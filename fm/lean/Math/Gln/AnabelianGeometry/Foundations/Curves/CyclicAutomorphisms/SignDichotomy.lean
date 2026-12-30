import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CyclicAutomorphisms.MinimalPolynomialKernel
noncomputable section
open Classical Polynomial Matrix
namespace PadicSections.G.LtL_MC_I
open PadicSections.B PadicSections.G.ArtinSchreierPicard PadicSections.G.LocalCurveModels PadicSections.G.LtL_MC_A PadicSections.G.LtL_MC_B PadicSections.G.LtL_MC_C PadicSections.G.LtL_MC_G PadicSections.G.LtL_MC_H

variable {l : ℕ} [Fact l.Prime] {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F]

theorem ne_const {z : F} (hz : Transcendental Ω z) (c : Ω) : z ≠ algebraMap Ω F c := fun h =>
  hz (h ▸ isAlgebraic_algebraMap c)

theorem w_ne {l j m : ℕ} {y : Ω} {z w : F} (hz : Transcendental Ω z) (hw : w ^ l ^ m = hh l j m (algebraMap Ω F y) z)
    (hl : 0 < l) : w ≠ 0 := by
  rintro rfl
  rw [zero_pow (pow_pos hl m).ne'] at hw
  unfold hh at hw
  rcases mul_eq_zero.1 hw.symm with h | h
  · rcases mul_eq_zero.1 h with h | h
    · exact ne_const hz 0 (by rw [h, map_zero])
    · exact ne_const hz y (sub_eq_zero.1 (eq_zero_of_pow_eq_zero h))
  · exact ne_const hz 1 (by rw [map_one]; exact sub_eq_zero.1 (eq_zero_of_pow_eq_zero h))

theorem eq_pow_pred_of_Tz_inv {z w : F} {ξ : Ω} {ζ ζ' : ConstantPreservingAut₃ Ω F} (N : ℕ) (hS : IntermediateField.adjoin Ω {z, w} = ⊤)
    (hξN : ξ ^ (N - 1) = ξ⁻¹) (hζ : FixesBaseScalesFibre z w ζ 1 ξ) (hζ' : FixesBaseScalesFibre z w ζ' 1 ξ⁻¹) : ζ'.σ = ζ.σ ^ (N - 1) := by
  obtain ⟨pz, pw, pc⟩ := pow_gen hζ (N - 1)
  obtain ⟨h1, hz', hw'⟩ := hζ'
  refine ext_equiv _ hS _ _ (fun d => ?_) (fun x hx => ?_)
  · rw [aut_algebraMap_eq_of_trivial_on_constants h1, pc]
  · rcases hx with h | h
    · rw [h, hz', pz]
    · rw [Set.mem_singleton_iff.1 h, hw', pw, hξN]

theorem sign (T : PicardTorsionBasis l Ω F) {i m : ℕ} {y ξ : Ω} {z w : F} {ζ ζ' : ConstantPreservingAut₃ Ω F} {θ₀ θ : ℂ_[l]}
    {φ : Pic Ω F →+ Pic Ω F} (hcv : Cv l i m y z w) (hξ : IsPrimitiveRoot ξ (l ^ m)) (hθ₀ : IsPrimitiveRoot θ₀ (l ^ m))
    (hζ : FixesBaseScalesFibre z w ζ 1 ξ) (hζ' : FixesBaseScalesFibre z w ζ' 1 ξ⁻¹)
    (hφ : if y = 0 then φ = Pic.push ζ + Pic.push ζ' ∧ θ = θ₀ + θ₀⁻¹ else φ = Pic.push ζ ∧ θ = θ₀) (hV : Vp T φ θ ≠ ⊥)
    (t : ConstantPreservingAut₃ Ω F) (g : Ω ≃+* Ω) (β : Ω) (ht : FixesBaseScalesFibre z w t g β ∨ ActsByTwistedInvolution y z w t g β) (hcm : T.m t * T.mt φ = T.mt φ * T.m t) :
    t.σ * ζ.σ = ζ.σ * t.σ ∨ ζ.σ * t.σ * ζ.σ = t.σ := by
  obtain ⟨⟨-, hl2, hi1, him, -⟩, ⟨hz, hS, hw⟩⟩ := hcv
  have hlpos : 0 < l := (Fact.out : l.Prime).pos
  set N := l ^ m with hNdef
  have hN : 0 < N := pow_pos hlpos m
  haveI : NeZero N := ⟨hN.ne'⟩
  have hz0 : z ≠ 0 := by rw [← map_zero (algebraMap Ω F)]; exact ne_const hz 0
  have hw0 : w ≠ 0 := w_ne hz hw hlpos
  have hξ0 : ξ ≠ 0 := hξ.ne_zero hN.ne'
  have hξinv : ξ ^ (N - 1) = ξ⁻¹ := by
    apply eq_inv_of_mul_eq_one_left; rw [← pow_succ, Nat.sub_add_cancel hN, hξ.pow_eq_one]
  have key : ∀ c : ℕ, t.σ * ζ.σ = ζ.σ ^ c * t.σ → ξ ^ c = ξ ∨ ξ ^ c * ξ = 1 := by
    intro c hrel
    set Z := T.m ζ
    obtain ⟨uN, huN, -⟩ := EquivariantMatrixRingMap.pow_ex T ζ N
    have hZN : Z ^ N = 1 := by
      rw [← autAction_pow T ζ N uN huN]; exact autAction_one T uN (by rw [huN]; exact pow_one_of hS hζ N hξ.pow_eq_one)
    obtain ⟨uc, huc, -⟩ := EquivariantMatrixRingMap.pow_ex T ζ c
    have hAZ : T.m t * Z = Z ^ c * T.m t := by
      rw [← autAction_mul T t ζ (constAutMul t ζ) rfl, ← autAction_pow T ζ c uc huc, ← autAction_mul T uc t (constAutMul uc t) rfl]
      apply autAction_congr
      show t.σ * ζ.σ = uc.σ * t.σ
      rw [huc, hrel]
    obtain ⟨u, hu, hPu⟩ := exists_aeval_minpoly_mulVec_eq_zero_of_Vp_ne_bot T φ θ hV
    have fin : ∀ η : ℂ_[l], IsPrimitiveRoot η N → (η ^ c = η ∨ η ^ c * η = 1) → ξ ^ c = ξ ∨ ξ ^ c * ξ = 1 := by
      intro η hη h
      have h1 : ξ * ξ ^ (N - 1) = 1 := by rw [← pow_succ', Nat.sub_add_cancel hN, hξ.pow_eq_one]
      rcases h with h | h
      · left
        have e : η ^ (c + (N - 1)) = 1 := by
          rw [pow_add, h, ← pow_succ', Nat.sub_add_cancel hN, hη.pow_eq_one]
        have e2 := (hξ.pow_eq_one_iff_dvd _).2 ((hη.pow_eq_one_iff_dvd _).1 e)
        rw [pow_add] at e2
        exact mul_right_cancel₀ (pow_ne_zero _ hξ0) (e2.trans h1.symm)
      · right
        rw [← pow_succ] at h ⊢
        exact (hξ.pow_eq_one_iff_dvd _).2 ((hη.pow_eq_one_iff_dvd _).1 h)
    by_cases hy : y = 0
    · rw [if_pos hy] at hφ
      obtain ⟨hφe, hθe⟩ := hφ
      have hζ'σ : ζ'.σ = ζ.σ ^ (N - 1) := by
        obtain ⟨pz, pw, pc⟩ := pow_gen hζ (N - 1)
        obtain ⟨h1, hz', hw'⟩ := hζ'
        refine ext_equiv _ hS _ _ (fun d => ?_) (fun x hx => ?_)
        · rw [aut_algebraMap_eq_of_trivial_on_constants h1, pc]
        · rcases hx with h | h
          · rw [h, hz', pz]
          · rw [Set.mem_singleton_iff.1 h, hw', pw, hξinv]
      have hMx : T.mt φ = aeval Z ((X : ℚ_[l][X]) + X ^ (N - 1)) := by
        rw [hφe, mt_add₂, map_add, map_pow, aeval_X]
        show Z + T.m ζ' = Z + Z ^ (N - 1)
        rw [autAction_pow T ζ (N - 1) ζ' hζ'σ]
      obtain ⟨η, hηN, hsg, hP⟩ := LtL_MC_D.main Z (T.m t) (T.m t.inv) (T.mt φ) N c hN hZN (autAction_inv_mul T t) hAZ _
        (Or.inr rfl) hMx hcm (minpoly ℚ_[l] θ) u hu hPu
      rw [hθe] at hP
      simp only [map_add, map_pow, aeval_X] at hP
      exact fin η (LtL_MC_E.isPrimitiveRoot_of_aeval_minpoly_add_inv θ₀ N hN hθ₀ η hηN hP) hsg
    · rw [if_neg hy] at hφ
      obtain ⟨hφe, hθe⟩ := hφ
      have hMx : T.mt φ = aeval Z (X : ℚ_[l][X]) := by rw [hφe, aeval_X]; rfl
      obtain ⟨η, hηN, hsg, hP⟩ := LtL_MC_D.main Z (T.m t) (T.m t.inv) (T.mt φ) N c hN hZN (autAction_inv_mul T t) hAZ _
        (Or.inl rfl) hMx hcm (minpoly ℚ_[l] θ) u hu hPu
      rw [hθe, aeval_X] at hP
      exact fin η (LtL_MC_E.isPrimitiveRoot_of_aeval_minpoly θ₀ N hN hθ₀ η hP) hsg
  have hgξ : IsPrimitiveRoot (g ξ) N := hξ.map_of_injective g.injective
  rcases ht with ht | ht
  · obtain ⟨c, -, hc⟩ := hξ.eq_pow_of_pow_eq_one hgξ.pow_eq_one
    obtain ⟨s1, s2⟩ := commute_or_dihedral_of_scaling hS hξ0 hζ ht
    rcases key c (scaling_mul_eq_pow_mul hS hζ ht c hc) with h | h
    · exact Or.inl (s1 (hc.symm.trans h))
    · exact Or.inr (s2 (hc.symm.trans (eq_inv_of_mul_eq_one_left h)))
  · obtain ⟨c, -, hc⟩ := hξ.eq_pow_of_pow_eq_one hgξ.inv.pow_eq_one
    obtain ⟨s1, s2⟩ := commute_or_dihedral_of_inversion hS hz0 hw0 hξ0 hζ ht
    rcases key c (inversion_mul_eq_pow_mul hS hz0 hw0 hξ0 hζ ht c hc) with h | h
    · exact Or.inl (s1 (by rw [← inv_inv (g ξ), ← hc, h]))
    · exact Or.inr (s2 (by rw [← inv_inv (g ξ), ← hc, eq_inv_of_mul_eq_one_left h, inv_inv]))

end PadicSections.G.LtL_MC_I
