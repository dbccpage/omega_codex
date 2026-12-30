import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscAutomorphisms.SubstitutionInverse
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.AxSenTate.CyclicExtension
noncomputable section
open Classical Filter Topology
set_option linter.unusedSectionVars false
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section O6J
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F}
  {k : FinitePadicSubfield l} {r : ℕ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {τ : Au l → ConstantPreservingAut₃ Ω F} {C : PolarGapLaurentChart D ℂ_[l] K}
  (X : ModelInDiscsAtInfinity M τ C)

theorem eq_of_coeff_expansion_disc_eq (i : Fin (r + 1)) {a a' : F} (h : C.co (X.ex a) i = C.co (X.ex a') i) : a = a' := by
  by_contra hne
  have hd : a - a' ≠ 0 := sub_ne_zero.2 hne
  have h0 : C.co (X.ex (a - a')) i = C.co (0 : K) i := by rw [map_sub, map_sub, Pi.sub_apply, h, sub_self, map_zero]; rfl
  have h1 := coeff_disc_mul_congr C.toLr i h0 (rfl : C.co (X.ex (a - a')⁻¹) i = C.co (X.ex (a - a')⁻¹) i)
  rw [← map_mul, mul_inv_cancel₀ hd, map_one, zero_mul, map_zero] at h1
  have := congrFun h1 0
  rw [laurentCoeff_one₂] at this
  simp at this

theorem galois_fixes_discParameter (σ : Au l) (hσ : IsIsometryFixingField k σ) (i : Fin (r + 1)) : (τ σ).σ (X.ta i) = X.ta i := by
  apply eq_of_coeff_expansion_disc_eq X i
  funext n
  rw [(X.xp.2.2 (X.ta i)).2.2.1 σ hσ i n, coeff_expansion_discParameter]
  by_cases h : n = 1
  · subst h; simp
  · rw [Pi.single_eq_of_ne h, map_zero]

theorem coeff_expansion_mem_of_galois_fixed (hAx : AxLemma₄) (a : F) (ha : ∀ σ, IsIsometryFixingField k σ → (τ σ).σ a = a) (j : Fin (r + 1)) (n : ℤ) :
    C.co (X.ex a) j n ∈ k.1 :=
  PadicSections.G.PrimeDegreeCyclicExtension.fixIn hAx k (fun σ hσ => by rw [← (X.xp.2.2 a).2.2.1 σ hσ j n, ha σ hσ])

theorem isClosed_baseField : IsClosed (k.1 : Set ℂ_[l]) := by
  haveI := k.2
  exact Submodule.closed_of_finiteDimensional (k.1.toSubalgebra.toSubmodule)

end O6J

section O6J2
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F}
  {k : FinitePadicSubfield l} {r : ℕ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {τ : Au l → ConstantPreservingAut₃ Ω F} {C : PolarGapLaurentChart D ℂ_[l] K}
  (X : ModelInDiscsAtInfinity M τ C)

theorem mem_baseField_of_hasSum {ι : Type} {f : ι → ℂ_[l]} {a : ℂ_[l]} (hf : HasSum f a) (h : ∀ i, f i ∈ k.1) : a ∈ k.1 :=
  isClosed_baseField.mem_of_tendsto hf (Filter.Eventually.of_forall (fun s => k.1.sum_mem (fun i _ => h i)))

theorem coeff_substitution_mem_baseField (hAx : AxLemma₄) (s0 : ConstantPreservingAut₃ Ω F) (hcomm : ∀ σ, IsIsometryFixingField k σ → (τ σ).σ * s0.σ = s0.σ * (τ σ).σ)
    (z : K →+* K) (hz : ∀ a, z (X.ex a) = X.ex (s0.σ a)) (π : Equiv.Perm (Fin (r + 1))) (U : Kˣ)
    (hf : ∀ x j m, HasSum (fun n : ℤ => C.co x (π j) n * C.co ((U ^ n : Kˣ) : K) j m) (C.co (z x) j m))
    (x : K) (hx : ∀ j n, C.co x j n ∈ k.1) (j : Fin (r + 1)) (m : ℤ) : C.co (z x) j m ∈ k.1 := by
  have hgfix : ∀ σ, IsIsometryFixingField k σ → (τ σ).σ (s0.σ (X.ta (π j))) = s0.σ (X.ta (π j)) := by
    intro σ hσ
    have := congrArg (fun e : F ≃+* F => e (X.ta (π j))) (hcomm σ hσ)
    change (τ σ).σ (s0.σ (X.ta (π j))) = s0.σ ((τ σ).σ (X.ta (π j))) at this
    rw [this, galois_fixes_discParameter X σ hσ]
  have hUj : C.co (U : K) j = C.co (X.ex (s0.σ (X.ta (π j)))) j := by
    funext m'
    have h1 := hf (X.ex (X.ta (π j))) j m'
    rw [hz, coeff_expansion_discParameter] at h1
    have key := h1.unique ((hasSum_ite_eq (1 : ℤ) (C.co ((U ^ (1 : ℤ) : Kˣ) : K) j m')).congr_fun (fun n => ?_))
    · rw [zpow_one] at key; exact key.symm
    · by_cases hn : n = 1
      · subst hn; simp
      · simp [hn, Pi.single_eq_of_ne hn]
  have hg0 : s0.σ (X.ta (π j)) ≠ 0 := (map_ne_zero s0.σ).2 (ne_zero_of_coeff_expansion_eq_single X (π j) (coeff_expansion_discParameter X (π j)))
  have hUn : ∀ n : ℤ, C.co ((U ^ n : Kˣ) : K) j = C.co (X.ex (s0.σ (X.ta (π j)) ^ n)) j := by
    intro n
    cases n with
    | ofNat k' =>
      rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, Units.val_pow_eq_pow_val, map_pow X.ex]
      exact coeff_disc_pow_congr C.toLr j hUj k'
    | negSucc k' =>
      rw [zpow_negSucc, zpow_negSucc]
      refine coeff_disc_inv_congr C.toLr j (x := ((U ^ (k' + 1) : Kˣ) : K)) (y := X.ex (s0.σ (X.ta (π j)) ^ (k' + 1)))
        (Units.mul_inv _) (by rw [← map_mul, mul_inv_cancel₀ (pow_ne_zero _ hg0), map_one]) ?_
      rw [Units.val_pow_eq_pow_val, map_pow X.ex]
      exact coeff_disc_pow_congr C.toLr j hUj _
  refine mem_baseField_of_hasSum (hf x j m) (fun n => k.1.mul_mem (hx _ _) ?_)
  rw [hUn n]
  exact coeff_expansion_mem_of_galois_fixed X hAx _ (fun σ hσ => by rw [map_zpow₀, hgfix σ hσ]) j m

end O6J2

theorem substitution_preserves_rationality (hAx : AxLemma₄) : O6d := by
  intro l r f _ k ρ R Ω κ F _ _ _ _ _ P b M τ S X s ζ hs ht hτ hz x hx
  obtain ⟨hex, hnorm, -, -, -, ⟨π, U, -, -, -, hf⟩, ⟨π', U', -, -, -, hf'⟩⟩ := hz
  refine ⟨⟨(hnorm x).1.trans hx.1, fun j n => coeff_substitution_mem_baseField X hAx s hτ ζ.toRingHom (fun a => (hex a).symm) π U hf x hx.2 j n⟩,
    ⟨(hnorm x).2.trans hx.1, fun j n => coeff_substitution_mem_baseField X hAx s.inv (fun σ hσ => Commute.inv_right (hτ σ hσ))
      ζ.symm.toRingHom (fun a => ?_) π' U' hf' x hx.2 j n⟩⟩
  show ζ.symm (X.ex a) = X.ex (s.σ.symm a)
  rw [RingEquiv.symm_apply_eq, ← hex, RingEquiv.apply_symm_apply]

end PadicSections.G.LocalCurveModels
