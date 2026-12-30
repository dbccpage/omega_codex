import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.ThetaGerms.Rigidity
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Basic
import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TorsionTower.GaloisFromTowers

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Flow
open Matrix ProP.Family
open ProP.Family.Varieties (null_ne_zero torsionPoint_eq_smul_iff)
open ProP.Count (Mat)

variable {ι : ℂ ≃+* ℂ_[2]} {g N : ℕ} {Ω Ω' : Mat g ℂ} {ε ε' : ℝ}

theorem hasTaylorSum_unique {F : ℂ → ℂ} {a b : ℂ} (h : HasTaylorSum ι F a) (h' : HasTaylorSum ι F b) :
    a = b := ι.injective (HasSum.unique h h')

theorem coeff_zero_thetaJet (Ω : Mat g ℂ) (T N m β) :
    (thetaJet Ω T N m β).coeff 0 = torsionPoint Ω N m β := by
  rw [thetaJet, MumfordTateTateForms.taylorCoeff_zero₄, mulVec_zero, Germs.thetaGerm_apply_zero]

theorem torsionPoint_mul_order_smul_label {k : ℕ} (hk : k ≠ 0) (Ω : Mat g ℂ) (m) :
    torsionPoint Ω (k * N) ((k : ℤ) • m) = torsionPoint Ω N m := by
  refine congrArg (coord Ω) (funext fun i => ?_)
  simp
  field_simp

theorem label_eq_of_torsionPoint (h : IsPeriodMatrix Ω) (hN : Odd N) {U U' : Mat (g + g) ℤ}
    (e : ∀ m, torsionPoint Ω N (U *ᵥ m) = torsionPoint Ω N (U' *ᵥ m)) :
    U.map (Int.cast : ℤ → ZMod N) = U'.map Int.cast := by
  ext i j
  simpa using (torsionPoint_eq_smul_iff h hN _ _).1 ⟨1, (e (Pi.single j 1)).trans (one_smul ..).symm⟩ i

variable (t : Transport ι ε Ω Ω')

theorem hasTaylorSum_torsionPoint (hN : Odd N) (m β) :
    HasTaylorSum ι (fun z => torsionPoint (Ω + z • t.step) N m β)
      (t.scalar * torsionPoint Ω' N (t.label N *ᵥ m) β) := by
  simpa only [coeff_zero_thetaJet] using t.jets N hN m β 0

theorem hasTaylorSum_null (β) :
    HasTaylorSum ι (fun z => null (Ω + z • t.step) β) (t.scalar * null Ω' β) := by
  simpa only [mulVec_zero, Germs.torsionPoint_zero] using hasTaylorSum_torsionPoint t odd_one 0 β

theorem tate_eq {l : ℕ} [Fact l.Prime] {γ : Mat (g + g) ℤ_[l]}
    (h : ∀ a, γ.map (PadicInt.toZModPow a) = (t.label (l ^ a)).map Int.cast) : t.tate l = γ := by
  rw [Transport.tate, dif_pos ⟨γ, h⟩]
  generalize_proofs H
  exact Matrix.ext fun i j => PadicInt.ext_of_toZModPow.1 fun a =>
    congr_fun₂ ((H.choose_spec a).trans (h a).symm) i j

variable (ht : t.scalar ≠ 0)
include ht

theorem label_of_dvd (N M : ℕ) (hM : Odd M) (dvd : N ∣ M) :
    (t.label M).map (Int.cast : ℤ → ZMod N) = (t.label N).map Int.cast := by
  obtain ⟨k, rfl⟩ := exists_eq_mul_left_of_dvd dvd
  obtain ⟨hk, hN⟩ := Nat.odd_mul.1 hM
  refine label_eq_of_torsionPoint t.isPeriodMatrix hN fun m => funext fun β =>
    mul_left_cancel₀ ht (hasTaylorSum_unique ?_ (hasTaylorSum_torsionPoint t hN m β))
  simpa only [mulVec_smul, torsionPoint_mul_order_smul_label hk.pos.ne'] using hasTaylorSum_torsionPoint t hM ((k : ℤ) • m) β

theorem map_tate_of_ne_two (l : ℕ) [hl : Fact l.Prime] (two : l ≠ 2) (a : ℕ) :
    (t.tate l).map (PadicInt.toZModPow a) = (t.label (l ^ a)).map Int.cast := by
  choose γ hγ using fun i j => MumfordTateTateForms.LG.zmod_lim (l := l) (fun a => t.label (l ^ a) i j) fun a =>
    (map_intCast ..).trans
      (congr_fun₂ (label_of_dvd t ht _ _ (hl.out.odd_of_ne_two two).pow (pow_dvd_pow l a.le_succ)) i j)
  have h (a) : (of γ).map (PadicInt.toZModPow a) = (t.label (l ^ a)).map Int.cast := Matrix.ext (hγ · · a)
  rw [tate_eq t h, h]

theorem eq_of_jets {T : Mat (g + g) ℂ} {c : ℂ} (hT : Tᵀ * riemannForm ℂ g * T = riemannForm ℂ g)
    (jets : ∀ β d, HasTaylorSum ι (fun z => (thetaJet (Ω + z • t.step) 1 1 0 β).coeff d)
      (c * (thetaJet Ω' T 1 0 β).coeff d)) : T = t.deRham ∧ c = t.scalar := by
  have e (β d) := hasTaylorSum_unique (jets β d) (t.jets 1 odd_one 0 β d)
  rw [mulVec_zero] at e
  obtain ⟨β, hβ⟩ := Function.ne_iff.1 (null_ne_zero t.isPeriodMatrix)
  obtain rfl : c = t.scalar :=
    mul_right_cancel₀ hβ (by simpa only [coeff_zero_thetaJet, Germs.torsionPoint_zero] using e β 0)
  exact ⟨Germs.eq_of_thetaJet_eq t.isPeriodMatrix (.of_mul_eq_one_right _
    (Varieties.rosati_mul_self_of_symplectic hT)) (hT.trans t.symplectic.symm)
    fun β => MvPowerSeries.ext fun d => mul_left_cancel₀ ht (e β d), rfl⟩

theorem eq_of_step_eq (t' : Transport ι ε' Ω Ω') (step : t'.step = t.step) :
    t'.deRham = t.deRham ∧ t'.scalar = t.scalar ∧
      ∀ N, Odd N → (t'.label N).map (Int.cast : ℤ → ZMod N) = (t.label N).map Int.cast := by
  obtain ⟨deRham, scalar⟩ := eq_of_jets t ht (c := t'.scalar) t'.symplectic
    (by simpa only [step, mulVec_zero] using t'.jets 1 odd_one 0)
  refine ⟨deRham, scalar, fun N hN => label_eq_of_torsionPoint t.isPeriodMatrix hN fun m => funext fun β =>
    mul_left_cancel₀ ht (hasTaylorSum_unique ?_ (hasTaylorSum_torsionPoint t hN m β))⟩
  simpa only [step, scalar] using hasTaylorSum_torsionPoint t' hN m β

end MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Flow
