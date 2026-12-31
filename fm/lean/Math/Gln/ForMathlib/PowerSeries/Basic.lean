import Gln.ForMathlib.Compatibility02.Lemmas
import Gln.ForMathlib.Compatibility.ShortNames
later_mathlib

namespace MvPowerSeries

variable {σ τ A B k : Type*} [CommRing A] [CommRing B] [Field k]

instance isDomain [IsDomain A] : IsDomain (MvPowerSeries σ A) := NoZeroDivisors.to_isDomain _

instance charZero [CharZero A] : CharZero (MvPowerSeries σ A) :=
  (constantCoeff (σ := σ) (R := A)).charZero

theorem mem_range_map_iff {f : A →+* B} {F : MvPowerSeries σ B} :
    F ∈ (map (σ := σ) f).range ↔ ∀ α, coeff α F ∈ f.range := by
  refine ⟨fun ⟨G, hG⟩ α ↦ ⟨coeff α G, by simp [← hG]⟩, fun mem ↦ ?_⟩
  choose G hG using mem
  exact ⟨G, ext hG⟩

noncomputable def withCoeffsIn (O : Subring A) (σ : Type*) : Subring (MvPowerSeries σ A) :=
  (map (σ := σ) O.subtype).range

theorem mem_withCoeffsIn {O : Subring A} {F : MvPowerSeries σ A} :
    F ∈ withCoeffsIn O σ ↔ ∀ α, coeff α F ∈ O := by
  rw [withCoeffsIn, mem_range_map_iff, Subring.range_subtype]

open Matrix in
theorem det_coeff_mul_monomial_ne_zero {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (e : κ ↪ σ →₀ ℕ) {M : Matrix ι ι (MvPowerSeries σ k)}
    (det_ne : (M.map constantCoeff).det ≠ 0) :
    (of fun q q' : ι × κ ↦ coeff (e q.2) (M q.1 q'.1 * monomial (e q'.2) 1)).det ≠ 0 := by
  rw [Ne, ← exists_mulVec_eq_zero_iff]
  rintro ⟨r, ne, zero⟩
  suffices ∀ α, (fun j ↦ r (j, α)) = 0 from ne (funext fun q ↦ congrFun (this q.2) q.1)
  intro α
  induction α using (InvImage.wf e wellFounded_lt).induction with | _ α below
  have term (i j β) : coeff (e α) (M i j * monomial (e β) 1) * r (j, β) =
      if β = α then constantCoeff (M i j) * r (j, α) else 0 := by
    obtain rfl | ne := eq_or_ne β α
    · simp [coeff_mul_monomial]
    · have (le : e β ≤ e α) : r (j, β) = 0 := congrFun (below β (le.lt_of_ne (e.injective.ne ne))) j
      simp +contextual [coeff_mul_monomial, ne, this]
  refine eq_zero_of_mulVec_eq_zero det_ne (funext fun i ↦ ?_)
  simpa [mulVec, dotProduct, Fintype.sum_prod_type, term] using congrFun zero (i, α)

theorem C_dvd_iff_forall_dvd_coeff {a : A} {f : MvPowerSeries σ A} :
    C a ∣ f ↔ ∀ α, a ∣ coeff α f := by
  constructor
  · rintro ⟨g, rfl⟩ α
    exact ⟨coeff α g, coeff_C_mul α g a⟩
  · intro dvd
    choose g hg using dvd
    exact ⟨g, ext fun α ↦ (hg α).trans (coeff_C_mul α g a).symm⟩

theorem pderiv_map (f : A →+* B) (i : σ) (F : MvPowerSeries σ A) :
    CompatibilityTheory.MvPowerSeries.pderiv _ i (map f F) = map f (CompatibilityTheory.MvPowerSeries.pderiv _ i F) := by
  ext α
  simp [coeff_pderiv]

end MvPowerSeries
