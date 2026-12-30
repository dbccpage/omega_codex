import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.TateAlgebra.Reduction
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.UltrametricPolydiscs

open MvPowerSeries Filter

noncomputable section

variable {p : ℕ} [Fact p.Prime] {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  {σ : Type} {r : Red p K}

theorem isReduction_zero_iff_unitGaussNorm_lt_one {f : MvPowerSeries σ K} (hf : IsInUnitTateAlgebra f) : IsRed r f 0 ↔ gn f < 1 := by
  constructor
  · rintro ⟨-, hi, hc⟩
    refine unitGaussNorm_lt_of_norm_coeff_lt hf fun I => ?_
    have := hc I
    rw [CompatibilityTheory.MvPolynomial.coeff_zero] at this
    exact (r.res_eq_zero _ (hi I)).mp this
  · intro h
    have hi : ∀ I, ‖coeff I f‖ < 1 := fun I => (norm_coeff_le_unitGaussNorm hf I).trans_lt h
    exact ⟨hf, fun I => (hi I).le, fun I => by
      rw [CompatibilityTheory.MvPolynomial.coeff_zero]; exact (r.res_eq_zero _ (hi I).le).mpr (hi I)⟩

theorem isReduction_unique {f : MvPowerSeries σ K} {P Q : MvPolynomial σ r.k} (h : IsRed r f P)
    (h' : IsRed r f Q) : P = Q :=
  CompatibilityTheory.MvPolynomial.ext _ _ fun I => by rw [← h.2.2 I, ← h'.2.2 I]

theorem unitGaussNorm_sub_lt_one_of_isReduction {f h : MvPowerSeries σ K} {P : MvPolynomial σ r.k} (hf : IsRed r f P)
    (hh : IsRed r h P) : gn (f - h) < 1 := by
  have := isReduction_sub hf hh
  rw [sub_self] at this
  exact (isReduction_zero_iff_unitGaussNorm_lt_one (restrictedSeries_sub hf.1 hh.1)).mp this

theorem isReduction_of_unitGaussNorm_sub_lt_one {f h : MvPowerSeries σ K} {P : MvPolynomial σ r.k} (hf : IsRed r f P)
    (hh : IsInUnitTateAlgebra h) (hs : gn (h - f) < 1) : IsRed r h P := by
  have h0 : IsRed r (h - f) 0 := (isReduction_zero_iff_unitGaussNorm_lt_one (restrictedSeries_sub hh hf.1)).mpr hs
  have := isReduction_add hf h0
  rwa [add_sub_cancel, add_zero] at this

theorem exists_isReduction_of_integral (r : Red p K) {f : MvPowerSeries σ K} (hf : IsInUnitTateAlgebra f) (hi : HasIntegralCoeffs₃ f) :
    ∃ P : MvPolynomial σ r.k, IsRed r f P := by
  have hfin : (Function.support fun I : σ →₀ ℕ => r.res (coeff I f)).Finite := by
    have h1 := ((restricted_iff_tendsto_norm_coeff_cofinite f).mp hf).eventually (gt_mem_nhds one_pos)
    refine (Filter.eventually_cofinite.mp h1).subset fun I hI => ?_
    simp only [Function.mem_support] at hI
    intro hlt
    exact hI ((r.res_eq_zero _ (hi I)).mpr hlt)
  refine ⟨AddMonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite _ hfin), hf, hi, fun I => ?_⟩
  rfl

def residueLift₂ (r : Red p K) (c : r.k) : K := by
  classical
  exact if h : c = 0 then 0 else Classical.choose (r.res_surj c)

theorem norm_residueLift_le_one_and_residueMap_eq (r : Red p K) (c : r.k) : ‖residueLift₂ r c‖ ≤ 1 ∧ r.res (residueLift₂ r c) = c := by
  classical
  unfold residueLift₂
  split_ifs with h
  · subst h; simp [residueMap_zero]
  · exact Classical.choose_spec (r.res_surj c)

theorem residueLift_zero (r : Red p K) : residueLift₂ r 0 = 0 := by
  unfold residueLift₂; simp

theorem residueLift_ne_zero (r : Red p K) {c : r.k} (hc : c ≠ 0) : residueLift₂ r c ≠ 0 := by
  intro h
  have := (norm_residueLift_le_one_and_residueMap_eq r c).2
  rw [h, residueMap_zero] at this
  exact hc this.symm

theorem exists_mvPolynomial_isReduction_support_eq (r : Red p K) (P : MvPolynomial σ r.k) :
    ∃ f : MvPolynomial σ K, IsRed r (f : MvPowerSeries σ K) P ∧ f.support = P.support := by
  classical
  let f : MvPolynomial σ K :=
    AddMonoidAlgebra.ofCoeff (Finsupp.mapRange (residueLift₂ r) (residueLift_zero r) (AddMonoidAlgebra.coeff P))
  have hc : ∀ I, MvPolynomial.coeff I f = residueLift₂ r (MvPolynomial.coeff I P) := fun I =>
    Finsupp.mapRange_apply (hf := residueLift_zero r)
  refine ⟨f, ⟨restrictedSeries_coe_mvPolynomial f, fun I => ?_, fun I => ?_⟩, ?_⟩
  · rw [CompatibilityTheory.MvPolynomial.coeff_coe, hc]; exact (norm_residueLift_le_one_and_residueMap_eq r _).1
  · rw [CompatibilityTheory.MvPolynomial.coeff_coe, hc]; exact (norm_residueLift_le_one_and_residueMap_eq r _).2
  · ext I
    rw [CompatibilityTheory.MvPolynomial.mem_support_iff, CompatibilityTheory.MvPolynomial.mem_support_iff, hc]
    constructor
    · intro h h0; rw [h0, residueLift_zero] at h; exact h rfl
    · exact residueLift_ne_zero r

end

end AbsoluteGrothendieck.UltrametricPolydiscs
