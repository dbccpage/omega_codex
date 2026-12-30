import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GapCount.PolarFunctionsStatement
import Gln.AnabelianGeometry.Foundations.Curves.PolarGaps.FinitelyManyGaps
import Gln.AnabelianGeometry.Foundations.RigidGeometry.RegularOffDiscs.MaximumPrinciple
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val)
namespace PolarDivisorDegree

theorem cst_val_one {K L : Type} [Field K] [Field L] [Algebra K L] (P : HPlace K L) {c : K} (hc : c ≠ 0) :
    P.1.valuation (algebraMap K L c) = 1 := by
  have hu : IsUnit (⟨algebraMap K L c, P.2.1 c⟩ : P.1) :=
    IsUnit.of_mul_eq_one (⟨algebraMap K L c⁻¹, P.2.1 c⁻¹⟩ : P.1)
      (Subtype.ext (by simp only [MulMemClass.mk_mul_mk, OneMemClass.coe_one]; rw [← map_mul, mul_inv_cancel₀ hc, map_one]))
  exact (P.1.valuation_eq_one_iff _).1 hu

theorem val_zero_of {K L : Type} [Field K] [Field L] [Algebra K L] (P : HPlace K L) {x : L} {c : K}
    (h : PadicSections.V.IsValueAtPlace P x c) (hx : P.1.valuation x < 1) : c = 0 := by
  unfold PadicSections.V.IsValueAtPlace at h
  by_contra hc
  have e : algebraMap K L c = x - (x - algebraMap K L c) := by ring
  have h1 : P.1.valuation (algebraMap K L c) < 1 := by
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hx h)
  rw [cst_val_one P hc] at h1
  exact lt_irrefl _ h1

variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
variable {M : GaussModel b F} {k : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} {r : ℕ}

theorem norm_lt_of_r (c : b.O) (hrc : b.r c = 0) : ‖b.j c.1‖ < 1 := by
  have hle : ‖b.j c.1‖ ≤ 1 := (b.ok.2.2.1 c.1).1 c.2
  refine lt_of_le_of_ne hle (fun heq => ?_)
  have hc0 : c.1 ≠ 0 := by
    intro h0; rw [h0, map_zero, norm_zero] at heq; exact zero_ne_one heq
  have hinv : c.1⁻¹ ∈ b.O := (b.ok.2.2.1 _).2 (by rw [map_inv₀, norm_inv, heq, inv_one])
  have hu : IsUnit c := IsUnit.of_mul_eq_one (⟨c.1⁻¹, hinv⟩ : b.O) (Subtype.ext (mul_inv_cancel₀ hc0))
  have := hu.map b.r
  rw [hrc] at this
  exact not_isUnit_zero this

theorem t_ne_zero : M.t ≠ 0 := fun h => M.ff.2.1 (h ▸ isAlgebraic_zero)

theorem A_iff_val (h1 : M1) (h2 : M2) (X : DiscExpansionDatum M k τ r) (a : F) :
    IsRegularOffDiscs X a ↔ ∀ P : HPlace Ω F, (∃ d ∈ b.O, Val P M.t d) → a ∈ P.1 := by
  constructor
  · intro ha P ⟨d, hdO, hd⟩
    refine (isRegularOffDiscs_iff X a).1 ha P (fun j hj => ?_)
    have hw : M.red (X.w j).1 M.t ∉ (X.w j).2.1 := (X.pl.2.2.1 (X.w j)).2 ⟨j, rfl⟩
    obtain ⟨c, hcP, hcw⟩ := hj M.t⁻¹ (by rw [LtL_D1_PtA.chart_eq_inv_of_reduction_not_mem hw]; exact FinitenessOfGaps.mem_self _)
    have ht : M.t ∈ M.V (X.w j).1 := maximumPrincipleOffDiscs_t _
    have hti : M.t⁻¹ ∈ M.V (X.w j).1 := LtL_D1_PtA.nm h1 (FinitenessOfGaps.mem_self _) _
    have ht0 : M.t ≠ 0 := t_ne_zero
    have hmul : M.red (X.w j).1 M.t * M.red (X.w j).1 M.t⁻¹ = 1 := by
      rw [← FinitenessOfGaps.red_mul _ ht hti, mul_inv_cancel₀ ht0]
      unfold GaussModel.red; rw [dif_pos (one_mem _)]; exact map_one _
    have hv : (X.w j).2.1.valuation (M.red (X.w j).1 M.t⁻¹) < 1 := by
      have hgt : 1 < (X.w j).2.1.valuation (M.red (X.w j).1 M.t) := by
        by_contra hc; push_neg at hc
        exact hw (((X.w j).2.1.valuation_le_one_iff _).1 hc)
      have hm := congrArg (X.w j).2.1.valuation hmul
      rw [map_mul, map_one] at hm
      by_contra hc; push_neg at hc
      have : 1 < (X.w j).2.1.valuation (M.red (X.w j).1 M.t) * (X.w j).2.1.valuation (M.red (X.w j).1 M.t⁻¹) :=
        one_lt_mul_of_lt_of_le hgt hc
      rw [hm] at this; exact lt_irrefl _ this
    have hrc : b.r c = 0 := val_zero_of (X.w j).2 hcw hv
    have hjc := norm_lt_of_r c hrc
    have hm := ResidueValueDivisor.isval_mul hd hcP
    rw [mul_inv_cancel₀ ht0] at hm
    unfold PadicSections.V.IsValueAtPlace at hm
    have e : algebraMap Ω F (1 - d * c.1) = 1 - algebraMap Ω F (d * c.1) := by rw [map_sub, map_one]
    have h1dc : 1 - d * c.1 = 0 := by
      by_contra hne
      rw [← e, cst_val_one P hne] at hm
      exact lt_irrefl _ hm
    have hlt : ‖b.j (d * c.1)‖ < 1 := by
      rw [map_mul, norm_mul]
      calc ‖b.j d‖ * ‖b.j c.1‖ ≤ 1 * ‖b.j c.1‖ := by
            gcongr; exact (b.ok.2.2.1 d).1 hdO
        _ < 1 := by rw [one_mul]; exact hjc
    rw [← sub_eq_zero.mp h1dc, map_one, norm_one] at hlt
    exact lt_irrefl _ hlt
  · intro H
    rw [isRegularOffDiscs_iff]
    intro P hP
    obtain ⟨w, hw⟩ := (h2 l Ω κ F b M).2.1 P
    have ht : M.red w.1 M.t ∈ w.2.1 := by
      by_contra h
      obtain ⟨j, hj⟩ := (X.pl.2.2.1 w).1 h
      exact hP j (hj ▸ hw)
    have hch : M.ch w = M.t := by unfold GaussModel.ch; rw [if_pos ht]
    obtain ⟨c, hc, -⟩ := hw M.t (by rw [hch]; exact FinitenessOfGaps.mem_self _)
    exact H P ⟨c.1, c.2, hc⟩

theorem A_gal (h1 : M1) (h2 : M2) (X : DiscExpansionDatum M k τ r) {σ : Au l} (hσ : IsIsometryFixingField k σ) {f : F} (hf : IsRegularOffDiscs X f) :
    IsRegularOffDiscs X ((τ σ).σ f) := by
  rw [A_iff_val h1 h2] at hf ⊢
  rintro P ⟨d, hdO, hd⟩
  obtain ⟨d', hd'⟩ := (τ σ).keep_symm d
  obtain ⟨c', hc', hjc'⟩ := X.pl.1.1.cst σ hσ d'
  have hsd : (τ σ).σ (algebraMap Ω F d') = algebraMap Ω F d := by
    rw [← hd', RingEquiv.apply_symm_apply]
  have hcd : c' = d := (algebraMap Ω F).injective (hc'.symm.trans hsd)
  have hd'O : d' ∈ b.O := by
    rw [b.ok.2.2.1] at hdO ⊢
    rw [← hσ.1 (b.j d'), ← hjc', hcd]; exact hdO
  have ht := (X.pl.1.2 σ hσ).1
  have hP' : f ∈ (HPlace.push (τ σ).inv P).1 := by
    apply hf
    refine ⟨d', hd'O, ?_⟩
    simp only [ArtinSchreierPicard.Val, PadicSections.V.IsValueAtPlace] at hd ⊢
    have h3 := (HPlace.push_lt_iff (τ σ).inv P (M.t - algebraMap Ω F d') 1).2 (by
      show P.1.valuation ((τ σ).σ.symm.symm (M.t - algebraMap Ω F d')) < P.1.valuation ((τ σ).σ.symm.symm 1)
      rw [RingEquiv.symm_symm, map_sub, hsd, ht, map_one, map_one]; exact hd)
    simpa using h3
  exact hP'

end PolarDivisorDegree
end PadicSections.G.LocalCurveModels
