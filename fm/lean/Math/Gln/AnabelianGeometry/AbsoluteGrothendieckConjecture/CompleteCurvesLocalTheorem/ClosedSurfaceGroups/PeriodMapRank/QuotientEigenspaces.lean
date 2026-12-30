import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PeriodMapRank.QuotientConnection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PeriodMapRank.EigenvectorSum

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.R1
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W71.Ch AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CuspSections PowerSeries Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h R r n : ℕ}
  {β : (Fin h → ℤ_[p]) → CC} {T : Matrix (Fin R) (Fin R) (PowerSeries CC)}
  {w : Fin n → Fin R → PowerSeries CC} {y : Fin n → CC}

theorem r1_sat_zero (H : exponentialProperties β) (hw : ∀ f, IsEig β T (y f) (w f)) {x : CC} (hx : ∀ f, ¬ Eqv β (y f) x)
    {v : Fin R → PowerSeries CC} (hv : IsEig β T x v)
    (hs : v ∈ powerSeriesSaturation (Submodule.span (PowerSeries CC) (Set.range w))) : v = 0 := by
  obtain ⟨c, hc, hs⟩ := hs
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hs
  obtain ⟨c', g', h1, h2, h3, h4⟩ := r1_coef (holomorphicSubring H.cl) Finset.univ v w hv.1 (fun f => (hw f).1) ⟨c, g, hc, hg.symm⟩
  obtain ⟨J, k, hk, d, hd, h5⟩ := eigensection_congr_mod_saturation (T := T) H (n := 0) (w := Fin.elim0) (y := Fin.elim0) (fun i => i.elim0)
    (fun f => (hw f).2) (x := x) (v := v) (by
      rw [show eigenDefectOperator T x v = 0 from funext fun i => sub_eq_zero.2 (hv.2 i)]; exact Submodule.zero_mem _)
    Finset.univ c' g' h1 h2 h3 (by rw [h4, sub_self]; exact Submodule.zero_mem _)
  rw [Finset.sum_eq_zero fun i hi => by rw [(hk i hi).resolve_right (hx i), map_zero, zero_mul, zero_smul], sub_zero,
    Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at h5
  exact (smul_eq_zero.1 h5).resolve_left hd

theorem r1_sat_last (H : exponentialProperties β) (hw : ∀ f, IsEig β T (y f) (w f)) {xu : Fin R → CC}
    {u : Fin R → Fin R → PowerSeries CC} (hu : Split p β T xu u) {x : CC} {v : Fin R → PowerSeries CC}
    (h1 : ∀ r, Hol β (v r)) (h3 : eigenDefectOperator T x v ∈ powerSeriesSaturation (Submodule.span (PowerSeries CC) (Set.range w))) :
    ∃ v0, IsEig β T x v0 ∧ v - v0 ∈ powerSeriesSaturation (Submodule.span (PowerSeries CC) (Set.range w)) := by
  obtain ⟨-, -, he, A1, A2, hA, -, hX⟩ := hu
  have h4 : (X : PowerSeries CC) • v = ∑ i, A2.mulVec v i • u i := by
    have h5 := congrArg (fun B => B.mulVec v) hX
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at h5
    rw [h5]
    funext r
    simp [Matrix.mulVec, dotProduct, mul_comm]
  obtain ⟨J, k, hk, hc⟩ := eigensection_congr_mod_saturation H (fun f => (hw f).2) (fun i => (he i).2) (x := x) (v := v) h3
    Finset.univ X (A2.mulVec v) X_ne_zero (hol_X H.cl.zero)
    (fun i => (holomorphicSubring H.cl).sum_mem (t := Finset.univ) fun r _ => (holomorphicSubring H.cl).mul_mem (hA i r).2 (h1 r))
    (by rw [h4, sub_self]; exact Submodule.zero_mem _)
  refine ⟨_, ?_, hc⟩
  refine sum_shifted_sections_mem (N := eigensectionSubmodule₃ H.cl T x) J hk ?_
  rintro i ⟨a, rfl⟩
  rw [add_sub_cancel_left]
  exact isEig_es_smul H.cl (he i) a

def r1_Hp (β : (Fin h → ℤ_[p]) → CC) (A : Matrix (Fin r) (Fin R) (PowerSeries CC)) (u : Fin r → PowerSeries CC) :
    Prop := ∃ v, (∀ i, Hol β (v i)) ∧ A *ᵥ v = u

theorem r1_dim (H : exponentialProperties β) (hw : ∀ f, IsEig β T (y f) (w f)) {xu : Fin R → CC}
    {u : Fin R → Fin R → PowerSeries CC} (hu : Split p β T xu u)
    {A : Matrix (Fin r) (Fin R) (PowerSeries CC)} {B : Matrix (Fin R) (Fin r) (PowerSeries CC)}
    (Q : r1_Q (powerSeriesSaturation (Submodule.span (PowerSeries CC) (Set.range w))) A B) {δ : Fin R → PowerSeries CC}
    (hδ : ∀ v ∈ powerSeriesSaturation (Submodule.span (PowerSeries CC) (Set.range w)), δ ⬝ᵥ v = 0) {x : CC}
    (hx : ∀ f, ¬ Eqv β (y f) x) (hd : ∀ v ∈ Eig β T x, δ ⬝ᵥ v = 0) :
    Module.finrank CC (kernelEigenSpan (r1_Hp β A) (quotientThetaMatrix A B T) (δ ᵥ* B) x) = Module.finrank CC (Eig β T x) := by
  have hT := r1_sat_Th fun f => (hw f).2
  let f : (Fin R → PowerSeries CC) →ₗ[CC] (Fin r → PowerSeries CC) := A.mulVecLin.restrictScalars CC
  have hf : ∀ v, f v = A *ᵥ v := fun _ => rfl
  have e : kernelEigenSpan (r1_Hp β A) (quotientThetaMatrix A B T) (δ ᵥ* B) x = (Eig β T x).map f := by
    refine le_antisymm (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨⟨⟨v, h1, rfl⟩, h2⟩, -⟩
      obtain ⟨v0, h3, h4⟩ := r1_sat_last H hw hu (x := x) h1 ((Q.ker _).1 (by
        rw [eigenDefectOperator, mulVec_sub, mulVec_smul, ← Q.th hT, sub_eq_zero]
        exact funext h2))
      exact ⟨v0, (mem_Eig H.cl T x v0).2 h3, (Q.congr h4).symm⟩
    · rintro _ ⟨v, hv, rfl⟩
      have h1 := (mem_Eig H.cl T x v).1 hv
      refine Submodule.subset_span ⟨⟨⟨v, h1.1, rfl⟩, fun i => ?_⟩, ?_⟩
      · rw [hf, Q.th hT, show ThetaConnection T v = (1 + C x * X : PowerSeries CC) • v from funext h1.2, mulVec_smul]
        rfl
      · rw [hf, Q.dot hδ, hd v hv]
  rw [e, ← LinearMap.range_domRestrict]
  refine LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 fun v hv => Subtype.ext ?_)
  exact r1_sat_zero H hw hx ((mem_Eig H.cl T x v).1 v.2) ((Q.ker _).1 hv)

theorem r1_eig_dot {x : Fin R → CC} {u : Fin R → Fin R → PowerSeries CC} (hu : EigBasis p β T x u) {i0 : Fin R}
    (h0 : x i0 = 0) {δ : Fin R → PowerSeries CC} (hδ : ∀ i, i ≠ i0 → δ ⬝ᵥ u i = 0) {z : CC} (hz : ¬ Eqv β 0 z) :
    ∀ v ∈ Eig β T z, δ ⬝ᵥ v = 0 := by
  intro v hv
  rw [(hu.2.2.2.2 z).1] at hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i, hi, rfl⟩ := hv
    rw [dotProduct_smul, hδ i fun e => hz (by rwa [e, h0] at hi), smul_zero]
  | zero => exact dotProduct_zero _
  | add a b _ _ ha hb => rw [dotProduct_add, ha, hb, add_zero]
  | smul c a _ ha => rw [dotProduct_smul, ha, smul_zero]

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.R1
