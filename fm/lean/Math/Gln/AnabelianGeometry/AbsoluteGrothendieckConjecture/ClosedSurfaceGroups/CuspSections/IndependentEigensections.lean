import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.CuspSections.Saturation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.FieldExtension

namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CuspSections
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W71.Ch PowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h R : ℕ}
  {β : (Fin h → ℤ_[p]) → CC} {T : Matrix (Fin R) (Fin R) (PowerSeries CC)} {δ : Fin R → Fin h → ℤ_[p]}

def differentialLinearMap (β : (Fin h → ℤ_[p]) → CC) (δ : Fin R → Fin h → ℤ_[p]) :
    (Fin R → PowerSeries CC) →ₗ[PowerSeries CC] PowerSeries CC where
  toFun := dd β δ
  map_add' a b := by simp [dd, add_mul, Finset.sum_add_distrib]
  map_smul' a b := by simp [dd, Finset.mul_sum, mul_assoc]

theorem C_mul_smul_eq_smul_smul (k : CC) (f : PowerSeries CC) (v : Fin R → PowerSeries CC) : (C k * f) • v = k • f • v := by
  funext r
  simp [smul_eq_C_mul, mul_assoc]

theorem isEig_es_smul_and_dd_eq_zero (hc : holomorphicClosureProperties β) {y x : CC} {w : Fin R → PowerSeries CC} (h1 : IsEig β T y w) (h2 : dd β δ w = 0)
    (e : Eqv β y x) : IsEig β T x (es (x - y) • w) ∧ dd β δ (es (x - y) • w) = 0 := by
  obtain ⟨a, rfl⟩ := e
  rw [add_sub_cancel_left]
  exact ⟨isEig_es_smul hc h1 a, ((differentialLinearMap β δ).map_smul _ _).trans (by rw [show differentialLinearMap β δ w = 0 from h2, smul_zero])⟩

structure independentEigensectionFamily (β : (Fin h → ℤ_[p]) → CC) (T : Matrix (Fin R) (Fin R) (PowerSeries CC))
    (δ : Fin R → Fin h → ℤ_[p]) {n : ℕ} (y : Fin n → CC) (w : Fin n → Fin R → PowerSeries CC) : Prop where
  ex : exponentialProperties β
  eig : ∀ f, IsEig β T (y f) (w f)
  cyc : ∀ f, dd β δ (w f) = 0
  li : LinearIndependent (PowerSeries CC) w
  form : ∃ (ρ : PowerSeries CC) (Ψ : Fin n → Fin R → PowerSeries CC), ρ ≠ 0 ∧ Hol β ρ ∧ (∀ f r, Hol β (Ψ f r)) ∧
    ∀ (c : Fin n → PowerSeries CC) f, ∑ r, Ψ f r * (∑ f', c f' • w f') r = ρ * c f

def shiftedSectionSpan (β : (Fin h → ℤ_[p]) → CC) {n : ℕ} (y : Fin n → CC) (w : Fin n → Fin R → PowerSeries CC) (x : CC) :
    Submodule CC (Fin R → PowerSeries CC) := Submodule.span CC {v | ∃ f, Eqv β (y f) x ∧ v = es (x - y f) • w f}

variable {n : ℕ} {y : Fin n → CC} {w : Fin n → Fin R → PowerSeries CC}

theorem sum_shifted_sections_mem {ι : Type} {y : ι → CC} {w : ι → Fin R → PowerSeries CC} {x : CC}
    {N : Submodule CC (Fin R → PowerSeries CC)} (J : Finset ι) {k : ι → CC} (hk : ∀ i ∈ J, k i = 0 ∨ Eqv β (y i) x)
    (hN : ∀ i, Eqv β (y i) x → es (x - y i) • w i ∈ N) : ∑ i ∈ J, (C (k i) * es (x - y i)) • w i ∈ N := by
  refine N.sum_mem fun i hi => ?_
  rw [C_mul_smul_eq_smul_smul]
  rcases hk i hi with h | h
  · simp [h]
  · exact N.smul_mem _ (hN i h)

theorem independentEigensectionFamily.sat (H : independentEigensectionFamily β T δ y w) {x : CC} {v : Fin R → PowerSeries CC} (hv : IsEig β T x v)
    {c : PowerSeries CC} (c0 : c ≠ 0) (hm : c • v ∈ Submodule.span (PowerSeries CC) (Set.range w)) :
    v ∈ shiftedSectionSpan β y w x := by
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hm
  have h1 := quotientEigenDefect_smul T c x v
  rw [← hg, quotientEigenDefect_sum _ fun f => (H.eig f).2, show eigenDefectOperator T x v = 0 from funext fun i => sub_eq_zero.2 (hv.2 i),
    smul_zero] at h1
  choose k hk using fun f => H.ex.mer (x - y f) (g f) c c0 (sub_eq_zero.1
    ((mul_eq_zero.1 (Fintype.linearIndependent_iff.1 H.li _ h1 f)).resolve_left X_ne_zero))
  have h2 : v = ∑ f, (C (k f) * es (x - y f)) • w f := by
    refine smul_right_injective _ c0 ?_
    show c • v = c • _
    rw [← hg, Finset.smul_sum]
    exact Finset.sum_congr rfl fun f _ => by rw [smul_smul, hk f, mul_comm]
  obtain ⟨ρ, Ψ, h3, h4, h5, h6⟩ := H.form
  rw [h2]
  refine sum_shifted_sections_mem _ (fun f _ => H.ex.coef h3 h4 ?_) fun f hf => Submodule.subset_span ⟨f, hf, rfl⟩
  rw [mul_comm, ← h6 (fun f => C (k f) * es (x - y f)) f, ← h2]
  exact (holomorphicSubring H.ex.cl).sum_mem fun r _ => (holomorphicSubring H.ex.cl).mul_mem (h5 f r) (hv.1 r)

theorem independentEigensectionFamily.cu (H : independentEigensectionFamily β T δ y w) (x : CC) :
    KK β T δ x ⊓ (Submodule.span (PowerSeries CC) (Set.range w)).restrictScalars CC = shiftedSectionSpan β y w x := by
  refine le_antisymm (fun v hv => H.sat ((mem_KK_iff_isEig_and_dd_eq_zero H.ex.cl _ _ x v).1 hv.1).1 one_ne_zero
    (by rw [one_smul]; exact hv.2)) (Submodule.span_le.2 ?_)
  rintro _ ⟨f, hf, rfl⟩
  exact ⟨Submodule.subset_span (isEig_es_smul_and_dd_eq_zero H.ex.cl (H.eig f) (H.cyc f) hf),
    Submodule.smul_mem (Submodule.span (PowerSeries CC) (Set.range w)) _ (Submodule.subset_span ⟨f, rfl⟩)⟩

open Classical in
theorem independentEigensectionFamily.rank (H : independentEigensectionFamily β T δ y w) (x : CC) :
    Module.finrank CC (shiftedSectionSpan β y w x) = (Finset.univ.filter fun f => Eqv β (y f) x).card := by
  have h1 : LinearIndependent (PowerSeries CC) fun f => es (x - y f) • w f := H.li.units_smul fun f => expSeriesUnit (x - y f)
  have h2 := (h1.restrict_scalars' CC).comp (fun f : {f // Eqv β (y f) x} => f.1) Subtype.val_injective
  have h3 : shiftedSectionSpan β y w x = Submodule.span CC (Set.range ((fun f => es (x - y f) • w f) ∘
      fun f : {f // Eqv β (y f) x} => f.1)) := congrArg (Submodule.span CC) (Set.ext fun v =>
    ⟨fun ⟨f, h, e⟩ => ⟨⟨f, h⟩, e.symm⟩, fun ⟨f, e⟩ => ⟨f.1, f.2, e.symm⟩⟩)
  rw [← Fintype.card_subtype, ← finrank_span_eq_card h2, h3]

theorem independentEigensectionFamily.last (H : independentEigensectionFamily β T δ y w) {xu : Fin R → CC} {u : Fin R → Fin R → PowerSeries CC}
    (hu : Split p β T xu u) {x : CC} {v : Fin R → PowerSeries CC} (h1 : ∀ r, Hol β (v r)) (h2 : dd β δ v = 0)
    (h3 : ∃ c : PowerSeries CC, c ≠ 0 ∧ c • (ThetaConnection T v - (1 + C x * X : PowerSeries CC) • v) ∈
      Submodule.span (PowerSeries CC) (Set.range w)) :
    ∃ v0 ∈ KK β T δ x, ∃ c : PowerSeries CC, c ≠ 0 ∧ c • (v - v0) ∈ Submodule.span (PowerSeries CC) (Set.range w) := by
  obtain ⟨-, -, he, A1, A2, hA, -, hX⟩ := hu
  have h4 : (X : PowerSeries CC) • v = ∑ i, A2.mulVec v i • u i := by
    have h5 := congrArg (fun B => B.mulVec v) hX
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at h5
    rw [h5]
    funext r
    simp [Matrix.mulVec, dotProduct, mul_comm]
  obtain ⟨J, k, hk, c, c0, hc⟩ := eigensection_congr_mod_saturation H.ex (fun f => (H.eig f).2) (fun i => (he i).2) (x := x) (v := v) h3
    Finset.univ X (A2.mulVec v) X_ne_zero (hol_X H.ex.cl.zero)
    (fun i => (holomorphicSubring H.ex.cl).sum_mem (t := Finset.univ) fun r _ => (holomorphicSubring H.ex.cl).mul_mem (hA i r).2 (h1 r))
    (by rw [h4, sub_self]; exact Submodule.zero_mem _)
  refine ⟨_, Submodule.subset_span ⟨?_, ?_⟩, c, c0, hc⟩
  · refine sum_shifted_sections_mem (N := eigensectionSubmodule₃ H.ex.cl T x) J hk ?_
    rintro i ⟨a, rfl⟩
    rw [add_sub_cancel_left]
    exact isEig_es_smul H.ex.cl (he i) a
  · have h6 : Submodule.span (PowerSeries CC) (Set.range w) ≤ LinearMap.ker (differentialLinearMap β δ) :=
      Submodule.span_le.2 (by rintro _ ⟨f, rfl⟩; exact H.cyc f)
    have h7 := LinearMap.mem_ker.1 (h6 hc)
    rw [map_smul, map_sub, show differentialLinearMap β δ v = 0 from h2, zero_sub, smul_eq_mul, mul_eq_zero, neg_eq_zero] at h7
    exact h7.resolve_left c0

end
end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.CuspSections
