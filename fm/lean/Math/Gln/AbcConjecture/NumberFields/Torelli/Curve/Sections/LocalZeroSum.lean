import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

noncomputable section
namespace AbcNumberFields.Torelli
open Complex Set Filter
open scoped Topology InnerProductSpace ComplexConjugate

namespace LocalZeroSums

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {Λ : AddSubgroup W} [DiscreteTopology Λ]
  {W' : Type} [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] [FiniteDimensional ℂ W']
  {Λ' : AddSubgroup W'} [DiscreteTopology Λ']

private theorem inner_multiset_sum {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (w : E) (A : Multiset ℂ) (f : ℂ → E) :
    ⟪w, (A.map f).sum⟫_ℂ = (A.map fun z => ⟪w, f z⟫_ℂ).sum := by
  have := map_multiset_sum (innerSL ℂ w) (A.map f)
  simpa [Multiset.map_map, Function.comp_def] using this

private theorem exists_local_sum [UptoTrack] {c : Curve Λ} {n : ℕ} {s : W → ℂ} {e : W}
    {Z : Multiset c.C} (h : Level Λ n s) (hZ : c.Zeros n s e Z) (m : c.toSurf.Map Λ')
    {β : W →L[ℂ] W'}
    (hβ : ∀ v w, ⟪w, β v⟫_ℂ = c.int fun P => m.curve.form w P * conj (c.form v P)) :
    ∃ G : W → W', AnalyticAt ℂ G e ∧ fderiv ℂ G e = (n : ℂ) • β ∧
      ∀ᶠ y in 𝓝 e, ∃ Y, c.Zeros n s y Y ∧ m.curve.sum Y - G y ∈ Λ' := by
  classical
  let T : Finset c.C := Z.toFinset
  let O : c.C → Set ℂ := fun P =>
    {z | AnalyticAt ℂ (m.lf P) z ∧ m.lf P z - m.curve.x (c.loc P z) ∈ Λ'}
  have hO : ∀ P, O P ∈ 𝓝 (c.pt P) := fun P =>
    (m.an P).eventually_analyticAt.and ((m.curve.curve_localLift_near P).mono fun z hz => hz.1)
  obtain ⟨A, -, hA, hd⟩ := hZ.track h (T := T) (fun P => by simp [T]) O hO
  let G : W → W' := fun y => ∑ P ∈ T, ((A P y).map (m.lf P)).sum
  have hg : ∀ (w : W') P, AnalyticOnNhd ℂ (fun z => ⟪w, m.lf P z⟫_ℂ) (O P) := fun w P z hz =>
    ((innerSL ℂ w).analyticAt _).comp hz.1
  have hG : ∀ w, (fun y => ⟪w, G y⟫_ℂ) = fun y => ∑ P ∈ T, ((A P y).map fun z => ⟪w, m.lf P z⟫_ℂ).sum :=
    fun w => funext fun y => by simp only [G, inner_sum, inner_multiset_sum]
  have hGw : ∀ w, AnalyticAt ℂ (fun y => ⟪w, G y⟫_ℂ) e := fun w => by
    rw [hG w]
    exact Finset.analyticAt_fun_sum _ fun P hP => (hd P hP _ (hg w P)).1
  have hGa : AnalyticAt ℂ G e := by
    let b := stdOrthonormalBasis ℂ W'
    have : G = fun y => ∑ i, ⟪b i, G y⟫_ℂ • b i := funext fun y => (b.sum_repr' (G y)).symm
    rw [this]
    exact Finset.analyticAt_fun_sum _ fun i _ => (hGw (b i)).smul analyticAt_const
  refine ⟨G, hGa, ?_, ?_⟩
  · ext1 v
    refine ext_inner_left ℂ fun w => ?_
    have h1 : ⟪w, fderiv ℂ G e v⟫_ℂ = fderiv ℂ (fun y => ⟪w, G y⟫_ℂ) e v := by
      rw [show (fun y => ⟪w, G y⟫_ℂ) = innerSL ℂ w ∘ G from rfl,
        ((innerSL ℂ w).hasFDerivAt.comp e hGa.differentiableAt.hasFDerivAt).fderiv]
      rfl
    rw [h1, hG w, fderiv_fun_sum fun P hP => (hd P hP _ (hg w P)).1.differentiableAt,
      sum_apply, smul_apply, inner_smul_right, hβ v w,
      ← hZ.res_sum h (T := T) (fun P hP => by simpa [T] using hP)
        (fun P => m.curve.form_hol w P) v]
    refine Finset.sum_congr rfl fun P hP => ?_
    rw [(hd P hP _ (hg w P)).2 v]
    refine planeResidue_congr (nhdsWithin_le_nhds ?_)
    filter_upwards [(m.an P).eventually_analyticAt, m.curve.curve_chartCoeff_form w P] with z hz hz'
    simp only [Pi.mul_apply]
    congr 1
    rw [show c.rd 1 0 (m.curve.form w) P z = m.curve.rd 1 0 (m.curve.form w) P z from rfl, hz']
    exact ((innerSL ℂ w).hasFDerivAt.comp_hasDerivAt z hz.differentiableAt.hasDerivAt).deriv
  · filter_upwards [hA] with y hy
    refine ⟨_, hy.1, ?_⟩
    rw [← neg_sub, neg_mem_iff]
    have hs : m.curve.sum (∑ P ∈ T, (A P y).map (c.loc P)) =
        ∑ P ∈ T, ((A P y).map fun z => m.curve.x (c.loc P z)).sum := by
      rw [Curve.sum, ← Multiset.coe_mapAddMonoidHom, map_sum, Multiset.sum_sum]
      simp [Multiset.map_map]
    rw [hs, ← Finset.sum_sub_distrib]
    refine Λ'.sum_mem fun P hP => ?_
    rw [← Multiset.sum_map_sub]
    refine Λ'.multiset_sum_mem _ fun a ha => ?_
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 ha
    exact ((hy.2 P hP).2 z hz).2

end LocalZeroSums

theorem localZeroSumLemmas_holds : LocalZeroSumLemmasOf := by
  intro _
  exact ⟨LocalZeroSums.exists_local_sum⟩

end AbcNumberFields.Torelli
