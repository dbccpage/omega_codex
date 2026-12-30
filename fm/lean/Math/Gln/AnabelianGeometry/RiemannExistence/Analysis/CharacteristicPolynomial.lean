import Gln.AnabelianGeometry.RiemannExistence.PuncturedPlaneCoverings
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section

namespace NonPolarizableAndCovers

open MeasureTheory Complex Metric
open scoped Classical

theorem analysis_lemma1 {ι : Type} (s : Finset ι) (a : ι → ℂ → ℂ) (z0 : ℂ)
    (ha : ∀ i ∈ s, DifferentiableAt ℂ (a i) z0) (k : ℕ) :
    DifferentiableAt ℂ (fun z => (∏ i ∈ s, (Polynomial.X - Polynomial.C (a i z))).coeff k) z0 := by
  induction s using Finset.induction_on generalizing k with
  | empty => simp
  | @insert j s hj ih =>
    have hs : ∀ i ∈ s, DifferentiableAt ℂ (a i) z0 := fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have haj : DifferentiableAt ℂ (a j) z0 := ha j (Finset.mem_insert_self j s)
    have hlin : ∀ m : ℕ,
        DifferentiableAt ℂ (fun z => (Polynomial.X - Polynomial.C (a j z)).coeff m) z0 := by
      intro m
      simp only [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
      split_ifs <;> first
        | exact (differentiableAt_const _).sub haj
        | exact (differentiableAt_const _).sub (differentiableAt_const _)
    simp only [Finset.prod_insert hj, Polynomial.coeff_mul]
    have key : (fun z => ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k,
        (Polynomial.X - Polynomial.C (a j z)).coeff x.1 *
          (∏ i ∈ s, (Polynomial.X - Polynomial.C (a i z))).coeff x.2) =
        ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, (fun z =>
          (Polynomial.X - Polynomial.C (a j z)).coeff x.1 *
            (∏ i ∈ s, (Polynomial.X - Polynomial.C (a i z))).coeff x.2) := by
      ext z
      simp
    rw [key]
    exact DifferentiableAt.sum (fun x _ => (hlin x.1).mul (ih hs x.2))

theorem charpoly_hol {S : Set ℂ} {Y : Type} [TopologicalSpace Y] {p : Y → Base S} (hc : Cov S Y p)
    (f : Y → ℂ) (hf : IsHolomorphicOnCover p Set.univ f) (k : ℕ) :
    DifferentiableOn ℂ (fun z : ℂ => if h : z ∈ S then 0 else
      ((hc.fib ⟨z, h⟩).toFinset.val.map (fun y => Polynomial.X - Polynomial.C (f y))).prod.coeff k) Sᶜ := by
  have hSc : IsOpen Sᶜ := hc.fin.isClosed.isOpen_compl
  intro z0 hz0
  refine DifferentiableAt.differentiableWithinAt ?_
  obtain ⟨-, U, hx0U, hUo, -, H, hH⟩ := hc.cov ⟨z0, hz0⟩
  letI : Fintype ↥(p ⁻¹' {(⟨z0, hz0⟩ : Base S)}) := (hc.fib ⟨z0, hz0⟩).fintype
  let toB : ℂ → Base S := fun z => if h : z ∈ S then ⟨z0, hz0⟩ else ⟨z, h⟩
  have htoB : ∀ z (h : z ∉ S), toB z = ⟨z, h⟩ := fun z h => dif_neg h
  have htoBc : ∀ z, z ∉ S → ContinuousAt toB z := by
    intro z hz
    apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
    refine continuousAt_id.congr ?_
    filter_upwards [hSc.mem_nhds hz] with w hw
    show w = ((toB w : Base S) : ℂ)
    rw [htoB w hw]
  let σ : ↥(p ⁻¹' {(⟨z0, hz0⟩ : Base S)}) → Base S → Y := fun i x =>
    if hx : x ∈ U then (H.symm (⟨x, hx⟩, i)).1 else i.1
  have hpsym : ∀ q, p (H.symm q).1 = (q.1 : Base S) := by
    intro q
    have h1 := hH (H.symm q)
    rw [Homeomorph.apply_symm_apply] at h1
    exact h1.symm
  have hleft : ∀ q (w : Y) (hw : p w ∈ U), w = (H.symm q).1 → (H ⟨w, hw⟩).2 = q.2 := by
    rintro q w hw rfl
    have : (⟨(H.symm q).1, hw⟩ : ↥(p ⁻¹' U)) = H.symm q := rfl
    rw [this, Homeomorph.apply_symm_apply]
  have hright : ∀ (x : Base S) (hx : x ∈ U) (w : Y) (hw : p w ∈ U), p w = x →
      (H.symm (⟨x, hx⟩, (H ⟨w, hw⟩).2)).1 = w := by
    intro x hx w hw hpw
    have h1 : (H ⟨w, hw⟩).1 = ⟨x, hx⟩ := Subtype.ext ((hH ⟨w, hw⟩).trans hpw)
    have h2 : ((⟨x, hx⟩ : ↥U), (H ⟨w, hw⟩).2) = H ⟨w, hw⟩ := Prod.ext h1.symm rfl
    rw [h2, Homeomorph.symm_apply_apply]
  have hσc : ∀ i, ContinuousOn (σ i) U := by
    intro i
    rw [continuousOn_iff_continuous_domRestrict]
    have : U.domRestrict (σ i) = fun x : U => (H.symm (x, i)).1 := by
      funext x
      exact dif_pos x.2
    rw [this]
    exact continuous_subtype_val.comp (H.symm.continuous.comp (continuous_id.prodMk continuous_const))
  let V : Set ℂ := Subtype.val '' U
  have hVo : IsOpen V := hSc.isOpenMap_subtype_val _ hUo
  have hz0V : z0 ∈ V := ⟨_, hx0U, rfl⟩
  have hVmem : ∀ z ∈ V, ∃ h : z ∉ S, (⟨z, h⟩ : Base S) ∈ U := by
    rintro z ⟨x, hx, rfl⟩
    exact ⟨x.2, hx⟩
  let sec : ↥(p ⁻¹' {(⟨z0, hz0⟩ : Base S)}) → ℂ → Y := fun i z => σ i (toB z)
  have hsecval : ∀ i z (h : z ∉ S) (hU : (⟨z, h⟩ : Base S) ∈ U),
      sec i z = (H.symm (⟨⟨z, h⟩, hU⟩, i)).1 := by
    intro i z h hU
    show σ i (toB z) = _
    rw [htoB z h]
    exact dif_pos hU
  have hsec : ∀ i, IsLocSec p V (sec i) := by
    intro i
    refine ⟨hVo, ?_, ?_, ?_⟩
    · ext z
      constructor
      · rintro ⟨hz, hzS⟩
        exact absurd hzS (hVmem z hz).1
      · intro hz
        exact hz.elim
    · intro z hz
      obtain ⟨h, hU⟩ := hVmem z hz
      have hb : toB z ∈ U := by rw [htoB z h]; exact hU
      exact ((hσc i).continuousAt (hUo.mem_nhds hb)).comp_continuousWithinAt
        (htoBc z h).continuousWithinAt
    · intro z hz
      obtain ⟨h, hU⟩ := hVmem z hz
      rw [hsecval i z h hU, hpsym]
  have hdiff : ∀ i, DifferentiableAt ℂ (fun z => f (sec i z)) z0 := fun i =>
    ((hf.2.2 V (sec i) (hsec i) (Set.subset_univ _)) z0 hz0V).differentiableAt (hVo.mem_nhds hz0V)
  refine (analysis_lemma1 Finset.univ (fun i z => f (sec i z)) z0 (fun i _ => hdiff i)
    k).congr_of_eventuallyEq ?_
  filter_upwards [hVo.mem_nhds hz0V] with z hz
  obtain ⟨h, hU⟩ := hVmem z hz
  have hyfib : ∀ y ∈ (hc.fib ⟨z, h⟩).toFinset, p y = ⟨z, h⟩ := by
    intro y hy
    simpa using hy
  have hfibU : ∀ y ∈ (hc.fib ⟨z, h⟩).toFinset, p y ∈ U := by
    intro y hy
    rw [hyfib y hy]
    exact hU
  rw [dif_neg h, ← Finset.prod_eq_multiset_prod]
  congr 2
  refine Finset.prod_bij' (fun y hy => (H ⟨y, hfibU y hy⟩).2) (fun i _ => sec i z)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_ ?_
  · intro i _
    rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff, hsecval i z h hU, hpsym]
  · intro y hy
    rw [hsecval _ z h hU]
    exact hright _ hU y _ (hyfib y hy)
  · intro i _
    exact hleft (⟨⟨z, h⟩, hU⟩, i) (sec i z) _ (hsecval i z h hU)
  · intro y hy
    rw [hsecval _ z h hU, hright _ hU y _ (hyfib y hy)]

end NonPolarizableAndCovers

end
