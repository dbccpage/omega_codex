import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.MarkedCurves.LiftGroup
import Gln.AnabelianGeometry.Foundations.Valuations.DecompositionGroup.KrullConvergence
import Gln.AnabelianGeometry.Foundations.Valuations.DecompositionGroup.AutomorphismLimit

noncomputable section

namespace PadicSections
namespace G
namespace UltrafilterLiftLimits

open B HR FrobeniusDatumAction GaloisActionValuationRings DecompositionLiftGroup FamCut Filter Topology

variable {p l n g : ℕ} {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* HE.GK K} {c : Fin n → π.ker} {u : ValuationSubring (HE.Cl K)}
  {D : Dat p l n g π c u} {tr : ∀ h : HE.GK K, HE.act h u = u → D.L ≃+* D.L}

theorem act_closed {ι : Type} {F : Filter ι} [F.NeBot] {h : ι → HE.GK K} {h₀ : HE.GK K}
    (hlim : Tendsto h F (𝓝 h₀)) (hev : ∀ᶠ i in F, HE.act (h i) u = u) : HE.act h₀ u = u := by
  ext a
  have ev := eventually_apply_eq_of_krull_tendsto hlim.inv a
  obtain ⟨i, hi1, hi2⟩ := (hev.and ev).exists
  rw [mem_act]
  show h₀⁻¹ a ∈ u ↔ a ∈ u
  rw [← hi2]
  show a ∈ HE.act (h i) u ↔ a ∈ u
  rw [hi1]

theorem tr_ev (htr : IsDecompositionActionOnCurve D tr) {ι : Type} {F : Filter ι} {h : ι → HE.GK K} {h₀ : HE.GK K}
    (hh₀ : HE.act h₀ u = u) (hlim : Tendsto h F (𝓝 h₀)) (a : D.L) :
    ∀ᶠ i in F, ∀ hi : HE.act (h i) u = u, tr (h i) hi a = tr h₀ hh₀ a := by
  obtain ⟨N, hNo, hN⟩ := htr.2.2.2.2.2.2 a
  have h1 : Tendsto (fun i => h₀⁻¹ * h i) F (𝓝 1) := by
    have := (tendsto_const_nhds (x := h₀⁻¹)).mul hlim
    rwa [inv_mul_cancel] at this
  filter_upwards [h1 (hNo.mem_nhds N.one_mem)] with i hi hhi
  have hinv : HE.act h₀⁻¹ u = u := by
    conv_lhs => rw [← hh₀]
    exact act_inv h₀ u
  have hk : HE.act (h₀⁻¹ * h i) u = u := by rw [act_mul, hhi, hinv]
  rw [tr_congr (show h i = h₀ * (h₀⁻¹ * h i) by group) hhi (by rw [act_mul, hk, hh₀]),
    htr.1 h₀ _ hh₀ hk _ a, hN _ hk hi]

theorem LOk_symm (htr : IsDecompositionActionOnCurve D tr) {h : HE.GK K} {hh : HE.act h u = u} {ψ : TT D ≃+* TT D}
    (hψ : LOk D tr h hh ψ) (hi : HE.act h⁻¹ u = u) : LOk D tr h⁻¹ hi ψ.symm := by
  intro x
  have hm : HE.act (h * h⁻¹) u = u := by rw [mul_inv_cancel]; exact act_one u
  rw [symm_alg hψ]
  congr 1
  apply (tr h hh).injective
  rw [RingEquiv.apply_symm_apply, ← htr.1 h h⁻¹ hh hi hm x,
    tr_congr (mul_inv_cancel h) hm (act_one u) x, htr.2.2.1 1 _ inert_one x]

theorem lim_ev {M : Type} {ι : Type} (U : Ultrafilter ι) (f : ι → M) {s : Set M} (hs : s.Finite)
    (hf : ∀ᶠ i in (U : Filter ι), f i ∈ s) : ∃ y, ∀ᶠ i in (U : Filter ι), f i = y := by
  have h : (⋃ y ∈ s, {i | f i = y}) ∈ U := by
    refine Filter.mem_of_superset hf ?_
    intro i hi
    exact Set.mem_biUnion hi rfl
  obtain ⟨y, -, hy⟩ := (Ultrafilter.finite_biUnion_mem_iff hs).1 h
  exact ⟨y, hy⟩

theorem ev_fin (htr : IsDecompositionActionOnCurve D tr) {ι : Type} {F : Filter ι} {h : ι → HE.GK K} {h₀ : HE.GK K}
    (hh₀ : HE.act h₀ u = u) (hlim : Tendsto h F (𝓝 h₀)) (ψ : ι → TT D ≃+* TT D)
    (hok : ∀ᶠ i in F, ∃ hi, LOk D tr (h i) hi (ψ i)) (x : TT D) :
    ∃ s : Set (TT D), s.Finite ∧ ∀ᶠ i in F, ψ i x ∈ s := by
  have hint : IsIntegral D.L x := by
    rw [IntermediateField.isIntegral_iff]
    exact (D.hC.2.2.2.2.2.isAlgebraic (x : D.A)).isIntegral
  set f := minpoly D.L x with hfdef
  let φ0 : D.L →+* TT D := (algebraMap D.L (TT D)).comp (tr h₀ hh₀ : D.L →+* D.L)
  have hq : f.map φ0 ≠ 0 := ((minpoly.monic hint).map φ0).ne_zero
  refine ⟨{y | (f.map φ0).IsRoot y}, Polynomial.finite_setOf_isRoot hq, ?_⟩
  have hc : ∀ᶠ i in F, ∀ j ∈ f.support, ∀ hi : HE.act (h i) u = u,
      tr (h i) hi (f.coeff j) = tr h₀ hh₀ (f.coeff j) :=
    (Filter.eventually_all_finset f.support).2 (fun j _ => tr_ev htr hh₀ hlim (f.coeff j))
  filter_upwards [hok, hc] with i hψi hci
  obtain ⟨hi, hψ⟩ := hψi
  show Polynomial.IsRoot (f.map φ0) (ψ i x)
  rw [Polynomial.IsRoot, Polynomial.eval_map]
  have h0 : Polynomial.eval₂ (algebraMap D.L (TT D)) x f = 0 := by
    rw [← Polynomial.aeval_def]; exact minpoly.aeval D.L x
  have h1 := Polynomial.hom_eval₂ f (algebraMap D.L (TT D)) (ψ i).toRingHom x
  have key : Polynomial.eval₂ φ0 (ψ i x) f =
      Polynomial.eval₂ ((ψ i).toRingHom.comp (algebraMap D.L (TT D))) (ψ i x) f := by
    rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    by_cases hj : j ∈ f.support
    · show algebraMap _ _ (tr h₀ hh₀ (f.coeff j)) = ψ i (algebraMap _ _ (f.coeff j))
      rw [hψ, hci j hj hi]
    · rw [Polynomial.mem_support_iff, not_not] at hj
      rw [hj, map_zero, map_zero]
  rw [key]
  have h2 : (ψ i).toRingHom x = ψ i x := rfl
  rw [← h2, ← h1, h0, map_zero]

theorem psi_lim (htr : IsDecompositionActionOnCurve D tr) {ι : Type} (U : Ultrafilter ι) {h : ι → HE.GK K} {h₀ : HE.GK K}
    (hh₀ : HE.act h₀ u = u) (hlim : Tendsto h (U : Filter ι) (𝓝 h₀)) (ψ : ι → TT D ≃+* TT D)
    (hok : ∀ᶠ i in (U : Filter ι), ∃ hi, LOk D tr (h i) hi (ψ i)) :
    ∃ ψ₀ : TT D ≃+* TT D, ∀ x, (∀ᶠ i in (U : Filter ι), ψ i x = ψ₀ x) ∧
      (∀ᶠ i in (U : Filter ι), (ψ i).symm x = ψ₀.symm x) := by
  have hinv : HE.act h₀⁻¹ u = u := by
    conv_lhs => rw [← hh₀]
    exact act_inv h₀ u
  have hok' : ∀ᶠ i in (U : Filter ι), ∃ hi, LOk D tr (h i)⁻¹ hi (ψ i).symm := by
    filter_upwards [hok] with i hψi
    obtain ⟨hi, hψ⟩ := hψi
    have hi' : HE.act (h i)⁻¹ u = u := by
      conv_lhs => rw [← hi]
      exact act_inv (h i) u
    exact ⟨hi', LOk_symm htr hψ hi'⟩
  have hA : ∀ x, ∃ y, ∀ᶠ i in (U : Filter ι), ψ i x = y := fun x => by
    obtain ⟨s, hs, hev⟩ := ev_fin htr hh₀ hlim ψ hok x
    exact lim_ev U _ hs hev
  have hB : ∀ x, ∃ y, ∀ᶠ i in (U : Filter ι), (ψ i).symm x = y := fun x => by
    obtain ⟨s, hs, hev⟩ := ev_fin htr hinv hlim.inv (fun i => (ψ i).symm) hok' x
    exact lim_ev U _ hs hev
  choose Fm hF using hA
  choose Gm hG using hB
  let ψ₀ : TT D ≃+* TT D :=
    { toFun := Fm
      invFun := Gm
      left_inv := fun x => by
        obtain ⟨i, h1, h2⟩ := ((hF x).and (hG (Fm x))).exists
        rw [← h2, ← h1]; exact (ψ i).symm_apply_apply x
      right_inv := fun x => by
        obtain ⟨i, h1, h2⟩ := ((hG x).and (hF (Gm x))).exists
        rw [← h2, ← h1]; exact (ψ i).apply_symm_apply x
      map_mul' := fun x y => by
        obtain ⟨i, h1, h2, h3⟩ := ((hF (x * y)).and ((hF x).and (hF y))).exists
        rw [← h1, ← h2, ← h3, map_mul]
      map_add' := fun x y => by
        obtain ⟨i, h1, h2, h3⟩ := ((hF (x + y)).and ((hF x).and (hF y))).exists
        rw [← h1, ← h2, ← h3, map_add] }
  exact ⟨ψ₀, fun x => ⟨hF x, hG x⟩⟩

end UltrafilterLiftLimits
end G
end PadicSections
