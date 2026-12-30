import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoverCurves.Defs

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionLimitTower.J
open scoped Pointwise
theorem point_ext_of_regular_iff {k : Type} [Field k] {X : NodalCurve k} {z z' : X.Pt} (h : ∀ w : X.Fn, w z.1 ∈ z.2.1 ↔ w z'.1 ∈ z'.2.1) : z = z' := by
  classical
  obtain ⟨a, P⟩ := z
  obtain ⟨a', P'⟩ := z'
  obtain rfl : a = a' := by
    by_contra n
    refine P.2.2 (eq_top_iff.2 fun y _ => ?_)
    have := h (Pi.single (M := fun a => (X.C a).F) a y)
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm n)] at this
    exact this.2 (zero_mem _)
  refine congrArg _ (Subtype.ext (SetLike.ext fun y => ?_))
  simpa using h (Pi.single (M := fun a => (X.C a).F) a y)
theorem coverLayerPointsFromPlaces_of_vertexFunctionFields : EmbeddedFunctionFieldPlaces → VertexFunctionFields → CoverLayerPointsFromPlaces := by
  classical
  intro ka kb p _ _ Q G _ _ _ _ _ _ _ g h r x hU hl S L
  have ov : ∀ f v V P, IsPlaceTrivialOnConstants ℚ_[p] V → Ovp (L.em f v) V P → L.pt f v V = ⟨L.cm f v, P⟩ := fun f v V P hV hP =>
    point_ext_of_regular_iff fun w => (L.pl f v V hV w).trans (hP _).symm
  refine ⟨?_, fun f v V hV => ?_⟩
  · rintro ⟨a, P⟩
    obtain ⟨f, v, rfl⟩ := L.sur a
    obtain ⟨V, hV, hP⟩ := (ka p S.X _ (L.em f v)).2.1 P
    exact ⟨f, v, V, hV, ov f v V P hV hP⟩
  obtain ⟨P, hP⟩ := ((ka p S.X _ (L.em f v)).1 V hV).exists
  refine ⟨⟨P, hP, ov f v V P hV hP⟩, fun q => point_ext_of_regular_iff fun w => ?_, fun f' v' V' hV' => ⟨fun e => ?_, ?_⟩⟩
  · obtain ⟨w, rfl⟩ := (L.F (r q)).surjective w
    rw [L.fp, L.pl _ _ _ hV, L.pl _ _ _ hV, L.ac, inv_mul_cancel_left]
  · obtain ⟨P', hP'⟩ := ((ka p S.X _ (L.em f' v')).1 V' hV').exists
    have c : L.cm f v = L.cm f' v' := congrArg Sigma.fst ((ov f v V P hV hP).symm.trans (e.trans (ov f' v' V' P' hV' hP')))
    obtain ⟨rfl, s, hs, a⟩ := (L.eq _ _ _ _).1 c
    have o : Ovp (L.em f v) (s⁻¹ • V') P := fun y => by
      have m := L.mv (Pi.single (M := fun a => (L.X.C a).F) (L.cm f v) y) f f' v s hs a
      have n := L.pl f v V hV (Pi.single (M := fun a => (L.X.C a).F) (L.cm f v) y)
      rw [e, L.pl _ _ _ hV', ← m, Pi.single_eq_same] at n
      rw [hP, ← n, ValuationSubring.mem_inv_pointwise_smul_iff]; rfl
    obtain ⟨t, ht, b⟩ := ((ka p S.X _ (L.em f v)).2.2.2.2.2.2 V P hV hP).1 _ o
    have u : Set.range (L.em f v) = {z | ∀ s ∈ S.J r.ker v, s z = z} := Set.ext fun z => L.rng f v z
    rw [u, (kb p Q G g h r x hU hl S v).2.1] at ht
    refine ⟨rfl, s * t, mul_mem hs ht.1, ?_, by rw [mul_smul, b, smul_inv_smul]⟩
    rw [S.mul v s hs t ht.1, ← mul_assoc, map_mul, ← a, MonoidHom.mem_ker.1 ht.2, mul_one]
  · rintro ⟨rfl, s, hs, a, rfl⟩
    refine point_ext_of_regular_iff fun w => ?_
    rw [L.pl _ _ _ hV, L.pl _ _ _ hV', ← L.mv w f f' v s hs a]
    exact (ValuationSubring.smul_mem_pointwise_smul_iff (g := s)).symm
end ProPGrothendieck.NodalCurveReduction
