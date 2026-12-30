import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CoverCurves.VertexUnit

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionLimitTower.J
open scoped Pointwise
theorem dc5_of_dc1_dc2_dc3_dc4 : SenTheoryCharts.PlaceValuesAndConjugacy → FunctionAndNormValues₂ → PadicSimpsonCocycles.CornerIsLinearForm → PadicSimpsonCocycles.CornerUniformBound → PadicSimpsonCocycles.CocycleSpanRankAndBound → PadicSimpsonCocycles.R1 → PadicSimpsonCocycles.R2 → ChangeOfScale → NodalLayerPointsFunctions → NodalLayerDegrees → NodalLayerForms → NodalLayerSheets → NodalLayerPeriodVectorsExist := by
  intro ev _ ht ub fb r1 r2 _ d1 d2 d3 d4 p _ _ Q G _ _ _ _ _ _ _ g h r x pq ly
  replace d1 := d1 p Q G g h r x pq ly
  replace d2 := d2 p Q G g h r x pq ly
  replace d3 := d3 p Q G g h r x pq ly
  replace d4 := d4 p Q G g h r x pq ly
  obtain ⟨-, op, ⟨x', hx, sf⟩, hh, -, p2, -⟩ := ly
  obtain rfl : x = fun i => (x' i : Q) := funext hx
  obtain ⟨c0, ht⟩ := ht p p2
  obtain ⟨c1, ub⟩ := ub p p2
  obtain ⟨c2, fb⟩ := fb p p2
  obtain ⟨c3, r1⟩ := r1 p p2
  obtain ⟨c4, r2⟩ := r2 p p2
  have a1 := abs_nonneg c1
  have a2 := abs_nonneg c2
  have a3 := abs_nonneg c3
  have a4 := abs_nonneg c4
  refine ⟨|c1| + |c2| + |c3| + |c4|, fun S L => ?_⟩
  let O : OpenNormalSubgroup Q := ⟨⟨r.ker, op⟩, r.normal_ker⟩
  obtain ⟨-, h2, h3⟩ := ht Q g h S O x' pq sf hh
  replace ub := ub Q g h S O x' pq sf hh
  replace fb := (fb Q g h S O x' pq sf hh).2
  replace r1 := r1 Q g h S O x' pq sf hh
  replace r2 := r2 Q g h S O x' pq sf hh
  change ∀ f v, ∀ V ∈ S.X.PP S.t S.Bᶜ, ∃ y, ∀ α, sy y α = S.cv 1 (NodalCurveWithGroup.hm r.ker (fun i => (x' i : Q)) α) f v V at h2
  change ∀ α, ∃ (n : ℕ) (a : Fin n → ℂ_[p]) (G : Fin n → _), (∀ i, S.IsLayerDualisingSection r.ker (G i)) ∧ ∀ f v, ∀ V ∈ S.X.PP S.t S.Bᶜ,
    S.cv 1 (NodalCurveWithGroup.hm r.ker (fun i => (x' i : Q)) α) f v V = ∑ i, a i * algebraMap (Qb p) ℂ_[p] (S.X.ev V (G i f v)) at h3
  obtain ⟨e1, -, -, e2⟩ := d1 S L
  obtain ⟨ad, -⟩ := d2 S L
  obtain ⟨g1, g2⟩ := d3 S L
  replace d4 := d4 S L
  clear d1 d2 d3 ht
  have lf : ∀ w ∈ L.X.W, S.IsLayerDualisingSection r.ker (L.sc w) := fun w m => (g1 _).2 ⟨w, m, rfl⟩
  have mm : ∀ w ∈ L.X.W, ∀ f v, ∀ V ∈ S.X.PP S.t S.Bᶜ, L.fn w f v ∈ V := fun w m f v V o => fn_mem_of_sc_mem L o.1 (((lf w m).1 f v).2.2.1 V o)
  have ee : ∀ w ∈ L.X.W, ∀ f v, ∀ V ∈ S.X.PP S.t S.Bᶜ, S.X.ev V (L.sc w f v) = vertexUnit S v * NodalCurve.ev w (L.pt f v V) := fun w m f v V o => by
    rw [sc_eq_vertexUnit_mul_fn, place_ev_c_mul o.1 _ (mm w m f v V o), (e2 f v V o.1).2.2.2.2.2 w (mm w m f v V o)]
  have ex : ∀ f v, ∀ V ∈ S.X.PP S.t S.Bᶜ, NodalCurve.ev L.X.x (L.pt f v V) = S.X.ev V S.t := fun f v V o => by
    have : L.fn L.X.x f v = S.t := L.tx f v
    rw [(e2 f v V o.1).2.2.2.2.2 _ (this ▸ o.2.1), this]
  have og : ∀ f v, ∀ V ∈ S.X.PP S.t S.Bᶜ, CoordinatisedFunctionField.LiesOutside (L.pt f v V).2 L.B := fun f v V o => (e2 f v V o.1).2.2.2.2.1.2 o
  have su : ∀ z : L.X.Pt, CoordinatisedFunctionField.LiesOutside z.2 L.B → ∃ f v, ∃ V ∈ S.X.PP S.t S.Bᶜ, L.pt f v V = z := fun z o => by
    obtain ⟨f, v, V, P, rfl⟩ := e1 z
    exact ⟨f, v, V, (e2 f v V P).2.2.2.2.1.1 o, rfl⟩
  have h4 : ∀ α, ∃ (n : ℕ) (a : Fin n → ℂ_[p]) (w : Fin n → L.X.Fn), (∀ i, w i ∈ L.X.W) ∧ ∀ f v, ∀ V ∈ S.X.PP S.t S.Bᶜ,
      S.cv 1 (NodalCurveWithGroup.hm r.ker (fun i => (x' i : Q)) α) f v V = zC p (S.u v) * ∑ i, a i * algebraMap (Qb p) ℂ_[p] (NodalCurve.ev (w i) (L.pt f v V)) := fun α => by
    obtain ⟨n, a, F, l, e⟩ := h3 α
    choose w m k using fun i => (g1 _).1 (l i)
    refine ⟨n, a, w, m, fun f v V o => ?_⟩
    rw [e f v V o, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← k, ee _ (m i) f v V o, map_mul, vertexUnit_z]; ring
  have h5 : ∀ z : L.X.Pt, ∃ y : Ix h → ℂ_[p], ∀ f v, ∀ V ∈ S.X.PP S.t S.Bᶜ, L.pt f v V = z → ∀ α, zC p (S.u v) * sy y α = S.cv 1 (NodalCurveWithGroup.hm r.ker (fun i => (x' i : Q)) α) f v V := fun z => by
    by_cases oz : CoordinatisedFunctionField.LiesOutside z.2 L.B
    · obtain ⟨f, v, V, o, rfl⟩ := su z oz
      obtain ⟨y, hy⟩ := h2 f v V o
      refine ⟨(zC p (S.u v))⁻¹ • y, fun f' v' V' o' e α => ?_⟩
      obtain ⟨n, a, w, -, k⟩ := h4 α
      rw [symplectic_smul_left₂, hy, k f v V o, k f' v' V' o', e, inv_mul_cancel_left₀ (zC_u_ne_zero v)]
    · exact ⟨0, fun f v V m e => (oz (e ▸ og f v V m)).elim⟩
  choose y hy using h5
  have yv : L.IsPeriodVectorField (fun i => (x' i : Q)) y := fun f v V o => hy _ f v V o rfl
  clear hy h2 h3
  have fo : ∀ w ∈ L.X.W, ∀ α, FunctionVectorRelation (algebraMap (Qb p) ℂ_[p]) L.X L.B y w α ↔ S.CornerEqualsForm r.ker (fun i => (x' i : Q)) (L.sc w) α := fun w m α => by
    refine ⟨fun H f v V o => ?_, fun H => ⟨m, fun z oz => ?_⟩⟩
    · rw [← yv f v V o, H.2 _ (og f v V o), ee w m f v V o, vertexUnit_z, ← map_mul]; rfl
    · obtain ⟨f, v, V, o, rfl⟩ := su z oz
      refine mul_left_cancel₀ (zC_u_ne_zero (S := S) v) ?_
      rw [yv f v V o, H f v V o, ee w m f v V o, vertexUnit_z, ← map_mul]; rfl
  refine ⟨y, yv, fun α => ?_, fun U α => ?_, fun w m η H => ?_, fun U w α n1 n0 H j0 j1 => ?_, fun n U w α η n1 n0 H al => ?_⟩
  · obtain ⟨n, a, w, m, k⟩ := h4 α
    refine ⟨n, a, w, m, fun z oz => ?_⟩
    obtain ⟨f, v, V, o, rfl⟩ := su z oz
    exact mul_left_cancel₀ (zC_u_ne_zero (S := S) v) (by rw [yv f v V o, k f v V o])
  · obtain ⟨T, k1, k2, -⟩ := d4 U
    have := ub T α T.V T.ok.2.1
    erw [← yv T.f T.v T.V (mem_places_compl_of_mem_sheet T T.ok.2.1) α] at this
    rw [norm_mul, norm_zC_u_eq_one, one_mul, k1, k2] at this
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    linarith [le_abs_self c1]
  · have nt : S.HasSimplePoleBound (L.sc w) η := fun f v V o => by
      obtain ⟨b, mb, k⟩ := H _ (og f v V o)
      refine ⟨b, L.bb ▸ mb, ?_⟩
      rwa [ee w m f v V o, norm_mul, vertexUnit_norm, one_mul, ← norm_mul, ← ex f v V o]
    have e0 : 0 ≤ η := by
      obtain ⟨z, hz⟩ := S.fin.1.exists_notMem
      obtain ⟨V, o⟩ := (((ev p S.X p2).2 _ S.tr).2.1 z).1
      obtain ⟨b, -, k⟩ := nt 1 0 V (PP_mono (Set.singleton_subset_iff.2 hz) o)
      exact le_trans (by positivity) k
    obtain ⟨α, k1, k2⟩ := fb _ η (lf w m) nt
    refine ⟨α, k1.trans (mul_le_mul_of_nonneg_right ?_ e0), (fo w m α).2 k2⟩
    linarith [le_abs_self c2]
  · obtain ⟨T, k1, k2, -⟩ := d4 U
    have o := mem_places_compl_of_mem_sheet T T.ok.2.1
    have o' := og T.f T.v T.V o
    refine ⟨zC p (S.u T.v), norm_zC_u_eq_one _, db_mono_of_abs_le (r2 T (L.sc w) α _ n1 n0 (lf w H.1) ((fo w H.1 α).1 H) (fun β => ?_) ?_) (by linarith)⟩
    · erw [← yv T.f T.v T.V o β]
      rw [symplectic_smul_left₂, k2, ← k1, mul_comm (zC p _), mul_assoc]; rfl
    · refine valuation_sc_le_valuation_sq L o.1 _ ?_
      rw [← ex T.f T.v T.V o]
      rw [NodalCurve.Sk.jt, ← k2] at j0 j1
      exact div_sq_mem_place_of_ev_dx_eq_zero o'.1 (ad.2.2.2.2.1 _ _ o') ((L.pl _ _ _ o.1 w).2 (mm w H.1 _ _ _ o)) ((mul_eq_zero.1 j0).resolve_left (pow_ne_zero _ U.ok.1))
        ((mul_eq_zero.1 j1).resolve_left (pow_ne_zero _ U.ok.1))
  · choose T k1 k2 k3 using fun j => d4 (U j)
    have o := fun j => mem_places_compl_of_mem_sheet (T j) (T j).ok.2.1
    refine gd_mono_of_abs_le n0 (r1 n T (L.sc w) α η ⟨n1, n0, lf w H.1, (fo w H.1 α).1 H, fun j => ⟨?_, fun W m => ?_⟩, fun j l W m W' m' e => ?_, fun f v W u D P d un => ?_⟩) (by linarith)
    · rw [ee w H.1 _ _ _ (o j), ev_eq_zero_of_zr_of_off_branch ad (og _ _ _ (o j)) ((al.1 _).2 ⟨j, k2 j⟩), mul_zero]
    · have := al.2.1 j _ (k3 j ▸ Set.mem_image_of_mem _ m)
      rw [← k2, ex _ _ _ (o j), ex _ _ _ (mem_places_compl_of_mem_sheet _ m), norm_mul, norm_pow, ← k1] at this
      rwa [ee w H.1 _ _ _ (mem_places_compl_of_mem_sheet _ m), norm_mul, vertexUnit_norm, one_mul]
    · by_contra ne
      obtain ⟨e0, q, mq, s, ms, e3, e4⟩ := e
      have : L.pt (T j).f (T j).v W = L.pt (T l).f (T l).v W' := ((e2 _ _ _ m.1.1).2.2.1 _ _ _ m'.1.1).2 ⟨e0, s, ms, by
        rw [e3, mul_assoc, map_mul, show r q = 1 from mq, one_mul], e4⟩
      exact Set.disjoint_left.1 (al.2.2 ne) (k3 j ▸ Set.mem_image_of_mem _ m) (k3 l ▸ this ▸ Set.mem_image_of_mem _ m')
    · by_cases z : NodalCurve.NodalVanishesAt w (L.pt f v W)
      · obtain ⟨j, e⟩ := (al.1 _).1 z
        rw [← k2] at e
        refine ⟨fun k => (not_mem_range_node_of_off_branch ad (og _ _ _ (o j)) (e ▸ (e2 f v W P).2.2.2.1.2 k)).elim, .inr (.inr ⟨j, ?_⟩)⟩
        obtain ⟨e0, s, ms, e3, e4⟩ := ((e2 f v W P).2.2.1 _ _ _ (o j).1).1 e
        exact ⟨e0, f * ((T j).f * S.π v s)⁻¹, show r _ = 1 by rw [map_mul, map_inv, e3, mul_inv_cancel], s, ms, by group, e4⟩
      · have := (g2 w f v W P).2 u D d un H.1 z
        exact ⟨this.1, this.2.imp_right .inl⟩
end ProPGrothendieck.NodalCurveReduction
