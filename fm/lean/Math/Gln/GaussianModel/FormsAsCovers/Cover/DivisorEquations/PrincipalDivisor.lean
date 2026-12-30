import Gln.GaussianModel.FormsAsCovers.Cover.DivisorEquations.Units

noncomputable section

namespace FormsAsCovers.Cover
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Lin.Sub Filter Topology MeasureTheory Grand FormsAsCovers.Powers FormsAsCovers.Powers.Bands Eqns
open GaussianFoundations.Places (order)

variable {L L' : Lin} [World L] [Arith L] [World L'] [Sheaves L'] [Places L'] {Z : GaussianFoundations.Flow} {N : Integers.Cover (thetaCode L) Z} {R : Realisation N L'} {s δ ε : ℝ}

local notation "𝔽" => CoverField.of N

variable (R) in
def divOf {n : ℕ} [HasField n] (a : (Fld n)ˣ) : L'.Place → ℝ :=
  Places.order (R.ext.div (-(matrices L).size (embeddingInAlgebraicClosure₂ n a) ⊔ 0)) - Places.order (R.ext.div ((matrices L).size (embeddingInAlgebraicClosure₂ n a) ⊔ 0))

namespace Eqns

omit [Arith L] in
theorem hasDiv_scalar {z : Auto L} {E E'} (h : Graph.Base.HasDivisor z E E') (φ : Ext L L') : HasDiv (order (φ.div E) - order (φ.div E')) (φ z.1.graph) 0 := by
  have p := φ.div_nonneg h.nonneg; have q := φ.div_nonneg h.nonneg'; have b := φ.bdl_iff.2 h.bundle_graph₂
  have j := Motives.GaloisCurveConstruction.divisible_order p; have j' := Motives.GaloisCurveConstruction.divisible_order q
  have len {V : L'.Div} (p : 0 ≤ V) (f : Mat _ Unit) : lenAt (L := Bands.Wide L') (wide (Motives.GaloisCurveConstruction.divisible_order p)) f (φ z.1.graph) = lenAt V f (φ z.1.graph) := by
    have := Motives.GaloisCurveConstruction.newVol_graph (Motives.GaloisCurveConstruction.divisible_order p) f b zero_le_one
    rw [one_smul, one_smul] at this
    exact this.trans (Places.lenAt_eq_lenMod f p b).symm
  have k : twist (order (φ.div E)) (order (φ.div E')) (φ z.1.graph) ≤ ht (φ z.1.graph) - rk (φ z.1.graph) * ddeg (wide j') + _ + _ := (twist_eq j j' _).trans_le
    ((Graph.Base.twistHt_le (L := Bands.Wide L') (E := wide j) (E' := wide j') (fun x => Places.order_nonneg _ x.2) (fun x => Places.order_nonneg _ x.2) _).trans
      (add_le_add (add_le_add le_rfl (len p _).le) (len q _).le))
  rw [φ.lenAt_eq, φ.lenAt_eq, h.zeros, ← Graph.Base.lenAt_relSymm h.nonneg' h.bundle_graph₂, ← Auto.graph_inv, h.poles, ddeg_wide_eq_integral, Places.integral_order q, φ.divisorDegree_div, h.deg_eq,
    φ.ht_eq h.bundle_graph₂] at k
  refine ⟨b, (Places.integrable_order _).sub (Places.integrable_order _), _, _, j, j', by rw [Places.integral_order p, Places.integral_order q, φ.divisorDegree_div, φ.divisorDegree_div, h.deg_eq], ?_⟩
  simpa using k.trans (by simpa using (hasSize_zero.1 h.size).2)

theorem sizes_legs {X : InvertibleMatrixClass (𝔽).lin} (h : (InvertibleMatrixClass.emb (𝔽).incl X).Size ε ε) (p : 0 ≤ ε) :
    ∀ H ∈ (𝔽).sqSizes, H.matrixSizes (InvertibleMatrixClass.emb (𝔽).leg₁ X) ε ε ∧ H.matrixSizes (InvertibleMatrixClass.emb (𝔽).leg₂ X) ε ε := by
  obtain ⟨x, rfl⟩ := X.exists_rep
  rw [InvertibleMatrixClass.emb_matrixClass, InvertibleMatrixClass.size_matrixClass, Auto.graph_hom] at h
  obtain ⟨B, b, l, d⟩ := h
  have u : HasSize ((𝔽).sight ((𝔽).leg₁ x.1.graph)) ε ε :=
    (𝔽).sight_leg₁ x.1.graph ▸ ⟨_, (Cover.stay L).bdl_iff.2 b, ((Cover.stay L).ht_eq b).trans_le l, ((Cover.stay L).dist_eq ..).trans_le d⟩
  have v : HasSize ((𝔽).sight ((𝔽).leg₂ x.1.graph)) ε ε := (𝔽).sight_leg₂ x.1.graph ▸ (HasSize.of_neutral ((𝔽).neutral_frozen _)).mono p p
  simp only [InvertibleMatrixClass.emb_matrixClass, Maass.Height.matrixSizes_matrixClass_iff, Auto.graph_hom]
  exact (𝔽).forall_sqSizes.2 ⟨⟨⟨trivial, u⟩, trivial, v⟩, ⟨trivial, by rwa [← (𝔽).swap_leg₁] at v⟩, trivial, by rwa [← (𝔽).swap_leg₂] at u⟩

theorem exists_near_scalar {z : Auto L} {X} (h : HasDiv X (R.ext z.1.graph) 0) {B} (a : R.curve.Alg B) (n : NearIso B ε) (k : HasDiv X B ε) :
    ∀ᶠ p in R.ext.copies, ∃ y : Auto (𝔽).lin, dist (back N p B) y.1.graph ≤ 5 * ε ∧ HasSize (z⁻¹ * Auto.hom (𝔽).incl.toHom y).1.graph ε (5 * ε) := by
  have t := h.relSymm.relComp k
  rw [neg_add_cancel, zero_add] at t
  filter_upwards [incl_back R a, R.ext.eventually_dom (R.ext z.1.graph), R.ext.eventually_fix z.1.graph, R.alg_le_above a] with p ⟨d, e⟩ d' fix m
  obtain ⟨x, m, -, l⟩ := Twisted.exists_extends (Integers.rich ((thetaCode L).constants_le.trans N.le)) m Set.countable_empty (by simp)
  have r (f : Mat Unit _) : rk ((p B).comap f) = rk (B.comap f) := by rw [← p.emb.map_comap _ d, p.emb.rk_eq (Class.comap _ d)]
  have near : dist (p B) x.1.graph ≤ 5 * ε := by
    rw [r, r] at l; rw [dist_eq_two_mul_excess, Lin.Map.rk_graph, Nat.card_unique, Nat.cast_one, p.emb.rk_eq d]; linarith [n.1, n.2.1, n.2.2]
  obtain ⟨y, eq⟩ : ∃ y : Auto (𝔽).lin, (𝔽).incl y.1.graph = x.1.graph :=
    ⟨Auto.map (𝔽).field.toLin.toPHom x, (congrArg _ (Auto.graph_map (𝔽).field.toLin.toPHom m)).trans ((𝔽).field.incl_toLin m)⟩
  have b := p.ht_le (Class.relComp _ (Class.relSymm _ d') d) t.1
  rw [p.emb.map_relComp (Class.relSymm _ d') d, p.emb.map_relSymm d', fix] at b
  refine ⟨y, by rwa [← (𝔽).incl.dist_eq, e, eq], _, b.1, b.2.trans t.ht_le, ?_⟩
  grw [Auto.graph_mul, Auto.graph_hom, Auto.graph_inv, dist_relComp, dist_self, zero_add]; exact eq ▸ near

end Eqns

theorem AreEquations.agree_number {D u} (h : AreEquations R D u) (rich : (consts R.curve).Rich) {n : ℕ} [HasField n] {a : (Fld n)ˣ} (round : Graph.Base.IsRound a.1)
    {x : ℕ → InvertibleMatrixClass (𝔽).lin} (im : Graph.Imitates a atTop fun i => InvertibleMatrixClass.emb (𝔽).incl (x i)) (χ) :
    (D χ = (0, divOf R a, 0) → ∀ᶠ p in R.ext.copies, ∀ h ∈ (𝔽).sqSizes, h.matrixSizes.Agree atTop (u p χ) fun i => InvertibleMatrixClass.emb (𝔽).leg₁ (x i)) ∧
    (D χ = (0, 0, divOf R a) → ∀ᶠ p in R.ext.copies, ∀ h ∈ (𝔽).sqSizes, h.matrixSizes.Agree atTop (u p χ) fun i => InvertibleMatrixClass.emb (𝔽).leg₂ (x i)) := by
  have div := Graph.Base.hasDivisor_numAt (W := matrices L) (embeddingInAlgebraicClosure₂ n) a.ne_zero round one_pos
  rw [one_smul, one_smul] at div
  by_cases side : D χ = (0, divOf R a, 0) ∨ D χ = (0, 0, divOf R a)
  swap; tauto
  have (i : ℕ) : ∃ B : L'.Sub (Unit ⊕ Unit), R.curve.Alg B ∧ NearIso B (1 / (i + 1)) ∧ HasDiv (divOf R a) B (1 / (i + 1)) := by
    obtain ⟨j, has, -⟩ := h.choose_spec χ i
    generalize h.choose j = f at has
    have alg (y : R.curve.Point) {ι : Type} [Finite ι] (f : Formula R.curve ι) : R.curve.Alg (f.first y) ∧ R.curve.Alg (f.second y) := by
      induction f with
      | left X a => exact ⟨a, R.curve.alg_of_const (y.const X)⟩
      | right X a => exact ⟨R.curve.alg_of_const (y.const X), a⟩
      | inf _ _ h k => exact ⟨Class.inf _ h.1 k.1, Class.inf _ h.2 k.2⟩
      | sup _ _ h k => exact ⟨Class.sup _ h.1 k.1, Class.sup _ h.2 k.2⟩
      | map _ _ h => exact ⟨Class.map _ h.1, Class.map _ h.2⟩
      | comap _ _ h => exact ⟨Class.comap _ h.1, Class.comap _ h.2⟩
      | perm _ _ h => exact ⟨R.curve.alg_perm.2 h.1, R.curve.alg_perm.2 h.2⟩
      | relComp _ _ h k => exact ⟨Class.relComp _ h.1 k.1, Class.relComp _ h.2 k.2⟩
    have same {ι : Type} [Finite ι] (f : Formula R.curve ι) : ∀ᶠ y in R.curve.generic, rk (f.second y) = rk (f.first y) := by
      obtain ⟨⟨_, a, b⟩, _, c, d⟩ := f.tied.choose_spec.imp Tied.exists_rk Tied.exists_rk
      obtain ⟨p, rfl, rfl⟩ := (b.and d).exists
      filter_upwards [a, c] with y a c; rw [a, c, Emb.rk_eq]
    obtain ⟨y, ⟨iso, u, v⟩, r, r₁, r₂⟩ := (Eventually.and has ((same f).and ((same (.comap .inl f)).and (same (.comap .inr f))))).exists
    obtain e | e := side
    exacts [⟨_, (alg y f).1, iso, by simpa [e, Triple.slice] using u⟩,
      ⟨_, (alg y f).2, ⟨iso.1.trans r.ge, r₁.trans_le iso.2.1, r₂.trans_le iso.2.2⟩, by simpa [e, Triple.slice, Triple.flip] using v⟩]
  choose B alg iso has using this
  choose y near using fun i => (exists_near_scalar (hasDiv_scalar div R.ext) (alg i) (iso i) (has i)).choice
  have le (i : ℕ) : 1 / (i + 1 : ℝ) ≤ 5 * (1 / (i + 1)) := le_mul_of_one_le_left (by positivity) (by simp)
  have zero (i) (q : R.curve.Point) : HasDiv 0 (q (B i)) (5 * (1 / (i + 1))) := by
    refine ⟨q.isBundle_point_apply _, integrable_zero .., 0, 0, .zero, .zero, rfl, ?_⟩
    rw [twist_eq .zero .zero, sub_self, show _ = (0 : ℝ) from (Theta.twistHt_zero (L := Bands.Wide L') (q (B i))).trans (q.neutral _).2]
    simp; positivity
  have agree : ∀ᶠ p in R.ext.copies, ∀ ε > 0, ∀ᶠ i in atTop, (InvertibleMatrixClass.emb (𝔽).incl (matrixClass (y i p) / x i)).Size ε ε := by
    filter_upwards [eventually_countable_forall.2 near] with p near ε q
    filter_upwards [im.near _ (half_pos q), eventually_small 5 (half_pos q)] with i k small
    have u := InvertibleMatrixClass.size_matrixClass.2 (near i).2; have v := k 0
    rw [Graph.Base.mtx_inv_mul_eq_div div.scalar, ← InvertibleMatrixClass.emb_matrixClass] at u
    rw [Real.exp_zero, show (InvertibleMatrixClass.emb (𝔽).incl (x i)).map (frob L 0) = _ from
      (congrArg matrixClass (Graph.Base.flow_zero (legField_le_closure L n (im.mem i)))).trans (InvertibleMatrixClass.matrixClass_rep _)] at v
    have w := u.mul v.inv
    rw [← div_eq_mul_inv, div_div_div_comm, ← Graph.Base.mtx_inv_mul_eq_div div.scalar, inv_mul_cancel, matrixClass_one, div_one, ← emb_div] at w
    exact HasSize.mono w (by linarith [le i]) (by linarith)
  have first (i V) : Shows R (fun p => InvertibleMatrixClass.emb (𝔽).leg₁ (matrixClass (y i p))) (0, divOf R a, V) (5 * (1 / (i + 1))) := ⟨_, _, _, .left (alg i) (has i).1,
    .of_forall fun _ => by simpa [Triple.slice] using (has i).mono (le i), (near i).mono fun p k => ⟨_, (InvertibleMatrixClass.emb_matrixClass ..).symm, by simpa only [Auto.graph_hom, Emb.dist_eq] using k.1⟩⟩
  have second (i V) : Shows R (fun p => InvertibleMatrixClass.emb (𝔽).leg₂ (matrixClass (y i p))) (0, 0, V) (5 * (1 / (i + 1))) := ⟨_, _, _, .right (alg i),
    .of_forall fun q => by simpa [Triple.slice] using zero i q, (near i).mono fun p k => ⟨_, (InvertibleMatrixClass.emb_matrixClass ..).symm, by simpa only [Auto.graph_hom, Emb.dist_eq] using k.1⟩⟩
  have swap (y : Auto (𝔽).lin) : InvertibleMatrixClass.emb (𝔽).swap (InvertibleMatrixClass.emb (𝔽).leg₁ (matrixClass y)) = InvertibleMatrixClass.emb (𝔽).leg₂ (matrixClass y) ∧
      InvertibleMatrixClass.emb (𝔽).swap (InvertibleMatrixClass.emb (𝔽).leg₂ (matrixClass y)) = InvertibleMatrixClass.emb (𝔽).leg₁ (matrixClass y) := by
    rw [InvertibleMatrixClass.emb_matrixClass _ y, InvertibleMatrixClass.emb_matrixClass _ y]; constructor <;> exact InvertibleMatrixClass.emb_eq _ (by simp only [Auto.graph_hom, CoverField.swap_leg₁, CoverField.swap_leg₂])
  constructor <;> intro e
  · filter_upwards [agree, h.agree_of_shows rich χ (X := fun p i => InvertibleMatrixClass.emb (𝔽).leg₁ (matrixClass (y i p))) fun δ q => (eventually_small 5 q).mono fun i =>
      ShowsBoth.mono ⟨e ▸ first i _, by simpa only [e, Triple.flip, Rules.adj_zero, swap] using second i _⟩] with p k u H m
    exact (u H m).trans fun ε q => (k ε q).mono fun i k => by simpa [emb_div] using (sizes_legs k q.le H m).1
  · filter_upwards [agree, h.agree_of_shows rich χ (X := fun p i => InvertibleMatrixClass.emb (𝔽).leg₂ (matrixClass (y i p))) fun δ q => (eventually_small 5 q).mono fun i =>
      ShowsBoth.mono ⟨e ▸ second i _, by simpa only [e, Triple.flip, Rules.adj_zero, swap] using first i _⟩] with p k u H m
    exact (u H m).trans fun ε q => (k ε q).mono fun i k => by simpa [emb_div] using (sizes_legs k q.le H m).2

end FormsAsCovers.Cover
