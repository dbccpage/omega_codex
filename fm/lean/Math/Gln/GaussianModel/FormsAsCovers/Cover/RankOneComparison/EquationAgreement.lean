import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.RankOneUnits.Main
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Cover.Units

noncomputable section

namespace FormsAsCovers.Cover.Link
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Lin.Sub Grand FormsAsCovers.Graph FormsAsCovers.Graph.Base FormsAsCovers.Powers FormsAsCovers.Powers.Bands Filter Topology MeasureTheory Real
open FormsAsCovers.Powers.Cover (ConstantUltralimit constantModelUltralimit to_stay)

variable {L L' : Lin} [World L] [Arith L] [World L'] [Sheaves L'] [Places L'] {Z : GaussianFoundations.Flow} {N : Integers.Cover (thetaCode L) Z} {R : Realisation N L'}
  {n : ℕ} [HasField n] {θ : Z → ℝ} {f g : ℝ → ℝ} {ε : ℝ} {e : Eqn R.curve}

local notation "𝔽" => CoverField.of N

variable (n) in
def Weighs (g : ℝ → ℝ) (ε : ℝ) (X : InvertibleMatrixClass (ConstantUltralimit L)) : Prop := ∃ (a : Auto _) (A : ℕ → L.Sub (Unit ⊕ Unit)) (B : _), matrixClass a = X ∧ (∀ i, intClosure L (A i)) ∧
  (constantModelUltralimit L).To A B ∧ dist B a.1.graph ≤ 5 * ε ∧ ∀ᶠ i : ℕ in atTop, ∃ w : Nat.Primes →₀ ℝ, (∀ p, w p = if Splits n p then exp i / p * g (i - log p) else 0) ∧
    HasSize ((primeProd (matrices L) w).1.graph.relSymm.relComp (frob L i (A i))) (exp i * (6 * ε)) 0

theorem Weighs.disc_le {X X' : InvertibleMatrixClass (ConstantUltralimit L)} (h : Weighs n g ε X) (k : Weighs n g ε X') (U) : disc X U ≤ disc X' U + 22 * ε := by
  obtain ⟨⟨a, A, B, rfl, m, t, d, h⟩, a', A', B', rfl, m', t', d', k⟩ := And.intro h k
  have size := (constantModelUltralimit L).hasSize_of_eventually ((constantModelUltralimit L).to_natural₂ (μ := Unit ⊕ Unit) (fun X Y => X.relSymm.relComp Y) (by intros; simp) t' t) (s := 12 * ε) (δ := 0) <|
    Nat.hyperfilter_le_atTop <| (h.and k).mono fun i ⟨⟨w, e, x⟩, w', e', y⟩ => by
      obtain rfl : w = w' := Finsupp.ext fun p => (e p).trans (e' p).symm
      have s := Class.relSymm _ (m' i)
      refine (hasSize_of_scale (exp_pos i) fun _ z => tiltHt_frob (Class.relComp _ s (m i)) z ..).1 ?_
      convert y.relSymm.relComp x using 1
      · rw [(frob L i).map_relComp s (m i), (frob L i).map_relSymm (m' i)]
        refine rel_ext fun u v => ?_
        simp only [rel_relComp, rel_relSymm]
        constructor
        · rintro ⟨z, p, q⟩
          obtain ⟨c, o, rfl⟩ := mem_map.1 ((map_snd_graph (primeProd (matrices L) w)).ge (mem_top (x := z)))
          have r : (primeProd (matrices L) w).1.graph.Rel (c <| .inl ·) (Mat.snd.app c) := by convert mem_iff_rel.1 o; simp
          exact ⟨_, ⟨_, p, r⟩, _, q, r⟩
        · rintro ⟨c, ⟨z, p, o⟩, z', q, o'⟩
          exact ⟨z, p, by simp_all⟩
      all_goals ring
  have := (InvertibleMatrixClass.size_matrixClass.2 (size.move (Y := (a'⁻¹ * a).1.graph) (ε := 5 * ε + 5 * ε) <| by
    rw [Auto.graph_mul, Auto.graph_inv]; exact (dist_relComp ..).trans (add_le_add ((dist_comap_le ..).trans d') d))).disc_one_le
  have l := disc_comp a' (a'⁻¹ * a) U 1
  rw [mul_inv_cancel_left, mul_one] at l
  linarith

theorem eventually_weighs [IsGauss (Fld n)] (h : IsEquation e θ ε) (lie : Z.Lie) (b : IsBand N n θ f) : ∀ᶠ r in atTop, ∀ᶠ p in R.ext.copies,
    ∀ X, Completes X (e.copy 1 1 p) → Weighs n (fun ξ => f (-ξ) * cut r ξ) ε (InvertibleMatrixClass.emb (𝔽).sight X) := by
  classical
  have ε0 := h.pos
  obtain ⟨S, -, -, all, fix⟩ := exists_fixing b.le
  choose z pos _ act using exists_central N
  have mem t : z t ∈ S := (fix _).2 fun _ _ _ m => by rw [pos, act t (b.le m)]
  have far : Tendsto (fun i : ℕ => z i) atTop (comap Z.pos atTop) := tendsto_comap_iff.2 (by simpa only [Function.comp_def, pos] using tendsto_natCast_atTop_atTop)
  have tr {ι : Type} [Finite ι] {X : L'.Sub ι} (x : R.curve.Alg X) : ∀ᶠ p : Copy L' L in R.ext.copies,
      ∀ i : ℕ, p (R.curve.tr (z i) X) = (𝔽).incl ((𝔽).flow i (back N p X)) := eventually_countable_forall.2 fun i => by
    filter_upwards [incl_back R x, R.eventually_tr x (z i)] with p a c
    rw [CoverField.incl_flow, ← act i (X := (𝔽).incl (back N p X)) (N.field.incl_mem _), a.2, c]
  refine (eventually_cut b.continuous b.integrable.1 ε0).mono fun r ⟨bump, small⟩ => ?_
  obtain ⟨w, k⟩ := ((far.eventually (h.first.eventually_size R lie (P := Splits n) (by simpa only [fix] using likely_fixes b.le R) all bump
    (g := fun ξ => f (-ξ) * cut r ξ) (fun y => by simp [b.eq, fix]) S.one_mem ε0)).mono fun _ k => k (mem _)).choice
  filter_upwards [(h.isFor.1.nearIso 1 1).2, eventually_countable_forall.2 fun i => (R.ext.eventually_fix (primeProd (matrices L) (w i)).1.graph).and <|
    (R.ext.eventually_dom (R.ext (primeProd (matrices L) (w i)).1.graph)).and <| (R.ext.eventually_dom (onGraph e (z i) 1)).and <|
      copy_ratio (R := R) (R.curve.tr (z i) (e.K₁.pow _)) (R.curve.tr 1 (e.K₂.pow _)) e.Φ e.Ψ, tr (Class.pow (κ := Fin e.n) _ e.mem₁.1),
    incl_back R (Class.pow (κ := Fin e.n) _ e.mem₂.1), tr (R.curve.alg_of_const e.const.1), tr (R.curve.alg_of_const e.const.2)] with p iso dom k₁ k₂ c₁ c₂ X comp
  obtain ⟨a, rfl, d⟩ := comp.near iso
  simp only [R.curve.tr_const e.const.1, R.curve.tr_const e.const.2] at c₁ c₂
  refine ⟨_, fun i => (𝔽).incl (ratio (back N p (e.K₁.pow _) ⊔ (𝔽).flow (-i) (back N p (e.K₂.pow _))) (back N p e.Φ) (back N p e.Ψ)), (𝔽).sight (e.copy 1 1 p),
    (InvertibleMatrixClass.emb_matrixClass ..).symm, fun _ => (𝔽).closure_incl _, ?_, by rwa [Auto.graph_hom, (𝔽).sight.dist_eq], k.mono fun i h => ⟨w i, ?_, ?_⟩⟩
  · simp only [Eqn.copy, map_ratio, Hom.map_sup, R.curve.tr_one, CoverField.sight_leg₁, CoverField.sight_leg₂]
    have k := (constantModelUltralimit L).to_natural₂ (μ := Fin e.n) (fun X Y => X ⊔ Y) (fun σ => σ.map_sup) (to_stay ((𝔽).incl (back N p (e.K₁.pow (Fin e.n)))))
      ((𝔽).to_frozen (back N p (e.K₂.pow _)))
    have r := (constantModelUltralimit L).to_natural₂ (μ := Unit ⊕ Fin e.n) (fun K Φ => (K.comap (.fst - .snd : Mat (Fin e.n ⊕ Fin e.n) _)).relComp Φ.relSymm) (by intros; simp) k
      (to_stay ((𝔽).incl (back N p e.Φ)))
    have := (constantModelUltralimit L).to_relComp (to_stay ((𝔽).incl (back N p e.Ψ))) r
    simpa only [ratio] using this
  · intro q; rw [h.1]; simp [Flow.exp, pos]
  obtain ⟨bdl, l⟩ := hasSize_zero.1 h.2
  obtain ⟨fix, u, v, eq⟩ := dom i
  have u' : p.dom (R.ext (primeProd (matrices L) (w i)).1.graph).relSymm := Class.comap _ u
  have q := p.ht_le (Class.relComp _ u' v) bdl
  rw [p.emb.map_relComp u' v, p.emb.map_relSymm u] at q
  rw [← CoverField.incl_flow, map_ratio, map_ratio, Hom.map_sup, Hom.map_sup, CoverField.flow_flow, add_neg_cancel, CoverField.flow_zero, ← k₁, k₂.2, ← c₁, ← c₂,
    ← R.curve.tr_one (e.K₂.pow _), ← eq, ← fix]
  refine .of_height_le₂ q.1 ((q.2.trans l).trans ?_)
  grw [Flow.exp, pos, small]; linarith

theorem exists_inclusion {F G : CoverField L} (le : F.field ≤ G.field) : ∃ j : SitedFieldEmbedding F.Sq G.Sq,
    (∀ ⦃ι : Type⦄ [Finite ι] (X : F.lin.Sub ι), ∃ Y, G.incl Y = F.incl X ∧ j (F.leg₁ X) = G.leg₁ Y ∧ j (F.leg₂ X) = G.leg₂ Y) ∧
      ∀ ⦃ι : Type⦄ [Finite ι] (A : F.Sq.Sub ι), G.sight (j A) = F.sight A ∧ G.swap (j A) = j (F.swap A) := by
  obtain ⟨i, incl⟩ : ∃ i : SitedFieldEmbedding F.lin G.lin, ∀ ⦃ι : Type⦄ [Finite ι] (X : F.lin.Sub ι), G.incl (i X) = F.incl X :=
    ⟨SubField.inclusion le, fun _ _ _ => SubField.incl_inclusion ..⟩
  have free : F.IsFree (G.leg₁.comp i) (G.leg₂.comp i) := fun ι _ X Y => (G.isFree_legs (i X) (i Y)).congr fun ξ => by
    rw [← G.incl.rk_eq, ← F.incl.rk_eq, Hom.map_inf, Hom.map_inf, G.incl_flow, F.incl_flow, incl, incl]
  refine ⟨free.lift, fun _ _ X => ⟨_, incl X, free.lift_leg₁ X, free.lift_leg₂ X⟩, fun _ _ A => ⟨CoverField.ext_legs (G.sight.comp free.lift) F.sight
    (fun _ _ X => by simp [incl]) (fun _ _ X => ?_) A, CoverField.ext_legs (G.swap.comp free.lift) (free.lift.comp F.swap) (by simp) (by simp) A⟩⟩
  have := (constantModelUltralimit L).to_iff.1 (G.to_frozen (i X))
  simp only [G.incl_flow, incl, ← F.incl_flow, ← (constantModelUltralimit L).to_iff.1 (F.to_frozen X)] at this
  simpa using (constantModelUltralimit L).toUProd.isometry.injective this

variable {L₀ : Lin} [World L₀] [Sheaves L₀] [Places L₀] {Y : GaussianFoundations.Flow} {M : Integers.Cover (thetaCode L) Y} {R₀ : Realisation M L₀} [IsGauss (Fld n)] [NeZero n]

theorem agree_equations {θ₀} {e : ℕ → Eqn R.curve} {e₀ : ℕ → Eqn R₀.curve} (h : ∀ i, IsEquation (e i) θ (1 / (i + 1))) (h₀ : ∀ i, IsEquation (e₀ i) θ₀ (1 / (i + 1)))
    (lie : Z.Lie) (lie₀ : Y.Lie) (b : IsBand N n θ f) (b₀ : IsBand M n θ₀ f) {j : SitedFieldEmbedding (CoverField.of M).Sq (𝔽).Sq}
    (same : ∀ A : Lin.Sub _ (Unit ⊕ Unit), (𝔽).sight (j A) = (CoverField.of M).sight A ∧ (𝔽).swap (j A) = j ((CoverField.of M).swap A)) :
    ∀ᶠ p in R.ext.copies, ∀ᶠ q in R₀.ext.copies, ∀ H ∈ (𝔽).sqSizes, ∀ U, H.matrixSizes.Agree (hyperfilter ℕ) (fun i => (e i).matrix p) U →
      H.matrixSizes.Agree (hyperfilter ℕ) (fun i => InvertibleMatrixClass.emb j ((e₀ i).matrix q)) U := by
  choose r x y using fun i => ((eventually_weighs (h i) lie b).and (eventually_weighs (h₀ i) lie₀ b₀)).exists
  choose r' x' y' using fun i => ((eventually_weighs (h i).swap lie b.adj).and (eventually_weighs (h₀ i).swap lie₀ b₀.adj)).exists
  filter_upwards [eventually_countable_forall.2 fun i => (x i).and ((x' i).and (e i).swap_copy)] with p x
  filter_upwards [eventually_countable_forall.2 fun i => (y i).and ((y' i).and (e₀ i).swap_copy)] with q y
  have key (H : Maass.Height (𝔽).sqConsts ⊤)
      (w : ∀ (i : ℕ) U, disc (Powers.Cover.seen H (InvertibleMatrixClass.emb j ((e₀ i).matrix q))) U ≤ disc (Powers.Cover.seen H ((e i).matrix p)) U + 22 * (1 / (i + 1)))
      (U) : H.matrixSizes.Agree (hyperfilter ℕ) (fun i => (e i).matrix p) U → H.matrixSizes.Agree (hyperfilter ℕ) (fun i => InvertibleMatrixClass.emb j ((e₀ i).matrix q)) U := by
    rw [H.agree_matrixSizes (by simp) (by simp), H.agree_matrixSizes (by simp) (by simp)]
    simp only [Powers.Cover.map_eq_seen]
    exact fun t => squeeze_zero (fun _ => disc_nonneg ..) (w · _)
      (by simpa using t.add ((tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop).const_mul 22))
  have eq {Ω Ω' Ω'' : Lin} [Tensor Ω] [Tensor Ω'] [Tensor Ω''] (σ : SitedFieldEmbedding Ω' (ConstantUltralimit L)) (σ' : SitedFieldEmbedding Ω Ω') (τ : SitedFieldEmbedding Ω'' (ConstantUltralimit L)) (τ' : SitedFieldEmbedding Ω Ω'')
      (e : ∀ A : Ω.Sub (Unit ⊕ Unit), σ (σ' A) = τ (τ' A)) (X) : InvertibleMatrixClass.emb σ (InvertibleMatrixClass.emb σ' X) = InvertibleMatrixClass.emb τ (InvertibleMatrixClass.emb τ' X) := by
    obtain ⟨a, rfl⟩ := X.exists_rep
    simp only [InvertibleMatrixClass.emb_matrixClass]; congr 1; rw [← Auto.graph_inj]; simp only [Auto.graph_hom]; exact e _
  refine (𝔽).forall_sqSizes.2 ⟨key _ fun i => ?_, key _ fun i => ?_⟩
  · have := ((y i).1 _ ((e₀ i).completes q)).disc_le ((x i).1 _ ((e i).completes p))
    rw [← (show InvertibleMatrixClass.emb (𝔽).sight (InvertibleMatrixClass.emb j ((e₀ i).matrix q)) = _ from by
      obtain ⟨a, k⟩ := ((e₀ i).matrix q).exists_rep
      rw [← k, InvertibleMatrixClass.emb_matrixClass j, InvertibleMatrixClass.emb_matrixClass (CoverField.of M).sight]; exact InvertibleMatrixClass.emb_eq _ (by simp only [Auto.graph_hom]; exact (same _).1) :
        _ = InvertibleMatrixClass.emb (CoverField.of M).sight ((e₀ i).matrix q))] at this
    exact this
  have := ((y i).2.1 _ ((y i).2.2 ▸ ((e₀ i).completes q).emb (CoverField.of M).swap)).disc_le ((x i).2.1 _ ((x i).2.2 ▸ ((e i).completes p).emb (𝔽).swap))
  rw [← eq ((𝔽).sight.comp (𝔽).swap) j _ _ fun A => by rw [SitedFieldEmbedding.comp_apply, (same A).2, (same _).1], ← InvertibleMatrixClass.emb_comp (𝔽).sight] at this
  exact this

end FormsAsCovers.Cover.Link
