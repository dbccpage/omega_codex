import Gln.ArtinConjecture.AllFields.Chains.PoincareDuality.Hull
import Gln.ArtinConjecture.AllFields.Chains.PoincareDuality.Mahler
import Gln.ArtinConjecture.AllFields.Chains.PoincareDuality.HermitianConeTopology
noncomputable section
open NumberField Filter
open ArtinSoluble.L.Op.FiniteDomination (Lat RyshkovPolyhedron Herm le_tr)
namespace ArtinAllFields.Ch.PD
variable {K : Type} [Field K] [NumberField K] {N : ℕ} {Δ : Subgroup (GeneralLinearOver K N)}

theorem exists_isLat (h : IsNeat Δ) : ∃ Λ, IsLat Δ Λ := ArithmeticLattices.exists_lat h

theorem isNeat_comap_conj (h : IsNeat Δ) (γ : GeneralLinearOver K N) : IsNeat (Δ.comap (MulAut.conj γ).toMonoidHom) := ArithmeticLattices.isNeat_comap_conj₂ h γ

theorem IsLin.inv_of_hom {Γ V : Type} [Group Γ] [NormedAddCommGroup V] [NormedSpace ℝ V] {X : Set V} [MulAction Γ X] (h : IsLin Γ X)
    (k : ∀ f : Γ →* ℤ, f = 1) {D} (o : Orient X D) : o.Inv Γ := fun γ p => by
  let T (γ : Γ) (α : List X → ℤ) (s : List X) := α (s.map (γ • ·))
  have d (γ α) : cob (T γ α) = T γ (cob α) := funext fun s => (ArtinSoluble.Z.K.cob_map _ α s).symm
  have cl (γ) {α} (c : cob α = 0) : cob (T γ α) = 0 := by rw [d, c]; rfl
  refine DFunLike.congr_fun (k ⟨⟨fun γ => o.tr (T γ (o.θ p)), by simpa [T] using o.tr_θ p⟩, fun γ δ => ?_⟩) γ
  have := h.continuous
  have cp := isCompact_hull h.convex [p, γ⁻¹ • p]
  have m : p ∈ hull [p, γ⁻¹ • p] := mem_hull (by simp)
  have a : CochainSupportedOn (hull [p, γ⁻¹ • p]) (T γ (o.θ p)) := (h.on_mv γ (o.supp p)).mono fun x (e : γ • x = p) => mem_hull (by simp [← e])
  have b : CochainSupportedOn _ (T δ (o.θ p)) := h.on_mv δ ((o.supp p).mono (Set.singleton_subset_iff.2 m))
  obtain ⟨β, u, e⟩ := o.exists_cob cp (isConvex_hull h.convex _) a (cl γ (o.closed p)) m
  have cp := (Homeomorph.smul δ).isCompact_preimage.2 cp
  have z := o.tr_cob (T δ β) ⟨_, cp, h.on_mv δ u⟩
  rw [d, e] at z
  have z := (o.tr_sub (T δ (T γ (o.θ p))) (o.tr (T γ (o.θ p)) • T δ (o.θ p)) ⟨_, cp, h.on_mv δ a⟩ ⟨_, cp, b.smul _⟩ (cl _ (cl _ (o.closed p)))
    (closed_smul (cl _ (o.closed p)) _)).symm.trans z
  rw [o.tr_smul cp b (cl _ (o.closed p)), sub_eq_zero] at z
  simpa [T, Function.comp_def, mul_smul] using z

namespace HermitianFamily
variable {Λ : Submodule ℤ (Fin N → K)} {ε : ℝ}

theorem mem_herm (Q : HermitianFamily K N) : (ev · Q) ∈ Herm K (Fin N) := by
  refine ⟨fun x y => ?_, fun v => (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨fun w => (star (emb v w) ⬝ᵥ (Q.mat w).mulVec (emb v w)).re, funext fun a => ?_⟩⟩
  · have a : emb (x + y) = emb x + emb y := by ext; simp [emb]
    have b : emb (x - y) = emb x - emb y := by ext; simp [emb]
    simp [ev, a, b, evC_apply, Matrix.mulVec_add, Matrix.mulVec_sub, Finset.sum_add_distrib]; ring
  · rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun w _ => ?_
    have e : emb (a • v) w = w.embedding a • emb v w := by ext; simp [emb]
    simp [e, Matrix.mulVec_smul, ← w.norm_embedding_eq, Complex.sq_norm, Complex.normSq_apply]; ring

theorem lat (L : IsLat Δ Λ) : Lat Λ := ArithmeticLattices.lat L.fg L.full L.smul

theorem inv_mul_eval_mem_ryshkov (L : IsLat Δ Λ) (e : 0 < ε) {Q} (h : ∀ x ∈ Λ, x ≠ 0 → ε ≤ ev x Q) : (ε⁻¹ * ev · Q) ∈ RyshkovPolyhedron Λ :=
  (lat L).mem_ryshkovPolyhedron (Submodule.smul_mem _ ε⁻¹ (mem_herm Q)) fun x m n => (one_le_inv_mul₀ e).2 (h x m n)

theorem exists_min (f : Λ.FG) : ∃ c > 0, ∀ x ∈ Λ, x ≠ 0 → c ≤ ev x 1 := by
  obtain ⟨m, m0, h⟩ := ArithmeticLattices.full_std.den f
  refine ⟨(m : ℝ)⁻¹ ^ 2, by positivity, fun v hv v0 => ?_⟩
  obtain ⟨i, n⟩ := Function.ne_iff.1 v0
  obtain ⟨w, l⟩ : ∃ w : InfinitePlace K, 1 ≤ w (m • v i) := by
    by_contra! c
    exact (c (Classical.arbitrary _)).not_ge (InfinitePlace.one_le_of_lt_one (a := ⟨_, ArithmeticLattices.mem_std.1 (h v hv) i⟩)
      (fun z => smul_ne_zero m0 n (congrArg Subtype.val z)) fun w _ => c w)
  refine le_trans ?_ (norm_sq_le_evalComplex_one (emb v) w i)
  gcongr
  exact (inv_le_iff_one_le_mul₀' (by positivity)).2 (by simpa [← w.norm_embedding_eq, emb] using l)

theorem isLinC : IsLin (InfinitePlaceGeneralLinear K N) (pos K N) := ⟨isOpen_pos, convex_pos, fun g => ⟨(hermitianPullback fun w => (g w)⁻¹.1).toContinuousLinearMap, fun _ => rfl⟩⟩

theorem orientation_pos_invariant {D} (o : Orient (pos K N) D) : o.Inv (InfinitePlaceGeneralLinear K N) := isLinC.inv_of_hom hom_eq_one o

theorem isProper (h : IsNeat Δ) : IsProper Δ (pos K N) where
  toIsLin := ⟨isOpen_pos, convex_pos, fun g => isLinC.lin (toC g.1)⟩
  proper B cp := by
    obtain ⟨Λ, L⟩ := exists_isLat h
    obtain ⟨ε, e, l⟩ := exists_min L.fg
    obtain ⟨c, c0, k⟩ := compare cp
    choose m m0 hm using fun i => L.full (Pi.single i 1)
    refine .of_injOn (f := fun (γ : Δ) i => γ.1 • m i • (Pi.single i 1 : Fin N → K)) ?_ (fun g _ g' _ e => ?_)
      (Set.Finite.pi' fun i => (lat L).finite (inv_mul_eval_mem_ryshkov L e l) (ε⁻¹ * (ev (m i • Pi.single i 1) (1 : HermitianFamily K N) / c / c)))
    · rintro ⟨γ, hγ⟩ ⟨Q, a, (b : γ • Q ∈ B)⟩ i
      refine ⟨L.stable γ hγ _ (hm i), mul_le_mul_of_nonneg_left ((le_div_iff₀' c0).2 ((k _ b _).1.trans ?_)) (by positivity)⟩
      rw [ev_smul, inv_smul_smul]; exact (k Q a _).2
    · refine Subtype.ext (Units.ext (Matrix.ext_of_mulVec_single fun i => nsmul_right_injective (m0 i) ?_))
      exact (smul_comm g.1 (m i) _).symm.trans ((congrFun e i).trans (smul_comm g'.1 (m i) _))
  tf γ f := by
    obtain ⟨n, n0, e⟩ := f.exists_pow_eq_one
    refine Subtype.ext (Units.ext (Matrix.ext_of_mulVec_single fun i => (h.neat γ γ.2 (n - 1) _ ?_).trans (Matrix.one_mulVec _).symm))
    rw [Nat.sub_add_cancel n0, ← Subgroup.coe_pow, e]; exact Matrix.one_mulVec _

theorem bdd (L : IsLat Δ Λ) (B : Set (pos K N)) (cp : IsCompact B) : ∃ ε > 0, ∃ R, ∀ Q ∈ B, sv ev Λ Q ε = ⊥ ∧ sv ev Λ Q R = ⊤ := by
  obtain ⟨ε, e, l⟩ := exists_min L.fg
  obtain ⟨c, c0, k⟩ := compare cp
  choose m m0 hm using fun i => L.full (Pi.single i 1)
  obtain ⟨R, r⟩ := Finite.exists_le fun i => ev (m i • Pi.single i 1) (1 : HermitianFamily K N) / c
  refine ⟨c * ε / 2, by positivity, R, fun Q h => ⟨Submodule.span_eq_bot.2 fun x a => by_contra fun n => ?_, top_unique fun v _ => ?_⟩⟩
  · nlinarith [a.2, (k Q h x).1, l x a.1 n]
  · rw [pi_eq_sum_univ' v]
    refine sum_mem fun i _ => Submodule.smul_mem _ _ ((Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := K).2 (m0 i))).1 ?_)
    rw [Nat.cast_smul_eq_nsmul]; exact Submodule.subset_span ⟨hm i, (k Q h _).2.trans (r i)⟩

theorem rat_spec (g : GeneralLinearOver K N) (F : CoordSubspace K N) : ∃ A : Module.End K (Fin N → K), ∀ x, ev x (rat g F) = ev (A x) 1 ∧ (A x = 0 ↔ x ∈ F) :=
  ⟨(kerMat (F.comap g.1.mulVecLin) * g⁻¹.1).mulVecLin, fun x => ⟨ev_pull .., by
    rw [Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec]; exact ((exists_ker _).choose_spec _).trans (by simp)⟩⟩

variable [IsTotallyComplex K]

theorem isCompact_frame (L : IsLat Δ Λ) (e : 0 < ε) (R : ℝ) (t : GeneralLinearOver K N) :
    IsCompact {Q : pos K N | (ε⁻¹ * ev · Q.1) ∈ RyshkovPolyhedron Λ ∧ ∀ i, ε⁻¹ * ev (t • Pi.single i 1) Q.1 ≤ R} := by
  choose c c0 hc using le_tr (K := K) (ι := Fin N)
  have cp : IsCompact (RyshkovPolyhedron Λ ∩ {Q | ∀ i, Q (t • Pi.single i 1) ≤ R}) := by
    refine (isCompact_Icc (a := 0) (b := fun v => c (t⁻¹ • v) * ∑ _ : Fin N, R)).of_isClosed_subset (ArtinSoluble.L.Op.FiniteDomination.isClosed_ryshkovPolyhedron.inter ?_)
      fun Q h => ⟨h.1.1.2, fun v => ?_⟩
    · rw [Set.setOf_forall]; exact isClosed_iInter fun _ => isClosed_le (continuous_apply _) continuous_const
    · simpa using (hc (t⁻¹ • v) _ (h.1.1.move t)).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h.2 i) (c0 _).le)
  have cp := (LinearMap.isClosedEmbedding_of_injective (f := ε⁻¹ • LinearMap.pi (ev (K := K) (N := N))) (LinearMap.ker_eq_bot.2 fun Q Q' k =>
    ev_ext _ _ fun x => mul_left_cancel₀ (inv_ne_zero e.ne') (congrFun k x))).isCompact_preimage cp
  refine Topology.IsInducing.subtypeVal.isCompact_preimage' cp fun Q h => ⟨⟨Q, fun z n => ?_⟩, rfl⟩
  have h : (ε⁻¹ * ev · Q) ∈ RyshkovPolyhedron Λ := h.1
  obtain ⟨d, l⟩ := (lat L).dom h ⟨mem_herm 1, fun _ => evalComplex_nonneg_of_mem_pos one_mem_pos _⟩
  have := evalComplex_nonneg_of_eval_nonneg ((lat L).mem_ryshkovPolyhedron (mem_herm (((|d| + 1) * ε⁻¹) • Q - 1)) fun v a b => by
    rw [map_sub, map_smul, smul_eq_mul]; linarith [l v a b, h.2 v a b, mul_le_mul_of_nonneg_right (le_abs_self d) (h.1.2 v)]).1.2 z
  rw [map_sub, map_smul, sub_nonneg] at this
  exact pos_of_mul_pos_right ((one_mem_pos z n).trans_le this) (by positivity)

theorem mahler (n : IsNeat Δ) (L : IsLat Δ Λ) (F R) (e : 0 < ε) : ∃ B : Set (pos K N), IsCompact B ∧
    ∀ (Q : pos K N) a, sv ev Λ Q ε = ⊥ → sv ev Λ Q R = ⊤ → sv ev Λ Q a = F → ∃ γ ∈ Δ ⊓ par F, γ • Q ∈ B := by
  obtain ⟨T, f, k⟩ := ArithmeticLattices.frames n L F (ε⁻¹ * R)
  refine ⟨_, f.isCompact_biUnion fun t _ => isCompact_frame L e (ε⁻¹ * R) t, fun Q a bot top hF => ?_⟩
  obtain ⟨a, l, hF⟩ : ∃ a ≤ R, sv ev Λ Q a = F := (le_total a R).elim (⟨a, ·, hF⟩) fun l =>
    ⟨R, le_rfl, hF ▸ le_antisymm (Submodule.span_mono fun x m => ⟨m.1, m.2.trans l⟩) (le_top.trans top.ge)⟩
  have h := inv_mul_eval_mem_ryshkov L e (Q := Q.1) fun x m n => le_of_not_ge fun l => n (Submodule.span_eq_bot.1 bot x ⟨m, l⟩)
  have k := k _ h
  simp only [mul_le_mul_iff_right₀ (inv_pos.2 e)] at k
  obtain ⟨γ, m, t, ht, k⟩ := k top {x | x ∈ Λ ∧ ev x Q.1 ≤ a} (fun x m => ⟨m.1, m.2.trans l⟩) hF
  refine ⟨γ, m, Set.mem_biUnion ht ?_⟩
  simp only [Set.mem_setOf_eq, ev_smul, mul_le_mul_iff_right₀ (inv_pos.2 e)]
  exact ⟨⟨h.1.move γ⁻¹, fun v hv v0 => h.2 _ (L.stable _ (inv_mem m).1 v hv) ((smul_ne_zero_iff_ne γ⁻¹).2 v0)⟩, k⟩

variable (K N) in
theorem isForms : IsForms (pos K N) (ev (K := K) (N := N)) rat where
  toIsLin := ⟨isOpen_pos, convex_pos, fun g => isLinC.lin (toC g)⟩
  ext := ev_ext
  ev_smul γ x Q := (ev_smul γ (γ • x) Q).trans (by rw [inv_smul_smul])
  nonneg x Q := evalComplex_nonneg_of_mem_pos Q.2 _
  add_mem c c0 Q h Q' h' z n := by rw [map_add, map_smul]; exact add_pos_of_pos_of_nonneg (mul_pos c0 (h z n)) (evalComplex_nonneg_of_eval_nonneg h' z)
  near := near
  q_bot g := by
    obtain ⟨u, e⟩ : IsUnit (kerMat ((⊥ : CoordSubspace K N).comap g.1.mulVecLin)) := Matrix.mulVec_injective_iff_isUnit.1
      ((injective_iff_map_eq_zero (Matrix.mulVecLin _)).2 fun x z => (smul_eq_zero_iff_eq g).1 (((exists_ker ((⊥ : CoordSubspace K N).comap g.1.mulVecLin)).choose_spec x).1 z))
    rw [rat, ← e]; exact ((u * g⁻¹)⁻¹ • (⟨1, one_mem_pos⟩ : pos K N)).2
  q_smul γ g F x := by
    have : (CoordSubspace.move γ F).comap (γ * g).1.mulVecLin = F.comap g.1.mulVecLin := by
      rw [Units.val_mul, Matrix.mulVecLin_mul, Submodule.comap_comp]
      exact congrArg _ (Submodule.comap_map_eq_of_injective (Matrix.mulVec_injective_iff_isUnit.2 γ.isUnit) F)
    rw [rat, rat, this, ev_pull, ev_pull]; simp [mul_assoc]
  q_nonneg g F x := by rw [rat, ev_pull]; exact evalComplex_nonneg_of_mem_pos one_mem_pos _
  q_zero g F x m := by
    obtain ⟨A, h⟩ := rat_spec g F
    rw [(h x).1, (h x).2.2 m]; exact ArtinSoluble.L.Op.FiniteDomination.herm_zero (mem_herm 1)
  q_pos g F Λ f := by
    obtain ⟨A, h⟩ := rat_spec g F
    exact (exists_min (f.map (A.restrictScalars ℤ))).imp fun c l => ⟨l.1, fun x m n => (l.2 _ ⟨x, m, rfl⟩ (mt (h x).2.1 n)).trans (h x).1.ge⟩
  inv D o γ := orientation_pos_invariant o (toC γ)
  proper _ := isProper
  bdd _ _ := bdd
  mahler _ _ n L F R _ := mahler n L F R

end HermitianFamily

variable (K N) in
theorem exists_forms [IsTotallyComplex K] [NeZero N] : ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (_ : FiniteDimensional ℝ V) (X : Set V)
    (_ : MulAction (GeneralLinearOver K N) X) (ev : (Fin N → K) → V →ₗ[ℝ] ℝ) (q : _), Module.finrank ℝ V = dimX K N ∧ IsForms X ev q :=
  ⟨HermitianFamily K N, _, _, inferInstance, _, _, _, _, HermitianFamily.finrank_eq, HermitianFamily.isForms K N⟩

end ArtinAllFields.Ch.PD
