import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.FiniteOrderCharacters.LayerCoordinates
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Analytic.LogarithmBound

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck.SecondMomentDistributions Multiplicative Module Finset PadicInt ProPGrothendieck.IR Matrix Filter
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime]
theorem tw_ev {I : Type} {ψ : Multiplicative (I → ℤ_[p]) →* ℂ_[p]} (z : ψ ∈ FiniteOrderCharacters₂ p _) (t : I → ℤ_[p]) : ∀ᶠ m : ℕ in atTop, ψ (ofAdd (p ^ m • t)) = 1 := by
  have : Tendsto (fun m : ℕ => p ^ m • t) atTop (nhds 0) := by
    simpa [← Nat.cast_smul_eq_nsmul ℤ_[p], -nsmul_eq_mul] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (norm_natCast_lt_one_iff.2 (dvd_refl p))).smul_const t
  exact (this.eventually (z.eventually_eq 1)).mono fun m e => e.trans (map_one ψ)
theorem exists_finiteIndex_stabilizing_open_subgroup {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] {g : ℕ} {a b : Fin g → Q} (h2 : ProP p Q) (h3 : IsProPSurfaceGroup p a b) {P : Subgroup (MulAut Q)} (pc : ∀ k ∈ P, Continuous k)
    {U : Subgroup Q} (o : IsOpen (U : Set Q)) : ∃ K : Subgroup P, K.index ≠ 0 ∧ ∀ k ∈ K, ∀ y, k.1 y ∈ U ↔ y ∈ U := by
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o U.one_mem
  let K : Subgroup P := ⟨⟨⟨{k | ∀ y, (k.1 y : Q ⧸ N.toSubgroup) = y}, fun u v y => (u _).trans (v y)⟩, fun _ => rfl⟩, fun {k} u y => (u _).symm.trans (congrArg _ (k.1.apply_symm_apply y))⟩
  have : Finite (P ⧸ K) := Finite.of_injective (fun q j => (q.out⁻¹.1 (Sum.elim a b j) : Q ⧸ N.toSubgroup)) fun q r e => by
    have := QuotientGroup.discreteTopology N.isOpen
    rw [← q.out_eq', ← r.out_eq', QuotientGroup.eq]
    exact fun y => (SurfaceGroupOuterActions.M.mk_dense h2 h3 (((QuotientGroup.mk' _).comp q.out⁻¹.1.toMonoidHom).eqLocus ((QuotientGroup.mk' _).comp r.out⁻¹.1.toMonoidHom))
      (isClosed_eq (QuotientGroup.continuous_mk.comp (pc _ q.out⁻¹.2)) (QuotientGroup.continuous_mk.comp (pc _ r.out⁻¹.2))) (congrFun e) (r.out.1 y)).trans (congrArg _ (r.out.1.symm_apply_apply y))
  exact ⟨K, K.index_ne_zero_of_finite, fun k m y => by rw [← mul_inv_cancel_left y (k.1 y)]; exact mul_mem_cancel_right (hN (QuotientGroup.eq.1 (m y).symm))⟩
theorem tw_of (fl : FlatDecomposition) (uq : TransformUniqueRankLeOrder) (fk : CyclicCoveringFixedClasses) (ds : DescentAlongLayers) : NonconstantFiniteOrderAdditive := by
  intro p hp Q _ _ _ _ _ _ g a b G h1 h2 h3 h4 h5 P pj pc U₀ j i cr H ⟨ψ₀, c₀, n₀⟩
  let 𝓤 := {U : Subgroup Q // U ≤ U₀ ∧ IsOpen (U : Set Q)}
  have ⟨L⟩ : Nonempty (∀ U : 𝓤, twL U.1 (i U.1) j) := ⟨fun U => Classical.choice (let ⟨_, _, _, u⟩ := universalStatement_holds p Q g a b G h1 h2 h3 h4 h5 U.1 U.2.2; nonempty_layer_coordinates fl uq h2 u (H _ U.2.1 U.2.2).1 (H _ U.2.1 U.2.2).2.1)⟩
  let R := {r | ∃ U : 𝓤, ∃ w ∈ (L U).c.support, finrank ℤ_[p] w.1 = r}
  have bd : BddAbove R := ⟨j, fun _ ⟨U, w, m, e⟩ => e ▸ ((L U).nz w m).1⟩
  have mx U w (m : w ∈ (L U).c.support) : finrank ℤ_[p] w.1 ≤ sSup R := le_csSup bd ⟨U, w, m, rfl⟩
  have r0 : sSup R ≠ 0 := fun e => n₀ (by
    let V : 𝓤 := ⟨U₀, le_rfl, cr.1⟩
    obtain ⟨ψ, c, rfl⟩ := (L V).kr ψ₀ c₀
    refine ((L V).eq ψ c).trans (Eq.trans (sum_congr rfl fun w m => if_congr (forall₂_congr fun y k => ?_) rfl rfl) ((L V).eq 1 (IsLocallyConstant.const 1)).symm)
    rw [show y = 0 from (Submodule.finrank_eq_zero.1 (Nat.le_zero.1 (e ▸ mx V w m))).le k, ofAdd_zero]; simp)
  obtain ⟨V, w₀, m₀, e₀⟩ := Nat.sSup_mem (Set.nonempty_iff_ne_empty.2 fun e : R = ∅ => r0 (by simp [e])) bd
  generalize sSup R = r at mx r0 e₀
  have sa U B (m : B ∈ (L U).c.support.image Prod.fst) : twS B ∧ finrank ℤ_[p] B ≤ r := let ⟨w, k, e⟩ := mem_image.1 m; e ▸ ⟨((L U).ch w k).2, mx U w k⟩
  have stp (U : 𝓤) (f : Q → ZMod p) (hf : IsZeroExtendedHom U.1 f) (n : f ≠ 0) : ∃ U' : 𝓤, (∀ y, y ∈ U'.1 ↔ y ∈ U.1 ∧ f y = 0) ∧ ∃ A : _ →ₗ[ℤ_[p]] _, (∀ (y : U'.1) (z : U.1), z.1 = y → A ((L U').π y).toAdd = ((L U).π z).toAdd) ∧
      ∀ B ∈ (L U).c.support.image Prod.fst, finrank ℤ_[p] B = r → ∀ (y : U.1) t, t = ((L U).π y).toAdd → t ∈ B → f y = 0 → p * twF (L U).c B t = ∑ C ∈ twX (L U').c A B t, twI (C.map A) B * twF (L U').c C (Function.invFunOn A C t) ∧
        ∀ C ∈ twX (L U').c A B t, finrank ℤ_[p] C = r ∧ Set.InjOn A C := by
    obtain ⟨U', le, o, k, ζ, z1, z2, z3, z4⟩ := tw_sub U.2.2 hf n
    let W : 𝓤 := ⟨U', le.trans U.2.1, o⟩
    obtain ⟨A, hA⟩ := tw_map (L U) (L W) (Subgroup.inclusion le) (continuous_subtype_val.subtype_mk _)
    refine ⟨W, k, A, fun y z e => (hA y).trans (by rw [show z = Subgroup.inclusion le y from Subtype.ext e]), fun B m e y t ht n o => ⟨ht ▸ tw_st (L U) (L W) uq hA z1 z3 ((H _ U.2.1 U.2.2).2.2.1 U' le ζ z1 z2 z3 z4) (sa U B m).1
      (fun w k => e ▸ mx W w k) (ht ▸ n) (z4.le ((k y).2 ⟨y.2, o⟩)), fun C x => ?_⟩⟩
    obtain ⟨x, -, -, x2⟩ := mem_filter.1 x
    have := e ▸ tw_rk x2
    exact ⟨(sa W C x).2.antisymm (this.trans (Submodule.finrank_map_le _ _)), tw_inj ((sa W C x).2.trans this)⟩
  have p0 : (p : ℂ_[p]) ≠ 0 := NeZero.ne _
  by_cases r1 : r = 1
  · refine ds p Q g a b G h1 h2 h3 h4 h5 P pj pc {z | z.2.2 = 0 ∧ ∃ (U : 𝓤) (y : U.1) (B : _), U.1 = z.1 ∧ y.1 = z.2.1 ∧ B ∈ (L U).c.support.image Prod.fst ∧ finrank ℤ_[p] B = r ∧ ((L U).π y).toAdd ∈ B ∧ ((L U).π y).toAdd ≠ 0 ∧ twF (L U).c B ((L U).π y).toAdd ≠ 0} ?_ ?_
    · obtain ⟨t, m, n, k⟩ : ∃ t ∈ w₀.1, t ≠ 0 ∧ twF (L V).c w₀.1 t ≠ 0 := by
        obtain ⟨t, m, k⟩ := ((L V).nz w₀ m₀).2
        refine by_cases (fun e : t = 0 => ?_) fun e => ⟨t, m, e, k⟩
        obtain ⟨s, m, n⟩ := (Submodule.ne_bot_iff w₀.1).1 fun e => r0 (by rw [← e₀, e, finrank_bot])
        obtain ⟨d, h⟩ := ((eventually_all_finset _).2 fun w o => tw_ev ((L V).ch w o).1 (-s)).exists
        exact ⟨p ^ d • s, nsmul_mem m _, smul_ne_zero (NeZero.ne _) n, Eq.trans_ne (sum_congr rfl fun w o => by rw [← smul_neg, h w (mem_filter.1 o).1, e, neg_zero, ofAdd_zero, map_one]) k⟩
      obtain ⟨y, rfl⟩ := (L V).su t
      exact ⟨(V.1, y.1, 0), rfl, V, y, _, rfl, rfl, mem_image_of_mem _ m₀, e₀, m, n, k⟩
    rintro _ _ _ ⟨rfl, U, y, B, rfl, rfl, m, e, n, n0, k⟩
    refine ⟨U.2.2, y.2, ?_, ?_, fun f hf f0 ft => ?_⟩
    · obtain ⟨s, q⟩ := Function.ne_iff.1 n0
      obtain ⟨l, u, v⟩ := tw_mk (L U) (Pi.single s 1)
      exact ⟨l, u, by rwa [tw_ho (L U) u, v, dotProduct_single, mul_one]⟩
    · obtain ⟨K, k1, k2⟩ := exists_finiteIndex_stabilizing_open_subgroup h2 h3 pc U.2.2
      obtain ⟨α, a1, a2⟩ := tw_act (L U) uq (P.subtype.comp K.subtype) fun k => ⟨pc _ k.1.2, k2 _ k.2, (H _ U.2.1 U.2.2).2.2.2 _ k.1.2 (k2 _ k.2)⟩
      have iv k t : α k (α k⁻¹ t) = t := by rw [← End.mul_apply, ← map_mul, mul_inv_cancel, map_one, End.one_apply]
      let M : Subgroup K := ⟨⟨⟨{k | ∀ t, α k t ∈ B ↔ t ∈ B}, fun u v t => by rw [map_mul]; exact (u _).trans (v t)⟩, fun t => by rw [map_one]; rfl⟩, fun {k} u t => by rw [← u, iv]⟩
      have : Finite (K ⧸ M) := Finite.of_injective (β := (L U).c.support.image Prod.fst) (fun q => ⟨_, (a2 q.out⁻¹ B m fun w o => e ▸ mx U w o).1⟩) fun q s x => by
        rw [← q.out_eq', ← s.out_eq', QuotientGroup.eq]
        exact fun t => by rw [map_mul]; exact (SetLike.ext_iff.1 (congrArg Subtype.val x) _).trans (by rw [Submodule.mem_comap, ← End.mul_apply, ← map_mul, inv_mul_cancel, map_one, End.one_apply])
      refine ⟨(M.map K.subtype).map P.subtype, Subgroup.map_subtype_le _, ?_, ?_⟩
      · rw [Subgroup.relIndex, Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective P.subtype_injective, Subgroup.index_map_subtype]
        exact mul_ne_zero M.index_ne_zero_of_finite k1
      rintro _ ⟨_, ⟨q, v, rfl⟩, rfl⟩
      refine ⟨k2 _ q.2, fun l l' u u' => ?_⟩
      let z : U.1 := ⟨_, (k2 _ q.2 y).2 y.2⟩
      obtain ⟨x, hx⟩ := (finrank_le_one_iff (K := ℤ_[p]) (V := B)).1 (e.trans r1).le
      obtain ⟨c, d⟩ := hx ⟨_, n⟩
      obtain ⟨c', d'⟩ := hx ⟨_, a1 q y z rfl ▸ (v _).2 n⟩
      show l y * l' z = l z * l' y
      rw [tw_ho (L U) u, tw_ho (L U) u, tw_ho (L U) u', tw_ho (L U) u', ← show c • x.1 = ((L U).π y).toAdd from congrArg Subtype.val d, ← show c' • x.1 = ((L U).π z).toAdd from congrArg Subtype.val d']
      simp only [smul_dotProduct, smul_eq_mul]
      ring
    obtain ⟨U', k1, A, k2, k3⟩ := stp U f hf f0
    obtain ⟨k3, k4⟩ := k3 B m e y _ rfl n ft
    obtain ⟨C, x, q⟩ := exists_ne_zero_of_sum_ne_zero (k3.symm.trans_ne (mul_ne_zero p0 k))
    obtain ⟨s1, s2⟩ := Function.invFunOn_pos (mem_filter.1 x).2.2.1
    obtain ⟨z, hz⟩ := (L U').su (Function.invFunOn A C ((L U).π y).toAdd)
    rw [← hz] at q s1 s2
    refine ⟨U'.1, z, 0, 1, ⟨rfl, U', z, C, rfl, rfl, (mem_filter.1 x).1, (k4 C x).1, s1, fun o => n0 (by rw [← s2, o, map_zero]), right_ne_zero_of_mul q⟩, k1, one_ne_zero, by simp, fun l u => ?_⟩
    rw [one_mul, tw_ho (L U) u, ← s2, k2 z ⟨z, ((k1 _).1 z.2).1⟩ rfl, ← tw_ho (L U) u]
  have p1 := (SurfaceGroupOuterActions.A.padicComplex_p_ne_zero_and_norm_lt_one (p := p)).2
  have key k : ∀ U, ∀ B ∈ (L U).c.support.image Prod.fst, finrank ℤ_[p] B = r → ∀ t ∈ B, ‖twF (L U).c B t‖ ≤ ‖(p : ℂ_[p])‖ ^ k := by
    induction k with
    | zero =>
      refine fun U B _ _ t _ => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun w o => ?_
      obtain ⟨d, h⟩ := (tw_ev ((L U).ch w (mem_filter.1 o).1).1 (-t)).exists
      rw [ofAdd_nsmul, map_pow] at h
      rw [norm_mul, (pow_eq_one_iff_of_nonneg (norm_nonneg (w.2 (ofAdd (-t)))) (NeZero.ne (p ^ d))).1 (by rw [← norm_pow, h, norm_one]), mul_one, pow_zero]
      exact IsUltrametricDist.norm_intCast_le_one _ _
    | succ k ih =>
      intro U B m e t n
      obtain ⟨y, hy⟩ := (L U).su t
      obtain ⟨F, F', f1, f2, ⟨v, f3⟩, f4⟩ := tw_fg (L U).uv.2.1.1 (sa U B m).1 (by omega) n
      obtain ⟨q, rfl⟩ := (L U).su v
      obtain ⟨l, hl, rfl⟩ := tw_mk (L U) F
      obtain ⟨l', hl', rfl⟩ := tw_mk (L U) F'
      have hf : IsZeroExtendedHom U.1 (toZMod ∘ l) := ⟨(continuous_of_continuousAt_zero (toZMod (p := p)) (tendsto_const_nhds.congr' (mem_of_superset (Metric.ball_mem_nhds 0 one_pos) fun z o =>
        (map_zero _).trans (tw_z.2 ((norm_lt_one_iff_dvd z).1 (mem_ball_zero_iff.1 o))).symm))).comp hl.1, fun x o => by simp [hl.2.1 x o], fun x o z o' => by simp [hl.2.2 x o z o']⟩
      rw [← tw_ho (L U) hl] at f3
      obtain ⟨U', k1, A, k2, k3⟩ := stp U _ hf fun o => f3 (congrFun o q)
      obtain ⟨k3, k4⟩ := k3 B m e y t hy.symm n (by rwa [← hy, ← tw_ho (L U) hl] at f1)
      let φ : U.1 →* Multiplicative (ZMod p) := .mk' (fun y => ofAdd (toZMod (l y))) fun a b => hf.2.2 _ a.2 _ b.2
      have mφ (u : U.1) : u.1 ∈ U'.1 ↔ φ u = 1 := (k1 _).trans (and_iff_right u.2)
      have cj (u : U.1) x : MulAut.conj u.1 x ∈ U'.1 ↔ x ∈ U'.1 := by
        refine by_cases (fun o : x ∈ U.1 => Iff.trans (b := φ (u * ⟨x, o⟩ * u⁻¹) = 1) (mφ (u * (⟨x, o⟩ : U.1) * u⁻¹ : U.1) :) (.trans (by simp) (mφ ⟨x, o⟩).symm)) fun o => iff_of_false (fun a => o ?_) fun a => o ((k1 _).1 a).1
        simpa [mul_assoc] using mul_mem (mul_mem (inv_mem u.2) ((k1 _).1 a).1) u.2
      obtain ⟨α, a1, a2⟩ := tw_act (L U') uq (MulAut.conj.comp U.1.subtype) fun u => ⟨pc _ (pj ⟨_, rfl⟩), cj u, (H _ U'.2.1 U'.2.2).2.2.2 _ (pj ⟨_, rfl⟩) (cj u)⟩
      have a3 u s : A (α u s) = A s := by
        obtain ⟨z, rfl⟩ := (L U').su s
        rw [a1 u z ⟨_, (cj u _).2 z.2⟩ rfl, k2 _ (u * ⟨z, ((k1 _).1 z.2).1⟩ * u⁻¹) rfl, k2 z ⟨z, ((k1 _).1 z.2).1⟩ rfl]
        simp
      have a4 (u : U.1) (o : φ u = 1) s : α u s = s := by
        obtain ⟨z, rfl⟩ := (L U').su s
        rw [a1 u z (⟨u, (mφ u).2 o⟩ * z * ⟨u, (mφ u).2 o⟩⁻¹) rfl]
        simp
      have mp (C : Submodule ℤ_[p] _) : (C.comap (α q)).map A = C.map A := le_antisymm (fun _ ⟨s, a, b⟩ => ⟨_, a, (a3 q s).trans b⟩) fun _ ⟨s, a, b⟩ =>
        ⟨α q⁻¹ s, by rwa [SetLike.mem_coe, Submodule.mem_comap, ← End.mul_apply, ← map_mul, mul_inv_cancel, map_one], (a3 _ s).trans b⟩
      have it n (C : Submodule ℤ_[p] _) : (Submodule.comap (α q))^[n] C = C.comap (α (q ^ n)) := by
        induction n with
        | zero => rw [pow_zero, map_one]; rfl
        | succ n i => rw [Function.iterate_succ_apply', i, pow_succ, map_mul]; rfl
      have bd C (x : C ∈ twX (L U').c A B t) {d : ℕ} (o : d ∣ twI (C.map A) B) : ‖twI (C.map A) B * twF (L U').c C (Function.invFunOn A C t)‖ ≤ ‖(d : ℂ_[p])‖ * ‖(p : ℂ_[p])‖ ^ k := by
        obtain ⟨c, o⟩ := o
        rw [o, Nat.cast_mul, mul_assoc, norm_mul, ← nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_left ((IsUltrametricDist.norm_nsmul_le _ _).trans (ih U' C (mem_filter.1 x).1 (k4 C x).1 _ (Function.invFunOn_pos (mem_filter.1 x).2.2.1).1)) (norm_nonneg _)
      have dv (C : Submodule ℤ_[p] _) := f4 (C.map A) (by
        rintro _ ⟨s, -, rfl⟩
        obtain ⟨z, rfl⟩ := (L U').su s
        rw [k2 z ⟨z, ((k1 _).1 z.2).1⟩ rfl, ← tw_ho (L U) hl]
        exact ((k1 _).1 z.2).2)
      have rk C (x : C ∈ twX (L U').c A B t) := a2 q C (mem_filter.1 x).1 fun w o => (k4 C x).1 ▸ mx U' w o
      refine le_of_mul_le_mul_left ?_ (norm_pos_iff.2 p0)
      rw [← norm_mul, k3, pow_succ']
      refine tw_orb _ (σ := Submodule.comap (α q)) (funext fun C => (it p C).trans (SetLike.ext fun s => by rw [Submodule.mem_comap, a4 _ (by rw [map_pow]; exact ZModModule.char_nsmul_eq_zero p (toZMod (l q)))]; rfl))
        (fun C x => mem_filter.2 ⟨(rk C x).1, by rw [mp]; exact (mem_filter.1 x).2⟩) (fun C x => ?_) (by positivity) (fun C x => bd C x (dv C).1) fun C x e => ?_
      · obtain ⟨s1, s2⟩ := Function.invFunOn_pos (mp C ▸ (mem_filter.1 x).2.2.1 : t ∈ (C.comap (α q)).map A)
        obtain ⟨t1, t2⟩ := Function.invFunOn_pos (mem_filter.1 x).2.2.1
        rw [mp, (rk C x).2 _ s1, (k4 C x).2 s1 t1 ((a3 _ _).trans (s2.trans t2.symm))]
      refine (bd C x ((dv C).2 ?_)).trans_eq (by rw [Nat.cast_mul, norm_mul, mul_assoc])
      rintro _ ⟨s, x', rfl⟩
      have fx (u : U.1) : α u s = s := by
        have o n : α (q ^ n) s = s := by rw [map_pow, End.pow_apply]; exact Function.iterate_fixed ((k4 C x).2 (e.ge x') x' (a3 q s)) n
        rw [← mul_inv_cancel_left (q ^ (toZMod (l u) / toZMod (l q)).val) u, map_mul, End.mul_apply, a4 (_ * u), o]
        rw [map_mul, map_inv, map_pow, inv_mul_eq_one]
        show (toZMod (l u) / toZMod (l q)).val • toZMod (l q) = toZMod (l u)
        rw [nsmul_eq_mul, ZMod.natCast_zmod_val, div_mul_cancel₀ _ f3]
      obtain ⟨z, rfl⟩ := (L U').su s
      obtain ⟨c, hc⟩ := fk p Q g a b G h1 h2 h3 h4 h5 U.1 U'.1 _ _ _ l 1 0 z (L U).uv hl ⟨q, IsLocalRing.notMem_maximalIdeal.1 fun o => f3 (ker_toZMod.ge o)⟩ (fun y => (k1 y).trans (and_congr_right' (by simpa using tw_z))) z.2
        fun u o _ m hm => by
          have := a1 ⟨u, o⟩ z ⟨_, (cj ⟨u, o⟩ _).2 z.2⟩ rfl
          exact (tw_ho (L U') hm ⟨_, (cj ⟨u, o⟩ _).2 z.2⟩).trans (by rw [← this, fx, ← tw_ho (L U') hm])
      have := tw_z.2 (pow_one (p : ℤ_[p]) ▸ hc l' hl')
      rwa [map_sub, map_mul, f2, mul_zero, sub_zero, tw_ho (L U) hl' ⟨z, ((k1 _).1 z.2).1⟩, ← k2 z _ rfl] at this
  obtain ⟨t, m, n⟩ := ((L V).nz w₀ m₀).2
  exact (n (norm_le_zero_iff.1 (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) p1) fun k => key k V _ (mem_image_of_mem _ m₀) e₀ t m))).elim
end ProPGrothendieck.VirtuallySolubleAction
