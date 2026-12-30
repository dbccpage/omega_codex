import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.Characters.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UniversalNorms.RootsOfFiniteOrder

noncomputable section
namespace ProPGrothendieck.SO.P
open Filter Topology Module ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR ProPGrothendieck.SurfaceActionWeightCriterion Multiplicative PadicInt
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
theorem virtually_unipotent_of_tendsto_pow {p : ℕ} [hp : Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {k : MulAut Y.Q} (c : Continuous k) {U : Subgroup Y.Q} (o : IsOpen (U : Set Y.Q)) (t : ∀ y ∈ U, Tendsto (fun n : ℕ => (k ^ p ^ n) y) atTop (𝓝 y))
    (v : ∀ O, IsOpenCharacteristicSubgroup O → ∃ n ≠ 0, ∃ N, IsUnipotentLogarithm O (k ^ n) N) : SO.U.PrimePowerUnipotentOnLayers k := fun O cr => by
  obtain ⟨n, n0, -, m, h, -⟩ := v O cr
  let W := Submodule.span ℂ_[p] {l : Y.Q → ℂ_[p] | IsZeroExtendedHom O l}
  obtain ⟨g, x, L, -, bs⟩ := C.exists_surface_generators_dual_basis Y cr.1
  have : Module.Finite ℂ_[p] W := .of_injective (LinearMap.funLeft ℂ_[p] ℂ_[p] (Subtype.val ∘ x) ∘ₗ W.subtype) fun a b e => Subtype.ext (funext fun y => by
    rw [bs.2 _ (C.Ho_of_mem_span a.2), bs.2 _ (C.Ho_of_mem_span b.2) y]; exact Finset.sum_congr rfl fun i _ => congrArg _ (congrFun e i))
  have pw : ∀ i : ℕ, pb (k ^ i) = pb k ^ i := fun i => i.rec rfl fun i t => by rw [pow_succ', pow_succ, ← t]; rfl
  have st : ∀ l ∈ W, pb k l ∈ W := fun l m => Submodule.subset_span (C.isForm_comp_of_isOpenInvariant (C.Ho_of_mem_span m) c (C.Ke_of_Cr cr c))
  obtain ⟨r, e⟩ := isNilpotent_pow_sub_one_of_eigenvalues (T := (pb k).restrict st) (e := p ^ n) fun β l a b => by
    have ev : (pb k).HasEigenvector β l.1 := ⟨End.mem_eigenspace_iff.2 (congrArg Subtype.val b), fun z => a (Subtype.ext z)⟩
    have hl := C.Ho_of_mem_span l.2
    have b1 : β ^ n = 1 := sub_eq_zero.1 (eq_zero_of_pow_eq_zero ((smul_eq_zero.1 ((End.HasEigenvector.pow_apply ⟨End.mem_eigenspace_iff.2 (by simp [pw, ev.pow_apply, sub_smul]), ev.2⟩ m).symm.trans (h l hl))).resolve_right ev.2))
    obtain ⟨y, u⟩ := Function.ne_iff.1 ev.2
    have := U.quotient_finite_of_isOpen o
    obtain ⟨N, N0, -, w⟩ := U.exists_pow_mem_of_index_ne_zero U.index_ne_zero_of_finite y
    have u' : l.1 (y ^ N) ≠ 0 := by rw [SO.U.u_n hl (by_contra fun z => u (hl.2.1 y z))]; exact smul_ne_zero N0.ne' u
    have q : Tendsto (fun i : ℕ => β ^ p ^ i) atTop (𝓝 1) := by
      have := ((hl.1.tendsto _).comp (t _ w)).div_const (l.1 (y ^ N))
      rw [div_self u'] at this
      exact this.congr fun i => by rw [div_eq_iff u']; exact congrFun ((LinearMap.congr_fun (pw _) l.1).trans (ev.pow_apply _)) _
    have fo := isOfFinOrder_iff_pow_eq_one.2 ⟨n, n0.bot_lt, b1⟩
    obtain ⟨i, z⟩ := (q.eventually_mem ((fo.finite_powers.sdiff (t := {1})).isClosed.isOpen_compl.mem_nhds fun a => a.2 rfl)).exists
    obtain ⟨j, -, d⟩ := (Nat.dvd_prime_pow hp.out).1 (orderOf_dvd_of_pow_eq_one (by_contra fun a => z ⟨⟨_, rfl⟩, a⟩))
    exact orderOf_dvd_iff_pow_eq_one.1 (d ▸ pow_dvd_pow _ ((Nat.lt_pow_self hp.out.one_lt).le.trans (d ▸ orderOf_le_of_pow_eq_one n0.bot_lt b1)))
  refine ⟨n, _, r, fun l m => ?_, rfl⟩
  have a : ∀ {A : End ℂ_[p] W} {B : End ℂ_[p] (Y.Q → ℂ_[p])}, (∀ v, (A v).1 = B v) → ∀ (i : ℕ) v, ((A ^ i) v).1 = (B ^ i) v := fun h i => i.rec (fun _ => rfl) fun i t v => by rw [pow_succ, pow_succ, End.mul_apply, End.mul_apply, t, h]
  exact (a (fun v => by rw [pw]; exact congrArg (· - v.1) (a (fun _ => rfl) _ v)) r ⟨l, Submodule.subset_span m⟩).symm.trans (congrArg Subtype.val (LinearMap.congr_fun e _))
theorem r3_k {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {U : Subgroup Y.Q} (o : IsOpen (U : Set Y.Q)) {S : Set (MulAut Y.Q)} {k} (m : k ∈ Subgroup.closure S)
    (e : S = {k : MulAut Y.Q | ∀ φ : Y.Q → ℂ_[p], Continuous φ → (∀ l : List Y.Q, l.length = 3 → (∀ y ∈ l, y ∈ U) → SurfaceGroupOuterActions.IteratedDifference₂ l φ = 0) → ∀ y ∈ U, φ (k y) = φ y} := by rfl) : k ∈ S := by
  subst e
  have := U.quotient_finite_of_isOpen o
  have a : ∀ k ∈ {k : MulAut Y.Q | ∀ φ : Y.Q → ℂ_[p], Continuous φ → (∀ l : List Y.Q, l.length = 3 → (∀ y ∈ l, y ∈ U) → SurfaceGroupOuterActions.IteratedDifference₂ l φ = 0) → ∀ y ∈ U, φ (k y) = φ y}, U = U.comap k.toMonoidHom := fun k h =>
    eq_of_le_of_not_lt (fun y w => by_contra fun n => by
      have := h ((U : Set Y.Q).indicator 1) (IsClopen.continuous_indicator ⟨U.isClosed_of_isOpen o, o⟩ continuous_const) (fun l s t => funext fun y => by
        obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.1 s
        have : ∀ y, (U : Set Y.Q).indicator (1 : Y.Q → ℂ_[p]) (c * y) = (U : Set Y.Q).indicator 1 y := fun y => (em (y ∈ U)).elim (fun w => (Set.indicator_of_mem (mul_mem (t c (by simp)) w) _).trans (Set.indicator_of_mem w 1).symm)
          fun w => (Set.indicator_of_notMem (mt (U.mul_mem_cancel_left (t c (by simp))).1 w) _).trans (Set.indicator_of_notMem w _).symm
        simp [SurfaceGroupOuterActions.IteratedDifference₂, this]) y w
      rw [Set.indicator_of_mem w, Set.indicator_of_notMem (s := U) (a := k y) n] at this
      exact zero_ne_one this) fun l => have := U.finiteIndex_of_finite_quotient; (Subgroup.index_strictAnti l).ne (U.index_comap_of_surjective k.surjective)
  induction m using Subgroup.closure_induction with
  | mem _ h => exact h
  | one => exact fun _ _ _ _ _ => rfl
  | mul k k' _ _ s t => exact fun φ c z y w => (s φ c z _ ((a _ t).le w)).trans (t φ c z y w)
  | inv k _ s => exact fun φ c z y w => (s φ c z _ ((a _ s).ge (show k _ ∈ U by simpa using w))).symm.trans (by simp)
theorem r3_of (rt : SO.U.UnipotentRoots) : R3 := by
  rintro p hp Y _ U ⟨-, E, _, _, _, _, κ₀, kc, rfl⟩ vu cr ψ lc k ⟨m, q⟩ k' e c mc
  obtain ⟨m, kU, kl⟩ := mem_nn_iff.1 m
  have ck : Continuous k := m.elim fun g t => t ▸ kc.comp (.prodMk_right g)
  replace q : ∀ φ : Y.Q → ℂ_[p], Continuous φ → (∀ l : List Y.Q, l.length = 3 → (∀ y ∈ l, y ∈ U) → SurfaceGroupOuterActions.IteratedDifference₂ l φ = 0) → ∀ y ∈ U, φ (k y) = φ y := r3_k cr.1 q
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen cr.1).isCompact
  have pU := proP_of_isOpen_subgroup₅ (C.proP_surfaceGroup Y) cr.1
  obtain ⟨h, x, χ, u⟩ := SO.U.u_as' universalStatement_holds Y U cr.1
  obtain ⟨κ, rfl⟩ : ∃ κ : MulAut U, ⇑κ = k' := ⟨⟨⟨k', fun q => ⟨k.symm q, (kU _).1 (by simp)⟩, fun q => Subtype.ext (by simp [e]), fun q => Subtype.ext (by simp [e])⟩, fun q r => Subtype.ext (by simp [e])⟩, rfl⟩
  have cκ : Continuous κ := continuous_induced_rng.2 ((ck.comp continuous_subtype_val).congr fun q => (e q).symm)
  have fx : ∀ l : U → ℂ_[p], Continuous l → (∀ a b, l (a * b) = l a + l b) → ∀ y, l (κ y) = l y := fun l a b y => by
    obtain ⟨L, s, t⟩ := exists_extension_of_continuous_additive₂ cr.1 a b
    rw [← t, ← t, e]; exact congrFun (kl L s) y
  obtain ⟨-, K, -⟩ := SO.U.u_as' (surfaceFoxMatrixProducts_of foxVectorStatement_holds) Y U h x χ cr u
  have kc : ∀ φ : U →* ℂ_[p], Continuous φ → χ.ker ≤ φ.ker := fun φ a y z => by
    obtain ⟨ev, -, t⟩ := (SO.U.u_as' foxVectorStatement_holds Y U h x χ cr u).2.2.1 ((TrivSqZeroExt.inlHom ℂ_[p] ℂ_[p]).toMonoidHom.comp φ) (TrivSqZeroExt.continuous_inl.comp a)
    exact congrArg TrivSqZeroExt.fst ((DFunLike.congr_fun t y).symm.trans ((congrArg ev z).trans (map_one ev)))
  have kb : ∀ y, κ y * y⁻¹ ∈ χ.ker := fun y => (K _).2.2.2 fun l a => by
    have := a.2.2 _ (κ y * y⁻¹).2 _ y.2
    rw [← Subgroup.coe_mul, inv_mul_cancel_right, e] at this
    exact right_eq_add.1 ((congrFun (kl l a) y).symm.trans this)
  have pw : ∀ (i : ℕ) y, ((κ ^ i) y : Y.Q) = (k ^ i) y := fun i => i.rec (fun _ => rfl) fun i t y => by rw [pow_succ, pow_succ, MulAut.mul_apply, MulAut.mul_apply, t, e]
  obtain ⟨r, t, R⟩ := rt p Y U (χ.ker.map U.subtype) k _ cr.1 (fun y => ⟨fun a => ⟨Subgroup.map_subtype_le _ a, fun _ _ b => b y a⟩, fun ⟨a, b⟩ => ⟨⟨y, a⟩, (K _).2.2.2 fun l s => b l s (by rintro _ ⟨z, w, rfl⟩; exact (K z).2.2.1 w l s), rfl⟩⟩)
    ⟨ck, fun y => ⟨kU y, fun a => ⟨_, kb ⟨y, a⟩, by simp [e]⟩⟩⟩ ⟨1, fun l a => by rw [pow_one]; exact sub_eq_zero.2 (kl l a), rfl⟩ (virtually_unipotent_of_tendsto_pow ck cr.1 (fun y a => ((continuous_subtype_val.tendsto _).comp (tendsto_aut_pow_apply pU u.2.1 (κ := κ)
      ⟨cκ, fun _ => .rfl, fun y _ => ⟨1, trivial, fun l s => by
        have ad : ∀ a b, l (a * b) = l a + l b := fun a b => by simpa using (s.2.2.2 a trivial b trivial).2
        rw [fx l (continuousOn_univ.1 s.2.1) ad, show l 1 = 0 by simpa using ad 1 1]; simp⟩⟩ ⟨y, a⟩)).congr fun n => pw _ _) (vu k m))
  have key : ∀ φ : U →* ℂ_[p], Continuous φ → φ ≠ 1 → ∃ T : End ℂ_[p] (ContinuousTwistedCocycles φ), Module.Finite ℂ_[p] (ContinuousTwistedCocycles φ) ∧ (∀ c, (T c).1 = c.1 ∘ κ) ∧ ∀ β ≠ 1, (∃ i, β = φ (t i)) ↔ ∃ v ≠ 0, T v = β • v := fun φ a b => by
    have f : ∀ y, φ (κ y) = φ y := fun y => by rw [← inv_mul_cancel_right (κ y) y, map_mul, kc φ a (kb y), one_mul]
    have : Module.Finite ℂ_[p] (ContinuousTwistedCocycles φ) := .of_injective (LinearMap.funLeft ℂ_[p] ℂ_[p] x ∘ₗ (ContinuousTwistedCocycles φ).subtype) ((injective_iff_map_eq_zero _).2 fun c z => Subtype.ext (funext (SurfaceGroupOuterActions.M.mk_dense pU u.2.1
      ⟨⟨⟨{y | c.1 y = 0}, fun {a b} s w => by simp only [Set.mem_ofPred_eq] at *; simp [(continuous_and_cocycle_of_mem_Zc₂ c.2).2, s, w]⟩, by simpa using (continuous_and_cocycle_of_mem_Zc₂ c.2).2 1 1⟩, fun {a} s => by
        have := (continuous_and_cocycle_of_mem_Zc₂ c.2).2 a⁻¹ a
        rw [inv_mul_cancel, show c.1 a = 0 from s, show c.1 1 = 0 by simpa using (continuous_and_cocycle_of_mem_Zc₂ c.2).2 1 1] at this
        simpa using this.symm⟩ (isClosed_eq (continuous_and_cocycle_of_mem_Zc₂ c.2).1 continuous_const) (by rintro (i | i) <;> exact congrFun z _))))
    let T : End ℂ_[p] (ContinuousTwistedCocycles φ) := (LinearMap.funLeft _ _ κ).restrict fun c s => Submodule.subset_span ⟨(continuous_and_cocycle_of_mem_Zc₂ s).1.comp cκ, fun a b => by simp [(continuous_and_cocycle_of_mem_Zc₂ s).2, f]⟩
    let b₀ : ContinuousTwistedCocycles φ := ⟨fun y => φ y - 1, Submodule.subset_span ⟨by fun_prop, fun a b => by simp only [map_mul]; ring⟩⟩
    have W : (TwistedCoboundaries φ).submoduleOf (ContinuousTwistedCocycles φ) = ℂ_[p] ∙ b₀ := Submodule.map_injective_of_injective (ContinuousTwistedCocycles φ).subtype_injective (by
      rw [Submodule.map_span, Set.image_singleton]; exact Submodule.map_comap_eq_self ((Submodule.span_singleton_le_iff_mem _ _).2 ⟨b₀, rfl⟩))
    have tb : T b₀ = b₀ := Subtype.ext (funext fun y => congrArg (· - 1) (f y))
    refine ⟨T, this, fun _ => rfl, fun β n => ?_⟩
    have := SO.U.det_smul_sub_eq_sub_one_mul_det_quotient (a := β) (fun z => b (MonoidHom.ext fun y => sub_eq_zero.1 (congrFun (congrArg Subtype.val z) y))) tb W (A := Submodule.mapQ _ _ T (by rw [W, Submodule.span_singleton_le_iff_mem, Submodule.mem_comap, tb]; simp)) fun _ => rfl
    rw [R κ φ _ β e a b (fun y s => kc φ a ((Subgroup.mem_map_iff_mem U.subtype_injective).1 s)) fun c => ⟨T c, rfl, rfl⟩] at this
    have d := LinearMap.det_eq_zero_iff_ker_ne_bot (f := β • 1 - T)
    rw [this, Submodule.ne_bot_iff] at d
    simpa [sub_eq_zero, n, Finset.prod_eq_zero_iff, and_comm, eq_comm (a := T _), -Subtype.exists] using d
  by_cases o : ψ = 1
  · exact ⟨1, sub_eq_zero.2 (funext (fx c (continuous_and_cocycle_of_mem_Zc₂ mc).1 (by simpa [o] using (continuous_and_cocycle_of_mem_Zc₂ mc).2)))⟩
  obtain ⟨T, _, a, b⟩ := key ψ lc.continuous o
  obtain ⟨n, z⟩ := isNilpotent_pow_sub_one_of_eigenvalues (T := T) (e := 1) fun β v s w => by_contra fun d => by
    rw [pow_one] at d
    obtain ⟨i, rfl⟩ := (b β d).2 ⟨v, s, w⟩
    refine d (kc ψ lc.continuous ((K _).2.1.2 fun l cl => ext_of_toZModPow.1 fun n => (show (l (t i)).toAdd ∈ RingHom.ker _ from ?_).trans (map_zero _).symm))
    rw [ker_toZModPow, Ideal.mem_span_singleton]
    refine (pow_dvd_pow _ n.le_succ).trans ?_
    obtain ⟨θ, cθ, hθ⟩ := exists_character_congr_one_add_prime_pow_mul (p := p) n.succ_ne_zero
    have : (p : ℤ_[p]) ^ (n + 1 + (n + 1)) ∣ θ (l (t i)) - 1 := by_contra fun g => by
      have g' : zC p (θ (l (t i))) ≠ 1 := fun z => g (by rw [C.zC_injective (z.trans (map_one _).symm)]; simp)
      obtain ⟨T, -, a, b⟩ := key ((zC p).toMonoidHom.comp (θ.comp l)) (continuous_zC.comp (cθ.comp cl)) fun z => g' (DFunLike.congr_fun z _)
      obtain ⟨v, s, w⟩ := (b _ g').1 ⟨i, rfl⟩
      exact g (prime_pow_dvd_eigenvalue_sub_one Y.odd pU u.2.1 (fun φ cφ z y => C.zC_injective (by
        have := q (lex (zC p ∘ φ)) (continuous_extension_by_zero cr.1 (continuous_zC.comp cφ)) (fun L s w => funext fun y => by
          obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.1 s
          lift a to U using w a (by simp)
          lift b to U using w b (by simp)
          lift c to U using w c (by simp)
          by_cases m : y ∈ U
          · lift y to U using m
            simpa only [SurfaceGroupOuterActions.IteratedDifference₂, ← Subgroup.coe_mul, lex_in, map_sub, map_zero, Function.comp, Pi.zero_apply] using congrArg (zC p) (z a b c y)
          · simp [SurfaceGroupOuterActions.IteratedDifference₂, lex_out, m, U.mul_mem_cancel_left]) y y.2
        rwa [← e, lex_in, lex_in] at this)) (ψ := θ.comp l) (cθ.comp cl) (fun y => by simpa using dvd_add ((pow_dvd_pow _ (Nat.le_add_right _ _)).trans (hθ (l y).toAdd)) (dvd_mul_right _ (l y).toAdd))
        (continuous_and_cocycle_of_mem_Zc₂ v.2).1 (continuous_and_cocycle_of_mem_Zc₂ v.2).2 (fun z => s (Subtype.ext z)) (congrFun ((a v).symm.trans (congrArg Subtype.val w))))
    have := dvd_sub this (hθ (l (t i)).toAdd)
    rw [ofAdd_toAdd, sub_sub_cancel, pow_add] at this
    exact (mul_dvd_mul_iff_left (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero))).1 this
  refine ⟨n, .trans ?_ (congrArg Subtype.val (LinearMap.congr_fun z ⟨c, mc⟩))⟩
  rw [End.pow_apply]
  exact (Function.Semiconj.iterate_right (f := Subtype.val) (fun v => by simp [a]) n ⟨c, mc⟩).symm
end ProPGrothendieck.SO.P
