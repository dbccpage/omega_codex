import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part03.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part07.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part07.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.MarkedGroupProP

noncomputable section
namespace ProPGrothendieck.CurveTowers.A
open Filter Topology IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SenTheoryCharts ProPGrothendieck.HyperbolicCurves ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.SurfaceActionLimitTower.GeometricIsomorphismCriterion Module
variable {p : ℕ} [Fact p.Prime]
section
variable {X : ClosedCurveField p} {M : IntermediateField (Qb p) X.Ω} {Q : Type} [Group Q] [TopologicalSpace Q] {h : ProPGrothendieck.Ge M →* Q}
theorem Xr_levelKernel_of_Xr (l : LevelKernelData h) {γ : RingAut X.Ω} (a : ActsByRelation h γ Eq) : ActsByRelation l.k' γ Eq := fun u' => by
  obtain ⟨u, u1, u2, u3⟩ := levelKernelData_exists_restrict l u'
  obtain ⟨v, v1, v2⟩ := a u
  obtain ⟨w, w1, w2⟩ := levelKernelData_exists_lift l (v2 ▸ u2)
  exact ⟨w, fun z => by rw [w1, v1, u1], by rw [u3, w2, v2]⟩
theorem rootOfUnity_fixed_of_Xr {Y : ClosedProPSurfaceGroup p} {k : ProPGrothendieck.Ge M →* Y.Q} (G : IsCompleteCurveProPGroup p k) {γ : RingAut X.Ω} {g : RingAut (Qb p)} (c : ∀ c, γ (algebraMap _ _ c) = algebraMap _ _ (g c)) (a : ActsByRelation k γ Eq) (b : ActsByRelation k γ⁻¹ Eq)
    {n : ℕ} {z : Qb p} (hz : z ^ p ^ n = 1) : γ (algebraMap _ _ z) = algebraMap _ _ z := by
  have := G.1.2.2.2.1
  have : CharZero (algebraicClosure (Qb p) X.Ω) := charZero_of_injective_algebraMap (algebraMap (Qb p) _).injective
  have : IsAlgClosed (algebraicClosure (Qb p) X.Ω) := IsAlgClosure.isAlgClosed (Qb p)
  have hι : Nonempty (algebraicClosure (Qb p) X.Ω →+* Qb p) := ⟨(IsAlgClosed.lift : _ →ₐ[Qb p] Qb p).toRingHom⟩
  have q1 := qt_of_gh (C := ∅) G
  obtain ⟨T, e, R⟩ := (rep_holds_curveGroupHom p _ _ M ∅ G.1 _ k q1).1
  have f := (genusOverAlgebraicClosure_holds p _ _ Y.Q M ∅ Y.g _ _ k Y.odd G.1 Y.sf q1 hι T e R).2 G.2.2.2
  have r : ∀ {γ : RingAut X.Ω}, ActsByRelation k γ Eq → ∀ w, γ w ∈ Set.range e → w ∈ Set.range e := fun {γ} a w m => (R.1 w).2 fun s o => by
    obtain ⟨v, v1, v2⟩ := a s
    exact γ.injective ((v1 w).symm.trans ((R.1 _).1 m v (v2.symm.trans o)))
  obtain ⟨τ, hτ⟩ := exists_ringEquiv_restrict_of_range_stable e.toRingHom γ fun w => ⟨r a w, fun m => r b _ (by rwa [show γ⁻¹ (γ w) = w from γ.symm_apply_apply w])⟩
  replace hτ : ∀ m, e (τ m) = γ (e m) := hτ
  obtain ⟨σ, hσ⟩ := exists_ringEquiv_restrict_of_range_stable (algebraMap (algebraicClosure (Qb p) X.Ω) X.Ω) γ fun w => by
    have i : ∀ w, w ∈ Set.range (algebraMap (algebraicClosure (Qb p) X.Ω) X.Ω) ↔ ∃ c : Qb p, algebraMap _ _ c = w := fun w =>
      ⟨fun ⟨x, o⟩ => o ▸ e1_alg.1 (mem_algebraicClosure_iff.1 x.2), fun o => ⟨⟨w, mem_algebraicClosure_iff.2 (e1_alg.2 o)⟩, rfl⟩⟩
    rw [i, i]
    exact ⟨fun ⟨x, o⟩ => ⟨g.symm x, γ.injective (by rw [c, g.apply_symm_apply, o])⟩, fun ⟨x, o⟩ => ⟨g x, by rw [← c, o]⟩⟩
  have ie : Function.Injective e := e.toRingHom.injective
  obtain ⟨ζ, hζ⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.exists_compatible_primitiveRoots p (algebraicClosure (Qb p) X.Ω)
  obtain ⟨l, m, a1, a2, o⟩ := FinitelyGeneratedFields.et_ex_one Y.sf
  have := (h2_action_iff_forall_om_comp_eq_mul Y.a Y.b 1 _).1 (SurfaceZariskiDensity.actsOnSecondHomologyBy_cyclotomicCharacter_of_Ov hι T f hζ (σ := σ) (τ := τ) ⟨fun x => ie (by rw [hτ, e.commutes, e.commutes, hσ]), G.2.2.1.forall.2 fun u y => ie (by
    obtain ⟨v, v1, v2⟩ := a u
    rw [hτ, R.2, MulAut.one_apply, v2, R.2, hτ, v1]), by simp⟩) l m a1 a2
  have e' : ((cyclotomicCharacter _ p σ : ℤ_[p]ˣ) : ℤ_[p]) = 1 := by
    rw [o, mul_one] at this
    exact this.symm.trans o
  have : NeZero (p : algebraicClosure (Qb p) X.Ω) := ⟨by exact_mod_cast (Fact.out : p.Prime).ne_zero⟩
  have hz' : algebraMap _ (algebraicClosure (Qb p) X.Ω) z ^ p ^ n = 1 := by rw [← map_pow, hz, map_one]
  have := hσ (algebraMap _ _ z)
  rw [cyclotomicCharacter.spec p σ _ hz', e', map_one, ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod 1 hz', pow_one] at this
  exact this.symm
end
section
variable {Ω Q : Type} [Field Ω] [Algebra (Qb p) Ω] [IsAlgClosed Ω] {M : IntermediateField (Qb p) Ω} [Group Q] [TopologicalSpace Q] {h : ProPGrothendieck.Ge M →* Q} {C 𝓘} (mc : IsHyperbolicCurveProGroup p {p} 𝓘 M C h)
include mc
theorem mem_closed_subgroup_iff_fixes_field_via_galois {U : Subgroup Q} (o : IsClosed (U : Set Q)) {L : IntermediateField (Qb p) Ω} (hL : ∀ z, z ∈ L ↔ ∀ u, h u ∈ U → u.1 z = z) (s) : h s ∈ U ↔ ∀ z ∈ L, s.1 z = z := by
  have := mc.1.2.2.2.1
  have := isGalois_of_isAlgClosed_of_charZero M
  exact ⟨fun m z n => (hL z).1 n s m, fun m => (InfiniteGalois.fixingSubgroup_fixedField ⟨U.comap (h.comp ((MonoidHom.id _).codRestrict _ (AbsoluteGenusZero.algEquiv_mem_geometricGroup_of_isAlgClosed M))), o.preimage (mc.2.1.comp (continuous_id.subtype_mk _))⟩).le
    fun z => m z ((hL z).2 fun w o => z.2 ⟨w.1, o⟩)⟩
theorem central_rootsOfUnity_inertia_properties [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] (hp : p ≠ 2) : (∀ θ : Ω ≃ₐ[Qb p] Ω, ActsByRelation h θ.toRingEquiv Eq → ∃ u : ProPGrothendieck.Ge M, (∀ z, u.1 z = θ z) ∧ h u = 1) ∧
    (∀ (γ : RingAut Ω) (g : RingAut (Qb p)), (∀ c, γ (algebraMap _ _ c) = algebraMap _ _ (g c)) → ActsByRelation h γ Eq → ActsByRelation h γ⁻¹ Eq → ∀ (n : ℕ) (z : Qb p), z ^ p ^ n = 1 → γ (algebraMap _ _ z) = algebraMap _ _ z) ∧
    (∀ V, IsPlaceTrivialOnConstants (Qb p) V → ∀ a ∈ AbsoluteGenusZero.InertiaImage h V, ∀ b ∈ AbsoluteGenusZero.InertiaImage h V, a * b = b * a) ∧ ∀ l : LayerWithFilledCusps h, Continuous l.q ∧ ∀ v : ProPGrothendieck.Ge l.L, ∃ u : ProPGrothendieck.Ge M, h u ∈ l.O ∧ ∀ z, u.1 z = v.1 z := by
  obtain ⟨G, na⟩ := q2_gh mc
  let _ : Algebra ℚ_[p] Ω := ((algebraMap (Qb p) Ω).comp (algebraMap ℚ_[p] _)).toAlgebra
  have : IsScalarTower ℚ_[p] (Qb p) Ω := .of_algebraMap_eq fun _ => rfl
  have := G.1.2.2.2.1
  obtain ⟨ζ, hζ⟩ := exists_compatible_primitiveRoots_prime_pow p
  let X : ClosedCurveField p := { Ω := Ω, dim := klT.symm.trans G.1.2.1, ζ := ζ, ep := hζ }
  obtain ⟨_, _, -, lf⟩ := decompositionGroups_statement_holds p X hp M C Q h G na
  replace lf : ∀ N : OpenSubgroup Q, ∃ l : LevelKernelData (X' := X) h, l.V.toOpenSubgroup ≤ N := fun N => let ⟨V, L, Y, k, q, a, b, _⟩ := lf N; ⟨⟨V, L, Y, k, q, b⟩, a⟩
  refine ⟨fun θ a => ?_, fun γ g c a b n z e => ?_, fun V v => ?_, fun l => LayerWithFilledCusps.on (X := X) G l⟩
  · have f : ∀ l : LevelKernelData (X' := X) h, ∀ z ∈ l.L, θ z = z := fun l z m => (θ.symm_apply_eq.1 (commuting_automorphism_fixes_tower l.lv.2.1 θ.symm ⊤ isOpen_univ (fun u _ => (Xr_levelKernel_of_Xr l a u).imp fun w o =>
      ⟨fun x => θ.eq_symm_apply.2 ((o.1 _).symm.trans (congrArg w.1 (θ.apply_symm_apply x))), o.2.symm⟩) z fun u _ => u.1.commutes ⟨z, m⟩)).symm
    obtain ⟨l, -⟩ := lf ⊤
    obtain ⟨u, e⟩ := exists_geometric_element_eq_ringEquiv (X' := X) (M := M) θ.toRingEquiv fun z m => f l z (l.lv.1 m)
    refine ⟨u, e, by_contra fun n => ?_⟩
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := h u)) (Ne.symm n)
    obtain ⟨l, o⟩ := lf N.toOpenSubgroup
    exact hN (o ((levelKernelData_mem_iff_fixes l u).2 fun z m => (e z).trans (f l z m))) rfl
  · obtain ⟨l, -⟩ := lf ⊤
    exact rootOfUnity_fixed_of_Xr l.lv.2.1 c (Xr_levelKernel_of_Xr l a) (Xr_levelKernel_of_Xr l b) e
  · have v' := (Pl_Qb_iff_Pl_padic (X := X)).1 v
    obtain ⟨y, hy⟩ := image_inertia_procyclic (X := X) hp G v'
    have c : ∀ a ∈ AbsoluteGenusZero.InertiaImage h V, ∀ b, Commute y b → a * b = b * a := by
      rintro _ ⟨s, m, rfl⟩ b o
      exact ((isClosed_eq (continuous_mul_const b) (continuous_const_mul b)).closure_subset_iff.2 (by rintro _ ⟨n, rfl⟩; exact (o.pow_left n).eq)) (hy s ((inertia_iff_decomposition v' _).1 m))
    exact fun a m b n => c a m b (c b n y rfl).symm
end
omit [Fact p.Prime] in
theorem mem_closed_subgroup_of_free_generators_mem {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P] {r} {x : Fin (r + 2) → P} (h : IsFreeProPOn₂ p x) (D : Subgroup P)
    (c : IsClosed (D : Set P)) (m : ∀ i, x i ∈ D) (g : P) : g ∈ D := by_contra fun hg => by
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (c.isOpen_compl.preimage (continuous_const_mul g)) (by simpa using hg)
  have hfin : Finite (P ⧸ U.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ U.isOpen
  obtain ⟨e, he⟩ := h.1 U.toOpenSubgroup
  have hD : IsPGroup p (P ⧸ U.toSubgroup) := IsPGroup.of_card (n := e) he
  let q := QuotientGroup.mk' U.toSubgroup
  have hq : IsLocallyConstant q := by
    have : DiscreteTopology (P ⧸ U.toSubgroup) := QuotientGroup.discreteTopology U.isOpen
    exact (IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk
  obtain ⟨t, ⟨h1, h2⟩, -⟩ := h.2 (D.map q) (hD.to_subgroup _) fun i => ⟨_, x i, m i, rfl⟩
  have := (h.2 _ hD (q ∘ x)).unique (y₁ := (D.map q).subtype.comp t) (y₂ := q) ⟨h1.comp Subtype.val, funext fun i => congrArg Subtype.val (congrFun h2 i)⟩ ⟨hq, rfl⟩
  obtain ⟨k, hk, hkg⟩ : q g ∈ D.map q := by nth_rw 2 [← this]; exact (t g).2
  exact hU (QuotientGroup.eq.1 hkg.symm : g⁻¹ * k ∈ U.toSubgroup) (by simpa using hk)
theorem finrank_eigenspace_le_succ {O : Type} [Group O] [TopologicalSpace O] [IsTopologicalGroup O] (ψ : O →* ℂ_[p]) (c : Continuous ψ) (d : O) (n : ψ d ≠ 1) {s} (y : Fin (s + 2) → O) (N : Set ψ.ker)
    (gn : ∀ D : Subgroup O, IsClosed (D : Set O) → (∀ i, y i ∈ D) → (∀ x ∈ N, x.1 ∈ D) → ∀ x, x ∈ D) (H : Submodule ℂ_[p] (ψ.ker → ℂ_[p]))
    (hH : ∀ l ∈ H, l ∈ AbsoluteGenusZero.PadicComplexHoms p N ∧ ∀ (d : O) x, l (MulAut.conjNormal d x) = ψ d * l x) : finrank ℂ_[p] H ≤ s + 1 := by
  let k : O → ψ.ker := fun y => ⟨y * d * y⁻¹ * d⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, mul_right_comm (ψ _), ← map_mul, mul_assoc, ← map_mul]; simp⟩
  have kc : Continuous k := Continuous.subtype_mk (by fun_prop) _
  let F := ((LinearMap.funLeft ℂ_[p] ℂ_[p] (k ∘ y)).comp H.subtype).coprod (LinearMap.toSpanSingleton ℂ_[p] _ fun i => ψ (y i) - 1)
  have i : Function.Injective F := (injective_iff_map_eq_zero _).2 fun ⟨⟨l, m⟩, a⟩ o => by
    obtain ⟨⟨l1, l2, l3⟩, l4⟩ := hH l m
    have z : ∀ u v, l (k (u * v)) = l (k u) + ψ u * l (k v) := fun u v => by
      rw [← l4, add_comm, ← l2]
      exact congrArg l (Subtype.ext (by simp [k, mul_assoc]))
    have v : ∀ x : ψ.ker, l (k x) = (1 - ψ d) * l x := fun x => by
      have := l2 (k x) (MulAut.conjNormal d x)
      rw [l4, show k x * MulAut.conjNormal d x = x from Subtype.ext (by simp [k, mul_assoc])] at this
      linear_combination -this
    have l0 : l 1 = 0 := by simpa using l2 1 1
    have k1 : l (k 1) = 0 := (v 1).trans (by rw [l0, mul_zero])
    have w := gn
      { carrier := {x | l (k x) + a * (ψ x - 1) = 0}
        one_mem' := by simp [k1]
        mul_mem' := fun {u v} (b : _ = _) (b' : _ = _) => show _ = _ by rw [z, map_mul]; linear_combination b + ψ u * b'
        inv_mem' := fun {u} (b : _ = _) => show _ = _ by
          have e := z u⁻¹ u
          have e' := map_mul ψ u⁻¹ u
          rw [inv_mul_cancel] at e e'
          rw [map_one] at e'
          linear_combination k1 - e - ψ u⁻¹ * b - a * e' }
      (isClosed_eq ((l1.comp kc).add (continuous_const.mul (c.sub continuous_const))) continuous_const) (congrFun o)
      fun x m => show _ = _ by rw [v, l3 x m, show ψ x = 1 from x.2]; simp
    replace w : ∀ x, l (k x) + a * (ψ x - 1) = 0 := w
    have a0 : a = 0 := by
      have := w d
      rw [show k d = 1 from Subtype.ext (by simp [k]), l0, zero_add] at this
      exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 n)
    refine Prod.ext (Subtype.ext (funext fun x => ?_)) a0
    have := w x
    rw [a0, v, zero_mul, add_zero] at this
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 n.symm)
  have := Module.Finite.of_injective (F.comp (LinearMap.inl _ _ _)) (i.comp LinearMap.inl_injective)
  simpa using LinearMap.finrank_le_finrank_of_injective i
open scoped Pointwise in
theorem exists_character_extension {Q E R : Type} [Group Q] [TopologicalSpace Q] [CompactSpace Q] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] [Monoid R]
    {j : Q →* E} (jc : Continuous j) (O : Subgroup Q) (ψ : O →* R) (o : IsOpen (ψ.ker.map O.subtype : Set Q)) (Z : Subgroup E) (zc : IsClosed (Z : Set E)) (zn : ∀ x ∈ O, ∀ e ∈ Z, j x * e * (j x)⁻¹ ∈ Z)
    (zk : ∀ x, j x ∈ Z → x ∈ ψ.ker.map O.subtype) : ∃ (W : OpenSubgroup E) (χ : W.toSubgroup →* R), IsOpen (χ.ker : Set W.toSubgroup) ∧ (∀ x, j x ∈ W ↔ x ∈ O) ∧ (∀ (x : O) w, w.1 = j x → χ w = ψ x) ∧
      (∀ e ∈ Z, e ∈ W) ∧ ∀ w, ∃ x, χ w = ψ x := by
  have k : IsCompact ((Z : Set E) * j '' (ψ.ker.map O.subtype : Set Q)ᶜ) := zc.isCompact.mul (o.isClosed_compl.isCompact.image jc)
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one k.isClosed.isOpen_compl (by
    rintro ⟨a, m, _, ⟨x, n, rfl⟩, e⟩
    exact n (zk x (eq_inv_of_mul_eq_one_right e ▸ inv_mem m)))
  have := V.isNormal'
  let P := Z ⊔ V.toSubgroup
  have po : IsOpen (P : Set E) := Subgroup.isOpen_mono le_sup_right V.isOpen'
  have pk : ∀ x, j x ∈ P → x ∈ ψ.ker.map O.subtype := fun x m => by_contra fun n => by
    obtain ⟨a, s, b, t, e⟩ := (Subgroup.mul_normal Z V.toSubgroup).le m
    exact hV t ⟨a⁻¹, inv_mem s, _, ⟨x, n, rfl⟩, by simp [← e]⟩
  have pn : ∀ x ∈ O, ∀ e ∈ P, j x * e * (j x)⁻¹ ∈ P := fun x n e m => by
    obtain ⟨a, s, b, t, rfl⟩ := (Subgroup.mul_normal Z V.toSubgroup).le m
    convert Subgroup.mul_mem_sup (zn x n a s) (this.conj_mem b t (j x)) using 1
    simp [mul_assoc]
  let W := O.map j ⊔ P
  have a : ∀ w : W, ∃ x : O, (j x)⁻¹ * w ∈ P := fun w => by
    obtain ⟨_, ⟨x, s, rfl⟩, b, t, e⟩ := (Subgroup.coe_mul_of_left_le_normalizer_right (O.map j) P (Subgroup.le_normalizer_iff.2 (by rintro _ ⟨x, s, rfl⟩; exact pn x s))).le w.2
    exact ⟨⟨x, s⟩, by simpa [← e] using t⟩
  choose v hv using a
  have u : ∀ (w : W) (x : O), (j x)⁻¹ * w ∈ P → ψ (v w) = ψ x := fun w x m => by
    obtain ⟨y, s, e⟩ := pk (x.1⁻¹ * v w) (by simpa using mul_mem m (inv_mem (hv w)))
    rw [show v w = x * y from Subtype.ext (by simp [show y.1 = _ from e]), map_mul, show ψ y = 1 from s, mul_one]
  let χ : W →* R := ⟨⟨fun w => ψ (v w), (u 1 1 (by simp)).trans ψ.map_one⟩, fun a b => (u _ (v a * v b) (by
    convert mul_mem (pn _ (inv_mem (v b).2) _ (hv a)) (hv b) using 1
    simp [mul_assoc])).trans (map_mul _ _ _)⟩
  refine ⟨⟨W, Subgroup.isOpen_mono le_sup_right po⟩, χ, Subgroup.isOpen_mono (H₁ := P.subgroupOf W) (fun w m => (u w 1 (by simpa [Subgroup.mem_subgroupOf] using m)).trans ψ.map_one) (po.preimage continuous_subtype_val),
    fun x => ⟨fun m => ?_, fun m => Subgroup.mem_sup_left ⟨x, m, rfl⟩⟩, fun x w e => u w x (by simp [e]), fun e m => Subgroup.mem_sup_right (Subgroup.mem_sup_left m), fun w => ⟨_, rfl⟩⟩
  obtain ⟨y, -, e⟩ := pk ((v ⟨_, m⟩).1⁻¹ * x) (by simpa using hv ⟨_, m⟩)
  exact (mul_mem_cancel_left (inv_mem (v ⟨_, m⟩).2)).1 (e ▸ y.2)
end ProPGrothendieck.CurveTowers.A
