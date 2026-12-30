import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Automorphisms.CommutingModuloNormal
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.MapSubspace

noncomputable section
namespace ProPGrothendieck.CurveTowers
open Filter Topology IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SenTheoryCharts ProPGrothendieck.HyperbolicCurves ProPGrothendieck.SurfaceActionLimitTower
open scoped Classical
def fixingFiniteSetFilter (Ω : Type) [Field Ω] : Filter (RingAut Ω) where
  sets := {A | ∃ S : Finset Ω, ∀ γ : RingAut Ω, (∀ z ∈ S, γ z = z) → γ ∈ A}
  univ_sets := ⟨∅, fun _ _ => trivial⟩
  sets_of_superset := fun ⟨S, a⟩ l => ⟨S, fun γ b => l (a γ b)⟩
  inter_sets := fun ⟨S, a⟩ ⟨T, b⟩ => ⟨S ∪ T, fun γ c => ⟨a γ fun z m => c z (Finset.mem_union_left _ m), b γ fun z m => c z (Finset.mem_union_right _ m)⟩⟩
theorem eventually_mem_open_of_iInter_closed_subset {A E I : Type} [TopologicalSpace E] [CompactSpace E] {F : Filter A} {t : I → Set E} {W : Set E} {P : A → E → Prop} (c : ∀ i, IsClosed (t i)) (o : IsOpen W)
    (l : ∀ e, (∀ i, e ∈ t i) → e ∈ W) (h : ∀ i, ∀ᶠ a in F, ∀ e, P a e → e ∈ t i) : ∀ᶠ a in F, ∀ e, P a e → e ∈ W := by
  obtain ⟨T, u⟩ := CompatibilityTheory.IsCompact.elim_finite_subfamily_closed (o.isClosed_compl.isCompact) t c (Set.eq_empty_of_forall_notMem fun e m => m.1 (l e (Set.mem_iInter.1 m.2)))
  exact ((eventually_all_finset T).2 fun i _ => h i).mono fun a b e m => by_contra fun n => (u.le ⟨n, Set.mem_iInter₂.2 fun i k => b i k e m⟩ :)
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {M : IntermediateField (Qb p) X.Ω} {Y : ClosedProPSurfaceGroup p} {h : ProPGrothendieck.Ge M →* Y.Q}
theorem e2_u {γ : RingAut X.Ω} {c} (a : ActsByRelation h γ c) {u v : ProPGrothendieck.Ge M} (e : ∀ z, v.1 (γ z) = γ (u.1 z)) : c (h u) (h v) := by
  obtain ⟨w, b, d⟩ := a u
  rwa [show v = w from geometric_group_ext (γ.surjective.forall.2 fun z => (e z).trans (b z).symm)]
theorem e2_w (θ : X.Ω ≃+* X.Ω) (m : ∀ z ∈ M, θ z ∈ M) (u : ProPGrothendieck.Ge M) : ∃ w : ProPGrothendieck.Ge M, ∀ x, u.1 (θ x) = θ (w.1 x) :=
  (exists_geometric_element_eq_ringEquiv ((θ.trans u.1.toRingEquiv).trans θ.symm) fun z o => θ.symm_apply_eq.2 (u.1.commutes ⟨_, m z o⟩)).imp fun w e x => by rw [e]; exact (θ.apply_symm_apply _).symm
def preservesFiltration (h : ProPGrothendieck.Ge M →* Y.Q) (φ : MulAut Y.Q) : Prop := ∀ O : OpenSubgroup Y.Q, ∀ ψ ∈ HodgeTateWeightZeroPart p h O.toSubgroup, pl p φ.toMonoidHom O.toSubgroup ψ ∈ HodgeTateWeightZeroPart p h _
variable (G : IsProPCurveGroup p ∅ h)
include G
theorem eventually_inv_mul_mem_of_actsByRelation (N : OpenSubgroup Y.Q) : ∀ᶠ γ in fixingFiniteSetFilter X.Ω, ∀ κ : Y.Q → Y.Q, ActsByRelation h γ (κ · = ·) → ∀ y, y⁻¹ * κ y ∈ N := by
  have := G.1.2.2.2.1
  obtain ⟨T, hT⟩ := (mem_nhds_one_galois_iff_exists_finset {γ | h ⟨γ, AbsoluteGenusZero.algEquiv_mem_geometricGroup_of_isAlgClosed M γ⟩ ∈ N}).1 ((N.isOpen.preimage (G.2.1.comp (continuous_id.subtype_mk _))).mem_nhds (show h 1 ∈ N by simp))
  have o : ∀ z : X.Ω, ∀ᶠ s in fixingFiniteSetFilter X.Ω, ∀ γ : X.Ω ≃ₐ[M] X.Ω, s (γ z) = γ z := fun z => ⟨((minpoly M z).rootSet_finite X.Ω).toFinset, fun s m γ => m _ (by
    rw [Set.Finite.mem_toFinset, Polynomial.mem_rootSet_of_ne (minpoly.ne_zero (Algebra.IsIntegral.isIntegral z)), Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero])⟩
  refine ((eventually_all_finset T).2 fun z _ => o z).mono fun s d κ a => G.2.2.1.forall.2 fun u => ?_
  obtain ⟨v, b, c⟩ := a u
  rw [c, ← map_inv, ← map_mul]
  refine hT (u⁻¹ * v).1 fun z m => u.1.symm_apply_eq.2 ?_
  have := b z
  rwa [d z m, show s z = z from d z m 1] at this
theorem e2_hf (γ : RingAut X.Ω) (g : RingAut (Qb p)) (c : ∀ c, γ.symm (algebraMap _ _ c) = algebraMap _ _ (g c)) (m : ∀ z ∈ M, γ z ∈ M) (m' : ∀ z ∈ M, γ.symm z ∈ M) :
    ∃ q : Y.Q →* Y.Q, Continuous q ∧ ActsByRelation h γ (q · = ·) := by
  have := G.1.2.2.2.1
  have := compactSpace_Ge M
  obtain ⟨r0, hc, hr⟩ := AbsoluteGenusZero.exists_continuous_restriction_hom (M := M) (M' := M) (((γ.symm : X.Ω →+* X.Ω).comp (algebraMap M _)).codRestrict M fun z => m' z.1 z.2) (γ.symm : X.Ω →+* X.Ω) fun _ => rfl
  let r : ProPGrothendieck.Ge M →* ProPGrothendieck.Ge M := (r0.comp (ProPGrothendieck.Ge M).subtype).codRestrict _ fun u => AbsoluteGenusZero.algEquiv_mem_geometricGroup_of_isAlgClosed M _
  have h1 : Continuous r := (hc.comp continuous_subtype_val).subtype_mk _
  have h3 : ∀ u z, γ.symm ((r u).1 z) = u.1 (γ.symm z) := fun u z => hr u.1 z
  have h4 : ∀ u z, (r u).1 (γ z) = γ (u.1 z) := fun u z => γ.symm.injective (by rw [h3]; simp)
  obtain ⟨q, q1, q2⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.as_lift h (h.comp r) G.2.1 G.2.2.1 (G.2.1.comp h1) fun u hu => G.2.2.2.ge (AbsoluteGenusZero.map_mem_maxProPUnramifiedKernel g.toRingHom γ.symm.toRingHom p c M M r h1
    (fun v => (e2_w γ m v).imp fun w e => geometric_group_ext (γ.surjective.forall.2 fun z => (h4 w z).trans (e z).symm)) h3 u (G.2.2.2.le hu))
  exact ⟨q, q1, fun u => ⟨r u, h4 u, q2 u⟩⟩
theorem e2_act : ∀ᶠ γ in fixingFiniteSetFilter X.Ω, ∀ g : RingAut (Qb p), (∀ c, γ (algebraMap _ _ c) = algebraMap _ _ (g c)) → ∃ α : MulAut Y.Q, Continuous α ∧ ActsByRelation h γ (α · = ·) := by
  obtain ⟨S, e⟩ := G.1.1
  have k : ∀ (γ : RingAut X.Ω) (g : RingAut (Qb p)), (∀ z ∈ S, γ z = z) → (∀ c, γ (algebraMap _ _ c) = algebraMap _ _ (g c)) → ∀ z ∈ M, γ z ∈ M := fun γ g a c z m => by
    subst e
    induction m using adjoin_induction with
    | mem z m => rw [a z m]; exact subset_adjoin _ _ m
    | algebraMap z => exact c z ▸ IntermediateField.algebraMap_mem _ _
    | add _ _ _ _ u v => rw [map_add]; exact add_mem u v
    | inv _ _ u => rw [map_inv₀]; exact inv_mem u
    | mul _ _ _ _ u v => rw [map_mul]; exact mul_mem u v
  refine ⟨S, fun γ a g c => ?_⟩
  have c' : ∀ x, γ.symm (algebraMap _ _ x) = algebraMap _ _ (g.symm x) := fun x => γ.symm_apply_eq.2 (by rw [c, g.apply_symm_apply])
  have m := k γ g a c
  have m' := k γ.symm g.symm (fun z o => γ.symm_apply_eq.2 (a z o).symm) c'
  obtain ⟨q, q1, q2⟩ := e2_hf G γ _ c' m m'
  obtain ⟨r, -, r2⟩ := e2_hf G γ.symm g c m' m
  have i : ∀ {γ : RingAut X.Ω} {q r : Y.Q →* Y.Q}, ActsByRelation h γ (q · = ·) → ActsByRelation h γ.symm (r · = ·) → r.comp q = .id _ := fun {γ q r} a b => MonoidHom.ext (G.2.2.1.forall.2 fun u => by
    obtain ⟨v, c, d⟩ := a u
    exact (congrArg r d).trans (e2_u b fun z => γ.eq_symm_apply.2 (by rw [← c, γ.apply_symm_apply])))
  exact ⟨q.toMulEquiv r (i q2 r2) (i r2 q2), q1, q2⟩
theorem e2_k {α β : MulAut Y.Q} (ca : Continuous α) (cb : Continuous β.symm) (H : ∀ (O : OpenSubgroup Y.Q) (c : O.toSubgroup → ℂ_[p]), Continuous c → (∀ a b, c (a * b) = c a + c b) →
    ∀ᶠ s in fixingFiniteSetFilter X.Ω, (∀ x : ℚ_[p], s (algebraMap (Qb p) _ (algebraMap _ _ x)) = algebraMap (Qb p) _ (algebraMap _ _ x)) → ∃ κ : MulAut Y.Q, ActsByRelation h s (κ · = ·) ∧
      ∀ y z z' : O.toSubgroup, α z = κ (α y) → β z' = κ (β y) → c z = c z') : preservesFiltration h (α * β⁻¹) := fun O ψ m => by
  refine (Submodule.span_le.2 ?_ : _ ≤ (HodgeTateWeightZeroPart p h _).comap (LinearMap.funLeft ℂ_[p] ℂ_[p] fun u : O.toSubgroup.comap (α * β⁻¹).toMonoidHom => (⟨_, u.2⟩ : O.toSubgroup))) m
  rintro l ⟨c1, c2, S, K⟩
  obtain ⟨T, t⟩ := ((H (O.comap α.toMonoidHom ca) (pl p α.toMonoidHom _ l) (c1.comp ((ca.comp continuous_subtype_val).subtype_mk _))
    fun x y => (congrArg l (Subtype.ext (map_mul α _ _))).trans (c2 _ _)).and (eventually_inv_mul_mem_of_actsByRelation G O)).and (show ∀ᶠ s in fixingFiniteSetFilter X.Ω, ∀ z ∈ S, s z = z from ⟨S, fun _ a => a⟩)
  refine Submodule.subset_span ⟨c1.comp (((ca.comp cb).comp continuous_subtype_val).subtype_mk _), fun x y => (congrArg l (Subtype.ext (map_mul (α * β⁻¹) _ _))).trans (c2 _ _),
    T, fun s hs σ cσ hσ u v a b o ha hb => ?_⟩
  obtain ⟨⟨t1, t2⟩, t3⟩ := t s.toRingEquiv hs
  obtain ⟨κ, k1, k2⟩ := t1 fun x => by rw [← IsScalarTower.algebraMap_apply]; exact s.commutes x
  have e : κ a = b := ha ▸ hb ▸ e2_u k1 o
  obtain ⟨u', e'⟩ := G.2.2.1 ((α * β⁻¹) a)
  obtain ⟨v', f, f'⟩ := k1 u'
  have m : h v' ∈ O := by
    rw [← f', e']
    exact (mul_mem_cancel_left (inv_mem (show (α * β⁻¹) a ∈ O from a.2))).1 (t2 κ k1 _)
  refine Eq.trans ?_ (K s t3 σ cσ hσ u' v' ⟨_, a.2⟩ ⟨_, m⟩ f e' rfl)
  refine (k2 ⟨β.symm a, a.2⟩ ⟨α.symm (h v'), show α _ ∈ O by rwa [α.apply_symm_apply]⟩ ⟨β.symm b, b.2⟩ (by rw [α.apply_symm_apply, ← f', e']; rfl) (by simp [e])).symm.trans
    (congrArg l (Subtype.ext (α.apply_symm_apply _)))
theorem exists_algEquiv_of_preservesFiltration (th : HyperbolicCurves.NonabelianMapGeometricIff) {φ : MulAut Y.Q} (c : Continuous φ) (c' : Continuous φ.symm) (k : preservesFiltration h φ) : ∃ θ : X.Ω ≃ₐ[Qb p] X.Ω, CarriesHomTo θ (φ ∘ h) h := by
  obtain ⟨x, y, n⟩ := mvN Y.sf
  have w : ∀ {φ : Y.Q →* Y.Q} {f : M →ₐ[Qb p] M} {θ : X.Ω ≃ₐ[Qb p] X.Ω}, (∀ z : M, θ z = f z) → (∀ u u' : ProPGrothendieck.Ge M, (∀ x, u.1 (θ x) = θ (u'.1 x)) → φ (h u) = h u') → CarriesHomTo θ (φ ∘ h) h :=
    fun {φ f θ} a b u => (e2_w θ.toRingEquiv (fun z m => (a ⟨z, m⟩ ▸ (f _).2 : θ (⟨z, m⟩ : M) ∈ M)) u).imp fun v e => ⟨e, (b u v e).symm⟩
  obtain ⟨-, O, ψ, a, b, d⟩ := (th p X.Ω _ _ M M ∅ ∅ h h (.id _) Y.odd G G continuous_id ⟨x, y, n⟩).2 ⟨.id _ _, ⟨.refl, fun _ => rfl, fun u v e => congrArg h (geometric_group_ext e)⟩,
    fun f ⟨θ, a, b⟩ => AlgHom.ext fun z => Subtype.ext ((a z).symm.trans (commuting_automorphism_fixes_tower G θ ⊤ isOpen_univ (fun u _ => w a b u) z fun u _ => u.1.commutes z))⟩
  obtain ⟨f, ⟨θ, a, b⟩, -⟩ := (th p X.Ω _ _ M M ∅ ∅ h h φ.toMonoidHom Y.odd G G c ⟨x, y, fun e => n (φ.injective e)⟩).1 ⟨k, O.comap φ.symm.toMonoidHom c', pl p φ.symm.toMonoidHom _ ψ,
    a.comp ((c'.comp continuous_subtype_val).subtype_mk _), fun x y => (congrArg ψ (Subtype.ext (map_mul φ.symm _ _))).trans (b _ _), fun m => d (by
      have : ∀ (A B : Subgroup Y.Q) (e : A = B) (l : A → ℂ_[p]) (l' : B → ℂ_[p]), (∀ x : A, l x = l' ⟨x, e ▸ x.2⟩) → l ∈ HodgeTateWeightZeroPart p h A → l' ∈ HodgeTateWeightZeroPart p h B := by
        rintro A _ rfl l l' e
        rw [funext e]
        exact id
      exact this _ _ (SetLike.ext fun x => show φ.symm (φ x) ∈ O ↔ x ∈ O by rw [φ.symm_apply_apply]) _ _ (fun x => congrArg ψ (Subtype.ext (φ.symm_apply_apply _))) m)⟩
  exact ⟨θ, w a b⟩
theorem exists_openSubgroup_inner_of_preservesFiltration (th : HyperbolicCurves.NonabelianMapGeometricIff) : ∃ N : OpenSubgroup Y.Q, ∀ φ : MulAut Y.Q, Continuous φ → Continuous φ.symm → (∀ y, y⁻¹ * φ y ∈ N) → preservesFiltration h φ → preservesFiltration h φ⁻¹ → ∃ d, ∀ y, d * φ y * d⁻¹ = y := by
  obtain ⟨N, hN⟩ := commutingAut_fixes_curve_of_deep_level G
  have P : ∀ (n : MulAut Y.Q) (θ : X.Ω ≃ₐ[Qb p] X.Ω), (∀ u, u⁻¹ * n u ∈ N) → CarriesHomTo θ (n ∘ h) h → CommutesModSubgroup h N.toSubgroup θ := fun n θ k c u => by
    obtain ⟨v, v1, v2⟩ := c u
    exact ⟨u⁻¹ * v, by rw [map_mul, map_inv, v2]; exact k _, fun x => by rw [← geometric_group_mul_apply, mul_inv_cancel_left, v1]⟩
  refine ⟨N, fun n c c' k a b => ?_⟩
  obtain ⟨θ, a⟩ := exists_algEquiv_of_preservesFiltration G th c c' a
  obtain ⟨θ', b⟩ := exists_algEquiv_of_preservesFiltration G th c' c b
  obtain ⟨d, hd⟩ := exists_geometric_element_eq_ringEquiv (M := M) θ.toRingEquiv (hN θ θ' (P n θ k a) (P n⁻¹ θ' (fun u => by simpa using N.inv_mem (k (n⁻¹ u))) b) fun u => by
    obtain ⟨v, v1, v2⟩ := a u
    obtain ⟨w, w1, w2⟩ := b v
    exact ⟨w, fun x => by rw [v1, w1], by simp [w2, v2]⟩)
  replace hd : ∀ x, d.1 x = θ x := hd
  refine ⟨h d, G.2.2.1.forall.2 fun u => ?_⟩
  obtain ⟨v, v1, v2⟩ := a u
  have e : u * d = d * v := geometric_group_ext fun x => by rw [geometric_group_mul_apply, geometric_group_mul_apply, hd, hd, v1]
  rw [show n (h u) = h v from v2.symm, ← map_mul, ← e, map_mul, mul_inv_cancel_right]
omit G
theorem e2_of (th : HyperbolicCurves.NonabelianMapGeometricIff) : E2 := by
  intro p _ g K κ Ω Q E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M ι h j π a b hp sf G jc ji πc _ ker lo al
  have : T2Space Q := .of_injective_continuous ji jc
  let _ : Algebra ℚ_[p] Ω := ((algebraMap (Qb p) Ω).comp (algebraMap ℚ_[p] _)).toAlgebra
  have : IsScalarTower ℚ_[p] (Qb p) Ω := .of_algebraMap_eq fun _ => rfl
  have := G.1.2.2.2.1
  have := IsAlgClosure.isAlgebraic (R := K) (K := κ)
  obtain ⟨-, -, hP⟩ := compact_totallyDisconnected_proP_of_qt M (C := ∅) ⟨G.2.1, G.2.2.1, G.2.2.2.ge, G.2.2.2 ▸ normal_map_Nu M ∅ p⟩
  obtain ⟨ζ, hζ⟩ := exists_compatible_primitiveRoots_prime_pow p
  let X : ClosedCurveField p := { Ω := Ω, dim := klT.symm.trans G.1.2.1, ζ := ζ, ep := hζ }
  let Y : ClosedProPSurfaceGroup p := { Q := Q, g := g, a := a, b := b, odd := hp, pro := exists_index_openSubgroup_eq_pow_of_proP Fact.out hP, sf := sf }
  have : j.range.Normal := ker ▸ inferInstance
  choose k hk using fun e : E => show ∃ k : MulAut Q, ∀ y, j (k y) = e * j y * e⁻¹ from
    ⟨((j.ofInjective ji).trans (MulAut.conjNormal e)).trans (j.ofInjective ji).symm, fun y => congrArg Subtype.val ((j.ofInjective ji).apply_symm_apply _)⟩
  have kc : Continuous fun x : E × Q => k x.1 x.2 := (jc.isClosedEmbedding ji).isInducing.continuous_iff.2 (by simp only [Function.comp_def, hk]; fun_prop)
  have sy : ∀ {φ : MulAut Q}, Continuous φ → Continuous φ.symm := fun {φ} c => c.continuous_symm_of_equiv_compact_to_t2 (f := φ.toEquiv)
  have cl : ∀ x, IsClosed {e | π e x = x} := fun x => (Subgroup.isClosed_of_isOpen _ (stabilizer_isOpen_of_isIntegral (K := K) x)).preimage πc
  have pa : ∀ x, ∀ᶠ γ in fixingFiniteSetFilter Ω, ∀ e, ExtendsImageOnConstants ι π γ e → π e x = x := fun x => ⟨{algebraMap _ Ω (ι x)}, fun γ m e ⟨g, c, d⟩ =>
    ι.injective ((d x).trans ((algebraMap _ Ω).injective ((c _).symm.trans (m _ (by simp)))))⟩
  have rg : ∀ e, (∀ x, π e x = x) → ∃ q, j q = e := fun e m => ker.le (AlgEquiv.ext m)
  have pj : ∀ {γ : RingAut Ω} {e} q, ExtendsImageOnConstants ι π γ e → ExtendsImageOnConstants ι π γ (j q * e) := fun q ⟨g, c, d⟩ => ⟨g, c, fun y => by rw [map_mul, show π (j q) = 1 from ker.ge ⟨q, rfl⟩, one_mul, d]⟩
  have op : ∀ (U : Set E) (R : Q → Prop), IsOpen U → IsOpen {e | ∃ q, R q ∧ j q * e ∈ U} := fun U R o => by
    rw [Set.ofPred_exists]
    exact isOpen_iUnion fun q => isOpen_const.inter (o.preimage (continuous_const_mul _))
  have lu : ∀ U : Set E, IsOpen U → 1 ∈ U → ∀ᶠ s in fixingFiniteSetFilter Ω, (∀ x : ℚ_[p], s (algebraMap (Qb p) _ (algebraMap _ _ x)) = algebraMap (Qb p) _ (algebraMap _ _ x)) →
      ∃ e ∈ U, ExtendsImageOnConstants ι π s e ∧ ActsByRelation h s (k e · = ·) := fun U o m => by
    have := eventually_mem_open_of_iInter_closed_subset (F := fixingFiniteSetFilter Ω) (t := fun i : OpenSubgroup Q × Q × κ => {e | i.2.1⁻¹ * k e i.2.1 ∈ i.1} ∩ {e | π e i.2.2 = i.2.2}) (P := fun s e => ExtendsImageOnConstants ι π s e ∧ ActsByRelation h s (k e · = ·))
      (fun i => (i.1.isClosed.preimage (f := fun e => i.2.1⁻¹ * k e i.2.1) (by fun_prop)).inter (cl _)) (op U (· ∈ Subgroup.center Q) o) (fun e m => by
        obtain ⟨q, rfl⟩ := rg e fun x => (m (⊤, 1, x)).2
        refine ⟨q⁻¹, inv_mem (Subgroup.mem_center_iff.2 fun y => by_contra fun n => ?_), by simpa⟩
        obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := y⁻¹ * k (j q) y)) fun e => n (ji (by
          have := hk (j q) y
          rw [← inv_mul_eq_one.1 (Set.mem_singleton_iff.1 e).symm] at this
          rw [map_mul, map_mul, ← eq_mul_inv_iff_mul_eq, ← this]))
        exact hN (m (N.toOpenSubgroup, y, 0)).1 rfl) fun i => ((eventually_inv_mul_mem_of_actsByRelation (X := X) (Y := Y) G i.1).and (pa i.2.2)).mono fun s c e d => ⟨c.1 _ d.2 _, c.2 e d.1⟩
    refine (this.and lo).mono fun s c f => ?_
    obtain ⟨e, d, x⟩ := c.2 f
    obtain ⟨q, z, m⟩ := c.1 e ⟨d, fun u => (x u).imp fun v w => ⟨w.1, ji ((hk ..).trans w.2.symm)⟩⟩
    refine ⟨_, m, pj q d, fun u => (x u).imp fun v w => ⟨w.1, ji ?_⟩⟩
    rw [hk, mul_inv_rev, ← mul_assoc, mul_assoc (j q), mul_assoc (j q), ← w.2, ← map_mul, ← Subgroup.mem_center_iff.1 z, map_mul, mul_inv_cancel_right]
  obtain ⟨N, hN⟩ := exists_openSubgroup_inner_of_preservesFiltration (X := X) (Y := Y) G th
  obtain ⟨U, u, o, m⟩ := eventually_nhds_iff.1 (isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : E)) (P := fun e y => y⁻¹ * k e y ∈ N) fun y _ =>
    (N.isOpen.preimage (continuous_snd.inv.mul kc)).mem_nhds (show y⁻¹ * k 1 y ∈ N by rw [show k 1 y = y from ji (by simp [hk]), inv_mul_cancel]; exact N.one_mem))
  refine (((eventually_mem_open_of_iInter_closed_subset cl (op U (fun _ => True) o) (fun e m => let ⟨q, c⟩ := rg e m; ⟨q⁻¹, trivial, by simpa [c]⟩) pa).and (e2_act (X := X) (Y := Y) G)).and
    (eventually_inv_mul_mem_of_actsByRelation (X := X) (Y := Y) G N)).mono fun γ ⟨⟨c1, c2⟩, c3⟩ e P => ?_
  obtain ⟨q, -, m⟩ := c1 e P
  obtain ⟨g, g1, g2⟩ := pj q P
  obtain ⟨α, ca, xa⟩ := c2 g g1
  have ee : e = (j q)⁻¹ * (j q * e) := by simp
  generalize j q * e = f at m g2 ee
  have cb : Continuous (k f) := by fun_prop
  have H : ∀ (O : OpenSubgroup Q) (c : O.toSubgroup → ℂ_[p]), Continuous c → (∀ a b, c (a * b) = c a + c b) →
      ∀ᶠ s in fixingFiniteSetFilter Ω, (∀ x : ℚ_[p], s (algebraMap (Qb p) _ (algebraMap _ _ x)) = algebraMap (Qb p) _ (algebraMap _ _ x)) → ∃ l : MulAut Q, ActsByRelation h s (l · = ·) ∧
        ∀ y z z' : O.toSubgroup, α z = l (α y) → k f z' = l (k f y) → c z = c z' := fun O c c1 c2 => by
    obtain ⟨S, V, A⟩ := al O
    refine ((lu {x | f⁻¹ * x * f ∈ V} (V.isOpen.preimage (f := fun x => f⁻¹ * x * f) (by fun_prop)) (by simp)).and
      (show ∀ᶠ s in fixingFiniteSetFilter Ω, ∀ z ∈ S, s (γ z) = γ z from ⟨S.image γ, fun s w z m => w _ (Finset.mem_image_of_mem _ m)⟩)).mono fun s w r => ?_
    obtain ⟨d, m, ⟨t, t1, t2⟩, x⟩ := w.1 r
    refine ⟨k d, x, fun y z z' e1 e2 => ?_⟩
    obtain ⟨u, hu⟩ := G.2.2.1 y
    obtain ⟨v, v1, v2⟩ := A ((γ.trans s).trans γ.symm) _ m (fun z m => γ.symm_apply_eq.2 (w.2 z m)) ⟨(g.trans t).trans g.symm,
      fun c => γ.symm_apply_eq.2 (by simp [g1, t1]), fun y => g.eq_symm_apply.2 (by simp [← g2, ← t2])⟩ u
    obtain ⟨u', a1, a2⟩ := xa u
    obtain ⟨v', b1, b2⟩ := xa v
    refine v2 c (Submodule.subset_span ⟨c1, by simpa using c2⟩) y z z' hu (α.injective ?_) ?_ rfl
    · rw [e1, ← hu, a2, b2]
      refine (e2_u (X := X) (Y := Y) x (γ.surjective.forall.2 fun z => ?_)).symm
      have := congrArg γ (v1 z)
      rw [← b1] at this
      simpa [a1] using this
    · have := congrArg j e2
      rw [hk, hk, hk] at this
      rw [eq_inv_mul_iff_mul_eq.2 (mul_inv_eq_iff_eq_mul.1 this)]
      group
  have cc : Continuous (α * (k f)⁻¹ : MulAut Q) := ca.comp (sy cb)
  obtain ⟨d, hd⟩ := hN _ cc (sy cc) ((k f).surjective.forall.2 fun y => by simpa [mul_assoc] using mul_mem (inv_mem (u f m y trivial)) (c3 α xa y))
    (e2_k (X := X) (Y := Y) G ca (sy cb) H) (by
      rw [mul_inv_rev, inv_inv]
      exact e2_k (X := X) (Y := Y) G cb (sy ca) fun O c c1 c2 => (H O c c1 c2).mono fun s w r => (w r).imp fun l x => ⟨x.1, fun y z z' a b => (x.2 y z' z b a).symm⟩)
  refine ⟨q⁻¹ * d, fun u => (xa u).imp fun v w => ⟨w.1, ?_⟩⟩
  have : d * h v * d⁻¹ = k f (h u) := by simpa [w.2] using hd (k f (h u))
  beta_reduce
  rw [show q⁻¹ * d * h v * (q⁻¹ * d)⁻¹ = q⁻¹ * (d * h v * d⁻¹) * q by group, this, map_mul, map_mul, hk, ee, map_inv]
  group
end ProPGrothendieck.CurveTowers
