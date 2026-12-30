import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section21.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part07.Part02

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.U
open Filter Topology IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SenTheoryCharts ProPGrothendieck.HyperbolicCurves ProPGrothendieck.SurfaceActionLimitTower ProPGrothendieck.CurveTowers.A ProPGrothendieck.CurveTowers.A.P Multiplicative
open scoped Classical
section
variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {M M' : IntermediateField (Qb p) X.Ω} {h : ProPGrothendieck.Ge M →* Q} {h' : ProPGrothendieck.Ge M' →* Q}
  {C : Set (ValuationSubring M)} {C' : Set (ValuationSubring M')}
theorem t5_n {𝓘} (mc : IsHyperbolicCurveProGroup p {p} 𝓘 M C h) {H} (m : H ∈ 𝓘 \ {{1}}) : ∃ N : OpenSubgroup Q, ∀ φ, KeepsCusps₂ 𝓘 φ → (∀ y, y⁻¹ * φ y ∈ N) → ∃ g, φ '' H = MulAut.conj g '' H := by
  obtain ⟨cy, ml, cj, F, f1, f2, f3⟩ := marks_conj_stable_and_finite mc
  obtain ⟨u, e⟩ := cy H m.1
  have u1 : u ∈ H := e.ge (subset_closure (Subgroup.mem_zpowers u))
  have u0 : u ≠ 1 := fun o => m.2 (by simp [e, o])
  obtain ⟨N, o⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := (u * ·) ⁻¹' (⋃ I ∈ {I ∈ F | ∀ g, H ≠ MulAut.conj g '' I}, (fun z : Q × Q => z.1 * z.2 * z.1⁻¹) '' Set.univ ×ˢ I)ᶜ)
    (((f1.sep _).isClosed_biUnion fun I i => ((isCompact_univ.prod ((cy I (f2 i.1)).elim fun _ e => e ▸ isClosed_closure.isCompact)).image (by fun_prop)).isClosed).isOpen_compl.preimage (continuous_const_mul u)) fun o => by
      obtain ⟨I, i, ⟨g, y⟩, a, b⟩ := Set.mem_iUnion₂.1 o
      exact i.2 g (ml _ m.1 _ (cj I (f2 i.1) g) u u1 ⟨y, a.2, b.trans (mul_one u)⟩ u0)
  refine ⟨N.toOpenSubgroup, fun φ k n => ?_⟩
  obtain ⟨I, i, a⟩ := (k.2 u).2 ⟨_, m.1, u1⟩
  rw [image_cusp_group_eq_of_keepsCusps mc k m.1 i u1 a u0]
  obtain ⟨I, c, g, rfl⟩ := (f3 I i).resolve_left fun c => u0 (by simpa using c a)
  obtain ⟨y, a, b⟩ := a
  obtain ⟨g', w⟩ := not_forall.1 fun w => o (n u) (Set.mem_iUnion₂.2 ⟨I, ⟨c, w⟩, (g, y), ⟨trivial, a⟩, b.trans (mul_inv_cancel_left _ _).symm⟩)
  exact ⟨g * g'⁻¹, by simp [not_not.1 w, Set.image_image, mul_assoc]⟩
variable (h h') in
def curveAuxiliaryStatement : Prop := ∀ W : OpenSubgroup Q, ∀ᶠ s in fixingFiniteSetFilter X.Ω, (∀ x : ℚ_[p], s (algebraMap (Qb p) _ (algebraMap _ _ x)) = algebraMap (Qb p) _ (algebraMap _ _ x)) →
  ∃ σ σ' : Q → Q, ActsByRelation h s (σ · = ·) ∧ ActsByRelation h' s (σ' · = ·) ∧ ∃ d ∈ W, ∀ y, σ' y = d * σ y * d⁻¹
theorem t5_a (th : HyperbolicCurves.NonabelianMapGeometricIff) (hp : p ≠ 2) (G : IsProPCurveGroup p C h) (G' : IsProPCurveGroup p C' h') (na : ∃ x y : Q, x * y ≠ y * x) (H : curveAuxiliaryStatement h h') : ∃ θ : X.Ω ≃ₐ[Qb p] X.Ω, CarriesHomTo θ h h' := by
  have w : ∀ {M' : IntermediateField (Qb p) X.Ω} {h' : ProPGrothendieck.Ge M' →* Q} {f : M' →ₐ[Qb p] M} {θ : X.Ω ≃ₐ[Qb p] X.Ω}, (∀ z : M', θ z = f z) → (∀ (u : ProPGrothendieck.Ge M) (u' : ProPGrothendieck.Ge M'), (∀ x, u.1 (θ x) = θ (u'.1 x)) → h u = h' u') → CarriesHomTo θ h h' :=
    fun {M' h' f θ} a b u => (exists_geometric_element_eq_ringEquiv ((θ.toRingEquiv.trans u.1.toRingEquiv).trans θ.symm.toRingEquiv) fun z o => θ.symm_apply_eq.2 (show u.1 (θ (⟨z, o⟩ : M')) = θ (⟨z, o⟩ : M') from a ⟨z, o⟩ ▸ u.1.commutes _)).imp fun v e =>
      have : ∀ x, u.1 (θ x) = θ (v.1 x) := fun x => by rw [e]; exact (θ.apply_symm_apply _).symm
      ⟨this, (b u v this).symm⟩
  obtain ⟨-, z⟩ := (th p X.Ω _ _ M M C C h h (.id _) hp G G continuous_id na).2 ⟨.id _ _, ⟨.refl, fun _ => rfl, fun u v e => congrArg h (geometric_group_ext e)⟩,
    fun f ⟨θ, a, b⟩ => AlgHom.ext fun z => Subtype.ext ((a z).symm.trans ((t_z hp G na θ ⊤ fun u _ => w a b u).elim fun d o => (o.2 z).symm.trans (d.1.commutes z)))⟩
  obtain ⟨f, ⟨θ, a, b⟩, -⟩ := (th p X.Ω _ _ M M' C C' h h' (.id _) hp G G' continuous_id na).1 ⟨fun O => show HodgeTateWeightZeroPart p h' O.toSubgroup ≤ HodgeTateWeightZeroPart p h O.toSubgroup from Submodule.span_mono fun l ⟨c1, c2, S, K⟩ => by
    obtain ⟨T, t⟩ := (H O).and (show ∀ᶠ s in fixingFiniteSetFilter X.Ω, ∀ z ∈ S, s z = z from ⟨S, fun _ a => a⟩)
    refine ⟨c1, c2, T, fun s hs σ cσ hσ u v a b o ha hb => ?_⟩
    obtain ⟨τ, τ', k1, k2, d, d1, d2⟩ := (t s.toRingEquiv hs).1 fun x => by rw [← IsScalarTower.algebraMap_apply]; exact s.commutes x
    obtain ⟨u', e'⟩ := G'.2.2.1 a
    obtain ⟨v', f, f'⟩ := k2 u'
    rw [← K s (t s.toRingEquiv hs).2 σ cσ hσ u' v' a (⟨d, d1⟩ * b * ⟨d, d1⟩⁻¹) f e' (f'.symm.trans (by rw [d2, e', ← ha, q2_u k1 o, hb]; rfl)), c2, add_comm, ← c2, inv_mul_cancel_left], z⟩
  exact ⟨θ, w a b⟩
theorem t5_b (th : HyperbolicCurves.NonabelianMapGeometricIff) (hp : p ≠ 2) (G : IsProPCurveGroup p C h) (G' : IsProPCurveGroup p C' h') (na : ∃ x y : Q, x * y ≠ y * x) (H : curveAuxiliaryStatement h h') :
    ∃ θ : X.Ω ≃ₐ[Qb p] X.Ω, CarriesHomTo θ h h' ∧ ∀ v : ProPGrothendieck.Ge M', ∃ u : ProPGrothendieck.Ge M, ∀ z, u.1 (θ z) = θ (v.1 z) := by
  obtain ⟨θ, a⟩ := t5_a th hp G G' na H
  obtain ⟨θ', b⟩ := t5_a th hp G' G na fun W => (H W).mono fun s o i => let ⟨σ, σ', u, v, d, m, e⟩ := o i; ⟨σ', σ, v, u, d⁻¹, inv_mem m, fun y => by simp [e, mul_assoc]⟩
  obtain ⟨d, -, e⟩ := t_z hp G na (θ * θ') ⊤ fun u _ => (a u).elim fun v o => (b v).imp fun w i => ⟨fun z => (o.1 _).trans (congrArg θ (i.1 z)), i.2.trans o.2⟩
  exact ⟨θ, a, fun v => (b v).elim fun w o => ⟨d * w * d⁻¹, θ'.surjective.forall.2 fun z => (e _).trans (congrArg θ ((congrArg (θ' <| w.1 ·) (d.1.symm_apply_eq.2 (e z).symm)).trans (o.1 z).symm))⟩⟩
end
theorem t5_of (th : HyperbolicCurves.NonabelianMapGeometricIff) (ka : FieldMapsAct) (sf : SurfaceWordLemma) (rg : LevelMapMemInertiaGroup) : T5 := by
  rintro p _ Ω Q _ _ _ _ _ _ _ _ M C r x h 𝓘 hp fe mc K κ E _ _ _ _ _ _ _ _ _ ι j π jc ji πc - ker cu lo g1 H₀ m₀ ⟨l₀, T₁, U₁, t₁⟩
  let _ : Algebra ℚ_[p] Ω := ((algebraMap (Qb p) Ω).comp (algebraMap ℚ_[p] _)).toAlgebra
  have : IsScalarTower ℚ_[p] (Qb p) Ω := .of_algebraMap_eq fun _ => rfl
  have := mc.1.2.2.2.1
  obtain ⟨ζ, hζ⟩ := exists_compatible_primitiveRoots_prime_pow p
  let X : ClosedCurveField p := { Ω := Ω, dim := klT.symm.trans mc.1.2.1, ζ := ζ, ep := hζ }
  obtain ⟨G, -⟩ := q2_gh mc
  obtain ⟨T₀, -, k₀⟩ := ka p Ω Q M C r x h 𝓘 hp fe mc
  have := IsAlgClosure.isAlgebraic (R := K) (K := κ)
  have : j.range.Normal := ker ▸ inferInstance
  obtain ⟨k, kc, hk⟩ := e1_kap jc ji
  have kJ : ∀ e, ∀ y ∈ ⋃₀ 𝓘, k e y ∈ ⋃₀ 𝓘 := fun e y m => (cu e y m).elim fun z o => ji (o.2.trans (hk e y).symm) ▸ o.1
  have kK : ∀ e, KeepsCusps₂ 𝓘 (k e) := fun e => ⟨by fun_prop, fun y => ⟨fun o => by simpa only [map_inv, MulAut.inv_apply_self] using kJ e⁻¹ _ o, kJ e y⟩⟩
  have cl : ∀ x, IsClosed {e | π e x = x} := fun x => (Subgroup.isClosed_of_isOpen _ (stabilizer_isOpen_of_isIntegral (K := K) x)).preimage πc
  have pa : ∀ x, ∀ᶠ γ in fixingFiniteSetFilter Ω, ∀ e, ExtendsImageOnConstants ι π γ e → π e x = x := fun x => ⟨{algebraMap _ Ω (ι x)}, fun γ m e ⟨g, c, d⟩ =>
    ι.injective ((d x).trans ((algebraMap _ Ω).injective ((c _).symm.trans (m _ (by simp)))))⟩
  have rn : ∀ e, (∀ x, π e x = x) → ∃ q, j q = e := fun e m => ker.le (AlgEquiv.ext m)
  have pj : ∀ {γ : RingAut Ω} {e} q, ExtendsImageOnConstants ι π γ e → ExtendsImageOnConstants ι π γ (j q * e) := fun q ⟨g, c, d⟩ => ⟨g, c, fun y => by rw [map_mul, show π (j q) = 1 from ker.ge ⟨q, rfl⟩, one_mul, d]⟩
  have op : ∀ (U : Set E) (R : Q → Prop), IsOpen U → IsOpen {e | ∃ q, R q ∧ j q * e ∈ U} := fun U R o => by
    rw [Set.ofPred_exists]
    exact isOpen_iUnion fun q => isOpen_const.inter (o.preimage (continuous_const_mul _))
  obtain ⟨N, hN⟩ := t5_n (X := X) mc m₀
  obtain ⟨U₂, u₂⟩ := exists_openSubgroup_conj_inv_mul_mem jc ji this (N ⊓ l₀.O)
  replace u₂ : ∀ e ∈ U₂, ∀ y, y⁻¹ * k e y ∈ N ⊓ l₀.O := fun e m y => (u₂ e m).elim fun k' o => ji ((o.1 y).trans (hk e y).symm) ▸ o.2 y
  obtain ⟨kn, -, k3, -, k5⟩ := t_K (X := X) sf hp fe mc g1 rfl
  refine (((eventually_mem_open_of_iInter_closed_subset cl (op _ (fun _ => True) (U₁ ⊓ U₂).isOpen) (fun e m => let ⟨q, c⟩ := rn e m; ⟨q⁻¹, trivial, by simp [c]⟩) pa).and (eventually_inv_mul_mem_openSubgroup (X := X) G (N ⊓ l₀.O))).and
    (Eventually.and (f := fixingFiniteSetFilter Ω) ⟨T₀, fun _ a => a⟩ ⟨T₁, fun _ a => a⟩)).mono fun γ ⟨⟨c1, c2⟩, c3, c4⟩ e P => ?_
  obtain ⟨q, -, m⟩ := c1 e P
  obtain ⟨g, g1', -⟩ := id P
  obtain ⟨α, ca, xa, aJ⟩ := k₀ γ g c3 g1'
  obtain ⟨α', -, xs, -⟩ := k₀ γ.symm g.symm (fun z o => γ.symm_apply_eq.2 (c3 z o).symm) fun c => γ.symm_apply_eq.2 (by rw [g1', g.apply_symm_apply])
  have kα : KeepsCusps₂ 𝓘 α := ⟨ca, aJ⟩
  obtain ⟨a, ha⟩ := hN α kα fun y => (c2 α xa y).1
  obtain ⟨b, hb⟩ := hN _ (kK _) fun y => (u₂ _ m.2 y).1
  obtain ⟨f, hf⟩ : ∃ f, f = j (a * b⁻¹) * (j q * e) := ⟨_, rfl⟩
  have kf : ∀ y, k f y = a * b⁻¹ * k (j q * e) y * (a * b⁻¹)⁻¹ := fun y => ji (by simp only [map_mul j, map_inv j, hk, hf]; group)
  have ab : α '' H₀ = k f '' H₀ := by rw [ha, funext kf, ← Set.image_image (a * b⁻¹ * · * (a * b⁻¹)⁻¹), hb, Set.image_image]; exact Set.image_congr' fun y => by simp [mul_assoc]
  have md : ∀ y, (α y)⁻¹ * k f y ∈ (Subgroup.closure (⋃₀ 𝓘)).topologicalClosure := fun y => by
    obtain ⟨s, t⟩ := level_quotient_surjective (X := X) G fe.1 l₀
    obtain ⟨d, o⟩ := s.exists.1 (t₁ γ _ m.1 c4 (pj q P) (fun y => ⟨α y, (mul_mem_cancel_left (inv_mem y.2)).1 (c2 α xa y).2⟩) (fun y => ⟨_, (mul_mem_cancel_left (inv_mem y.2)).1 (u₂ _ m.2 y).2⟩)
      (fun u => (xa u).imp fun v w => ⟨w.1, fun y i => w.2.symm.trans (congrArg α i)⟩) fun y => hk _ _)
    have := l₀.O.toSubgroup.quotient_finite_of_isOpen l₀.O.isOpen
    obtain ⟨n, n0, -, u⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (H := l₀.O.toSubgroup) Subgroup.index_ne_zero_of_finite y
    have := o ⟨_, u⟩
    rw [← map_inv, ← map_mul, ← map_mul, ← mul_inv_eq_one, ← map_inv, ← map_mul] at this
    replace this := (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_subgroupOf.1 (t _ (kn.subgroupOf _) ((Subgroup.isClosed_topologicalClosure _).preimage continuous_subtype_val) (fun V v _ z i => t_in (J := ⋃₀ 𝓘) ⟨_, mc.2.2.2.2.2.ge ⟨V, v, rfl⟩, i⟩) this))
    let _ : CommGroup (Q ⧸ (Subgroup.closure (⋃₀ 𝓘)).topologicalClosure) := { mul_comm := (Subgroup.Normal.quotient_commutative_iff_commutator_le.2 k3).is_comm.comm }
    exact k5 n n0.ne' _ ((QuotientGroup.eq_one_iff _).1 (by
      rw [QuotientGroup.mk_pow, QuotientGroup.mk_mul, kf, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv _ (a * b⁻¹), mul_inv_cancel_comm]
      simpa [mul_pow, mul_comm] using this))
  obtain ⟨g, g1', g2⟩ : ExtendsImageOnConstants ι π γ f := hf ▸ pj _ (pj q P)
  refine ⟨α, k f, (a * b⁻¹ * q)⁻¹, xa, fun y => by simp only [map_mul j, map_inv j, hk, hf]; group, fun l n U lU mv ⟨S, V, t⟩ => ?_⟩
  obtain ⟨_, _, mP⟩ := l.fe.2.1
  obtain ⟨-, y₁, y₂, ne⟩ := q2_gh mP
  have sq := (level_quotient_surjective (X := X) G fe.1 l).1
  have cq := (LayerWithFilledCusps.on (X := X) G l).1
  have mw : ∀ α, KeepsCusps₂ 𝓘 α → ∃ (L : IntermediateField (Qb p) Ω) (D : _) (k : ProPGrothendieck.Ge L →* l.P) (i : ProPGrothendieck.Ge L →* ProPGrothendieck.Ge M), IsProPCurveGroup p D k ∧ (∀ u, α⁻¹ (h u) ∈ l.O → ∃ v, i v = u) ∧ (∀ v, (∀ z, (i v).1 z = v.1 z) ∧ ∃ m, k v = l.q ⟨α⁻¹ (h (i v)), m⟩) ∧
      ∀ N : OpenNormalSubgroup l.P, ∀ᶠ s in fixingFiniteSetFilter Ω, ∀ (g : RingAut (Qb p)) (σ : Q → Q), (∀ c, s (algebraMap _ _ c) = algebraMap _ _ (g c)) → ActsByRelation h s (σ · = ·) → ∃ (τ : l.P → l.P) (F : l.O.toSubgroup → l.O.toSubgroup),
        ActsByRelation k s (τ · = ·) ∧ (∀ y, y⁻¹ * τ y ∈ N) ∧ ∀ y, α (F y) = σ (α y) ∧ τ (l.q y) = l.q (F y) := fun α kα => by
    obtain ⟨L, D, k, i, G', -, i1, i2⟩ := t_mv (X := X) mc fe.1 l kα
    obtain ⟨T, -, o⟩ := ka p Ω _ L D _ _ k _ hp l.fe.1 (t_mc (X := X) G' ne)
    refine ⟨L, D, k, i, G', i1, i2, fun N => ((eventually_inv_mul_mem_openSubgroup (X := X) G' N.toOpenSubgroup).and (show ∀ᶠ s in fixingFiniteSetFilter Ω, ∀ z ∈ T, s z = z from ⟨T, fun _ a => a⟩)).mono fun s w g σ c u => ?_⟩
    obtain ⟨τ, -, v, -⟩ := o s g w.2 c
    choose F hF using fun y : l.O.toSubgroup => show ∃ z : l.O.toSubgroup, α z = σ (α y) ∧ τ (l.q y) = l.q z by
      obtain ⟨a, e⟩ := G.2.2.1 (α y)
      obtain ⟨a, rfl⟩ := i1 a (by simp [e])
      obtain ⟨b, b1, b2⟩ := v a
      obtain ⟨⟨_, a'⟩, _, b'⟩ := And.intro (i2 a).2 (i2 b).2
      exact ⟨_, (α.apply_symm_apply _).trans (e ▸ (q2_u (X := X) u fun z => by rw [(i2 a).1, (i2 b).1, b1]).symm), (congrArg τ (a'.trans (congrArg l.q (Subtype.ext (α.symm_apply_eq.2 e)))).symm).trans (b2.trans b')⟩
    exact ⟨τ, F, v, w.1 τ v, hF⟩
  obtain ⟨La, Da, ka, ia, Ga, a1, a2, a3⟩ := mw α kα
  obtain ⟨Lb, Db, kb, ib, Gb, b1, b2, b3⟩ := mw _ (kK f)
  obtain ⟨θ, t1, t2⟩ := t5_b (X := X) th hp Ga Gb ⟨_, _, ne⟩ fun W => by
    obtain ⟨N, hN⟩ := q1_cen W.toSubgroup W.isOpen
    refine (((exists_local_element_near_one (X := X) G ji πc ker lo kc hk {x | f⁻¹ * x * f ∈ V} (V.isOpen.preimage (f := fun x => f⁻¹ * x * f) (by fun_prop)) (by simp)).and
      (show ∀ᶠ s in fixingFiniteSetFilter Ω, ∀ z ∈ S, s (γ z) = γ z from ⟨S.image γ, fun s w z m => w _ (Finset.mem_image_of_mem _ m)⟩)).and ((a3 N).and (b3 N))).mono fun s ⟨w, w1, w2⟩ i => ?_
    obtain ⟨d, m, ⟨c, c1, c2⟩, z⟩ := w.1 i
    obtain ⟨τ, F, u1, u2, u3⟩ := w1 c _ c1 z
    obtain ⟨τ', F', v1, v2, v3⟩ := w2 c _ c1 z
    obtain ⟨b, o⟩ := t ((γ.trans s).trans γ.symm) _ m (fun z m => γ.symm_apply_eq.2 (w.2 z m)) ⟨(g.trans c).trans g.symm, fun y => γ.symm_apply_eq.2 ((congrArg s (g1' y)).trans ((c1 _).trans ((congrArg _ (g.apply_symm_apply _).symm).trans (g1' _).symm))), fun y => g.eq_symm_apply.2 (by simp [← g2, ← c2])⟩ F F' (fun u => by
      obtain ⟨u₁, e1, e2⟩ := xa u
      obtain ⟨u₂, e3, e4⟩ := z u₁
      obtain ⟨u₃, e5, -⟩ := xs u₂
      exact ⟨u₃, fun y => (e5 _).trans (congrArg γ.symm ((e3 _).trans (congrArg s (e1 y)))), fun y i => α.injective ((q2_u (X := X) xa fun y => γ.symm_apply_eq.1 ((e5 _).symm.trans (congrArg u₃.1 (γ.symm_apply_apply y)))).trans
        (by rw [(u3 y).1, ← i, e2, e4]))⟩) fun y => by rw [(k f).eq_symm_apply.2 (v3 y).1, ← hk, map_mul, map_mul, map_inv]; rfl
    replace o : ∀ y, τ' y = b * τ y * b⁻¹ := sq.forall.2 fun y => by rw [(u3 y).2, (v3 y).2, o]
    obtain ⟨b', m', o'⟩ := hN b fun y => by simpa [o, mul_assoc] using mul_mem (v2 y) (N.isNormal'.conj_mem _ (inv_mem (u2 y)) b)
    exact ⟨τ, τ', u1, v1, b', m', fun y => (o y).trans (o' _)⟩
  refine rg p Ω Q M C r x h 𝓘 hp fe mc g1 l H₀ n U α _ θ m₀ lU mv kα (kK f) ab md (fun u y e => ?_) fun v m => ?_
  · obtain ⟨u, rfl⟩ := a1 u (by simp [e])
    obtain ⟨v, o, w⟩ := t1 u
    obtain ⟨⟨_, a'⟩, _, b'⟩ := And.intro (a2 u).2 (b2 v).2
    exact ⟨ib v, _, fun z => by rw [(a2 u).1, (b2 v).1, o], ((k f).apply_symm_apply _).symm, b'.symm.trans (w.trans (a'.trans (congrArg l.q (Subtype.ext (α.symm_apply_eq.2 e)))))⟩
  obtain ⟨v, rfl⟩ := b1 v m
  exact (t2 v).elim fun u o => ⟨ia u, fun z => by rw [(a2 u).1, (b2 v).1, o], (a2 u).2.1⟩
end ProPGrothendieck.CurveTowers.T.U
