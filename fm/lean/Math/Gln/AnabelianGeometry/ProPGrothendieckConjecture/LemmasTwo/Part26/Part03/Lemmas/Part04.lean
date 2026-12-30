import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part03.Lemmas.Part03

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.C
open Filter Topology IntermediateField ProPGrothendieck.CurveTowers
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.MotivicMarkedExtensions.T1.B (ProPQuotientKernel)
open ProPGrothendieck.HyperbolicCurves (IsProPCurveGroup CarriesHomTo exists_geometric_element_eq_ringEquiv geometric_group_ext geometric_group_mul_apply commuting_automorphism_fixes_tower exists_curve_field_of_open_subgroup)
variable {p : ℕ} [hp : Fact p.Prime] {X : SenTheoryCharts.ClosedCurveField p} {M L : IntermediateField (SenTheoryCharts.Qb p) X.Ω} {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {P : Type} [Group P] {h : Ge M →* P} {U N : Subgroup P} [U.Normal] [N.Normal]
  {r : U →* Y.Q} {j : Ge L →* Ge M} {f : Ge L →* U} (rs : Function.Surjective r) (rn : ∀ u, r u = 1 ↔ u.1 ∈ N) (je : ∀ t x, (j t).1 x = t.1 x) (jr : ∀ s, h s ∈ U → ∃ t, j t = s) (fe : ∀ t, (f t).1 = h (j t)) (G : IsProPCurveGroup p ∅ (r.comp f))
include rn je jr fe G
theorem exists_field_map_of_preserves_filtrations (th : HyperbolicCurves.NonabelianMapGeometricIff) (hs : Function.Surjective h) {φ : MulAut P} (st : ∀ u ∈ U, φ u ∈ U) {ψ : MulAut Y.Q} (c : Continuous ψ) (ds : ∀ u v : U, v.1 = φ u → ψ (r u) = r v) (k1 : preservesFiltration (r.comp f) ψ) (k2 : preservesFiltration (r.comp f) ψ⁻¹) :
    ∃ θ : X.Ω ≃ₐ[SenTheoryCharts.Qb p] X.Ω, ∀ w : Ge M, ∃ x : Ge M, (∀ z, w.1 (θ z) = θ (x.1 z)) ∧ (h x)⁻¹ * φ (h w) ∈ N := by
  have c' : Continuous ψ.symm := c.continuous_symm_of_equiv_compact_to_t2 (f := ψ.toEquiv)
  obtain ⟨θ, a⟩ := exists_algEquiv_of_preservesFiltration G th c c' k1
  obtain ⟨θ', b⟩ := exists_algEquiv_of_preservesFiltration G th c' c k2
  have kk : ∀ s t, r (f s) = ψ (r (f t)) ↔ (h (j s))⁻¹ * φ (h (j t)) ∈ N := fun s t => by
    rw [ds (f t) ⟨_, st _ (f t).2⟩ rfl, ← inv_mul_eq_one, ← map_inv, ← map_mul, rn, ← fe, ← fe]
    rfl
  obtain ⟨d, hd⟩ := exists_geometric_element_eq_ringEquiv (M := L) (θ.trans θ').toRingEquiv fun z m => commuting_automorphism_fixes_tower G (θ.trans θ') ⊤ isOpen_univ (fun u _ => by
    obtain ⟨v, v1, v2⟩ := b u
    obtain ⟨x, x1, x2⟩ := a v
    exact ⟨x, fun z => (v1 _).trans (congrArg θ' (x1 z)), x2.trans ((congrArg ψ v2).trans (ψ.apply_symm_apply _))⟩) z fun u _ => u.1.commutes ⟨z, m⟩
  replace hd : ∀ z, d.1 z = θ' (θ z) := hd
  have sj : ∀ u : Ge L, ∃ t : Ge L, (∀ z, t.1 (θ z) = θ (u.1 z)) ∧ r (f u) = ψ (r (f t)) := fun u => by
    obtain ⟨t, t1, -⟩ := b (d * u * d⁻¹)
    have e : ∀ z, t.1 (θ z) = θ (u.1 z) := fun z => θ'.injective (by rw [← t1, ← hd, ← geometric_group_mul_apply, inv_mul_cancel_right, geometric_group_mul_apply, hd])
    obtain ⟨v, v1, v2⟩ := a t
    exact ⟨t, e, (show v = u from geometric_group_ext fun z => θ.injective ((v1 z).symm.trans (e z))) ▸ v2⟩
  refine ⟨θ, fun w => ?_⟩
  obtain ⟨w', hw⟩ := hs (φ (h w))
  let η : X.Ω ≃ₐ[SenTheoryCharts.Qb p] X.Ω := (((w'⁻¹.1.restrictScalars _).trans θ).trans (w.1.restrictScalars _)).trans θ.symm
  have hη : ∀ z, θ (η z) = w.1 (θ (w'⁻¹.1 z)) := fun z => θ.apply_symm_apply _
  have fx := commuting_automorphism_fixes_tower G η ⊤ isOpen_univ fun u _ => by
    obtain ⟨t, t1, t2⟩ := sj u
    obtain ⟨s, s1⟩ := jr (w⁻¹ * j t * w) (by rw [map_mul, map_mul, map_inv, ← fe]; exact Subgroup.Normal.conj_mem' inferInstance _ (f t).2 _)
    obtain ⟨v, v1, v2⟩ := a s
    obtain ⟨x, x1⟩ := jr (w' * j v * w'⁻¹) (by rw [map_mul, map_mul, map_inv, ← fe]; exact Subgroup.Normal.conj_mem inferInstance _ (f v).2 _)
    refine ⟨x, fun z => θ.injective ?_, Eq.trans ((kk x t).2 ?_) t2.symm⟩
    · rw [← t1, hη, hη, ← je x, x1, ← geometric_group_mul_apply w'⁻¹, mul_assoc, inv_mul_cancel_left, geometric_group_mul_apply, je, ← v1, ← je s, s1, ← geometric_group_mul_apply w, ← mul_assoc, mul_inv_cancel_left, geometric_group_mul_apply, je]
    · have := Subgroup.Normal.conj_mem inferInstance _ ((kk v s).1 v2) (h w')
      rw [s1] at this
      rw [x1]
      simp only [map_mul, map_inv, hw] at this ⊢
      convert this using 1
      group
  obtain ⟨n, hn⟩ := exists_geometric_element_eq_ringEquiv (M := L) η.toRingEquiv fun z m => fx z fun u _ => u.1.commutes ⟨z, m⟩
  replace hn : ∀ z, n.1 z = η z := hn
  have nk : r (f n) = 1 := G.2.2.2.ge (Subgroup.mem_sInf.2 fun V o => by
    obtain ⟨L', -, -, l⟩ := exists_curve_field_of_open_subgroup G.1 V o.2.1
    exact (l n).2 fun z m => (hn z).trans (fx z fun u hu => (l u).1 (Subgroup.mem_sInf.1 (G.2.2.2.le hu) V o) z m))
  refine ⟨j n * w', fun z => by rw [geometric_group_mul_apply, je, hn, hη, ← geometric_group_mul_apply w'⁻¹, inv_mul_cancel]; rfl, ?_⟩
  have := Subgroup.Normal.conj_mem' inferInstance _ (N.inv_mem ((rn _).1 nk)) (h w')
  rwa [map_mul, ← hw, mul_inv_rev, ← fe]
variable [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [T2Space P]
include rs
theorem additive_map_eq_of_commute_local_maps (cr : IsOpenCharacteristicSubgroup U) (rc : Continuous r) (NU : N ≤ U) (z3 : ∀ d, (∀ u ∈ U, d * u * d⁻¹ * u⁻¹ ∈ N) → d ∈ N)
    (ds : ∀ φ : MulAut P, Continuous φ → ∃ ψ : MulAut Y.Q, Continuous ψ ∧ ∀ u v : U, v.1 = φ u → ψ (r u) = r v) {α β : MulAut P} (ca : Continuous α) (cb : Continuous β) {A B : MulAut Y.Q} (cA : Continuous A.symm) (cB : Continuous B.symm)
    (dA : ∀ u v : U, v.1 = α u → A (r u) = r v) (dB : ∀ u v : U, v.1 = β u → B (r u) = r v) {R : RingAut X.Ω → Prop}
    (H : ∀ᶠ s in fixingFiniteSetFilter X.Ω, R s → ∃ (κ : MulAut P) (q : P), Continuous κ ∧ ActsByRelation h s (κ · = ·) ∧ ∀ y, (q * α⁻¹ (κ (α y)) * q⁻¹)⁻¹ * β⁻¹ (κ (β y)) ∈ N)
    (O : OpenSubgroup Y.Q) (c : O.toSubgroup → ℂ_[p]) (c2 : ∀ a b, c (a * b) = c a + c b) : ∀ᶠ s in fixingFiniteSetFilter X.Ω, R s → ∃ κ : MulAut Y.Q, ActsByRelation (r.comp f) s (κ · = ·) ∧
      ∀ y z z' : O.toSubgroup, A z = κ (A y) → B z' = κ (B y) → c z = c z' := by
  have sy : ∀ {φ : MulAut P}, Continuous φ → Continuous (φ⁻¹ : MulAut P) := fun {φ} c => c.continuous_symm_of_equiv_compact_to_t2 (f := φ.toEquiv)
  let T (s : RingAut X.Ω) (q : P) : Prop := ∃ κ : MulAut Y.Q, ActsByRelation (r.comp f) s (κ · = ·) ∧ ∀ y a, A (r a) = κ (A y) → B (r (MulAut.conjNormal q a)) = κ (B y)
  have cp := eventually_mem_open_of_iInter_closed_subset (F := fixingFiniteSetFilter X.Ω) (t := fun i : OpenSubgroup Y.Q × U => {q | (r i.2)⁻¹ * r (MulAut.conjNormal q i.2) ∈ i.1}) (W := (O.toSubgroup.comap r).map U.subtype) (P := T)
    (fun i => i.1.isClosed.preimage (f := fun q => (r i.2)⁻¹ * r (MulAut.conjNormal q i.2)) (continuous_const.mul (rc.comp (Continuous.subtype_mk (show Continuous fun q : P => q * i.2.1 * q⁻¹ by fun_prop) _))))
    (cr.1.isOpenMap_subtype_val _ (O.isOpen.preimage rc)) (fun q m => by
      have k : q ∈ N := z3 q fun u o => (rn (MulAut.conjNormal q ⟨u, o⟩ * (⟨u, o⟩ : U)⁻¹)).1 (by
        by_contra n
        obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton (x := (r ⟨u, o⟩)⁻¹ * r (MulAut.conjNormal q ⟨u, o⟩))) fun e => n (by
          rw [map_mul, map_inv, ← inv_mul_eq_one.1 (Set.mem_singleton_iff.1 e).symm, mul_inv_cancel])
        exact hV (m (V.toOpenSubgroup, ⟨u, o⟩)) rfl)
      exact ⟨⟨q, NU k⟩, show r _ ∈ O.toSubgroup from (rn ⟨q, NU k⟩).2 k ▸ one_mem _, rfl⟩)
    fun i => ((eventually_inv_mul_mem_of_actsByRelation G (i.1.comap A.symm.toMonoidHom cA)).and (eventually_inv_mul_mem_of_actsByRelation G (i.1.comap B.symm.toMonoidHom cB))).mono fun s o q ⟨κ, x, e⟩ => by
      obtain ⟨y, hy⟩ := (κ * A).surjective (A (r i.2))
      have e1 : A.symm ((A y)⁻¹ * κ (A y)) ∈ i.1 := o.1 κ x _
      have e2 : B.symm ((B y)⁻¹ * κ (B y)) ∈ i.1 := o.2 κ x _
      rw [← e y _ hy.symm, ← map_inv, ← map_mul, B.symm_apply_apply] at e2
      rw [show κ (A y) = A (r i.2) from hy, ← map_inv, ← map_mul, A.symm_apply_apply] at e1
      have := mul_mem (inv_mem e1) e2
      rwa [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this
  refine (cp.and H).mono fun s ⟨w, o⟩ i => ?_
  obtain ⟨κ, q, ck, x, e⟩ := o i
  obtain ⟨k, -, dk⟩ := ds κ ck
  have t : T s q := ⟨k, fun u => by
    obtain ⟨v, v1, v2⟩ := x (j u)
    obtain ⟨v', rfl⟩ := jr v (v2 ▸ cr.2 κ ck _ (fe u ▸ (f u).2))
    exact ⟨v', fun z => by rw [← je, v1, je], dk _ _ (by rw [fe, fe, v2])⟩, fun y a l => by
      let u : U := ⟨α⁻¹ (κ⁻¹ (α a)), cr.2 _ (sy ca) _ (cr.2 _ (sy ck) _ (cr.2 _ ca _ a.2))⟩
      have m1 := cr.2 _ ca _ u.2
      have m2 := cr.2 _ cb _ u.2
      have m3 := cr.2 _ ck _ m2
      have : y = r u := A.injective (k.injective (by rw [← l, dA u ⟨_, m1⟩ rfl, dA a ⟨_, cr.2 _ ca _ a.2⟩ rfl, dk _ ⟨_, cr.2 _ ca _ a.2⟩ (by simp [u])]))
      rw [this, dB u ⟨_, m2⟩ rfl, dk _ ⟨_, m3⟩ rfl, ← dB ⟨_, cr.2 _ (sy cb) _ m3⟩ ⟨_, m3⟩ (by simp), B.injective.eq_iff, ← inv_mul_eq_one, ← map_inv, ← map_mul, rn]
      simpa [u] using e u⟩
  obtain ⟨g, g1, rfl⟩ := w q t
  obtain ⟨k, x, e⟩ := t
  refine ⟨k, x, fun y z z' e1 e2 => ?_⟩
  obtain ⟨a, ha⟩ := rs z
  have : z' * ⟨r g, g1⟩ = ⟨r g, g1⟩ * z := Subtype.ext (by
    show z'.1 * r g = r g * z
    rw [B.injective (e2.trans (e y a (ha ▸ e1)).symm), ← ha, ← map_mul, ← map_mul]
    exact congrArg r (Subtype.ext (inv_mul_cancel_right _ _)))
  have := congrArg c this
  rw [c2, c2, add_comm] at this
  exact (add_left_cancel this).symm
end ProPGrothendieck.MotivicMarkedExtensions.T1.C
