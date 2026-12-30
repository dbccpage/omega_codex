import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.NormalizedGraphs.BaseChange.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.AffineCurves.Automorphisms.CountingHomomorphisms

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField ProPGrothendieck.SenTheoryCharts
section
variable {K Ω P Q : Type} [Field K] [Field Ω] [Algebra K Ω] {L L' : IntermediateField K Ω}
def UdG (E : P → Q → Prop) (h : ProPGrothendieck.Ge L → P) (h' : ProPGrothendieck.Ge L' → Q) (θ : Ω → Ω) : Prop :=
  (∀ z ∈ L', θ z ∈ L) ∧ ∀ (u : ProPGrothendieck.Ge L) (v : ProPGrothendieck.Ge L'), (∀ x, u.1 (θ x) = θ (v.1 x)) → E (h u) (h' v)
def UdU (E : P → Q → Prop) (h : ProPGrothendieck.Ge L → P) (h' : ProPGrothendieck.Ge L' → Q) : Prop :=
  ∃ θ : Ω ≃ₐ[K] Ω, UdG E h h' θ ∧ ∀ η : Ω ≃ₐ[K] Ω, UdG E h h' η → ∀ z ∈ L', η z = θ z
theorem exists_intertwining_of_maps_subfield [IsAlgClosed K] (s : Ω ≃+* Ω) (h : ∀ z ∈ L', s z ∈ L) (u : ProPGrothendieck.Ge L) : ∃ v : ProPGrothendieck.Ge L', ∀ z, u.1 (s z) = s (v.1 z) :=
  ⟨⟨.ofRingEquiv (f := (s.trans u.1.toRingEquiv).trans s.symm) fun y => s.symm_apply_eq.2 (u.1.commutes ⟨_, h _ y.2⟩), AbsoluteGenusZero.algEquiv_mem_geometricGroup_of_isAlgClosed L' _⟩, fun _ => (s.apply_symm_apply _).symm⟩
variable {p : ℕ} [Fact p.Prime] [IsAlgClosed Ω] [Group P] [TopologicalSpace P] [T2Space P] [Group Q] [TopologicalSpace Q] {h : ProPGrothendieck.Ge L →* P} {h' : ProPGrothendieck.Ge L' →* Q}
theorem complete_curve_map_acts_on_groups [CharZero K] (G : GaloisHomCondition p ∅ h) (G' : GaloisHomCondition p ∅ h') (θ : Ω ≃ₐ[K] Ω) (m : ∀ z ∈ L', θ z ∈ L) : ∃ ψ : P →* Q, Continuous ψ ∧
    (∀ (u : ProPGrothendieck.Ge L) (v : ProPGrothendieck.Ge L'), (∀ x, u.1 (θ x) = θ (v.1 x)) → ψ (h u) = h' v) ∧ ∀ u : ProPGrothendieck.Ge L, ∃ v : ProPGrothendieck.Ge L', ∀ x, u.1 (θ x) = θ (v.1 x) := by
  have := G.1.2.2.2.1
  have := G'.1.2.2.2.1
  have := compactSpace_Ge L
  obtain ⟨r0, hc, hr⟩ := AbsoluteGenusZero.exists_continuous_restriction_hom (M := L') (M' := L) (((θ : Ω →+* Ω).comp (algebraMap L' Ω)).codRestrict L fun z => m z.1 z.2) (θ : Ω →+* Ω) fun _ => rfl
  let r : ProPGrothendieck.Ge L →* ProPGrothendieck.Ge L' := (r0.comp (ProPGrothendieck.Ge L).subtype).codRestrict _ fun u => (mem_Ge_iff_fixes_algebraic _ _).2 fun x a => θ.injective
    ((hr u.1 x).trans ((mem_Ge_iff_fixes_algebraic _ _).1 u.2 _ (a.algHom θ.toAlgHom)))
  have h1 : Continuous r := (hc.comp continuous_subtype_val).subtype_mk _
  have h3 : ∀ u z, θ ((r u).1 z) = u.1 (θ z) := fun u z => hr u.1 z
  have le : h.ker ≤ (h'.comp r).ker := fun u hu => by
    refine G'.2.2.2.ge (Subgroup.mem_sInf.2 fun U ⟨a, b, ⟨e, c⟩, d⟩ => ?_)
    refine Subgroup.mem_sInf.1 (G.2.2.2.le hu) (U.comap r) ⟨a.comap r, b.preimage h1, exists_eq_pow_of_dvd_prime_pow (e := e) Fact.out ?_, fun V v _ s hs => ?_⟩
    · rw [Subgroup.index_comap, ← c]
      exact Subgroup.relIndex_dvd_index_of_normal U _
    refine d (V.comap (θ : Ω →+* Ω)) ⟨fun o => v.1 (eq_top_iff.2 fun z _ => ?_), fun x a => v.2 _ (a.algHom θ.toAlgHom)⟩ (Set.notMem_empty _) _ fun z hz => ?_
    · obtain ⟨y, rfl⟩ := θ.surjective z
      exact (o ▸ ValuationSubring.mem_top y : y ∈ V.comap (θ : Ω →+* Ω))
    · have := hs (θ z) hz
      rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at this ⊢
      rwa [← h3, ← map_sub, map_eq_zero, ← map_inv₀] at this
  have e := h.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv G.2.2.1) ⟨_, le⟩
  refine ⟨_, (G.2.1.isClosedMap.isQuotientMap G.2.1 G.2.2.1).continuous_iff.2 ((G'.2.1.comp h1).congr fun u => (e u).symm), fun u v a => (e u).trans (congrArg h' ?_),
    fun u => ⟨r u, fun x => (h3 u x).symm⟩⟩
  exact Subtype.ext (AlgEquiv.ext fun x => θ.injective ((h3 u x).trans (a x)))
theorem exists_continuous_mulAut_of_galois [CharZero K] (G : GaloisHomCondition p ∅ h) (a : Ω ≃ₐ[L] Ω) : ∃ κ : MulAut P, Continuous κ ∧ ∀ u v : ProPGrothendieck.Ge L, v.1 = a * u.1 * a⁻¹ → h v = κ (h u) := by
  have H : ∀ a : Ω ≃ₐ[L] Ω, ∃ κ : P →* P, Continuous κ ∧ ∀ u v : ProPGrothendieck.Ge L, v.1 = a * u.1 * a⁻¹ → h v = κ (h u) := fun a => by
    obtain ⟨ψ, c, e, -⟩ := complete_curve_map_acts_on_groups G G (a⁻¹.restrictScalars K) fun z m => (a⁻¹.commutes ⟨z, m⟩).symm ▸ m
    exact ⟨ψ, c, fun u v o => (e u v fun x => by rw [o]; exact (a.symm_apply_apply _).symm).symm⟩
  choose κ c e using H
  have i : ∀ a b, b = a⁻¹ → (κ b).comp (κ a) = .id P := fun a b o => MonoidHom.ext (G.2.2.1.forall.2 fun u =>
    (congrArg (κ b) (e a u ⟨_, (Ge_normal₃ L).conj_mem _ u.2 a⟩ rfl).symm).trans (e b _ u (by rw [o]; group)).symm)
  exact ⟨(κ a).toMulEquiv (κ a⁻¹) (i _ _ rfl) (i _ _ (inv_inv a).symm), c a, e a⟩
end
variable {p : ℕ} [Fact p.Prime] {K Ω P Q : Type} [Field K] [IsAlgClosed K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {M M' : IntermediateField K Ω}
  {X : ClosedCurveField p} {ι : K →+* Qb p} {J : Ω →+* X.Ω} (hJ : ∀ c, J (algebraMap K Ω c) = algebraMap _ _ (ι c)) (d : Algebra.trdeg K Ω = 1) {x : Ω} (hx : Transcendental (Qb p) (J x))
include hJ d hx
theorem exists_surjective_restriction_gk [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q] (hp : p ≠ 2) {h : ProPGrothendieck.Ge M →* Q} (G : GaloisHomCondition p ∅ h) :
    ∃ r : ProPGrothendieck.Ge (adjoin (Qb p) (J '' M)) →* ProPGrothendieck.Ge M, GaloisHomCondition p ∅ (h.comp r) ∧ Function.Surjective r ∧ ∀ u z, J ((r u).1 z) = u.1 (J z) := by
  obtain ⟨C, r, ⟨⟨a, b, c, e, -⟩, -⟩, rs, hr, -⟩ := exists_baseChange_curve_surjective_hom hJ d hx groupInvariantUnderConstantChange_holds hp G
  obtain ⟨l, a1, a2⟩ := groupInvariantUnderConstantChange_holds p K Ω Q M ∅ h hp ⟨ι⟩ G (Qb p) X.Ω ι J _ ∅ ⟨.id _⟩ hJ rfl ⟨a, b, c, e, Set.finite_empty⟩ fun V _ => by simp
  refine ⟨r, ?_, rs, hr⟩
  rwa [show h.comp r = l from MonoidHom.ext fun u => (a2 u).elim fun v o =>
    (congrArg h (Subtype.ext (AlgEquiv.ext fun z => J.injective ((hr u z).trans (o.1 z))))).trans o.2]
theorem map_descends_along_constants [Algebra.IsAlgebraic M Ω] (xm : x ∈ M') {E : P → Q → Prop} {h : ProPGrothendieck.Ge M → P} {h' : ProPGrothendieck.Ge M' → Q} {r : ProPGrothendieck.Ge (adjoin (Qb p) (J '' M)) → ProPGrothendieck.Ge M}
    {r' : ProPGrothendieck.Ge (adjoin (Qb p) (J '' M')) → ProPGrothendieck.Ge M'} (rs : Function.Surjective r) (hr : ∀ u z, J ((r u).1 z) = u.1 (J z)) (hr' : ∀ u z, J ((r' u).1 z) = u.1 (J z))
    (H : UdU E (h ∘ r) (h' ∘ r')) : UdU E h h' := by
  have : CharZero K := ι.charZero
  have := isGalois_of_isAlgClosed_of_charZero M
  obtain ⟨θ', g, un⟩ := H
  have tx : Transcendental K x := fun o => hx (o.ringHom_of_comp_eq ι J ι.injective (RingHom.ext fun c => (hJ c).symm))
  have ax := AbsoluteGenusZero.isAlgebraic_adjoin_of_trdeg_eq_one d _ tx
  obtain ⟨y, hy⟩ := mem_range_of_fixed_by_automorphisms hJ d X.dim hx (y := θ' (J x)) fun σ τ a b => by
    have a' : ∀ c, τ.symm (algebraMap _ _ c) = algebraMap _ _ (σ.symm c) := fun c => τ.symm_apply_eq.2 (by rw [a, σ.apply_symm_apply])
    have b' : ∀ z, τ.symm (J z) = J z := fun z => τ.symm_apply_eq.2 (b z).symm
    let θ : X.Ω ≃ₐ[Qb p] X.Ω := .ofRingEquiv (f := (τ.symm.trans θ'.toRingEquiv).trans τ) fun c => by
      change τ (θ' (τ.symm _)) = _
      rw [a', θ'.commutes, a, σ.apply_symm_apply]
    have e : ∀ z, θ (τ z) = τ (θ' z) := fun z => congrArg (fun y => τ (θ' y)) (τ.symm_apply_apply z)
    have s : ∀ S : Set Ω, ∀ z ∈ adjoin (Qb p) (J '' S), τ z ∈ adjoin (Qb p) (J '' S) := fun S => map_mem_adjoin_of_fix_generators (S := J '' S) (f := τ) (fun c => ⟨_, a c⟩) fun _ ⟨z, _, e⟩ => e ▸ b z
    rw [← e, b]
    refine un θ ⟨fun z m => s _ _ (g.1 _ (map_mem_adjoin_of_fix_generators (S := J '' M') (f := τ.symm) (fun c => ⟨_, a' c⟩) (fun _ ⟨z, _, e⟩ => e ▸ b' z) z m)), fun u v o => ?_⟩ _ (subset_adjoin _ _ ⟨x, xm, rfl⟩)
    obtain ⟨u1, e1⟩ := exists_conj_of_mapsTo_intermediateField τ (s _) u
    obtain ⟨v1, e2⟩ := exists_conj_of_mapsTo_intermediateField τ (s _) v
    have q1 : r' v1 = r' v := Subtype.ext (AlgEquiv.ext fun z => J.injective (by rw [hr' v, ← b z, e2, ← hr', b]))
    have q2 : r u1 = r u := Subtype.ext (AlgEquiv.ext fun z => J.injective (by rw [hr u, ← b z, e1, ← hr, b]))
    have := g.2 u1 v1 fun z => τ.injective (by rw [← e1, ← e, o, e2, e])
    rwa [Function.comp, Function.comp, q1, q2] at this
  have ty : Transcendental K y := fun o => hx ((isAlgebraic_algHom_iff θ'.toAlgHom θ'.injective).1
    (show IsAlgebraic _ (θ' _) from hy ▸ o.ringHom_of_comp_eq ι J ι.injective (RingHom.ext fun c => (hJ c).symm)))
  obtain ⟨s, s1, s2⟩ := exists_ringEquiv_extending_apply_eq d (.refl K) tx ty
  obtain ⟨w, hw⟩ := exists_algEquiv_of_embeddings_agree ax (J.comp s) ((θ' : X.Ω →+* X.Ω).comp J) (fun c => by
    change θ' (J _) = J (s _)
    rw [s1, hJ, θ'.commutes, ← hJ]; rfl) (hy.symm.trans (congrArg J s2.symm))
  obtain ⟨θ, hθ⟩ : ∃ θ : Ω ≃ₐ[K] Ω, ∀ z, J (θ z) = θ' (J z) := ⟨.ofRingEquiv (f := w.toRingEquiv.trans s) fun c => (congrArg s (w.commutes (algebraMap K _ c))).trans (s1 c), hw⟩
  refine ⟨θ, ⟨fun z m => ?_, rs.forall.2 fun u v o => ?_⟩, fun η n z m => J.injective ?_⟩
  · obtain ⟨t, ht⟩ := mem_bot.1 ((InfiniteGalois.mem_bot_iff_fixed (k := M) (θ z)).2 fun a => by
      obtain ⟨u, e⟩ := rs ⟨a, AbsoluteGenusZero.algEquiv_mem_geometricGroup_of_isAlgClosed M a⟩
      refine J.injective ((congrArg (fun b : ProPGrothendieck.Ge M => J (b.1 (θ z))) e.symm).trans ?_)
      rw [hr, hθ]
      exact u.1.commutes ⟨_, g.1 _ (subset_adjoin _ _ ⟨z, m, rfl⟩)⟩)
    exact ht ▸ t.2
  · obtain ⟨v0, e⟩ := exists_intertwining_of_maps_subfield θ'.toRingEquiv g.1 u
    replace e : ∀ z, u.1 (θ' z) = θ' (v0.1 z) := e
    obtain rfl : r' v0 = v := Subtype.ext (AlgEquiv.ext fun z => J.injective (θ'.injective (by rw [hr', ← e, ← hθ, ← hr, o, hθ])))
    exact g.2 u v0 e
  obtain ⟨t, t1, t2⟩ := exists_ringEquiv_extending_apply_eq X.dim (.refl _) hx (transcendental_map_baseChange hJ d hx (y := η x) fun o => tx ((isAlgebraic_algHom_iff η.toAlgHom η.injective).1 o))
  obtain ⟨a, ha⟩ := exists_algEquiv_of_embeddings_agree ax ((t : X.Ω →+* X.Ω).comp J) (J.comp η) (fun c => by
    change J (η _) = t (J _)
    rw [η.commutes, hJ, t1]; rfl) t2.symm
  have : Algebra.IsAlgebraic (adjoin (Qb p) (J '' K⟮x⟯)) X.Ω := ⟨fun z => ((AbsoluteGenusZero.isAlgebraic_adjoin_of_trdeg_eq_one X.dim _ hx).isAlgebraic z).tower_top_of_subalgebra_le (A := (Qb p)⟮J x⟯.toSubalgebra)
    (B := (adjoin (Qb p) (J '' K⟮x⟯)).toSubalgebra) (adjoin_simple_le_iff.2 (subset_adjoin _ (J '' K⟮x⟯) ⟨x, mem_adjoin_simple_self _ _, rfl⟩))⟩
  obtain ⟨b, hb⟩ := AbsoluteGenusZero.exists_algEquiv_extending ι J hJ K⟮x⟯ _ rfl x ax hx a
  obtain ⟨η', hη⟩ : ∃ η' : X.Ω ≃ₐ[Qb p] X.Ω, ∀ z, J (η z) = η' (J z) := ⟨.ofRingEquiv (f := b.toRingEquiv.trans t) fun c => (congrArg t (b.commutes (algebraMap (Qb p) _ c))).trans (t1 c),
    fun z => (ha z).symm.trans (congrArg t (hb z))⟩
  rw [hη, hθ]
  refine un η' ⟨fun y o => (adjoin_le_iff.2 ?_ : _ ≤ (adjoin (Qb p) (J '' M)).comap η'.toAlgHom) o, fun u v o => n.2 _ _ fun y => J.injective (by rw [hr, hη, hη, hr', o])⟩ _
    (subset_adjoin _ _ ⟨z, m, rfl⟩)
  rintro _ ⟨y, o, rfl⟩
  exact subset_adjoin (Qb p) (J '' M) ⟨_, n.1 y o, hη y⟩
end ProPGrothendieck.HyperbolicCurves
