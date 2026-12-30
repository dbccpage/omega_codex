import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.FamilySteps

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Subgroup Polynomial Filter Topology

theorem curveAction_cur (m1 : M1) (br : HyperbolicCurveGaloisComparison) (gq : GaloisGroupStatement) (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] (p2 : p ≠ 2) (e : K →ₐ[ℚ_[p]] Qb p)
    (f : K[X]) (a b : K) (f0 : f ≠ 0) (ab : a ≠ b) (ha : f.IsRoot a) (hb : f.IsRoot b) :
    Pf (GeometricProPGroup p f) ∧ IsOpen (EmbeddedFieldGaloisGroup e.toRingHom : Set (G0 p)) ∧ ∃ ι q, IsActionOnConstants e.toRingHom ι (mq p f) q ∧ IsCenterFreeProPSubgroup p q.ker := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  obtain ⟨h1, h2⟩ := m1 p K f a b p2 ⟨e.toRingHom⟩ f0 ab ha hb
  have : T2Space (GeometricProPGroup p f) := h1.toT2Space
  obtain ⟨-, -, o, ι, q, h⟩ := br p K _ _ _ _ p2 h2 e
  exact ⟨h1, o, ι, q, h, h.2.2.2.2.1 ▸ gq p K _ _ _ _ p2 ⟨e.toRingHom⟩ h2⟩

theorem ad_sub {E B : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [Group B] [TopologicalSpace B] (q : E →* B) (G : Subgroup B) (s : G →* E) (U : OpenNormalSubgroup E)
    (qc : Continuous q) (sc : Continuous s) (o : IsOpen (G : Set B)) : ∃ H : Subgroup E, IsOpen (H : Set E) ∧ ∀ y, y ∈ H ↔ ∃ g : G, q y = g ∧ y * (s g)⁻¹ ∈ U := by
  have n := U.isNormal'
  refine ⟨⟨⟨⟨{y | ∃ g : G, q y = g ∧ y * (s g)⁻¹ ∈ U.toSubgroup}, ?_⟩, 1, map_one q, by simp⟩, ?_⟩, ?_, fun _ => Iff.rfl⟩
  · rintro y z ⟨g, a, b⟩ ⟨h, c, d⟩
    refine ⟨g * h, by rw [map_mul, a, c]; rfl, ?_⟩
    convert mul_mem (n.conj_mem _ d y) b using 1
    rw [map_mul]; group
  · rintro y ⟨g, a, b⟩
    refine ⟨g⁻¹, by rw [map_inv, a]; rfl, ?_⟩
    convert n.conj_mem _ (inv_mem b) y⁻¹ using 1
    rw [map_inv]; group
  · have c : Continuous fun y : q ⁻¹' G => y.1 * (s ⟨q y, y.2⟩)⁻¹ := continuous_subtype_val.mul (sc.comp ((qc.comp continuous_subtype_val).subtype_mk _)).inv
    convert (o.preimage qc).isOpenMap_subtype_val _ (U.toOpenSubgroup.isOpen.preimage c) using 1
    ext y
    constructor
    · rintro ⟨⟨g, m⟩, rfl, b⟩
      exact ⟨⟨y, m⟩, b, rfl⟩
    · rintro ⟨y, b, rfl⟩
      exact ⟨⟨q y, y.2⟩, rfl, b⟩

theorem ad_act {p : ℕ} [Fact p.Prime] {G : Subgroup (G0 p)} {M E E₁ E₂ : Type} [Group M] [Group E] [Group E₁] [Group E₂] (r : M →* E) (Q : Subgroup M) (n : Q.Normal) (Z : Subgroup E)
    (hZ : Z.comap r ≤ Q ⊔ centralizer Q) (s s' : G →* E) (q₁ : E₁ →* G0 p) (q₂ : E₂ →* G0 p) (i₁ : Q → q₁.ker) (i₂ : Q ≃* q₂.ker) (h₁ : CarriesOuterAction r Q s q₁ i₁) (h₂ : CarriesOuterAction r Q s' q₂ i₂)
    (g g' : G) (h : s g' * (s' g)⁻¹ ∈ Z) : ∃ y y', q₂ y = g ∧ q₁ y' = g' ∧ ∀ u v : q₂.ker, v.1 = y * u * y⁻¹ → (i₁ (i₂.symm v)).1 = y' * i₁ (i₂.symm u) * y'⁻¹ := by
  obtain ⟨y₁, z₁, a₁, b₁, c₁⟩ := h₁ g'
  obtain ⟨y₂, z₂, a₂, b₂, c₂⟩ := h₂ g
  have m : y₁ * y₂⁻¹ ∈ (↑(Q ⊔ centralizer Q) : Set M) := hZ (by rwa [Subgroup.mem_comap, map_mul, map_inv, a₁, a₂])
  rw [normal_mul] at m
  obtain ⟨t, ht, c, hc, e⟩ := m
  refine ⟨i₂ ⟨t, ht⟩ * z₂, z₁, by rw [map_mul, (i₂ ⟨t, ht⟩).2, one_mul, b₂], b₁, i₂.surjective.forall.2 fun u v hv => c₁ _ _ ?_⟩
  have k := c₂ u ⟨_, n.conj_mem _ u.2 y₂⟩ rfl
  have : v = i₂ (⟨t, ht⟩ * ⟨_, n.conj_mem _ u.2 y₂⟩ * ⟨t, ht⟩⁻¹) := Subtype.ext (by
    rw [map_mul, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, k, hv]; group)
  rw [this, i₂.symm_apply_apply, i₂.symm_apply_apply, ← eq_mul_inv_iff_mul_eq.1 e]
  change t * (y₂ * u * y₂⁻¹) * t⁻¹ = _
  rw [eq_mul_inv_of_mul_eq (hc _ (n.conj_mem _ u.2 y₂))]
  group

theorem ad_of (m1 : M1) (br : HyperbolicCurveGaloisComparison) (gq : GaloisGroupStatement) (fp : EqualOuterActions) (se : PlaceSectionsExist) (ka : KummerCocyclesExist) (oc : SectionsWithEqualNorms) (nr : NearbyPointSections) (fb : CurveFamilyGroupExists) (dj : DisjointFieldsAndGroups) : IsomorphicGroupsOfEqualNorms := by
  classical
  intro p _ K _ _ _ p2 k _ _ _ _ S x hd hS hx
  have hp : p.Prime := Fact.out
  have : FiniteDimensional ℚ_[p] k := FiniteDimensional.left ℚ_[p] k K
  let e : K →ₐ[ℚ_[p]] Qb p := IsAlgClosed.lift
  let e₀ : k →ₐ[ℚ_[p]] Qb p := e.comp (IsScalarTower.toAlgHom ℚ_[p] k K)
  obtain ⟨a, ha, b, hb, ab⟩ := Finset.one_lt_card.1 hS
  have cur := fun y : K => curveAction_cur m1 br gq p K p2 e (cv S y) (algebraMap k K a) (algebraMap k K b) ((monic_X_sub_C y).mul (monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _)).ne_zero
    (mt (algebraMap k K).injective.eq_iff.1 ab) (root_mul.2 (.inr (isRoot_prod _ _ _ |>.2 ⟨a, ha, root_X_sub_C.2 rfl⟩))) (root_mul.2 (.inr (isRoot_prod _ _ _ |>.2 ⟨b, hb, root_X_sub_C.2 rfl⟩)))
  obtain ⟨_, -, ι, q, ov, gq₀⟩ := curveAction_cur m1 br gq p k p2 e₀ (pb S) a b (monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _).ne_zero ab
    (isRoot_prod _ _ _ |>.2 ⟨a, ha, root_X_sub_C.2 rfl⟩) (isRoot_prod _ _ _ |>.2 ⟨b, hb, root_X_sub_C.2 rfl⟩)
  obtain ⟨ec, fx, hn, hs⟩ := dj p K p2 k e (EmbeddedFieldGaloisGroup e.toRingHom) (EmbeddedFieldGaloisGroup e₀.toRingHom) rfl rfl
  replace hs := hs hd
  have le : EmbeddedFieldGaloisGroup e.toRingHom ≤ EmbeddedFieldGaloisGroup e₀.toRingHom := le_sup_left.trans hs.le
  have fy : ∀ y, IsFixedBySubgroup₅ (EmbeddedFieldGaloisGroup e.toRingHom) (e y) := fun y => (fx _).1.2 ⟨y, rfl⟩
  obtain ⟨_, go, ι₁, q₁, ov₁, -⟩ := cur x
  have x0 : e x ∉ e₀.toRingHom '' S := by
    rintro ⟨c, hc, h⟩
    refine hp.not_dvd_one (hx (fun _ => 1) 0 0 ?_ c hc)
    rw [map_zero, mul_zero]
    exact Finset.prod_eq_zero hc (by rw [pow_one, sub_eq_zero]; exact e.injective h.symm)
  replace se := se p k S e₀ ι q p2 hS ov
  obtain ⟨V, hV⟩ := (se (e x)).1
  obtain ⟨s, s1, s2⟩ := (se (e x)).2 V _ le x0 hV (fy x)
  obtain ⟨pj, κ, ba, hκ⟩ := ka p k S e₀ ι q p2 hS ov
  obtain ⟨U, hU⟩ := oc p _ go _ le hs _ S q κ _ s (fun a => e x - e₀ a) ov.1 ov.2.2.2.2.2 gq₀ pj ba (fun a n => ⟨(hκ a n).1, (hκ a n).2.1⟩) (fun _ _ => Iff.rfl)
    ⟨s1.1, fun g => (s1.2 g).1, fun a n => (hκ a n).2.2 _ V _ s x0 hV s1⟩ (by
      intro i y r h1 h2 h c
      obtain ⟨y, rfl⟩ := (fx y).1.1 h1
      obtain ⟨r, rfl⟩ := (fx r).2.1 h2
      have := hx (fun c => if m : c ∈ S then i ⟨c, m⟩ else 0) y r (e.injective (by
        rw [← Finset.prod_coe_sort]
        simpa [e₀] using h)) c c.2
      simpa using this)
  obtain ⟨H, ho, hH⟩ := ad_sub q _ s U ov.1 s1.1 go
  have ev := nr p k S e₀ ι q p2 hS ov _ le go (e x) V (H.comap (mq p _)) (fy x) hV (ho.preimage continuous_quotient_mk') fun a h m =>
    (hH _).2 ⟨⟨_, m⟩, rfl, by rw [← s2 a ⟨_, m⟩ h rfl, mul_inv_cancel]; exact one_mem _⟩
  obtain ⟨M, _, _, r, Q, n, hZ, fm⟩ := fb p k S e₀ ι q p2 hS ov
  obtain ⟨i₁, f₁⟩ := fm K e.toRingHom x V ι₁ q₁ rfl x0 hV ov₁
  filter_upwards [ec.continuousAt.eventually (ev.and ((S.finite_toSet.image e₀.toRingHom).isClosed.isOpen_compl.mem_nhds x0))] with x' ⟨h1, x1⟩ h
  obtain ⟨V', hV', h2⟩ := h1 (fy x')
  obtain ⟨s', s3, -⟩ := (se (e x')).2 V' _ le x1 hV' (fy x')
  obtain ⟨β, hβ⟩ := hU s' (fun a => e x' - e₀ a) ⟨s3.1, fun g => (s3.2 g).1, fun a n => (hκ a n).2.2 _ V' _ s' x1 hV' s3⟩ (fun g => by
    obtain ⟨h3, a, h4, h5⟩ := s3.2 g
    obtain ⟨g', h6, h7⟩ := (hH _).1 (h2 a h4 (by rw [h5, h3]; exact g.2))
    rw [h5] at h6 h7
    rwa [Subtype.ext (h6.symm.trans h3)] at h7) fun c => by
      have := congrArg (fun z => e (algebraMap k K z)) (h c c.2)
      simp only [← hn, map_sub] at this
      exact this
  obtain ⟨_, -, ι₂, q₂, ov₂, gq₂⟩ := cur x'
  obtain ⟨i₂, f₂⟩ := fm K e.toRingHom x' V' ι₂ q₂ rfl x1 hV' ov₂
  obtain ⟨z, -⟩ := fp p _ _ _ q₂ q₁ β (i₂.symm.trans i₁) ov₂.1 ov₁.1 ov₂.2.2.2.2.2 ov₁.2.2.2.2.2 gq₂.2 fun g =>
    ad_act r Q n _ hZ s s' q₁ q₂ i₁ i₂.toMulEquiv (f₁ _ s ov₁.2.2.2.2.2.symm s1) (f₂ _ s' ov₂.2.2.2.2.2.symm s3) g (β g) (hβ g)
  exact ⟨z.symm⟩
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
