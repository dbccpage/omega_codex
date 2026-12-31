import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Levels

noncomputable section
namespace ProPGrothendieck.TowerLevels₃
open IntermediateField
variable {k κ Ω : Type} [Field k] [CharZero k] [Field κ] [Algebra k κ] [IsAlgClosed κ] [Algebra.IsAlgebraic k κ] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] [Algebra κ Ω] [IsScalarTower k κ Ω]
  {M : IntermediateField k Ω}
theorem exists_finite_constants_fixed_by_subgroup [Algebra.IsAlgebraic M Ω] (b : algebraicClosure k M = ⊥) (H : Subgroup (Ω ≃ₐ[M] Ω)) (o : IsOpen (H : Set (Ω ≃ₐ[M] Ω))) :
    ∃ k₁ : IntermediateField k κ, FiniteDimensional k k₁ ∧ ∀ y, y ∈ k₁ ↔ ∀ s ∈ H, s (algebraMap κ Ω y) = algebraMap κ Ω y := by
  have : IsAlgClosure k κ := ⟨inferInstance, inferInstance⟩
  have : IsGalois k κ := {}
  have := isGalois_of_isAlgClosed_of_charZero M
  let r : (Ω ≃ₐ[M] Ω) →* (κ ≃ₐ[k] κ) := (AlgEquiv.restrictNormalHom κ).comp (.mk' (fun s => s.restrictScalars k) fun _ _ => rfl)
  have e : ∀ s y, algebraMap κ Ω (r s y) = s (algebraMap κ Ω y) := fun s y => AlgEquiv.restrictNormal_commutes (s.restrictScalars k) κ y
  have e' : ∀ s y, r s y = y ↔ s (algebraMap κ Ω y) = algebraMap κ Ω y := fun s y => by rw [← e, (algebraMap κ Ω).injective.eq_iff]
  have c : Continuous r := by
    classical
    refine continuous_of_continuousAt_one r ?_
    rw [ContinuousAt, map_one]
    intro U u
    obtain ⟨S, hS⟩ := (mem_nhds_one_galois_iff_exists_finset _).1 u
    exact (mem_nhds_one_galois_iff_exists_finset _).2 ⟨S.image (algebraMap κ Ω), fun s m => hS _ fun x v => (e' s x).2 (m _ (Finset.mem_image_of_mem _ v))⟩
  have f : ∀ U : Subgroup (Ω ≃ₐ[M] Ω), IsClosed (U : Set (Ω ≃ₐ[M] Ω)) → (fixedField (U.map r)).fixingSubgroup = U.map r := fun U u =>
    InfiniteGalois.fixingSubgroup_fixedField ⟨U.map r, c.isClosedMap _ u⟩
  have g : ∀ (U : Subgroup (Ω ≃ₐ[M] Ω)) y, y ∈ fixedField (U.map r) ↔ ∀ s ∈ U, s (algebraMap κ Ω y) = algebraMap κ Ω y := fun U y => by
    rw [mem_fixedField_iff]
    exact ⟨fun a s m => (e' s y).1 (a _ ⟨s, m, rfl⟩), fun a _ ⟨s, m, z⟩ => z ▸ (e' s y).2 (a s m)⟩
  have t : Function.Surjective r := by
    have z : fixedField (Subgroup.map r ⊤) = ⊥ := bot_unique fun y m => by
      obtain ⟨x, w⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := M) _).2 fun s => (g ⊤ y).1 m s trivial
      have a : IsAlgebraic k (x : Ω) := (show (x : Ω) = _ from w) ▸ (Algebra.IsAlgebraic.isAlgebraic (R := k) y).algebraMap
      obtain ⟨v, rfl⟩ := b.le (mem_algebraicClosure_iff.2 (isAlgebraic_iff.2 a))
      exact ⟨v, (algebraMap κ Ω).injective ((IsScalarTower.algebraMap_apply k κ Ω v).symm.trans w)⟩
    have := f ⊤ isClosed_univ
    rw [z, fixingSubgroup_bot] at this
    exact fun s => let ⟨x, _, w⟩ := this.le (Subgroup.mem_top s); ⟨x, w⟩
  refine ⟨_, (InfiniteGalois.isOpen_iff_finite _).1 ?_, g H⟩
  rw [f H (H.isClosed_of_isOpen o)]
  exact (MonoidHom.isOpenQuotientMap_of_isQuotientMap (c.isClosedMap.isQuotientMap c t)).isOpenMap _ o
theorem exists_curve_fixed_by_open_subgroup {C} (v : Cv M C) (H : Subgroup (Ω ≃ₐ[M] Ω)) (o : IsOpen (H : Set (Ω ≃ₐ[M] Ω))) :
    ∃ k₁ : IntermediateField k κ, FiniteDimensional k k₁ ∧ ∃ (M₁ : IntermediateField k₁ Ω) (i : M →+* M₁), (∀ x, (i x).1 = x) ∧ Cv M₁ ∅ ∧ ∀ s, s ∈ H ↔ ∀ x ∈ M₁, s x = x := by
  obtain ⟨fg, d, b, al, -⟩ := v
  obtain ⟨k₁, fd, m⟩ := exists_finite_constants_fixed_by_subgroup (κ := κ) b H o
  have := isGalois_of_isAlgClosed_of_charZero M
  have ff : (fixedField H).fixingSubgroup = H := InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen o⟩
  have f1 : FiniteDimensional M (fixedField H) := (InfiniteGalois.isOpen_iff_finite _).1 (by rw [ff]; exact o)
  let M₁ : IntermediateField k₁ Ω := (fixedField H).toSubfield.toIntermediateField fun y => (mem_fixedField_iff _ _).2 ((m y).1 y.2)
  have a0 : Algebra.IsAlgebraic (fixedField H) Ω := Algebra.IsAlgebraic.tower_top (K := M) _
  have a1 : Algebra.IsAlgebraic M₁ Ω := a0
  refine ⟨k₁, fd, M₁, algebraMap M (fixedField H), fun _ => rfl, ⟨?_, ?_, bot_unique fun x u => ?_, a1, Set.finite_empty⟩, fun s => ?_⟩
  · have : Algebra.EssFiniteType k M := essFiniteType_iff.2 fg
    have : Algebra.EssFiniteType k (fixedField H) := .comp k M _
    have : Algebra.EssFiniteType k M₁ := this
    exact essFiniteType_iff.1 (.of_comp k k₁ M₁)
  · rw [← d, klT, klT, ← trdeg_add_eq k k₁, trdeg_eq_zero (R := k), zero_add]
  · have a : IsAlgebraic κ (x : Ω) := (isAlgebraic_iff.1 (mem_algebraicClosure_iff.1 u)).tower_top κ
    obtain ⟨y, w⟩ := (eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure κ Ω)).le (mem_algebraicClosure_iff.2 a)
    replace w : algebraMap κ Ω y = x := w
    exact ⟨⟨y, (m y).2 (w ▸ (mem_fixedField_iff _ _).1 x.2)⟩, Subtype.ext w⟩
  · rw [← ff]
    exact mem_fixingSubgroup_iff _ _
section
variable {G Q : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
theorem exists_open_subgroup_acting_as_conj_mod (Γ : Subgroup G) [Γ.Normal] [CompactSpace Γ] (h : Γ →* Q) (c : Continuous h) (O N : Subgroup Q) [N.Normal] (n : IsOpen (N : Set Q)) :
    ∃ H : Subgroup G, IsOpen (H : Set G) ∧ ∀ s, s ∈ H ↔ ∃ o ∈ O, ∀ u : Γ, ((o * h u * o⁻¹ : Q) : Q ⧸ N) = h (MulAut.conjNormal s u) := by
  refine ⟨⟨⟨⟨{s | ∃ o ∈ O, ∀ u : Γ, ((o * h u * o⁻¹ : Q) : Q ⧸ N) = h (MulAut.conjNormal s u)}, ?_⟩, 1, O.one_mem, by simp⟩, ?_⟩, Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_, fun _ => .rfl⟩
  · rintro s t ⟨o, m, e⟩ ⟨o', m', e'⟩
    refine ⟨o * o', O.mul_mem m m', fun u => ?_⟩
    rw [map_mul, MulAut.mul_apply, ← e]
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, ← e']
    group
  · rintro s ⟨o, m, e⟩
    refine ⟨o⁻¹, O.inv_mem m, fun u => ?_⟩
    have := e (MulAut.conjNormal s⁻¹ u)
    rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply] at this
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, ← this]
    group
  · have a : Continuous fun z : G × Γ => (h z.2)⁻¹ * h (MulAut.conjNormal z.1 z.2) :=
      (c.comp continuous_snd).inv.mul (c.comp (Continuous.subtype_mk (by fun_prop : Continuous fun z : G × Γ => z.1 * z.2 * z.1⁻¹) _))
    refine (isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : G)) (P := fun s (u : Γ) => (h u)⁻¹ * h (MulAut.conjNormal s u) ∈ N)
      fun u _ => (n.preimage a).mem_nhds (by simp)).mono fun s w => ⟨1, O.one_mem, fun u => ?_⟩
    rw [one_mul, inv_one, mul_one]
    exact QuotientGroup.eq.2 (w u trivial)
omit [IsTopologicalGroup Q] in
theorem mem_primeSetResidualKernel_of_map_mem [CompactSpace G] [T2Space Q] (f : G →* Q) (c : Continuous f) (s : Function.Surjective f) {P J J'} (a : f.ker ≤ primeSetResidualKernel P J) (j : J' ⊆ f '' J) {t} (m : f t ∈ primeSetResidualKernel P J') : t ∈ primeSetResidualKernel P J :=
  Subgroup.mem_sInf.2 fun U u => by
    have l : f.ker ≤ U := a.trans (sInf_le u)
    rw [← Subgroup.comap_map_eq_self l]
    exact Subgroup.mem_sInf.1 m (U.map f) ⟨u.1.map f s, (MonoidHom.isOpenQuotientMap_of_isQuotientMap (c.isClosedMap.isQuotientMap c s)).isOpenMap _ u.2.1,
      fun q x y => u.2.2.1 q x (y.trans (U.index_map_dvd s)), j.trans (Set.image_mono u.2.2.2)⟩
omit [TopologicalSpace Q] [IsTopologicalGroup Q] in
theorem mem_of_conj_eq_mod_normal {O N : Subgroup Q} [N.Normal] (z : ∀ d, (∀ x, d * x * d⁻¹ * x⁻¹ ∈ N) → d ∈ O) {o q : Q} (m : o ∈ O) (e : ∀ x, ((o * x * o⁻¹ : Q) : Q ⧸ N) = (q * x * q⁻¹ : Q)) : q ∈ O := by
  refine (O.mul_mem_cancel_left (O.inv_mem m)).1 (z _ fun x => (QuotientGroup.eq_one_iff _).1 ?_)
  have := e x
  simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at this ⊢
  calc _ = (o : Q ⧸ N)⁻¹ * (q * x * (q : Q ⧸ N)⁻¹) * o * (x : Q ⧸ N)⁻¹ := by group
    _ = 1 := by rw [← this]; group
end
theorem exists_placesOverZeroOneInfinity_conj_mod {p : ℕ} [Fact p.Prime] {P : Set ℕ} {k κ Q : Type} [Field k] [CharZero k] [Field κ] [Algebra k κ] [IsAlgClosed κ] [Algebra.IsAlgebraic k κ]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q] {𝓘} (l : ProPLevel p (⋃₀ 𝓘)) (N : OpenNormalSubgroup Q) (R : (κ → κ) → (Q → Q) → Prop) (hp : p ∈ P)
    (z : ∀ d, (∀ x, d * x * d⁻¹ * x⁻¹ ∈ N) → d ∈ l.O) (w : SurfaceActionLimitTower.IsHyperbolicCurveOuterAction p P 𝓘 fun σ : κ ≃ₐ[k] κ => R σ) :
    ∃ k₁ : IntermediateField k κ, FiniteDimensional k k₁ ∧ SurfaceActionLimitTower.IsCompleteCurveOuterAction p fun (σ : κ ≃ₐ[k₁] κ) c' => ∃ c, R σ c ∧ l.In c c' ∧ ∃ o ∈ l.O, ∀ x, o * x * o⁻¹ * (c x)⁻¹ ∈ N := by
  obtain ⟨Ω, _, _, _, M, C, θ, h, ⟨v, c, su, ke, -, rfl⟩, w⟩ := w
  let _ := θ.toRingHom.toAlgebra
  have : IsScalarTower k κ Ω := .of_algebraMap_eq fun x => (θ.commutes x).symm
  have := v.2.2.2.1
  have := Ge_normal₃ M
  have := compactSpace_Ge M
  obtain ⟨H, o, m⟩ := exists_open_subgroup_acting_as_conj_mod (Ge M) h c l.O.toSubgroup N.toSubgroup N.isOpen
  obtain ⟨k₁, fd, M₁, i, e, v₁, f⟩ := exists_curve_fixed_by_open_subgroup (κ := κ) v H o
  have := v₁.2.2.2.1
  have := compactSpace_Ge M₁
  obtain ⟨ρ, r1, r2, r0, r3, r4⟩ := klR (C := ∅) (M := M₁) (fun x => ⟨(·.restrictScalars k), (·.tower_top k₁)⟩) i e
  replace r3 : ρ ⁻¹' klJ M ∅ = klJ M₁ ∅ := r3
  have g : ∀ s : Ge M, s ∈ ρ.range ↔ h s ∈ l.O.toSubgroup := fun s => by
    have cn : ∀ u, h (MulAut.conjNormal s.1 u) = h s * h u * (h s)⁻¹ := fun u => by rw [← map_inv, ← map_mul, ← map_mul]; rfl
    refine ⟨?_, fun a => r4 s ((f _).1 ((m _).2 ⟨_, a, fun u => by rw [cn]⟩))⟩
    rintro ⟨t, rfl⟩
    obtain ⟨q, a, b⟩ := (m _).1 ((f (ρ t).1).2 fun x u => (r0 t x).trans (t.1.commutes ⟨x, u⟩))
    exact mem_of_conj_eq_mod_normal (N := N.toSubgroup) z a (su.forall.2 fun u => by rw [b, cn])
  let φ : Ge M₁ →* l.O.toSubgroup := (h.comp ρ).codRestrict _ fun t => (g _).1 ⟨t, rfl⟩
  have c1 : Continuous φ := (c.comp r1).subtype_mk _
  have s1 : Function.Surjective φ := fun ⟨x, a⟩ => by
    obtain ⟨s, rfl⟩ := su x
    obtain ⟨t, rfl⟩ := (g s).2 a
    exact ⟨t, rfl⟩
  rw [klE] at ke
  refine ⟨k₁, fd, Ω, _, _, ‹_›, M₁, IsScalarTower.toAlgHom k₁ κ Ω, l.q.comp φ, v₁, l.con.comp c1, l.sur.comp s1, ?_, ?_⟩
  · rw [klP, ← MonoidHom.comap_ker, l.ker]
    refine le_antisymm (fun t => mem_primeSetResidualKernel_of_map_mem φ c1 s1 (fun t a => ?_) ?_) fun t => klA φ c1 fun t a => ?_
    · exact klB ρ r1 r2 ((Set.ext g : _ = h ⁻¹' l.O.toSubgroup) ▸ l.O.isOpen.preimage c) (fun s b => (g s).2 ((show h s = 1 from ke.ge b) ▸ one_mem _))
        (fun _ u g => klS g.1 rfl u) (fun s ⟨V, a, _, b⟩ => r3.le ⟨V, a, id, b⟩) (Set.singleton_subset_iff.2 hp) (ke.le (congrArg Subtype.val a :))
    · rintro ⟨_, a⟩ ⟨_, ⟨V, b, rfl⟩, s, d, rfl⟩
      obtain ⟨t, rfl⟩ := (g s).2 a
      exact ⟨t, r3.le ⟨V, b, id, d⟩, rfl⟩
    · obtain ⟨V, b, -, d⟩ := r3.ge a
      exact ⟨_, ⟨V, b, rfl⟩, ρ t, d, rfl⟩
  rintro s σ c' a ⟨c₀, b, d, o₀, m₀, e₀⟩
  let s₀ : Ω ≃ₐ[M] Ω := .ofRingEquiv (f := s.toRingEquiv) fun x => show s x.1 = x.1 from e x ▸ s.commutes (i x)
  obtain ⟨q, hq⟩ := w s₀ (σ.restrictScalars k) c₀ a b
  obtain ⟨o₁, m₁, e₁⟩ := (m s₀).1 ((f s₀).2 fun x u => s.commutes ⟨x, u⟩)
  have mq : q ∈ l.O.toSubgroup := (l.O.toSubgroup.mul_mem_cancel_right m₀).1 (mem_of_conj_eq_mod_normal (N := N.toSubgroup) z m₁ (su.forall.2 fun u => by
    have y := (QuotientGroup.eq_one_iff (N := N.toSubgroup) _).2 (e₀ (h u))
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_inv_eq_one] at y
    rw [e₁, hq u _ rfl]
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, ← y]
    group))
  refine ⟨l.q ⟨q, mq⟩, fun u t y => ?_⟩
  have x := hq (ρ u) (ρ t) (AlgEquiv.ext fun x => by rw [r0, y, AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.mul_apply, r0]; rfl)
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, ← d (φ u) (⟨q, mq⟩⁻¹ * φ t * ⟨q, mq⟩) (show q⁻¹ * h (ρ t) * q = c₀ (h (ρ u)) by rw [x]; group), map_mul, map_mul, map_inv]
  group
theorem curveTower_L2 : L2 := by
  intro p _ κ Q _ _ _ _ _ _ _ _ _ _ _ P K _ _ _ k 𝓘 l N R hp _ fd z _ _ w
  obtain ⟨k₁, f, c⟩ := exists_placesOverZeroOneInfinity_conj_mod l N R hp z w
  have g : Module.Finite K k₁ := .trans k k₁
  exact ⟨k₁.restrictScalars K, g, c⟩
end ProPGrothendieck.TowerLevels₃
