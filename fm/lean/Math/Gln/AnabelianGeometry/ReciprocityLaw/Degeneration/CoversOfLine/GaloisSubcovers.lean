import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.CoversOfLine.DiscCentres

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Line.Disc
open Pointwise IntermediateField MulAction

variable {K G E : Type} [Field K] [Field E] [Algebra K E] [Group G] [TopologicalSpace G]
  [MulSemiringAction G E]

variable (K G E) in
structure Level where
  Γ : Type
  M : Type
  [group : Group Γ]
  [fintype : Fintype Γ]
  [topology : TopologicalSpace Γ]
  [discrete : DiscreteTopology Γ]
  [field : Field M]
  [algebra : Algebra K M]
  [action : MulSemiringAction Γ M]
  [faithful : FaithfulSMul Γ M]
  π : G →* Γ
  ι : M →ₐ[K] E
  surjective : Function.Surjective π
  isOpen : IsOpen (π.ker : Set G)
  map_smul : ∀ g x, ι (π g • x) = g • ι x
  fixed : ∀ y : E, (∀ g, π g = 1 → g • y = y) → ∃ x, ι x = y

namespace Level
attribute [instance] group fintype topology discrete field algebra action faithful
variable (L : Level K G E) {t : L.M}

theorem smul_eq_iff {g : G} {x : L.M} : L.π g • x = x ↔ g • L.ι x = L.ι x := by
  rw [← L.map_smul]
  exact L.ι.injective.eq_iff.symm

theorem isCover (h : IsCover K G (L.ι t)) : IsCover K L.Γ t where
  smooth _ := isOpen_discrete _
  transcendental k := h.transcendental (k.algHom L.ι)
  fixed x := by
    simp only [L.surjective.forall, L.smul_eq_iff, h.fixed]
    rw [← Set.image_singleton, ← adjoin_map, map_mem_map]

theorem comap_smul (g : G) (V : ValuationSubring E) :
    (g • V).comap (L.ι : L.M →+* E) = L.π g • V.comap (L.ι : L.M →+* E) := by
  ext x
  simp only [ValuationSubring.mem_comap, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv,
    RingHom.coe_coe, L.map_smul]

theorem exists_lift [IsTopologicalGroup G] [CompactSpace G] (hs : ∀ y : E, IsOpen {g : G | g • y = y})
    {V : ValuationSubring E} {γ : L.Γ} (h : γ • V.comap (L.ι : L.M →+* E) = V.comap (L.ι : L.M →+* E)) :
    ∃ g : G, L.π g = γ ∧ g • V = V := by
  obtain ⟨g, rfl⟩ := L.surjective γ
  have : CompactSpace L.π.ker := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ L.isOpen).isCompact
  obtain ⟨k, hk⟩ := exists_smul_eq (Γ := L.π.ker) (V := g • V) (V' := V)
    (fun y => (hs y).preimage continuous_subtype_val) fun y hy => by
      obtain ⟨x, rfl⟩ := L.fixed y fun g hg => hy ⟨g, hg⟩
      exact SetLike.ext_iff.1 ((L.comap_smul g V).trans h) x
  exact ⟨k * g, by simp [MonoidHom.mem_ker.1 k.2], (mul_smul ..).trans hk⟩

end Level

theorem IsCover.exists_level [IsTopologicalGroup G] [CompactSpace G] {t : E} (h : IsCover K G t)
    (Z : Set E) (hZ : Z.Finite) : ∃ L : Level K G E, (∀ y ∈ Z, ∃ x, L.ι x = y) ∧
      ∀ g : G, (∀ y ∈ Z, ∀ k : G, g • k • y = k • y) → L.π g = 1 := by
  let N := fixingSubgroup G (⋃ y ∈ Z, orbit G y)
  have hN (g) : g ∈ N ↔ ∀ y ∈ Z, ∀ k : G, g • k • y = k • y := by
    simp only [N, mem_fixingSubgroup_iff, Set.mem_iUnion₂]
    exact ⟨fun H y hy k => H _ ⟨y, hy, k, rfl⟩, by rintro H _ ⟨y, hy, k, rfl⟩; exact H y hy k⟩
  have isOpen : IsOpen (N : Set G) := by
    convert (hZ.biUnion fun y _ => finite_orbit h.smooth y).isOpen_biInter fun y _ => h.smooth y
    ext g
    rw [Set.mem_iInter₂]
    exact mem_fixingSubgroup_iff G
  let M : IntermediateField K E := (FixedPoints.subfield N E).toIntermediateField fun c g => h.smul_constant g c
  have : IsInvariantSubfield G (FixedPoints.subfield N E) := ⟨fun k x hx g => by
    have := hx ⟨k⁻¹ * g * k, (hN _).2 fun y hy l => by
      simpa [mul_smul, inv_smul_eq_iff] using (hN _).1 g.2 y hy (k * l)⟩
    simpa [Subgroup.smul_def, mul_smul, inv_smul_eq_iff] using this⟩
  let ρ : G →* RingAut M := MulSemiringAction.toRingAut G (FixedPoints.subfield N E)
  have le : N ≤ ρ.rangeRestrict.ker := fun g hg =>
    Subtype.ext (RingEquiv.ext fun x => Subtype.ext (x.2 ⟨g, hg⟩))
  replace isOpen := Subgroup.isOpen_mono le isOpen
  have := Subgroup.quotient_finite_of_isOpen _ isOpen
  have := Finite.of_equiv _ (QuotientGroup.quotientKerEquivOfSurjective _ ρ.rangeRestrict_surjective).toEquiv
  let _ : TopologicalSpace ρ.range := ⊥
  exact ⟨
    { Γ := ρ.range, M := M, fintype := .ofFinite _, discrete := ⟨rfl⟩, π := ρ.rangeRestrict, ι := M.val
      surjective := ρ.rangeRestrict_surjective, isOpen, map_smul := fun _ _ => rfl
      fixed := fun y hy => ⟨⟨y, fun g => hy g (le g.2)⟩, rfl⟩ },
    fun y hy => ⟨⟨y, fun g => by simpa [Subgroup.smul_def] using (hN _).1 g.2 y hy 1⟩, rfl⟩,
    fun g hg => le ((hN g).2 hg)⟩

variable {q : ℕ} [Fact q.Prime] [Algebra (PadicAlgCl q) E] {P : Subgroup G} {t : E}

theorem isCover_of_isTameCover (h : IsTameCover q P t) : IsCover (PadicAlgCl q) P t :=
  ⟨fun y => (h.smooth y).preimage continuous_subtype_val, h.transcendental,
    fun y => Subtype.forall.trans (h.fixed y)⟩

theorem Level.not_dvd_card (L : Level (PadicAlgCl q) P E) (h : IsPrimeTo q P) : ¬ q ∣ Nat.card L.Γ := by
  have e : (L.π.ker.map P.subtype).subgroupOf P = L.π.ker :=
    Subgroup.comap_map_eq_self_of_injective P.subtype_injective _
  have := h _ ⟨Subgroup.map_subtype_le L.π.ker, by rw [e]; exact L.isOpen⟩
  rwa [Subgroup.relIndex, e, Subgroup.index_ker, MonoidHom.range_eq_top.2 L.surjective,
    Subgroup.card_top] at this

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration.Line.Disc
