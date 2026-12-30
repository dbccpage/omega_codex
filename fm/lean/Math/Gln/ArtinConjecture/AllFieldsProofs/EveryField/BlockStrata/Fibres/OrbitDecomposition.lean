import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Fibres.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.StrataBlockAnnihilation
open Function Set ArtinAllFields.Ch ArtinAllFields.Cx ArtinAllFields.Cx.FlagStrata ArtinAllFields.Cx.Ind ArtinAllFields.Ch.Sys
set_option linter.unusedSectionVars false

section fibres
variable {p : ℕ} [Fact p.Prime] {R G P Q Γ I : Type} [CommRing R] [Algebra ℤ_[p] R] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [SigmaCompactSpace P]
  {H : Subgroup G} [IsClosed (H : Set G)] [AddCommGroup Q] [TopologicalSpace Q] [IsTopologicalAddGroup Q]
  {W : Type} [AddCommGroup W] [Module R W]
  [Group Γ] [MulAction Γ I] {ι : Γ →* G} {U : ℕ → Subgroup G} {Z₀ Z : Set (G ⧸ H)} {𝒮 : Submodule R (G → W)}

theorem cutOrbit_supp {χ : H →* Rˣ} {f : G → W} (i : IsInd χ f) : ∃ C : Set (G ⧸ H), IsCompact C ∧ ∀ a : G, ↑a ∈ C ↔ f a ≠ 0 := by
  obtain ⟨C, c, h⟩ := i.cpt
  refine ⟨_, (c.inter_right (i.lc.isOpen_fiber 0).isClosed_compl).image QuotientGroup.continuous_mk, fun a => ⟨fun ⟨b, m, e⟩ z => m.2 ?_, fun n => ?_⟩⟩
  · simpa [z] using i.eqv a ⟨_, QuotientGroup.eq.1 e.symm⟩
  · obtain ⟨h, m⟩ := h a n
    exact ⟨_, ⟨m, by simpa [i.eqv, Units.smul_def] using n⟩, by simp⟩

theorem cutOrbit_ind {χ : H →* Rˣ} {f : G → W} {W' : Set (G ⧸ H)} (e : ∀ a (h : H), f (a * h) = χ h • f a)
    (lc : IsLocallyConstant f) (c : IsCompact W') (o : IsOpen W') : IsInd χ (cosetTruncation (R := R) W' f) := by
  obtain ⟨D, d, le⟩ := exists_over (fun y => nhdsWithin_le_nhds.trans (QuotientGroup.isOpenMap_coe.nhds_le y)) c fun x _ => QuotientGroup.mk_surjective x
  refine ⟨by simp [e], ?_, D, d, fun a n => ?_⟩
  · rw [funext (cosetTruncation_apply (R := R) W' f)]; exact (LocallyConstant.indicator ⟨f, lc⟩ (IsClopen.preimage ⟨c.isClosed, o⟩ QuotientGroup.continuous_mk)).2
  · obtain ⟨b, m, e⟩ := le (show ↑a ∈ W' from by_contra fun h => n (by simp [h]))
    exact ⟨⟨_, QuotientGroup.eq.1 e.symm⟩, by simpa⟩

theorem exists_isCompact_support_vanishingSection {χ : H →* Rˣ} (F : FrameW χ U Z₀ Z 𝒮) {f : G → W} (m : f ∈ vanishingSectionsValued R Z₀ Z 𝒮) :
    ∃ C ⊆ Z \ Z₀, IsCompact C ∧ ∀ a : G, ↑a ∈ C ↔ f a ≠ 0 := by
  obtain ⟨g, m, rfl⟩ := m
  obtain ⟨C, c, h⟩ := cutOrbit_supp ((F.mem g).1 m.1)
  exact ⟨Z ∩ C, QuotientGroup.forall_mk.2 fun a k => ⟨k.1, fun z => (h a).1 k.2 (m.2 a z)⟩, c.inter_left F.cl, by simp [h]⟩

theorem cutOrbit_mem {χ : H →* Rˣ} (F : FrameW χ U Z₀ Z 𝒮) {T V V' : Set (G ⧸ H)} (oV : IsOpen V) (oV' : IsOpen V')
    (eV : T = V ∩ (Z \ Z₀)) (eV' : (Z \ Z₀) \ T = V' ∩ (Z \ Z₀)) {f : G → W} (m : f ∈ vanishingSectionsValued R Z₀ Z 𝒮) :
    cosetTruncation (R := R) T f ∈ vanishingSectionsValued R (Z₀ ∪ (Z \ T)) Z 𝒮 := by
  obtain ⟨C, le, c, h⟩ := exists_isCompact_support_vanishingSection F m
  obtain ⟨g, m, rfl⟩ := m
  obtain ⟨B, cB, oB, l, k⟩ := FlagStrata.exists_between F.tower (c.diff oV') (c.diff oV).isClosed.isOpen_compl fun x a b => by
    have hT := Set.ext_iff.1 eV x
    have hT' := Set.ext_iff.1 eV' x
    have := le a.1
    simp only [mem_inter_iff, mem_sdiff] at hT hT' a b this
    tauto
  have i := (F.mem g).1 m.1
  refine ⟨_, ⟨(F.mem _).2 (cutOrbit_ind i.eqv i.lc cB oB), fun a z => ?_⟩, funext fun a => ?_⟩
  · have hC := h a
    have hT := Set.ext_iff.1 eV (a : G ⧸ H)
    have hk := @k (a : G ⧸ H)
    have hz : (a : G ⧸ H) ∈ Z₀ → g a = 0 := fun z => m.2 a z
    simp only [cosetTruncation_apply, mem_preimage, mem_inter_iff, mem_sdiff, mem_union, mem_compl_iff] at hC hT hk z ⊢
    clear * - hC hT hk z hz
    by_cases hg : g a = 0 <;> by_cases hB : (a : G ⧸ H) ∈ B <;> simp_all
  · have hC := h a
    have hT := Set.ext_iff.1 eV (a : G ⧸ H)
    have hT' := Set.ext_iff.1 eV' (a : G ⧸ H)
    have hl := @l (a : G ⧸ H)
    have hk := @k (a : G ⧸ H)
    have hle := @le (a : G ⧸ H)
    simp only [cosetTruncation_apply, mem_inter_iff, mem_sdiff, mem_compl_iff] at hC hT hT' hl hk hle ⊢
    clear * - hC hT hT' hl hk hle
    by_cases hg : g a = 0 <;> by_cases hB : (a : G ⧸ H) ∈ B <;> by_cases hZ : (a : G ⧸ H) ∈ Z <;> by_cases hT'' : (a : G ⧸ H) ∈ T <;> simp_all

theorem cutOrbit_valid {χ : H →* Rˣ} (hm : ∀ f, f ∈ 𝒮 ↔ IsInd χ f) (free : ∀ (γ : Γ) (i : I), γ • i = i → γ = 1) {Y₀ : Set (G ⧸ H)}
    (s₀ : Stable Y₀ ι) (s : Stable Z ι) : (csW I (vanishingSectionsValued R Y₀ Z 𝒮) ι).Valid := by
  refine ⟨one_smul _, mul_smul, free, fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩, by simp [csW], by simp [csW, mul_assoc], fun _ _ _ _ => le_rfl,
    fun _ _ _ _ => le_rfl, ?_, fun _ _ f (m : f = 0) => m ▸ rfl⟩
  rintro γ _ _ ⟨g, m, rfl⟩
  obtain ⟨e, lc, C, c, h⟩ := (hm g).1 m.1
  exact ⟨fun a => g ((ι γ)⁻¹ * a), ⟨(hm _).2 ⟨by simp only [← mul_assoc, e, implies_true], lc.comp_continuous (continuous_const_mul _), _,
    c.image (continuous_const_mul (ι γ)), fun a n => (h _ n).imp fun _ m => ⟨_, m, by simp [mul_assoc]⟩⟩, fun a k => m.2 _ ((s₀ γ a).2 k)⟩,
    funext fun a => by simp only [csW, cosetTruncation_apply, s γ a]⟩

theorem cutOrbit_incl (Y₀ : Set (G ⧸ H)) : (csW I (vanishingSectionsValued R (Z₀ ∪ Y₀) Z 𝒮) ι).IsMap (csW I (vanishingSectionsValued R Z₀ Z 𝒮) ι) id id id :=
  ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ _ _ => rfl,
    fun _ _ _f ⟨g, m, e⟩ => ⟨g, ⟨m.1, fun a z => m.2 a (Or.inl z)⟩, e⟩, fun _ _ _ _ h => h⟩

theorem cutOrbit_isMap {χ : H →* Rˣ} (F : FrameW χ U Z₀ Z 𝒮) {T V V' : Set (G ⧸ H)} (oV : IsOpen V) (oV' : IsOpen V')
    (eV : T = V ∩ (Z \ Z₀)) (eV' : (Z \ Z₀) \ T = V' ∩ (Z \ Z₀)) (st : Stable T ι) :
    (csW I (vanishingSectionsValued R Z₀ Z 𝒮) ι).IsMap (csW I (vanishingSectionsValued R (Z₀ ∪ (Z \ T)) Z 𝒮) ι) id id (cosetTruncation (R := R) T) :=
  ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ _ _ => map_add _ _ _, fun _ _ _ => map_smul _ _ _⟩,
    fun γ _ _ f _ => funext fun a => by simp [csW, st γ a], fun _ _ _ m => cutOrbit_mem F oV oV' eV eV' m,
    by simp +contextual [csW]⟩

theorem cut_orbit {χ : H →* Rˣ} (F : FrameW χ U Z₀ Z 𝒮) (free : ∀ (γ : Γ) (i : I), γ • i = i → γ = 1)
    (s₀ : Stable Z₀ ι) (s : Stable Z ι) {α : Type} {A : Set α} (O : α → Set (G ⧸ H)) (cov : Z \ Z₀ ⊆ ⋃ a ∈ A, O a)
    (op : ∀ a ∈ A, ∃ V, IsOpen V ∧ O a = V ∩ (Z \ Z₀)) (so : ∀ a ∈ A, Stable (O a) ι)
    (disj : ∀ a ∈ A, ∀ a' ∈ A, O a = O a' ∨ Disjoint (O a) (O a'))
    (c : (csW I (vanishingSectionsValued R Z₀ Z 𝒮) ι).Ch) (hc : DifferentialGrading.d c = 0) :
    ∃ t : Finset α, (↑t : Set α) ⊆ A ∧ (↑t : Set α).Pairwise (fun a a' => O a ≠ O a') ∧
      ∃ x : ∀ a, (csW I (vanishingSectionsValued R (Z₀ ∪ (Z \ O a)) Z 𝒮) ι).Ch, (∀ a ∈ t, DifferentialGrading.d (x a) = 0) ∧
        c = ∑ a ∈ t, (csW I (vanishingSectionsValued R (Z₀ ∪ (Z \ O a)) Z 𝒮) ι).map (csW I (vanishingSectionsValued R Z₀ Z 𝒮) ι) id id (x a) := by
  choose V oV eV using op
  have rest : ∀ a ∈ A, ∃ V', IsOpen V' ∧ (Z \ Z₀) \ O a = V' ∩ (Z \ Z₀) := fun a ha => by
    refine ⟨⋃ b, ⋃ hb : b ∈ A, ⋃ _ : O b ≠ O a, V b hb, isOpen_iUnion fun b => isOpen_iUnion fun hb => isOpen_iUnion fun _ => oV b hb, ?_⟩
    ext y
    simp only [mem_sdiff, mem_inter_iff, mem_iUnion]
    constructor
    · rintro ⟨hy, ny⟩
      obtain ⟨b, hb, m⟩ := mem_iUnion₂.1 (cov hy)
      exact ⟨⟨b, hb, fun e => ny (e ▸ m), ((eV b hb) ▸ m).1⟩, hy⟩
    · rintro ⟨⟨b, hb, ne, m⟩, hy⟩
      refine ⟨hy, fun my => ?_⟩
      exact Set.disjoint_left.1 ((disj b hb a ha).resolve_left ne) ((eV b hb).symm ▸ ⟨m, hy⟩) my
  have im : ∀ a ∈ A, (csW I (vanishingSectionsValued R Z₀ Z 𝒮) ι).IsMap (csW I (vanishingSectionsValued R (Z₀ ∪ (Z \ O a)) Z 𝒮) ι) id id (cosetTruncation (R := R) (O a)) :=
    fun a ha => let ⟨V', o', e'⟩ := rest a ha; cutOrbit_isMap F (oV a ha) o' (eV a ha) e' (so a ha)
  have v := cutOrbit_valid (R := R) (I := I) F.mem free s₀ s
  have w : ∀ a ∈ A, (csW I (vanishingSectionsValued R (Z₀ ∪ (Z \ O a)) Z 𝒮) ι).Valid := fun a ha =>
    cutOrbit_valid F.mem free (fun γ b => by simp [mem_union, s₀ γ b, s γ b, so a ha γ b]) s
  let x (a : α) : (csW I (vanishingSectionsValued R (Z₀ ∪ (Z \ O a)) Z 𝒮) ι).Ch :=
    (csW I (vanishingSectionsValued R Z₀ Z 𝒮) ι).map (csW I (vanishingSectionsValued R (Z₀ ∪ (Z \ O a)) Z 𝒮) ι) id (cosetTruncation (R := R) (O a)) c
  have key : ∀ z : (csW I (vanishingSectionsValued R Z₀ Z 𝒮) ι).Ch, ∃ C ⊆ Z \ Z₀, IsCompact C ∧ ∀ t : Finset α, (↑t : Set α) ⊆ A →
      (↑t : Set α).Pairwise (fun a a' => O a ≠ O a') → C ⊆ ⋃ a ∈ t, O a →
      z = ∑ a ∈ t, (csW I (vanishingSectionsValued R (Z₀ ∪ (Z \ O a)) Z 𝒮) ι).map (csW I (vanishingSectionsValued R Z₀ Z 𝒮) ι) id id
        ((csW I (vanishingSectionsValued R Z₀ Z 𝒮) ι).map (csW I (vanishingSectionsValued R (Z₀ ∪ (Z \ O a)) Z 𝒮) ι) id (cosetTruncation (R := R) (O a)) z) := by
    intro z
    induction z using Sys.Ch.ind with
    | of l f hf =>
      obtain ⟨C, le, cC, hC⟩ := exists_isCompact_support_vanishingSection F hf
      refine ⟨C, le, cC, fun t tA pw ct => ?_⟩
      have m : ∀ a ∈ t, cosetTruncation (R := R) (O a) f ∈ vanishingSectionsValued R Z₀ Z 𝒮 := fun a ha => by
        obtain ⟨V', o', e'⟩ := rest a (tA ha)
        obtain ⟨g, m, e⟩ := cutOrbit_mem F (oV a (tA ha)) o' (eV a (tA ha)) e' hf
        exact ⟨g, ⟨m.1, fun b z => m.2 b (Or.inl z)⟩, e⟩
      have e : f = ∑ a ∈ t, cosetTruncation (R := R) (O a) f := funext fun b => by
        simp only [Finset.sum_apply, cosetTruncation_apply]
        by_cases z : f b = 0
        · simp [z]
        obtain ⟨a, ha, hb⟩ := mem_iUnion₂.1 (ct ((hC b).2 z))
        rw [Finset.sum_eq_single_of_mem a ha fun a' ha' ne => if_neg fun hb' =>
          Set.disjoint_left.1 ((disj a (tA ha) a' (tA ha')).resolve_left (pw ha ha' ne.symm)) hb hb', if_pos hb]
      let L : (vanishingSectionsValued R Z₀ Z 𝒮) →ₗ[R] (csW I (vanishingSectionsValued R Z₀ Z 𝒮) ι).Ch :=
        { toFun := fun f => (csW I (vanishingSectionsValued R Z₀ Z 𝒮) ι).of l f.1
          map_add' := fun f g => ((csW I (vanishingSectionsValued R Z₀ Z 𝒮) ι).isCo_of.lin l).add _ f.2 _ g.2
          map_smul' := fun r f => ((csW I (vanishingSectionsValued R Z₀ Z 𝒮) ι).isCo_of.lin l).smul r _ f.2 }
      have e' : (⟨f, hf⟩ : vanishingSectionsValued R Z₀ Z 𝒮) = ∑ a ∈ t.attach, ⟨_, m a.1 a.2⟩ :=
        Subtype.ext (by rw [AddSubmonoidClass.coe_finsetSum]; exact e.trans (Finset.sum_attach t _).symm)
      refine (congrArg L e').trans ?_
      rw [map_sum]
      refine Eq.trans ?_ (Finset.sum_attach t _)
      refine Finset.sum_congr rfl fun a _ => ?_
      have cutMem (a : t) : cosetTruncation (R := R) (O a.1) f ∈ (csW I (vanishingSectionsValued R (Z₀ ∪ (Z \ O a.1)) Z 𝒮) ι).sub l := by
        obtain ⟨V', o', e'⟩ := rest a.1 (tA a.2)
        exact cutOrbit_mem F (oV a.1 (tA a.2)) o' (eV a.1 (tA a.2)) e' hf
      rw [(im a.1 (tA a.2)).map_of hf, List.map_id,
        (cutOrbit_incl (Z \ O a.1)).map_of (cutMem a), List.map_id]
      rfl
    | add y y' hy hy' =>
      obtain ⟨C, le, cC, h⟩ := hy
      obtain ⟨C', le', cC', h'⟩ := hy'
      refine ⟨C ∪ C', union_subset le le', cC.union cC', fun t tA pw ct => ?_⟩
      simp only [map_add, Finset.sum_add_distrib]
      exact congrArg₂ (· + ·) (h t tA pw (subset_union_left.trans ct)) (h' t tA pw (subset_union_right.trans ct))
  obtain ⟨C, le, cC, h⟩ := key c
  obtain ⟨t₀, ht₀⟩ := cC.elim_finite_subcover (fun a : A => V a.1 a.2) (fun a => oV a.1 a.2) fun y hy => by
    obtain ⟨b, hb, m⟩ := mem_iUnion₂.1 (cov (le hy))
    exact mem_iUnion.2 ⟨⟨b, hb⟩, ((eV b hb) ▸ m).1⟩
  obtain ⟨t, sub, bij⟩ := Set.exists_subset_bijOn ((fun a : A => a.1) '' ↑t₀) O
  have fin : t.Finite := (t₀.finite_toSet.image _).subset sub
  have tA : (↑fin.toFinset : Set α) ⊆ A := fun a ha => by
    obtain ⟨b, -, rfl⟩ := sub (fin.coe_toFinset ▸ ha)
    exact b.2
  have pw : (↑fin.toFinset : Set α).Pairwise (fun a a' => O a ≠ O a') := by
    rw [fin.coe_toFinset]; exact fun a ha a' ha' ne e => ne (bij.injOn ha ha' e)
  refine ⟨fin.toFinset, tA, pw, x, fun a ha => ?_, h _ tA pw fun y hy => ?_⟩
  · rw [((im a (tA ha)).isHom v (w a (tA ha))).comm, hc, map_zero]
  · obtain ⟨b, hb, m⟩ := mem_iUnion₂.1 (ht₀ hy)
    obtain ⟨a, ha, e⟩ := bij.surjOn ⟨b.1, ⟨b, hb, rfl⟩, rfl⟩
    exact mem_iUnion₂.2 ⟨a, fin.mem_toFinset.2 ha, e ▸ (eV b.1 b.2).symm ▸ ⟨m, le hy⟩⟩

end fibres
end ArtinAllFieldsProofs.StrataBlockAnnihilation
