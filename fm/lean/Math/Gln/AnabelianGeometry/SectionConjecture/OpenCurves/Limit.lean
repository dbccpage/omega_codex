import Gln.AnabelianGeometry.SectionConjecture.OpenCurves.FunctionFieldDefs
import Gln.AnabelianGeometry.SectionConjecture.OpenCurves.GenusMonotone
import Gln.AnabelianGeometry.SectionConjecture.UnramifiedOutsideS.MaximalUnramified
import Gln.AnabelianGeometry.SectionConjecture.FundamentalGroups.SurfaceGroups
import Gln.AnabelianGeometry.SectionConjecture.Places.GaloisRamificationIndex

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂
namespace OpLimit
open scoped IntermediateField

theorem exists_fac {F A E : Type} [Field F] [Field A] [Field E] [Algebra F A] [Algebra F E] [Normal F A] (u u' : A →ₐ[F] E) :
    ∃ φ : A →ₐ[F] A, ∀ x, u (φ x) = u' x := by
  let := (u : A →+* E).toAlgebra
  have : IsScalarTower F A E := .of_algebraMap_eq fun a => (u.commutes a).symm
  exact ⟨u'.restrictNormal A, fun x => u'.restrictNormal_commutes A x⟩

theorem glue {E I : Type} [Field E] (A : I → Subfield E) (w : I → ValuationSubring E)
    (cover : ∀ x y, ∃ i, x ∈ A i ∧ y ∈ A i) (compat : ∀ i j, ∀ x ∈ A i, x ∈ A j → x ∈ w i → x ∈ w j) :
    ∃ W : ValuationSubring E, ∀ i, ∀ x ∈ A i, x ∈ W ↔ x ∈ w i := by
  refine ⟨{ carrier := {x | ∀ i, x ∈ A i → x ∈ w i}
            mul_mem' := fun {x y} hx hy i hi => ?_
            one_mem' := fun i _ => one_mem _
            add_mem' := fun {x y} hx hy i hi => ?_
            zero_mem' := fun i _ => zero_mem _
            neg_mem' := fun {x} hx i hi => neg_mem (hx i (by simpa using neg_mem hi))
            mem_or_inv_mem' := fun x => ?_ }, fun i x hx => ⟨fun h => h i hx, fun h j hj => compat i j x hx hj h⟩⟩
  · obtain ⟨j, h, h'⟩ := cover x y
    exact compat j i _ (mul_mem h h') hi (mul_mem (hx j h) (hy j h'))
  · obtain ⟨j, h, h'⟩ := cover x y
    exact compat j i _ (add_mem h h') hi (add_mem (hx j h) (hy j h'))
  · obtain ⟨j, h, -⟩ := cover x x
    exact ((w j).mem_or_inv_mem x).imp (fun a i hi => compat j i _ h hi a) fun a i hi => compat j i _ (inv_mem h) hi a

variable {K F E : Type} [Field K] [CharZero K] [Field F] [Field E] [Algebra K F] [Algebra F E] [Algebra K E] [IsScalarTower K F E]
  [IsGalois F E] {ι : AlgebraicClosure K →ₐ[K] E} {s : Gal K →ₜ* (E ≃ₐ[F] E)}

omit [CharZero K] [IsGalois F E] in
theorem tower (L : IntermediateField F E) : IsScalarTower K L E := .of_algebraMap_eq fun _ => rfl

attribute [local instance] tower

theorem isCurve (hF : IsCurve K F) (hs : ∀ σ a, s σ (ι a) = ι (σ a)) {L : IntermediateField F E} [FiniteDimensional F L]
    (hL : ∀ σ, ∀ x ∈ L, s σ x = x) : IsCurve K L where
  finite := by
    obtain ⟨t, ht, hf⟩ := hF.finite
    refine ⟨algebraMap F L t, (transcendental_algebraMap_iff (algebraMap F L).injective).2 ht, .of_finrank_pos ?_⟩
    rw [finrank_adjoin_map]
    exact Nat.mul_pos Module.finrank_pos Module.finrank_pos
  const a ha := by
    let := (ι : AlgebraicClosure K →+* E).toAlgebra
    have : IsScalarTower K (AlgebraicClosure K) E := .of_algebraMap_eq fun a => (ι.commutes a).symm
    obtain ⟨b, hb⟩ := minpoly.mem_range_of_degree_eq_one (AlgebraicClosure K) (a : E) (IsAlgClosed.degree_eq_one_of_irreducible _
      (minpoly.irreducible (ha.algHom (IsScalarTower.toAlgHom K L E)).isIntegral.tower_top))
    replace hb : ι b = a := hb
    obtain ⟨c, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := K) b).2 fun σ => ι.injective (by
      change ι (σ b) = ι b
      rw [← hs, hb, hL σ a a.2])
    exact ⟨c, Subtype.ext ((ι.commutes c).symm.trans hb)⟩

theorem exists_ι {L : IntermediateField F E} (u : unr K L ∅ →ₐ[L] E) :
    ∃ ι' : AlgebraicClosure K →ₐ[K] unr K L ∅, ∀ a, u (ι' a) = ι a := by
  obtain ⟨ι₀⟩ := nonempty_ι (k := K) (F := L) ∅
  obtain ⟨φ, hφ⟩ := exists_fac ((u.restrictScalars K).comp ι₀) ι
  exact ⟨ι₀.comp φ, hφ⟩

theorem layer (hs : ∀ σ a, s σ (ι a) = ι (σ a)) {L : IntermediateField F E} (hL : ∀ σ, ∀ x ∈ L, s σ x = x) (H : Fixes K L)
    (u : unr K L ∅ →ₐ[L] E) : ∃ w : ValuationSubring E, IsPlace K w ∧ (∀ σ x, s σ (u x) ∈ w ↔ u x ∈ w) ∧
      ∀ w' : ValuationSubring E, IsPlace K w' → (∀ σ x, s σ (u x) ∈ w' ↔ u x ∈ w') → ∀ x, u x ∈ w' ↔ u x ∈ w := by
  have (σ : Gal K) : ∃ τ : FundamentalGroupOutside K L ∅, ∀ x, u (τ x) = s σ (u x) :=
    BU.exists_restrict (RingHom.id L) (u : unr K L ∅ →+* E) u.commutes
      (AlgEquiv.ofRingEquiv (f := (s σ).toRingEquiv) fun a : L => hL σ a a.2)
  choose t ht using this
  let t' : Gal K →* FundamentalGroupOutside K L ∅ := MonoidHom.mk' t fun σ τ => AlgEquiv.ext fun x => u.injective (by
    change u (t _ x) = u (t σ (t τ x))
    rw [ht, ht, ht, map_mul]
    rfl)
  have hc : Continuous t' := SurfaceGroups₃.continuous_gal t' fun x =>
    ((s.continuous.tendsto' 1 1 (map_one s)).eventually (SurfaceGroups₃.eventually_fix (u x))).mono fun σ h => u.injective ((ht σ x).trans h)
  obtain ⟨ι', hι⟩ := exists_ι (ι := ι) u
  obtain ⟨v, ⟨hv, hv'⟩, hu⟩ := H ι' ⟨t', hc⟩ fun σ a => u.injective (by
    change u (t σ _) = u _
    rw [ht, hι, hι, hs])
  let := (u : unr K L ∅ →+* E).toAlgebra
  have : IsScalarTower L (unr K L ∅) E := .of_algebraMap_eq fun a => (u.commutes a).symm
  have : IsScalarTower K (unr K L ∅) E := .of_algebraMap_eq fun a => ((u.restrictScalars K).commutes a).symm
  have : Algebra.IsAlgebraic (unr K L ∅) E := .tower_top (K := L) _
  obtain ⟨w, rfl⟩ := exists_comap_eq (E := E) v
  refine ⟨w, (isPlace_comap_iff w).1 hv, fun σ x => ht σ x ▸ hv' σ x, fun w' hw h x => ?_⟩
  refine SetLike.ext_iff.1 (hu (w'.comap (algebraMap _ E)) ⟨(isPlace_comap_iff w').2 hw, fun σ x => ?_⟩) x
  change u (t σ x) ∈ w' ↔ u x ∈ w'
  rw [ht, h]

theorem range_mono {L L' : IntermediateField F E} (h : L ≤ L') (u : unr K L ∅ →ₐ[L] E) (u' : unr K L' ∅ →ₐ[L'] E)
    (x : unr K L ∅) : ∃ y, u' y = u x := by
  obtain ⟨m, hm⟩ := BU.map K L (unr K L ∅) K L' (unr K L' ∅) ∅ ∅ (IntermediateField.inclusion h) ⟨.refl⟩ ⟨.refl⟩ fun w hw _ =>
    (em _).imp id fun hn => ⟨⟨hn, fun a => hw.mem a⟩, id⟩
  let u₁ : unr K L ∅ →ₐ[L] E :=
    { (u' : unr K L' ∅ →+* E).comp m with
      commutes' := fun a => (congrArg u' (RingHom.congr_fun hm a)).trans (u'.commutes _) }
  obtain ⟨φ, hφ⟩ := exists_fac u₁ u
  exact ⟨m (φ x), hφ x⟩

omit [IsGalois F E] in
theorem nonempty_hom {S : Set (ValuationSubring F)} (hE : IsUnr K F S E) (L : IntermediateField F E) :
    Nonempty (unr K L ∅ →ₐ[L] E) := by
  obtain ⟨m, hm⟩ := BU.map K L (unr K L ∅) K L E ∅ _ (RingHom.id L) ⟨.refl⟩ (BU.tower K F K L E S hE) fun w hw _ =>
    Or.inr ⟨hw, id⟩
  exact ⟨{ m with commutes' := RingHom.congr_fun hm }⟩
end OpLimit

open OpLimit in
theorem limit (h : FieldForm) : Limit := fun K F E _ _ _ _ _ _ _ _ S ι s L₀ hF hE hs hfin hL₀ hg => by
  classical
  have := maximal_unramified_outside_properties.galois K F E S hE
  let N := IntermediateField.fixedField s.toMonoidHom.range
  have hN {x : E} : x ∈ N ↔ ∀ σ, s σ x = x :=
    ⟨fun hx σ => hx ⟨_, σ, rfl⟩, fun hx => by rintro ⟨_, σ, rfl⟩; exact hx σ⟩
  let I := {L : IntermediateField F E // FiniteDimensional F L ∧ L₀ ≤ L ∧ L ≤ N}
  let u (L : I) : unr K L.1 ∅ →ₐ[L.1] E := (nonempty_hom hE L.1).some
  have hfix (L : I) : Fixes K L.1 := by
    have := L.2.1
    refine h K L.1 (isCurve hF hs fun σ x hx => hN.1 (L.2.2.2 hx) σ) (hg.trans ?_)
    let := (IntermediateField.inclusion L.2.2.1 : L₀ →+* L.1).toAlgebra
    have : IsScalarTower F L₀ L.1 := .of_algebraMap_eq fun _ => rfl
    have : IsScalarTower K L₀ L.1 := .of_algebraMap_eq fun _ => rfl
    have : Algebra.IsAlgebraic L₀ L.1 := .tower_top (K := F) _
    exact genus_mono
  choose w hw hw' hu using fun L : I => layer hs (fun σ x hx => hN.1 (L.2.2.2 hx) σ) (hfix L) (u L)
  have sup (L L' : I) : ∃ M : I, L.1 ≤ M.1 ∧ L'.1 ≤ M.1 :=
    ⟨⟨L.1 ⊔ L'.1, haveI := L.2.1; haveI := L'.2.1; inferInstance, le_sup_of_le_left L.2.2.1, sup_le L.2.2.2 L'.2.2.2⟩,
      le_sup_left, le_sup_right⟩
  have one (x : E) : ∃ L y, u L y = x := by
    obtain ⟨T, hT, hx⟩ := adjoin_fixed_eq_top ι s hs x
    have : FiniteDimensional F (IntermediateField.adjoin F (T : Set E)) :=
      IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
    let L : I := ⟨L₀ ⊔ IntermediateField.adjoin F (T : Set E), inferInstance, le_sup_left,
      sup_le (fun x hx => hN.2 fun σ => hL₀ σ x hx) (IntermediateField.adjoin_le_iff.2 fun y hy => hN.2 (hT y hy))⟩
    refine ⟨L, (IntermediateField.adjoin_le_iff (T := ((u L).restrictScalars F).fieldRange)).2 ?_ hx⟩
    rintro y (⟨a, rfl⟩ | hy)
    · obtain ⟨ι', hι⟩ := exists_ι (ι := ι) (u L)
      exact ⟨ι' a, hι a⟩
    · exact ⟨_, (u L).commutes ⟨y, le_sup_right (a := L₀) (IntermediateField.subset_adjoin F _ hy)⟩⟩
  have two (x y : E) : ∃ L : I, x ∈ (u L : unr K L.1 ∅ →+* E).fieldRange ∧ y ∈ (u L : unr K L.1 ∅ →+* E).fieldRange := by
    obtain ⟨L, x, rfl⟩ := one x
    obtain ⟨L', y, rfl⟩ := one y
    obtain ⟨M, a, b⟩ := sup L L'
    exact ⟨M, range_mono a _ _ x, range_mono b _ _ y⟩
  have up {L M : I} (a : L.1 ≤ M.1) : ∀ x, u L x ∈ w M ↔ u L x ∈ w L := hu L _ (hw M) fun σ x => by
    obtain ⟨y, hy⟩ := range_mono a (u L) (u M) x
    rw [← hy, hw']
  obtain ⟨W, hW⟩ := glue (fun L : I => (u L : unr K L.1 ∅ →+* E).fieldRange) w two (by
    rintro L L' _ ⟨x, rfl⟩ ⟨y, hy⟩ hx
    obtain ⟨M, a, b⟩ := sup L L'
    replace hx : (u L : unr K L.1 ∅ →+* E) x ∈ w M := (up a x).2 hx
    rw [← hy] at hx ⊢
    exact (up b y).1 hx)
  refine ⟨W, ⟨?_, fun σ x => ?_⟩, fun W' ⟨h₁, h₂⟩ => SetLike.ext fun x => ?_⟩
  · obtain ⟨L, -⟩ := one 0
    have e : W.comap (algebraMap F E) = (w L).comap (algebraMap F E) :=
      SetLike.ext fun a => hW L _ ⟨_, ((u L).restrictScalars F).commutes a⟩
    exact (isPlace_comap_iff (F := F) W).1 (e ▸ (isPlace_comap_iff (F := F) _).2 (hw L))
  · obtain ⟨L, a, b⟩ := two x (s σ x)
    rw [hW L _ a, hW L _ b]
    obtain ⟨x, rfl⟩ := a
    exact hw' L σ x
  · obtain ⟨L, x, rfl⟩ := one x
    exact (hu L W' h₁ (fun σ _ => h₂ σ _) x).trans (hW L _ ⟨x, rfl⟩).symm

end SectionsAndComplements.FunctionField₂
