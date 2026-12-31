import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.LineAutomorphismStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.AbsoluteForm.CharacterNormalisedAtPlace

noncomputable section
namespace ProPGrothendieck.Birational₂
open IntermediateField Topology
theorem continuous_of_eventually_apply_eq {G E Ω : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Field E] [Field Ω] [Algebra E Ω] (f : G →* (Ω ≃ₐ[E] Ω)) (h : ∀ x, ∀ᶠ g in 𝓝 1, f g x = x) : Continuous f := by
  refine continuous_of_continuousAt_one f fun s hs => ?_
  rw [map_one] at hs
  obtain ⟨M, _, hM⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 hs
  let b := Module.finBasis E M
  refine (Filter.eventually_all.2 fun i => h (b i)).mono fun g k => hM fun x => ?_
  exact LinearMap.congr_fun (b.ext (f₁ := (f g).toLinearMap ∘ₗ M.val.toLinearMap) (f₂ := M.val.toLinearMap) k) x
theorem tw_st {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω] [Algebra.IsAlgebraic E Ω] (x : Ω) : ∀ᶠ g : Ω ≃ₐ[E] Ω in 𝓝 1, g x = x :=
  (stabilizer_isOpen_of_isIntegral x).mem_nhds (one_mem (MulAction.stabilizer (Ω ≃ₐ[E] Ω) x))
section
variable {F E Ω F' E' Ω' : Type} [Field F] [Field E] [Field Ω] [Algebra F Ω] [Algebra E Ω] [Algebra F E] [IsScalarTower F E Ω] [Algebra.IsAlgebraic F Ω]
  [Field F'] [Field E'] [Field Ω'] [Algebra F' Ω'] [Algebra E' Ω'] [Algebra.IsAlgebraic F' Ω'] (α : (Ω ≃ₐ[F] Ω) ≃ₜ* (Ω' ≃ₐ[F'] Ω'))
theorem tw_hom (h : ∀ g, (∀ y, g (algebraMap E Ω y) = algebraMap E Ω y) → ∀ y, α g (algebraMap E' Ω' y) = algebraMap E' Ω' y) :
    ∃ β : (Ω ≃ₐ[E] Ω) →* (Ω' ≃ₐ[E'] Ω'), Continuous β ∧ ∀ s x, β s x = α (s.restrictScalars F) x := by
  have : Algebra.IsAlgebraic E Ω := .tower_top (K := F) E
  let ι : (Ω ≃ₐ[E] Ω) →* (Ω ≃ₐ[F] Ω) := ⟨⟨fun s => s.restrictScalars F, rfl⟩, fun _ _ => rfl⟩
  have c : Filter.Tendsto (fun s => α (ι s)) (𝓝 1) (𝓝 1) := (α.continuous.comp (continuous_of_eventually_apply_eq ι tw_st)).tendsto' _ _ (by simp)
  exact ⟨⟨⟨fun s => .ofRingEquiv (f := (α (ι s)).toRingEquiv) (h _ s.commutes), AlgEquiv.ext fun x => by simp⟩, fun _ _ => AlgEquiv.ext fun x => by simp⟩, continuous_of_eventually_apply_eq _ fun x => c.eventually (tw_st x), fun _ _ => rfl⟩
theorem tw_iso [Algebra F' E'] [IsScalarTower F' E' Ω'] (h : ∀ g, (∀ y, g (algebraMap E Ω y) = algebraMap E Ω y) ↔ ∀ y, α g (algebraMap E' Ω' y) = algebraMap E' Ω' y) :
    ∃ β : (Ω ≃ₐ[E] Ω) ≃ₜ* (Ω' ≃ₐ[E'] Ω'), ∀ s x, β s x = α (s.restrictScalars F) x := by
  obtain ⟨β, c, e⟩ := tw_hom α fun g => (h g).1
  obtain ⟨γ, c', e'⟩ := tw_hom α.symm fun g k => (h _).2 (by simpa using k)
  refine ⟨⟨β.toMulEquiv γ (by ext s x; simp [e', show (β s).restrictScalars F' = _ from AlgEquiv.ext (e s)]) (by ext s x; simp [e, show (γ s).restrictScalars F = _ from AlgEquiv.ext (e' s)]), c, c'⟩, e⟩
end
theorem tw_fg {k k' Ω : Type} [Field k] [Field k'] [Field Ω] [Algebra k Ω] [Algebra k' Ω] {F : IntermediateField k' Ω} (f : F.FG) (M : IntermediateField F Ω) [FiniteDimensional F M]
    {N : IntermediateField k Ω} (e : ∀ x, x ∈ N ↔ x ∈ M) (K : IntermediateField k Ω) [FiniteDimensional k K] (l : K ≤ N) (r : ∀ c, algebraMap k' Ω c ∈ K) : N.FG := by
  classical
  obtain ⟨T, hT⟩ := f
  obtain ⟨B, hB⟩ : M.FG := essFiniteType_iff.1 inferInstance
  obtain ⟨R, rfl⟩ : K.FG := essFiniteType_iff.1 inferInstance
  refine ⟨R ∪ T ∪ B, le_antisymm (adjoin_le_iff.2 ?_) fun x m => ?_⟩
  · simp only [Finset.coe_union, Set.union_subset_iff]
    exact ⟨⟨adjoin_le_iff.1 l, fun x m => (e x).2 (M.algebraMap_mem ⟨x, hT.le (subset_adjoin _ _ m)⟩)⟩, fun x m => (e x).2 (hB.le (subset_adjoin _ _ m))⟩
  have a := subset_adjoin k (↑(R ∪ T ∪ B) : Set Ω)
  generalize adjoin k (↑(R ∪ T ∪ B) : Set Ω) = P at a
  simp only [Finset.coe_union, Set.union_subset_iff] at a
  refine (Subfield.closure_le (t := P.toSubfield)).2 (Set.union_subset ?_ a.2) (hB.ge ((e x).1 m))
  rintro _ ⟨y, rfl⟩
  refine (Subfield.closure_le (t := P.toSubfield)).2 (Set.union_subset ?_ a.1.2) (hT.ge y.2)
  rintro _ ⟨c, rfl⟩
  exact adjoin_le_iff.2 a.1.1 (r c)
theorem tw_gal (X : Fd) : IsGalois X.F X.Ω :=
  have : IsAlgClosure X.F X.Ω := ⟨inferInstance, inferInstance⟩
  {}
theorem tw_loc {X Y : Fd} (α : X.G ≃ₜ* Y.G) (P : P4 X.L) (t : LiesOverConstantIsoNearOne α) : ∃ (θ : Y.Ω ≃+* X.Ω) (S : Finset X.Ω), ∀ g : X.G, (∀ x ∈ S, g x = x) → ∀ x, θ (α g x) = g (θ x) := by
  obtain ⟨τ, S, t⟩ := t
  have := tw_gal X
  have := tw_gal Y
  let E := adjoin X.F (S : Set X.Ω)
  have : FiniteDimensional X.F E := finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  replace t g (m : g ∈ E.fixingSubgroup) := t g fun x k => m ⟨x, subset_adjoin _ _ k⟩
  let U := E.fixingSubgroup.comap α.symm.toMonoidHom
  have o : IsOpen (U : Set Y.G) := E.fixingSubgroup_isOpen.preimage α.symm.continuous
  have hU g : α g ∈ U ↔ g ∈ E.fixingSubgroup := show α.symm (α g) ∈ E.fixingSubgroup ↔ _ by rw [α.symm_apply_apply]
  let M := fixedField U
  have hM : M.fixingSubgroup = U := InfiniteGalois.fixingSubgroup_fixedField ⟨U, U.isClosed_of_isOpen o⟩
  have : FiniteDimensional Y.F M := (InfiniteGalois.isOpen_iff_finite M).1 (hM ▸ o)
  have em (x : X.kb) : (τ x).1 ∈ M ↔ x.1 ∈ E := by
    refine ⟨fun m => ?_, fun m => (mem_fixedField_iff _ _).2 (α.surjective.forall.2 fun g k => (t _ ((hU g).1 k) x x ((hU g).1 k ⟨_, m⟩).symm).symm)⟩
    rw [← InfiniteGalois.fixedField_fixingSubgroup E, mem_fixedField_iff]
    intro g k
    have := t g k x ⟨g x, mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 x.2).algHom (g.restrictScalars X.L).toAlgHom)⟩ rfl
    rw [(mem_fixedField_iff _ _).1 m (α g) ((hU g).2 k)] at this
    exact congrArg Subtype.val (τ.injective (Subtype.ext this))
  let ρ : X.kb →+* Y.Ω := (algebraMap Y.kb Y.Ω).comp τ
  let : Algebra X.L Y.Ω := (ρ.comp (algebraMap X.L X.kb)).toAlgebra
  let ψ : X.kb →ₐ[X.L] Y.Ω := ⟨ρ, fun _ => rfl⟩
  let ψ' : X.kb →ₐ[X.L] algebraicClosure X.L Y.Ω := ψ.codRestrict (algebraicClosure X.L Y.Ω).toSubalgebra fun x => mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic x).algHom ψ)
  have : IsAlgClosed X.kb := IsAlgClosure.isAlgClosed X.L
  have bj : Function.Bijective ψ' := IsAlgClosed.ringHom_bijective_of_isIntegral ψ'.toRingHom (.tower_top (algebraMap X.L X.kb) _ (by
    rw [show ψ'.toRingHom.comp _ = _ from ψ'.comp_algebraMap]; exact Algebra.IsIntegral.isIntegral))
  let E₁ := E.restrictScalars X.L
  let M₁ : IntermediateField X.L Y.Ω := M.toSubfield.toIntermediateField fun c => (em _).2 (E₁.algebraMap_mem c)
  have f₁ : E₁.FG := tw_fg X.fg E (fun _ => .rfl) ⊥ bot_le (IntermediateField.algebraMap_mem _)
  obtain ⟨K, l, _, hK⟩ := ProPGrothendieck.NumberFieldCase₂.W.exists_finiteDimensional_algebraic_subfield_of_fg f₁
  let κ := ψ.comp (inclusion (le_algebraicClosure X.L X.Ω K))
  have := κ.equivFieldRange.toLinearEquiv.finiteDimensional
  have f₂ : M₁.FG := tw_fg Y.fg M (fun _ => .rfl) κ.fieldRange (by rintro _ ⟨x, rfl⟩; exact (em _).2 (l x.2)) fun c => by
    obtain ⟨x, hx⟩ := τ.surjective (algebraMap Y.L Y.kb c)
    exact ⟨⟨x, hK _ ((em x).1 (hx ▸ M.algebraMap_mem (algebraMap Y.L Y.F c))) (mem_algebraicClosure_iff.1 x.2)⟩, congrArg Subtype.val hx⟩
  let : Algebra X.F E₁ := ((algebraMap X.F X.Ω).codRestrict E₁ E.algebraMap_mem).toAlgebra
  have : IsScalarTower X.F E₁ X.Ω := .of_algebraMap_eq fun _ => rfl
  let : Algebra Y.F M₁ := ((algebraMap Y.F Y.Ω).codRestrict M₁ M.algebraMap_mem).toAlgebra
  have : IsScalarTower Y.F M₁ Y.Ω := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic E₁ X.Ω := .tower_top (K := X.F) _
  have : Algebra.IsAlgebraic M₁ Y.Ω := .tower_top (K := Y.F) _
  obtain ⟨β, hβ⟩ := tw_iso (E := E₁) (E' := M₁) α fun g => show g ∈ E.fixingSubgroup ↔ α g ∈ M.fixingSubgroup by rw [hM, hU]
  obtain ⟨θ, -, hθ⟩ := P _ _ E₁ M₁ (AlgEquiv.ofBijective ψ' bj).symm β f₁ f₂ (fun z => Y.tr (trdeg_eq_zero_iff.2 ⟨fun y => by
    obtain ⟨x, hx⟩ := bj.2 ⟨y, mem_algebraicClosure_iff.2 (((trdeg_eq_zero_iff.1 z).1 (algebraMap _ _ y)).algHom M₁.val)⟩
    exact isAlgebraic_iff.2 (mem_algebraicClosure_iff.1 ((show (τ x).1 = y from congrArg Subtype.val hx) ▸ (τ x).2))⟩)) fun s x y k => by
      obtain ⟨a, rfl⟩ := (AlgEquiv.ofBijective ψ' bj).surjective x
      let b : X.kb := ⟨s a, mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 a.2).algHom (s.restrictScalars X.L).toAlgHom)⟩
      obtain rfl : y = AlgEquiv.ofBijective ψ' bj b := Subtype.ext (k.trans ((hβ _ _).trans (t (s.restrictScalars X.F) s.commutes a b rfl).symm))
      simp only [AlgEquiv.symm_apply_apply]
      rfl
  refine ⟨θ, S, fun g k x => ?_⟩
  have m : g ∈ E.fixingSubgroup := (le_iff_le (_root_.fixingSubgroup X.G (S : Set X.Ω)) E).1 (adjoin_le_iff.2 fun x m => (mem_fixedField_iff _ _).2 fun _ k => k ⟨x, m⟩) (show g ∈ _root_.fixingSubgroup _ (S : Set X.Ω) from fun x => k _ x.2)
  exact (congrArg θ (hβ (.ofRingEquiv (f := g.toRingEquiv) m) x)).symm.trans (hθ _ x)
theorem tw_of : Z0 → FieldIsoOfConstantIsoNearOne := by
  classical
  intro z X Y α P _ _ t
  have := tw_gal X
  have := tw_gal Y
  obtain ⟨θ, S, h⟩ := tw_loc α P t
  have a (g : X.G) (x) : θ.symm (g x) = α g (θ.symm x) := by
    have := z X (((θ.symm.trans (α g).toRingEquiv).trans θ).trans g.symm.toRingEquiv) (S ∪ S.image g.symm) fun u _ k x => by
      obtain ⟨y, rfl⟩ := θ.surjective x
      have e := h (g * u * g⁻¹) (fun x m => by simp [k (g.symm x) (by simp [m])]) (α g y)
      rw [← h u fun x m => k x (by simp [m])]
      rw [map_mul, map_mul, map_inv] at e
      simp only [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply] at e
      simp [e]
    rw [θ.symm_apply_eq, ← g.eq_symm_apply]
    exact (RingEquiv.congr_fun this x).symm
  have f (Z : Fd) (x : Z.Ω) : x ∈ Z.F ↔ ∀ g : Z.G, g x = x := by
    have := tw_gal Z
    rw [← InfiniteGalois.mem_range_algebraMap_iff_fixed]
    exact ⟨fun m => ⟨⟨x, m⟩, rfl⟩, fun ⟨y, e⟩ => e ▸ y.2⟩
  refine ⟨θ.symm, ⟨fun x => ?_, a⟩, fun η k => RingEquiv.ext fun x => θ.eq_symm_apply.2 (RingEquiv.congr_fun (z X (η.trans θ) ∅ fun g _ _ x => ?_) x)⟩
  · simp only [f, α.surjective.forall, ← a, θ.symm.injective.eq_iff]
  · exact θ.symm.injective (by simp [a, k.2])
end ProPGrothendieck.Birational₂
