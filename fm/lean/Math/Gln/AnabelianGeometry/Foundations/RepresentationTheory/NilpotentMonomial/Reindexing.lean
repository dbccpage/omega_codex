import Gln.AnabelianGeometry.Foundations.Statements.ProductFormula.Imprimitivity
noncomputable section
open Classical Polynomial Kronecker
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.Reindexing
variable {R G V : Type} [CommRing R] [Group G] [AddCommGroup V] [Module R V]
theorem reidx {ι ι' : Type} [DecidableEq ι] [DecidableEq ι'] {A : ι → Submodule R V} {B : ι' → Submodule R V} (h : DirectSum.IsInternal A) (e : ι' → ι)
    (he : Function.Bijective e) (hB : ∀ t, B t = A (e t)) : DirectSum.IsInternal B := by
  obtain rfl : B = A ∘ e := funext hB
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at h ⊢
  exact ⟨h.1.comp he.1, (he.2.iSup_comp A).trans h.2⟩
theorem st (ρ : G →* Module.End R V) {H : Subgroup G} {U : Submodule R V} (h : ∀ g ∈ H, U.map (ρ g) ≤ U) {g : G} (hg : g ∈ H) : U.map (ρ g) = U :=
  le_antisymm (h g hg) fun v hv => ⟨ρ g⁻¹ v, h _ (H.inv_mem hg) ⟨v, hv, rfl⟩, by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]⟩
theorem tr (ρ : G →* Module.End R V) {H : Subgroup G} {U : Submodule R V} (h : ∀ g ∈ H, U.map (ρ g) ≤ U) {x y : G} (e : (x : G ⧸ H) = y) :
    U.map (ρ y) = U.map (ρ x) := by
  conv_rhs => rw [← st ρ h (QuotientGroup.eq.1 e), ← Submodule.map_comp, ← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel_left]
theorem inj (ρ : G →* Module.End R V) (g : G) : Function.Injective (ρ g) :=
  ((Module.End.isUnit_iff _).1 ((Group.isUnit g).map ρ)).1
theorem bas (ρ : Representation R G V) {n : ℕ} {H : Fin n → Subgroup G} {U : Fin n → Submodule R V} (h : Im ρ H U) {κ : Fin n → Type}
    (b : ∀ i, Module.Basis (κ i) R (U i)) (y : ∀ i, G ⧸ H i → G) (hy : ∀ i x, (y i x : G ⧸ H i) = x) :
    ∃ B : Module.Basis ((x : (i : Fin n) × (G ⧸ H i)) × κ x.1) R V, ∀ x, B x = ρ (y _ x.1.2) (b _ x.2) := by
  have h2 : DirectSum.IsInternal fun x : (i : Fin n) × (G ⧸ H i) => (U x.1).map (ρ (y _ x.2)) :=
    reidx h.2 id Function.bijective_id fun x => tr ρ (h.1 _) (by rw [hy, id, QuotientGroup.out_eq'])
  refine ⟨h2.collectedBasis fun x => (b x.1).map (Submodule.equivMapOfInjective _ (inj ρ _) _), fun x => ?_⟩
  rw [DirectSum.IsInternal.collectedBasis_coe]; simp
theorem idem {ι : Type} [Fintype ι] [DecidableEq ι] (q : ι → Module.End R V) (c : R) (h1 : ∀ x y, x ≠ y → q x * q y = 0) (h2 : c • ∑ x, q x = 1) :
    DirectSum.IsInternal fun x => LinearMap.range (q x) := by
  have h3 : ∀ v, v = c • ∑ x, q x v := fun v => by
    have := congrArg (· v) h2
    simpa [LinearMap.sum_apply] using this.symm
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨fun x => ?_, eq_top_iff.2 fun v _ => ?_⟩
  · refine Disjoint.mono_right (b := _) (c := LinearMap.ker (q x)) (iSup₂_le fun y hy => ?_) (Submodule.disjoint_def.2 ?_)
    · rintro _ ⟨v, rfl⟩
      show (q x * q y) v = 0
      rw [h1 x y hy.symm]; rfl
    · rintro _ ⟨v, rfl⟩ hv
      rw [h3 (q x v), Finset.sum_eq_zero, smul_zero]
      intro y _
      by_cases e : y = x
      · subst e; exact hv
      · show (q y * q x) v = 0
        rw [h1 y x e]; rfl
  · rw [h3 v]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun x _ => Submodule.mem_iSup_of_mem x ⟨v, rfl⟩)
theorem free [IsLocalRing R] [Module.Free R V] [Module.Finite R V] (ρ : Representation R G V) {n : ℕ} {H : Fin n → Subgroup G} {U : Fin n → Submodule R V}
    (h : Im ρ H U) (i : Fin n) : ∃ e : ℕ, Nonempty (Module.Basis (Fin e) R (U i)) := by
  have h2 := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1 h.2
  have h3 : IsCompl ((U i).map (ρ ((1 : G) : G ⧸ H i).out)) _ := ⟨h2.1 ⟨i, (1 : G)⟩, codisjoint_iff.2 ((iSup_split_single (fun x : (i : Fin n) × (G ⧸ H i) => (U x.1).map (ρ x.2.out)) ⟨i, (1 : G)⟩).symm.trans h2.2)⟩
  rw [tr ρ (h.1 i) (QuotientGroup.out_eq' ((1 : G) : G ⧸ H i)).symm, st ρ (h.1 i) (H i).one_mem] at h3
  have h4 : ((U i).projectionOnto _ h3).comp (U i).subtype = LinearMap.id := by ext; simp
  have := Module.Projective.of_split _ _ h4
  have : Module.Finite R (U i) := Module.Finite.of_surjective ((U i).projectionOnto _ h3) fun v => ⟨v, by simp⟩
  have : Module.Free R (U i) := Module.free_of_flat_of_isLocalRing
  exact ⟨_, ⟨Module.finBasis R (U i)⟩⟩
theorem m0 : M1 → M0 := by
  intro h l _ G _ _ V _ _ _ ρ hG
  obtain ⟨n, H, χ, e, m, -, h⟩ := h l G hG
  obtain ⟨h1, h2⟩ := h (PadicAlgClosure₃ l) V ρ _ (inv_mul_cancel₀ (pow_ne_zero m (Nat.cast_ne_zero.2 Nat.card_pos.ne')))
  obtain ⟨U, h1, h2⟩ : ∃ U, Im ρ H U ∧ ∀ i, ∀ g ∈ H i, ∀ v ∈ U i, ∃ c : PadicAlgClosure₃ l, ρ g v = c • v := by
    refine ⟨_, h1, ?_⟩
    rintro i g hg _ ⟨v, rfl⟩
    exact ⟨_, congrArg (· v) (h2 i g hg)⟩
  choose d b using free ρ h1
  replace b := fun i => (b i).some
  obtain ⟨B, hB⟩ := bas ρ h1 b (fun _ x => x.out) fun _ x => x.out_eq'
  obtain ⟨k, ⟨ε⟩⟩ := Finite.exists_equiv_fin ((i : Fin n) × Fin (d i))
  replace ε := ε.symm
  refine ⟨k, fun j => H (ε j).1, fun j => Submodule.span _ {(b _ (ε j).2 : V)}, ⟨fun j g hg => ?_, ?_⟩, fun j => finrank_span_singleton ?_⟩
  · rw [Submodule.map_span, Set.image_singleton, Submodule.span_singleton_le_iff_mem]
    obtain ⟨c, hc⟩ := h2 _ g hg _ (b _ (ε j).2).2
    rw [hc]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · have h3 : DirectSum.IsInternal fun x => Submodule.span (PadicAlgClosure₃ l) {B x} :=
      (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2 ⟨B.linearIndependent.iSupIndep_span_singleton,
        by rw [← Submodule.span_range_eq_iSup, B.span_eq]⟩
    let E : ((t : (i : Fin n) × Fin (d i)) × (G ⧸ H t.1)) ≃ ((x : (i : Fin n) × (G ⧸ H i)) × Fin (d x.1)) :=
      ⟨fun t => ⟨⟨t.1.1, t.2⟩, t.1.2⟩, fun t => ⟨⟨t.1.1, t.2⟩, t.1.2⟩, fun _ => rfl, fun _ => rfl⟩
    refine reidx h3 _ ((Equiv.sigmaCongrLeft (β := fun t : (i : Fin n) × Fin (d i) => G ⧸ H t.1) ε).trans E).bijective fun t => ?_
    rw [Submodule.map_span, Set.image_singleton, hB]; rfl
  · exact fun h0 => (b _).ne_zero _ (Subtype.ext h0)
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.Reindexing
