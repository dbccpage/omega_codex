import Gln.ArtinConjecture.GaloisFields.Families.Approximation.SimplicityTransport
set_option autoImplicit false
open Filter Topology Polynomial Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.f7_73r
open ArtinGalois.Fam ArtinGaloisProofs.F8F_rec
open DworkFamily.St (Ql AbsGaloisRat)
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type} (C : Cx D c H)

def generatorsExplicitRank {L : Type} [Field L] (y : bT D c →+* L) (i r : ℕ) : H ⊕ {g : AbsGaloisRat // GalK D g} → Matrix (Fin r) (Fin r) L :=
  Sum.elim (fun h => matrixAtPointOfRanks y r r fun n => C.opH n h i) (fun g => matrixAtPointOfRanks y r r fun n => C.opG n g.1 i)

def ExplicitRankBoundaries {L : Type} [Field L] (y : bT D c →+* L) (R : ℕ → ℕ) : ∀ i : ℕ, Submodule L (Fin (R i) → L)
  | 0 => ⊥
  | j + 1 => LinearMap.range (matrixAtPointOfRanks y (R j) (R (j + 1)) fun n => C.d n j).mulVecLin

def UnobstructedAtRanks {L : Type} [Field L] (y : bT D c →+* L) (R : ℕ → ℕ) (β : ℕ) : Prop :=
  ∃ P : FreeAlgebra L (H ⊕ {g : AbsGaloisRat // GalK D g}),
    (∀ x ∈ GenEigenvectorsExplicitRank C y β (R β) (R (β + 1)) (ExplicitRankBoundaries C y R β), x ∉ ExplicitRankBoundaries C y R β →
      FreeAlgebra.lift L (generatorsExplicitRank C y β (R β)) P *ᵥ x ∉ ExplicitRankBoundaries C y R β) ∧
    ∀ x ∈ GenEigenvectorsExplicitRank C y (β + 1) (R (β + 1)) (R (β + 2)) (ExplicitRankBoundaries C y R (β + 1)),
      FreeAlgebra.lift L (generatorsExplicitRank C y (β + 1) (R (β + 1))) P *ᵥ x ∈ ExplicitRankBoundaries C y R (β + 1)

theorem unobstructed_iff_unobstructedAtRanks {L : Type} [Field L] (y : bT D c →+* L) (β : ℕ) :
    C.IsUnobstructed₂ β y ↔ C.Simple β y ∧ (∀ g, GalK D g → InvAt g y) ∧
      UnobstructedAtRanks C y (fun i => rankAtPoint y fun n => C.rk n i) β := by
  cases β <;> exact Iff.rfl

section tr
variable {k L : Type} [Field k] [Field L] (e : k ≃+* L)

theorem free_map (y : bT D c →+* k) (R : ℕ → ℕ) (P : FreeAlgebra L (H ⊕ {g : AbsGaloisRat // GalK D g})) :
    ∃ P' : FreeAlgebra k (H ⊕ {g : AbsGaloisRat // GalK D g}), ∀ i,
      FreeAlgebra.lift L (generatorsExplicitRank C ((e : k →+* L).comp y) i (R i)) P =
        (FreeAlgebra.lift k (generatorsExplicitRank C y i (R i)) P').map e := by
  induction P using FreeAlgebra.induction with
  | grade0 r =>
    refine ⟨algebraMap k _ (e.symm r), fun i => ?_⟩
    rw [AlgHom.commutes, AlgHom.commutes]
    ext a b
    simp [Matrix.algebraMap_matrix_apply]
    split_ifs <;> simp
  | grade1 x =>
    refine ⟨FreeAlgebra.ι k x, fun i => ?_⟩
    rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
    cases x <;> rfl
  | mul a b ha hb =>
    obtain ⟨a', ha'⟩ := ha
    obtain ⟨b', hb'⟩ := hb
    exact ⟨a' * b', fun i => by rw [map_mul, map_mul, ha', hb', Matrix.map_mul]⟩
  | add a b ha hb =>
    obtain ⟨a', ha'⟩ := ha
    obtain ⟨b', hb'⟩ := hb
    exact ⟨a' + b', fun i => by rw [map_add, map_add, ha', hb', Matrix.map_add _ (map_add e)]⟩

theorem unobstructed_clause_transport {r r' : ℕ} (G1 : Set (Fin r → k)) (G1' : Set (Fin r → L)) (B1 : Submodule k (Fin r → k))
    (B1' : Submodule L (Fin r → L)) (G2 : Set (Fin r' → k)) (G2' : Set (Fin r' → L))
    (B2 : Submodule k (Fin r' → k)) (B2' : Submodule L (Fin r' → L))
    (hG1 : ∀ v, v ∈ G1' ↔ e.symm ∘ v ∈ G1) (hB1 : ∀ v, v ∈ B1' ↔ e.symm ∘ v ∈ B1)
    (hG2 : ∀ v, v ∈ G2' ↔ e.symm ∘ v ∈ G2) (hB2 : ∀ v, v ∈ B2' ↔ e.symm ∘ v ∈ B2)
    (E1 : Matrix (Fin r) (Fin r) k) (E2 : Matrix (Fin r') (Fin r') k)
    (h1 : ∀ x ∈ G1', x ∉ B1' → E1.map e *ᵥ x ∉ B1') (h2 : ∀ x ∈ G2', E2.map e *ᵥ x ∈ B2') :
    (∀ x ∈ G1, x ∉ B1 → E1 *ᵥ x ∉ B1) ∧ ∀ x ∈ G2, E2 *ᵥ x ∈ B2 := by
  have hse : ∀ {a : ℕ} (w : Fin a → k), e.symm ∘ (e ∘ w) = w := fun w => by funext i; simp
  refine ⟨fun x hx hxB => ?_, fun x hx => ?_⟩
  · have hx' : e ∘ x ∈ G1' := by rw [hG1, hse]; exact hx
    have hxB' : e ∘ x ∉ B1' := by rw [hB1, hse]; exact hxB
    have := h1 _ hx' hxB'
    rw [mulVec_map_comp, hB1, hse] at this
    exact this
  · have hx' : e ∘ x ∈ G2' := by rw [hG2, hse]; exact hx
    have := h2 _ hx'
    rw [mulVec_map_comp, hB2, hse] at this
    exact this

theorem mem_coboundaries_comp_iff (y : bT D c →+* k) (R : ℕ → ℕ) (i : ℕ) (v : Fin (R i) → L) :
    v ∈ ExplicitRankBoundaries C ((e : k →+* L).comp y) R i ↔ e.symm ∘ v ∈ ExplicitRankBoundaries C y R i := by
  cases i with
  | zero =>
    change v ∈ (⊥ : Submodule L _) ↔ e.symm ∘ v ∈ (⊥ : Submodule k _)
    rw [Submodule.mem_bot, Submodule.mem_bot, comp_eq_zero_iff e]
  | succ j => exact range_comp e _ v

theorem unobstructedAtRanks_comp (y : bT D c →+* k) (R : ℕ → ℕ) (β : ℕ) (h : UnobstructedAtRanks C ((e : k →+* L).comp y) R β) :
    UnobstructedAtRanks C y R β := by
  obtain ⟨P, h1, h2⟩ := h
  obtain ⟨P', hP'⟩ := free_map C e y R P
  refine ⟨P', unobstructed_clause_transport e _ _ _ _ _ _ _ _
    (mem_genEigenvectorsExplicitRank_comp_iff C e y β _ _ _ _ (mem_coboundaries_comp_iff C e y R β)) (mem_coboundaries_comp_iff C e y R β)
    (mem_genEigenvectorsExplicitRank_comp_iff C e y (β + 1) _ _ _ _ (mem_coboundaries_comp_iff C e y R (β + 1))) (mem_coboundaries_comp_iff C e y R (β + 1)) _ _ ?_ ?_⟩
  · intro x hx hxB
    rw [← hP' β]; exact h1 x hx hxB
  · intro x hx
    rw [← hP' (β + 1)]; exact h2 x hx

theorem unobstructed_of_comp_equiv (y : bT D c →+* k) (β : ℕ) (h : C.IsUnobstructed₂ β ((e : k →+* L).comp y)) : C.IsUnobstructed₂ β y := by
  rw [unobstructed_iff_unobstructedAtRanks] at h ⊢
  obtain ⟨hs, hinv, hu⟩ := h
  refine ⟨simple_of_equiv C e y β hs, fun g hg t t' ht => e.injective (hinv g hg t t' ht), ?_⟩
  have hR : (fun i => rankAtPoint ((e : k →+* L).comp y) fun n => C.rk n i) = fun i => rankAtPoint y fun n => C.rk n i :=
    funext fun i => rankAtPoint_comp_fieldHom₂ _ _ _
  rw [hR] at hu
  exact unobstructedAtRanks_comp C e y _ β hu
end tr

end ArtinGaloisProofs.f7_73r
