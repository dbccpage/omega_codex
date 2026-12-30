import Gln.ArtinConjecture.GaloisFields.Statements.Families.CommutativeAlgebraLemmas
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.OccurrenceByKernel
import Gln.ArtinConjecture.GaloisFields.Families.EigenSystemBounds.CharacterValueField
import Gln.ArtinConjecture.GaloisFields.Families.Approximation.EtaleSections
import Gln.ArtinConjecture.GaloisFields.Families.Approximation.ConvergentSequences
set_option autoImplicit false
open Filter Topology Polynomial Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.f7_73r
open ArtinGalois.Fam ArtinGaloisProofs.F8F_rec
open DworkFamily.St (Ql)
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type} (C : Cx D c H)

def GenEigenvectorsExplicitRank {L : Type} [Field L] (y : bT D c →+* L) (i r q : ℕ) (Bm : Submodule L (Fin r → L)) : Set (Fin r → L) :=
  {x | x ∈ LinearMap.ker (matrixAtPointOfRanks y r q fun n => C.d n i).mulVecLin ∧
    ∀ t : bT D c, ∃ k : ℕ, (matrixAtPointOfRanks y r r (fun n => C.opT n (t.at n) i) - y t • (1 : Matrix _ _ L)) ^ k *ᵥ x ∈ Bm}

def HeckeOperatorsExplicitRank {L : Type} [Field L] (y : bT D c →+* L) (i r : ℕ) : Set (Matrix (Fin r) (Fin r) L) :=
  Set.range fun h : H => matrixAtPointOfRanks y r r fun n => C.opH n h i

theorem simple3_iff {L : Type} [Field L] (y : bT D c →+* L) (β : ℕ) :
    (∀ f : Module.End L (Fin (rankAtPoint y fun n => C.rk n β) → L),
      (∀ x ∈ GEy y C.rk C.d C.opT β, f x ∈ GEy y C.rk C.d C.opT β) → (∀ x ∈ BoundariesAtPoint₂ y C.rk C.d β, f x ∈ BoundariesAtPoint₂ y C.rk C.d β) →
      ∃ m ∈ Submodule.span L (Set.range fun h : H => C.hY y h β),
        ∀ x ∈ GEy y C.rk C.d C.opT β, m *ᵥ x - f x ∈ BoundariesAtPoint₂ y C.rk C.d β) ↔
    SimpleSpanningCondition (GenEigenvectorsExplicitRank C y β (rankAtPoint y fun n => C.rk n β) (rankAtPoint y fun n => C.rk n (β + 1)) (BoundariesAtPoint₂ y C.rk C.d β))
      (BoundariesAtPoint₂ y C.rk C.d β) (HeckeOperatorsExplicitRank C y β (rankAtPoint y fun n => C.rk n β)) := Iff.rfl

section tr
variable {k L : Type} [Field k] [Field L] (e : k ≃+* L)

theorem comp_eq_zero_iff {a : ℕ} (w : Fin a → L) : w = 0 ↔ e.symm ∘ w = 0 := by
  constructor
  · rintro rfl; funext i; simp
  · intro h; funext i; have := congrFun h i; simpa using this

theorem mem_genEigenvectorsExplicitRank_comp_iff (y : bT D c →+* k) (i r q : ℕ) (Bm : Submodule k (Fin r → k)) (Bm' : Submodule L (Fin r → L))
    (hB : ∀ v, v ∈ Bm' ↔ e.symm ∘ v ∈ Bm) (v : Fin r → L) :
    v ∈ GenEigenvectorsExplicitRank C ((e : k →+* L).comp y) i r q Bm' ↔ e.symm ∘ v ∈ GenEigenvectorsExplicitRank C y i r q Bm := by
  have hM : ∀ t : bT D c, (matrixAtPointOfRanks ((e : k →+* L).comp y) r r (fun n => C.opT n (t.at n) i) -
      ((e : k →+* L).comp y) t • (1 : Matrix (Fin r) (Fin r) L)) =
      (matrixAtPointOfRanks y r r (fun n => C.opT n (t.at n) i) - y t • (1 : Matrix (Fin r) (Fin r) k)).map e := by
    intro t; ext a b
    simp [matrixAtPointOfRanks_comp, Matrix.one_apply, apply_ite e]
  have hp : ∀ (M : Matrix (Fin r) (Fin r) k) (j : ℕ), M.map e ^ j = (M ^ j).map e := fun M j =>
    (map_pow (e : k →+* L).mapMatrix M j).symm
  simp only [GenEigenvectorsExplicitRank, Set.mem_setOf_eq, LinearMap.mem_ker, Matrix.mulVecLin_apply, hM, hp]
  rw [matrixAtPointOfRanks_comp]
  simp only [RingEquiv.coe_toRingHom]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun t => ?_⟩
    · rw [← symm_mulVec_map e]; exact (comp_eq_zero_iff e _).mp h1
    · obtain ⟨j, hj⟩ := h2 t
      exact ⟨j, by rw [← symm_mulVec_map e]; exact (hB _).mp hj⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, fun t => ?_⟩
    · rw [comp_eq_zero_iff e, symm_mulVec_map e]; exact h1
    · obtain ⟨j, hj⟩ := h2 t
      exact ⟨j, by rw [hB, symm_mulVec_map e]; exact hj⟩

theorem map_symm_mem_heckeOperatorsExplicitRank (y : bT D c →+* k) (i r : ℕ) :
    ∀ m ∈ HeckeOperatorsExplicitRank C ((e : k →+* L).comp y) i r, m.map e.symm ∈ HeckeOperatorsExplicitRank C y i r := by
  rintro m ⟨h, rfl⟩
  refine ⟨h, ?_⟩
  dsimp only
  rw [matrixAtPointOfRanks_comp]
  ext a b
  simp

theorem range_comp {a s : ℕ} (A : Matrix (Fin a) (Fin s) k) (v : Fin a → L) :
    v ∈ LinearMap.range (A.map e).mulVecLin ↔ e.symm ∘ v ∈ LinearMap.range A.mulVecLin := by
  simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨z, rfl⟩; exact ⟨e.symm ∘ z, (symm_mulVec_map e A z).symm⟩
  · rintro ⟨w, hw⟩
    refine ⟨e ∘ w, ?_⟩
    rw [mulVec_map_comp, hw]; funext i; simp

theorem simple_of_equiv (y : bT D c →+* k) (β : ℕ) (h : C.Simple β ((e : k →+* L).comp y)) : C.Simple β y := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun i hi hO => h1 i hi ((occurs_comp_iff C (e : k →+* L) y i).mpr hO), (occurs_comp_iff C (e : k →+* L) y β).mp h2, ?_⟩
  rw [simple3_iff] at h3 ⊢
  cases β with
  | zero =>
    change SimpleSpanningCondition (GenEigenvectorsExplicitRank C _ 0 _ _ ⊥) ⊥ (HeckeOperatorsExplicitRank C _ 0 _) at h3
    change SimpleSpanningCondition (GenEigenvectorsExplicitRank C _ 0 _ _ ⊥) ⊥ (HeckeOperatorsExplicitRank C _ 0 _)
    rw [rankAtPoint_comp_fieldHom₂, rankAtPoint_comp_fieldHom₂] at h3
    exact simpleSpanningCondition_transport e _ _ ⊥ ⊥ _ _ (mem_genEigenvectorsExplicitRank_comp_iff C e y 0 _ _ ⊥ ⊥ (fun v => by
      rw [Submodule.mem_bot, Submodule.mem_bot, comp_eq_zero_iff e])) (fun v => by
      rw [Submodule.mem_bot, Submodule.mem_bot, comp_eq_zero_iff e]) (map_symm_mem_heckeOperatorsExplicitRank C e y 0 _) h3
  | succ j =>
    change SimpleSpanningCondition (GenEigenvectorsExplicitRank C _ (j + 1) _ _ (LinearMap.range (matrixAtPointOfRanks _ (rankAtPoint _ fun n => C.rk n j) _ fun n => C.d n j).mulVecLin))
      (LinearMap.range (matrixAtPointOfRanks _ (rankAtPoint _ fun n => C.rk n j) _ fun n => C.d n j).mulVecLin) (HeckeOperatorsExplicitRank C _ (j + 1) _) at h3
    change SimpleSpanningCondition (GenEigenvectorsExplicitRank C _ (j + 1) _ _ (LinearMap.range (matrixAtPointOfRanks _ (rankAtPoint _ fun n => C.rk n j) _ fun n => C.d n j).mulVecLin))
      (LinearMap.range (matrixAtPointOfRanks _ (rankAtPoint _ fun n => C.rk n j) _ fun n => C.d n j).mulVecLin) (HeckeOperatorsExplicitRank C _ (j + 1) _)
    rw [rankAtPoint_comp_fieldHom₂, rankAtPoint_comp_fieldHom₂, rankAtPoint_comp_fieldHom₂, matrixAtPointOfRanks_comp] at h3
    exact simpleSpanningCondition_transport e _ _ _ _ _ _ (mem_genEigenvectorsExplicitRank_comp_iff C e y (j + 1) _ _ _ _ (range_comp e _)) (range_comp e _)
      (map_symm_mem_heckeOperatorsExplicitRank C e y (j + 1) _) h3
end tr

end ArtinGaloisProofs.f7_73r
