import Mathlib

namespace PadicSections
namespace G

section
variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

def LfJ (de : E) : Subgroup E := (Subgroup.normalClosure ({de} : Set E)).topologicalClosure

instance LfJ_normal (de : E) : (LfJ de).Normal := by
  unfold LfJ; exact Subgroup.is_normal_topologicalClosure _

def ClosedLowerCentralSeries (de : E) : ℕ → Subgroup E
  | 0 => LfJ de
  | k + 1 => (⁅ClosedLowerCentralSeries de k, LfJ de⁆).topologicalClosure

theorem closedLowerCentralSeries_normal₂ (de : E) : ∀ k, (ClosedLowerCentralSeries de k).Normal
  | 0 => LfJ_normal de
  | k + 1 => by
    have := closedLowerCentralSeries_normal₂ de k
    exact Subgroup.is_normal_topologicalClosure _

instance ClosedLowerCentralSeries_inst (de : E) (k : ℕ) : (ClosedLowerCentralSeries de k).Normal := closedLowerCentralSeries_normal₂ de k

theorem closedLowerCentralSeries_closed (de : E) : ∀ k, IsClosed (ClosedLowerCentralSeries de k : Set E)
  | 0 => Subgroup.isClosed_topologicalClosure _
  | _ + 1 => Subgroup.isClosed_topologicalClosure _

theorem closedLowerCentralSeries_succ_le (de : E) (k : ℕ) : ClosedLowerCentralSeries de (k + 1) ≤ ClosedLowerCentralSeries de k := by
  show (⁅ClosedLowerCentralSeries de k, LfJ de⁆).topologicalClosure ≤ ClosedLowerCentralSeries de k
  apply Subgroup.topologicalClosure_minimal
  · exact Subgroup.commutator_le_left _ _
  · exact closedLowerCentralSeries_closed de k

theorem closedLowerCentralSeries_le_J (de : E) : ∀ k, ClosedLowerCentralSeries de k ≤ LfJ de
  | 0 => le_rfl
  | k + 1 => (closedLowerCentralSeries_succ_le de k).trans (closedLowerCentralSeries_le_J de k)

def LowerCentralReductionSucc (de : E) (k : ℕ) : E ⧸ ClosedLowerCentralSeries de (k + 1) →* E ⧸ ClosedLowerCentralSeries de k :=
  QuotientGroup.map _ _ (MonoidHom.id E) (fun _ hx => closedLowerCentralSeries_succ_le de k hx)

def LowerCentralReduction (de : E) (k : ℕ) : E ⧸ ClosedLowerCentralSeries de k →* E ⧸ LfJ de :=
  QuotientGroup.map _ _ (MonoidHom.id E) (fun _ hx => closedLowerCentralSeries_le_J de k hx)

end

def LfZ {G : Type} [Group G] [TopologicalSpace G] (x : G) : Set G :=
  closure (Subgroup.zpowers x : Set G)

end G
end PadicSections

open scoped commutatorElement

namespace PadicSections
namespace G

section
variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

theorem closedLowerCentralSeries_comm_le (de : E) (k : ℕ) : ⁅ClosedLowerCentralSeries de k, ClosedLowerCentralSeries de k⁆ ≤ ClosedLowerCentralSeries de (k + 1) :=
  (Subgroup.commutator_mono le_rfl (closedLowerCentralSeries_le_J de k)).trans (Subgroup.le_topologicalClosure _)

abbrev LowerCentralGradedQuotient (de : E) (k : ℕ) : Type :=
  ↥(ClosedLowerCentralSeries de k) ⧸ (ClosedLowerCentralSeries de (k + 1)).subgroupOf (ClosedLowerCentralSeries de k)

theorem lowerCentralGradedQuotient_comm (de : E) (k : ℕ) (a b : LowerCentralGradedQuotient de k) : a * b = b * a := by
  induction a using QuotientGroup.induction_on with
  | H x =>
  induction b using QuotientGroup.induction_on with
  | H y =>
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq, Subgroup.mem_subgroupOf]
  have h : (((x * y)⁻¹ * (y * x) : ↥(ClosedLowerCentralSeries de k)) : E) = ⁅(y : E)⁻¹, (x : E)⁻¹⁆ := by
    simp [commutatorElement_def, mul_assoc]
  rw [h]
  exact closedLowerCentralSeries_comm_le de k (Subgroup.commutator_mem_commutator (inv_mem y.2) (inv_mem x.2))

instance LowerCentralGradedQuotient_commGroup (de : E) (k : ℕ) : CommGroup (LowerCentralGradedQuotient de k) :=
  { (inferInstance : Group (LowerCentralGradedQuotient de k)) with mul_comm := lowerCentralGradedQuotient_comm de k }

abbrev LfM (de : E) (k : ℕ) : Type := Additive (LowerCentralGradedQuotient de k)

def LowerCentralConjugation (de : E) (k : ℕ) (g : E) : ClosedLowerCentralSeries de k →* ClosedLowerCentralSeries de k where
  toFun x := ⟨g * x * g⁻¹, (closedLowerCentralSeries_normal₂ de k).conj_mem _ x.2 g⟩
  map_one' := by ext; simp
  map_mul' x y := by ext; simp [mul_assoc]

def GradedQuotientConjugation (de : E) (k : ℕ) (g : E) : LowerCentralGradedQuotient de k →* LowerCentralGradedQuotient de k :=
  QuotientGroup.map _ _ (LowerCentralConjugation de k g) (fun x hx => by
    simp only [Subgroup.mem_comap, Subgroup.mem_subgroupOf] at hx ⊢
    exact (closedLowerCentralSeries_normal₂ de (k + 1)).conj_mem _ hx g)

theorem gradedQuotientConjugation_mk (de : E) (k : ℕ) (g : E) (x : ClosedLowerCentralSeries de k) :
    GradedQuotientConjugation de k g (QuotientGroup.mk x) = QuotientGroup.mk (LowerCentralConjugation de k g x) := rfl

instance LfM_act (de : E) (k : ℕ) : DistribMulAction E (LfM de k) where
  smul g m := Additive.ofMul (GradedQuotientConjugation de k g (Additive.toMul m))
  one_smul m := by
    show Additive.ofMul (GradedQuotientConjugation de k 1 (Additive.toMul m)) = Additive.ofMul (Additive.toMul m)
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (Additive.toMul m)
    rw [← hx, gradedQuotientConjugation_mk]
    congr 2
    ext
    simp [LowerCentralConjugation]
  mul_smul g h m := by
    show Additive.ofMul (GradedQuotientConjugation de k (g * h) (Additive.toMul m)) =
      Additive.ofMul (GradedQuotientConjugation de k g (GradedQuotientConjugation de k h (Additive.toMul m)))
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (Additive.toMul m)
    rw [← hx, gradedQuotientConjugation_mk, gradedQuotientConjugation_mk, gradedQuotientConjugation_mk]
    congr 2
    ext
    simp [LowerCentralConjugation, mul_assoc]
  smul_zero g := by
    show Additive.ofMul (GradedQuotientConjugation de k g 1) = 0
    rw [map_one]; rfl
  smul_add g a b := by
    show Additive.ofMul (GradedQuotientConjugation de k g (Additive.toMul a * Additive.toMul b)) = _
    rw [map_mul]; rfl

end

end G
end PadicSections
