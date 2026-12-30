import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DerivationLifts.PBasisValue

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def IsPBasisCombination {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω) (p : ℕ) (t : C.F)
    (L : IntermediateField K Ω) (x : C.F) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (a : ι → Ω) (y : ι → C.F) (j : ι → Fin p),
    (∀ i, a i ∈ L) ∧ (∀ i, y i ∈ C.FunctionSubfieldOver L) ∧ x = PBasisCombinationValue p t a y j

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {C : Cv K Ω} {p : ℕ} {t : C.F}
  {L : IntermediateField K Ω}

theorem mem_FL_of_isPBasisCombination (ht : t ∈ C.FunctionSubfieldOver L) {x : C.F} (hx : IsPBasisCombination C p t L x) : x ∈ C.FunctionSubfieldOver L := by
  obtain ⟨ι, _, a, y, j, ha, hy, rfl⟩ := hx
  unfold PBasisCombinationValue
  refine Subfield.sum_mem _ (fun i _ => ?_)
  refine Subfield.mul_mem _ (Subfield.mul_mem _ ?_ (Subfield.pow_mem _ (hy i) _)) (Subfield.pow_mem _ ht _)
  exact Subfield.subset_closure (Or.inr ⟨a i, ha i, rfl⟩)

theorem isPBasisCombination_zero : IsPBasisCombination C p t L 0 :=
  ⟨Empty, inferInstance, Empty.elim, Empty.elim, Empty.elim, fun i => i.elim, fun i => i.elim,
    by simp [PBasisCombinationValue]⟩

theorem isPBasisCombination_add {x x' : C.F} (hx : IsPBasisCombination C p t L x) (hx' : IsPBasisCombination C p t L x') :
    IsPBasisCombination C p t L (x + x') := by
  obtain ⟨ι, _, a, y, j, ha, hy, rfl⟩ := hx
  obtain ⟨ι', _, a', y', j', ha', hy', rfl⟩ := hx'
  refine ⟨ι ⊕ ι', inferInstance, Sum.elim a a', Sum.elim y y', Sum.elim j j',
    fun i => ?_, fun i => ?_, ?_⟩
  · cases i <;> simp [ha, ha']
  · cases i <;> simp [hy, hy']
  · simp [PBasisCombinationValue, Fintype.sum_sum_type]

theorem isPBasisCombination_algebraMap_mul (c : Ω) (hc : c ∈ L) {x : C.F} (hx : IsPBasisCombination C p t L x) :
    IsPBasisCombination C p t L (algebraMap Ω C.F c * x) := by
  obtain ⟨ι, _, a, y, j, ha, hy, rfl⟩ := hx
  refine ⟨ι, inferInstance, fun i => c * a i, y, j, fun i => L.mul_mem hc (ha i), hy, ?_⟩
  simp only [PBasisCombinationValue, Finset.mul_sum, map_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

theorem isPBasisCombination_neg {x : C.F} (hx : IsPBasisCombination C p t L x) : IsPBasisCombination C p t L (-x) := by
  have := isPBasisCombination_algebraMap_mul (-1) (L.neg_mem L.one_mem) hx
  simpa using this

theorem isPBasisCombination_pow_char_mul {z : C.F} (hz : z ∈ C.FunctionSubfieldOver L) {x : C.F} (hx : IsPBasisCombination C p t L x) :
    IsPBasisCombination C p t L (z ^ p * x) := by
  obtain ⟨ι, _, a, y, j, ha, hy, rfl⟩ := hx
  refine ⟨ι, inferInstance, a, fun i => z * y i, j, ha, fun i => Subfield.mul_mem _ hz (hy i), ?_⟩
  simp only [PBasisCombinationValue, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

theorem isPBasisCombination_algebraMap (c : Ω) (hc : c ∈ L) (hp : 0 < p) :
    IsPBasisCombination C p t L (algebraMap Ω C.F c) := by
  refine ⟨Unit, inferInstance, fun _ => c, fun _ => 1, fun _ => ⟨0, hp⟩, fun _ => hc,
    fun _ => Subfield.one_mem _, ?_⟩
  simp [PBasisCombinationValue]

theorem isPBasisCombination_mul (ht : t ∈ C.FunctionSubfieldOver L) {x x' : C.F} (hx : IsPBasisCombination C p t L x)
    (hx' : IsPBasisCombination C p t L x') : IsPBasisCombination C p t L (x * x') := by
  obtain ⟨ι, _, a, y, j, ha, hy, rfl⟩ := hx
  obtain ⟨ι', _, a', y', j', ha', hy', rfl⟩ := hx'
  have hjp : ∀ q : ι × ι', (if (j q.1 : ℕ) + j' q.2 < p then (j q.1 : ℕ) + j' q.2
      else (j q.1 : ℕ) + j' q.2 - p) < p := by
    intro q
    have h1 := (j q.1).2
    have h2 := (j' q.2).2
    split_ifs <;> omega
  refine ⟨ι × ι', inferInstance, fun q => a q.1 * a' q.2,
    fun q => if (j q.1 : ℕ) + j' q.2 < p then y q.1 * y' q.2 else y q.1 * y' q.2 * t,
    fun q => ⟨_, hjp q⟩, fun q => L.mul_mem (ha q.1) (ha' q.2), fun q => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact Subfield.mul_mem _ (hy q.1) (hy' q.2)
    · exact Subfield.mul_mem _ (Subfield.mul_mem _ (hy q.1) (hy' q.2)) ht
  · unfold PBasisCombinationValue
    rw [Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun i' _ => ?_))
    dsimp only
    split_ifs with h
    · rw [map_mul, mul_pow, pow_add]; ring
    · have e : (j i : ℕ) + j' i' = ((j i : ℕ) + j' i' - p) + p := by omega
      have e2 : t ^ (j i : ℕ) * t ^ (j' i' : ℕ) = t ^ ((j i : ℕ) + j' i' - p) * t ^ p := by
        rw [← pow_add, ← pow_add, ← e]
      rw [map_mul, mul_pow, mul_pow]
      linear_combination (algebraMap Ω C.F (a i) * algebraMap Ω C.F (a' i') * y i ^ p *
        y' i' ^ p) * e2

end

end PadicSections.G.Mv
