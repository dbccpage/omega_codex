import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LimitTower.Statement

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.C
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField
open scoped IntermediateField

theorem exists_combination_linearIndependent_powers {k A M ι : Type} [Field k] [CharZero k] [Field A] [Field M] [Algebra k A] [Algebra k M] [Algebra A M] [IsScalarTower k A M]
    [FiniteDimensional A M] [Fintype ι] (w : ι → M) (hw : ∀ E : IntermediateField A M, (∀ i, w i ∈ E) → E = ⊤) :
    ∃ c : ι → k, LinearIndependent A fun b : Fin (Module.finrank A M) => (∑ i, c i • w i) ^ (b : ℕ) := by
  classical
  have : CharZero A := charZero_of_injective_algebraMap (algebraMap k A).injective
  have : Finite (IntermediateField A M) := Field.finite_intermediateField_of_exists_primitive_element A M (Field.exists_primitive_element A M)
  let S : {E : IntermediateField A M // E ≠ ⊤} → Submodule k (ι → k) := fun E =>
    (E.1.toSubalgebra.toSubmodule.restrictScalars k).comap (Fintype.linearCombination k w)
  obtain ⟨c, hc⟩ := Submodule.exists_forall_notMem_of_forall_ne_top S fun E hE => E.2 (hw _ fun i => by
    have : Pi.single i 1 ∈ S E := hE ▸ trivial
    simpa [S] using this)
  have h : A⟮∑ i, c i • w i⟯ = ⊤ := by
    by_contra hn
    exact hc ⟨_, hn⟩ (mem_adjoin_simple_self A _)
  refine ⟨c, ?_⟩
  rw [← (Field.primitive_element_iff_minpoly_natDegree_eq A _).1 h]
  exact linearIndependent_pow _

variable {k L : Type} [Field k] [Field L] [Algebra k L]

def PowersIndependentOver (A : IntermediateField k L) (y : L) (d : ℕ) : Prop :=
  ∀ a : Fin d → L, (∀ b, a b ∈ A) → ∑ b, a b * y ^ (b : ℕ) = 0 → ∀ b, a b = 0

theorem exists_combination_powersIndependentOver [CharZero k] {ι : Type} [Fintype ι] (w : ι → L) (A M : IntermediateField k L) (hA : A ≤ M) (hM : adjoin k (Set.range w) = M)
    (hd : relfinrank A M ≠ 0) : ∃ c : ι → k, PowersIndependentOver A (∑ i, c i • w i) (relfinrank A M) := by
  rw [relfinrank_eq_finrank_of_le hA] at hd ⊢
  have : FiniteDimensional A (extendScalars hA) := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hd)
  have hw : ∀ i, w i ∈ extendScalars hA := fun i => (hM ▸ subset_adjoin k _ ⟨i, rfl⟩ : w i ∈ M)
  obtain ⟨c, hc⟩ := exists_combination_linearIndependent_powers (k := k) (A := A) (fun i => (⟨w i, hw i⟩ : extendScalars hA)) fun E hE => top_le_iff.1 fun z _ => by
    have : M ≤ (lift E).restrictScalars k := hM.ge.trans (adjoin_le_iff.2 fun _ ⟨i, e⟩ => e ▸ (mem_lift (⟨w i, hw i⟩ : extendScalars hA)).2 (hE i))
    exact (mem_lift z).1 (this z.2)
  refine ⟨c, fun a ha e b => ?_⟩
  have := Fintype.linearIndependent_iff.1 hc (fun b => ⟨a b, ha b⟩) (Subtype.ext ?_) b
  · exact congrArg Subtype.val this
  · refine Eq.trans ?_ e
    simp [Algebra.smul_def]
    rfl

theorem eq_of_powersIndependentOver_relfinrank (A E M : IntermediateField k L) (hA : A ≤ E) (hE : E ≤ M) {y : L} (hy : y ∈ E) {d : ℕ} (hd : relfinrank A M = d) (h0 : d ≠ 0)
    (h : PowersIndependentOver A y d) : E = M := by
  have h1 := relfinrank_mul_relfinrank hA hE
  rw [hd] at h1
  have h2 : relfinrank A E ≠ 0 := fun e => h0 (by rw [← h1, e, zero_mul])
  have h3 : d ≤ relfinrank A E := by
    rw [relfinrank_eq_finrank_of_le hA] at h2 ⊢
    have : FiniteDimensional A (extendScalars hA) := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero h2)
    have hl : LinearIndependent A fun b : Fin d => (⟨y, hy⟩ : extendScalars hA) ^ (b : ℕ) :=
      Fintype.linearIndependent_iff.2 fun a e b => Subtype.ext (h (fun b => a b) (fun b => (a b).2) (by
        have := congrArg Subtype.val e
        simpa [Algebra.smul_def] using this) b)
    simpa using hl.fintype_card_le_finrank
  have h4 : relfinrank E M = 1 := by
    have : relfinrank E M ≠ 0 := fun e => h0 (by rw [← h1, e, mul_zero])
    by_contra hn
    have : 2 ≤ relfinrank E M := by omega
    have := Nat.pos_of_ne_zero h2
    nlinarith
  exact le_antisymm hE (relfinrank_eq_one_iff.1 h4)

theorem valuation_lt_one_iff_eq_zero_or_inv_notMem₁₁ (O : ValuationSubring L) (z : L) : O.valuation z < 1 ↔ z = 0 ∨ z⁻¹ ∉ O := by
  rw [← O.valuation_le_one_iff, map_inv₀]
  by_cases h : z = 0
  · simp [h]
  · have : 0 < O.valuation z := zero_lt_iff.2 (by simpa using h)
    simp [h, one_lt_inv₀ this]

theorem linearSystem_image_iff_valuation_lt_one {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] (T : BranchedGaloisCover k Q) {h : ℕ} (ω : Fin h → T.KK)
    (P : Place k T.KK) (y : Fin h → k) : Im T ω P y ↔
      ∃ j, y j ≠ 0 ∧ ∀ i, P.1.valuation (algebraMap k _ (y j) * (ω j)⁻¹ * ω i - algebraMap k _ (y i)) < 1 := by
  refine ⟨fun ⟨h0, z, hz⟩ => ?_, fun ⟨j, hj, h⟩ => ⟨fun e => hj (congrFun e j), _, h⟩⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h0
  refine ⟨j, hj, fun i => ?_⟩
  have hc : ∀ c : k, P.1.valuation (algebraMap k T.KK c) ≤ 1 := fun c => (P.1.valuation_le_one_iff _).2 (P.2.1 c)
  have h1 : P.1.valuation (algebraMap k T.KK (y j)) = 1 := le_antisymm (hc _) (not_lt.1 fun e => by
    rcases (valuation_lt_one_iff_eq_zero_or_inv_notMem₁₁ _ _).1 e with e | e
    · exact hj (by simpa using e)
    · exact e (map_inv₀ (algebraMap k T.KK) _ ▸ P.2.1 _))
  have h2 : P.1.valuation (z * ω j) = 1 := h1 ▸ Valuation.map_eq_of_sub_lt _ (h1.symm ▸ hz j)
  have h3 : z * ω j ≠ 0 := fun e => by simp [e] at h2
  have h4 := left_ne_zero_of_mul h3
  have h5 := right_ne_zero_of_mul h3
  have e : algebraMap k _ (y j) * (ω j)⁻¹ * ω i - algebraMap k _ (y i) = (z * ω j)⁻¹ *
      (algebraMap k _ (y j) * (z * ω i - algebraMap k _ (y i)) - algebraMap k _ (y i) * (z * ω j - algebraMap k _ (y j))) := by
    field_simp
    ring
  rw [e, map_mul, map_inv₀, h2, inv_one, one_mul]
  refine Valuation.map_sub_lt _ ?_ ?_ <;> rw [map_mul]
  · exact (mul_le_of_le_one_left' (hc _)).trans_lt (hz i)
  · exact (mul_le_of_le_one_left' (hc _)).trans_lt (hz j)
end ProPGrothendieck.SurfaceActionLimitTower.C
