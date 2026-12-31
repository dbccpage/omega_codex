import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.TestFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
section
variable {D R : Type} [Group D] [AddCommGroup R]
private theorem iteratedDifference_cons₂ (k : D) (l : List D) (Φ : D → R) : IteratedDifference₃ (k :: l) Φ = fun g => IteratedDifference₃ l Φ (g * k) - IteratedDifference₃ l Φ g := rfl
private theorem iteratedDifference_append_singleton₄ (k : D) (l : List D) (Φ : D → R) : IteratedDifference₃ (l ++ [k]) Φ = IteratedDifference₃ l fun g => Φ (g * k) - Φ g := by
  simp [IteratedDifference₃]
private theorem iteratedDifference_sub₄ (l : List D) (Φ Ψ : D → R) : IteratedDifference₃ l (Φ - Ψ) = IteratedDifference₃ l Φ - IteratedDifference₃ l Ψ := by
  induction l with
  | nil => rfl
  | cons k l ih => funext g; simp only [iteratedDifference_cons₂, ih, Pi.sub_apply]; abel
private theorem iteratedDifference_comp_hom {P : Type} [Group P] (t : P →* D) (l : List P) (Φ : D → R) : IteratedDifference₃ l (Φ ∘ t) = IteratedDifference₃ (l.map t) Φ ∘ t := by
  induction l with
  | nil => rfl
  | cons k l ih => funext g; simp [iteratedDifference_cons₂, ih]
variable (D R) in
private def differenceKernel (i : ℕ) : AddSubgroup (D → R) :=
  AddSubgroup.ofSub {v | ∀ l : List D, l.length = i → IteratedDifference₃ l v = 0} ⟨0, fun l _ => by simpa using iteratedDifference_sub₄ l (0 : D → R) 0⟩
    fun a ha b hb l hl => by rw [← sub_eq_add_neg, iteratedDifference_sub₄, ha l hl, hb l hl, sub_self]
private theorem mem_differenceKernel_iff (i : ℕ) (v : D → R) : v ∈ differenceKernel D R i ↔ ∀ l : List D, l.length = i → IteratedDifference₃ l v = 0 := Iff.rfl
private theorem differenceKernel_le_succ (i : ℕ) : differenceKernel D R i ≤ differenceKernel D R (i + 1) := by
  intro v hv l hl
  cases l with
  | nil => simp at hl
  | cons k l => funext g; simp [iteratedDifference_cons₂, (mem_differenceKernel_iff i v).1 hv l (by simpa using hl)]
private theorem mem_differenceKernel_succ_iff (i : ℕ) (v : D → R) : v ∈ differenceKernel D R (i + 1) ↔ ∀ k, (fun g => v (g * k) - v g) ∈ differenceKernel D R i := by
  refine ⟨fun h k l hl => ?_, fun h l hl => ?_⟩
  · rw [← iteratedDifference_append_singleton₄]; exact h _ (by simp [hl])
  · rcases List.eq_nil_or_concat l with rfl | ⟨l, k, rfl⟩
    · simp at hl
    · rw [List.concat_eq_append, iteratedDifference_append_singleton₄]; exact h k l (by simpa using hl)
private def rightTranslateFun (k : D) : (D → R) →+ (D → R) := { toFun := fun v g => v (g * k), map_zero' := rfl, map_add' := fun _ _ => rfl }

private theorem exists_differenceKernel_eq_top (p : ℕ) [Fact p.Prime] [Finite D] [Finite R] (hD : IsPGroup p D) (hR : ∀ r : R, p • r = 0) :
    ∃ i, differenceKernel D R i = ⊤ := by
  obtain ⟨i, hi⟩ := WellFoundedGT.monotone_chain_condition (⟨differenceKernel D R, monotone_nat_of_le_succ differenceKernel_le_succ⟩ : ℕ →o _)
  have hi' : differenceKernel D R i = differenceKernel D R (i + 1) := hi _ i.le_succ
  refine ⟨i, ?_⟩
  have hT : ∀ k : D, differenceKernel D R i ≤ (differenceKernel D R i).comap (rightTranslateFun k) := fun k v hv => by
    have := add_mem ((mem_differenceKernel_succ_iff i v).1 (differenceKernel_le_succ i hv) k) hv
    rw [AddSubgroup.mem_comap]
    convert this using 1
    funext g; simp [rightTranslateFun]
  let _ : MulAction D ((D → R) ⧸ differenceKernel D R i) :=
    { smul := fun k => QuotientAddGroup.map _ _ (rightTranslateFun k) (hT k)
      one_smul := by
        rintro ⟨v⟩
        exact congrArg QuotientAddGroup.mk (funext fun g => congrArg v (mul_one g))
      mul_smul := by
        rintro a b ⟨v⟩
        exact congrArg QuotientAddGroup.mk (funext fun g => congrArg v (mul_assoc g a b).symm) }
  by_contra hne
  obtain ⟨v, hv⟩ : ∃ v, v ∉ differenceKernel D R i := by
    by_contra h
    exact hne (eq_top_iff.2 fun v _ => by_contra fun hv => h ⟨v, hv⟩)
  have hp : p ∣ Nat.card ((D → R) ⧸ differenceKernel D R i) := by
    have : addOrderOf (v : (D → R) ⧸ differenceKernel D R i) = p := addOrderOf_eq_prime
      (by rw [← QuotientAddGroup.mk_nsmul, show p • v = 0 from funext fun g => hR _]; rfl)
      (fun h => hv ((QuotientAddGroup.eq_zero_iff v).1 h))
    exact this ▸ addOrderOf_dvd_natCard _
  obtain ⟨⟨w⟩, hw, hw0⟩ := hD.exists_fixed_point_of_prime_dvd_card_of_fixed_point ((D → R) ⧸ differenceKernel D R i) hp (a := 0)
    (fun k => show QuotientAddGroup.map (differenceKernel D R i) (differenceKernel D R i) (rightTranslateFun k) (hT k) 0 = 0 from map_zero _)
  refine hw0 ((QuotientAddGroup.eq_zero_iff w).2 ?_).symm
  rw [hi', mem_differenceKernel_succ_iff]
  intro k
  exact QuotientAddGroup.eq_iff_sub_mem.1 (show ((rightTranslateFun k w : D → R) : (D → R) ⧸ differenceKernel D R i) = w from hw k)
end

theorem measure_product_lemma_two : ProPGroupAuxiliaryProperty := by
  intro p _ P _ _ _ hP f hf
  classical
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := P) (U := {f}ᶜ) isOpen_compl_singleton hf.symm
  obtain ⟨e, he⟩ := hP U.toOpenSubgroup
  have hD : IsPGroup p (P ⧸ U.toSubgroup) := IsPGroup.of_card he
  obtain ⟨i, hi⟩ := exists_differenceKernel_eq_top (R := ZMod (p ^ 1)) p hD fun r => by
    rw [nsmul_eq_mul, show (p : ZMod (p ^ 1)) = ((p ^ 1 : ℕ) : ZMod (p ^ 1)) by rw [pow_one p], ZMod.natCast_self, zero_mul]
  have : Fact (1 < p ^ 1) := ⟨by simpa using (Fact.out : p.Prime).one_lt⟩
  refine ⟨i, (fun d => if d = 1 then 0 else 1) ∘ QuotientGroup.mk' U.toSubgroup, ⟨?_, fun l hl _ g _ => ?_⟩, ?_⟩
  · exact ((IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk).comp _
  · rw [iteratedDifference_comp_hom, (mem_differenceKernel_iff i _).1 (hi ▸ AddSubgroup.mem_top _) _ (by simpa using hl)]; rfl
  · have : f ∉ U.toSubgroup := fun h => hU h rfl
    simp [this]
end ProPGrothendieck.MeasureValuedCocycles
