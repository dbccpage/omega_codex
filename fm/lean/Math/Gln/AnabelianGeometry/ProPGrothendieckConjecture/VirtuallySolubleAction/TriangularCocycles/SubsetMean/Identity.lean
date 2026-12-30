import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.Cocycles
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.FunctionRing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.DeckGroupFaithful

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Matrix Filter PowerSeries Finset Nat
open scoped Classical
section
variable {A U S : Type} [CommRing A] [Fintype S] {ρ : U → Matrix S S A} {b : U → S → A}
theorem mem_bo_iff_exists_mulVec_sub : b ∈ MatrixCoboundaries₂ ρ ↔ ∃ a, ∀ x, b x = ρ x *ᵥ a - a := exists_congr fun a => by
  rw [funext_iff]
  exact forall_congr' fun x => by simp [eq_comm]
theorem continuous_and_cocycle_of_mem_zr [Group U] [TopologicalSpace U] [TopologicalSpace A] [IsTopologicalRing A] (h : b ∈ MatrixCocycles₃ ρ) : Continuous b ∧ ∀ x y, b (x * y) = b x + ρ x *ᵥ b y :=
  Submodule.span_induction (p := fun b _ => Continuous b ∧ ∀ x y, b (x * y) = b x + ρ x *ᵥ b y) (fun _ h => h) ⟨continuous_const, by simp⟩
    (fun u v _ _ s t => ⟨s.1.add t.1, fun x y => by simp only [Pi.add_apply, s.2, t.2, mulVec_add]; abel⟩)
    (fun r v _ s => ⟨s.1.const_smul r, fun x y => by simp only [Pi.smul_apply, s.2, mulVec_smul, smul_add]⟩) h
end
section
variable {K I : Type} [Field K] [Fintype I]
variable (K I) in
def subsetSeries : (Finset I → K) →ₗ[K] K⟦X⟧ := Fintype.linearCombination K fun T => if T = ∅ then 0 else ((Fintype.card I - #T)! : K) • X ^ (#T - 1)
theorem X_mul_subsetSeries_add (v : Finset I → K) : X * subsetSeries K I v + C (v ∅ * (Fintype.card I)!) = ∑ T, (v T * (Fintype.card I - #T)!) • X ^ #T := by
  rw [subsetSeries, Fintype.linearCombination_apply, mul_sum, ← sum_erase_add _ _ (mem_univ ∅), ← sum_erase_add _ _ (mem_univ ∅)]
  simp only [if_true, smul_zero, mul_zero, add_zero, card_empty, Nat.sub_zero, _root_.pow_zero, smul_eq_C_mul, mul_one]
  refine congrArg (· + _) (sum_congr rfl fun T m => ?_)
  obtain ⟨j, e⟩ := Nat.exists_eq_add_one.2 (card_pos.2 (nonempty_iff_ne_empty.2 (ne_of_mem_erase m)))
  rw [if_neg (ne_of_mem_erase m), e, Nat.add_sub_cancel, map_mul]
  ring
theorem X_pow_dvd_sum_sub_rescale_exp [CharZero K] (γ : K) (J : Finset I) : X ^ (Fintype.card I + 1) ∣ ∑ T, ((if J ⊆ T then γ ^ #(T \ J) else 0) * (Fintype.card I - #T)!) • (X : K⟦X⟧) ^ #T -
    ((Fintype.card I - #J)! : K) • (rescale γ (PowerSeries.exp K) * X ^ #J) := by
  refine X_pow_dvd_iff.2 fun m l => ?_
  rw [map_sub, map_sum, sub_eq_zero, map_smul, coeff_mul_X_pow', ← sum_subset (subset_univ ((powersetCard m univ).filter (J ⊆ ·))) fun T _ n => by
    by_cases h : J ⊆ T
    · rw [map_smul, coeff_X_pow, if_neg (c := m = _) fun e => n (by simp [h, e]), smul_zero]
    · simp [h], sum_congr rfl (g := fun _ => γ ^ (m - #J) * (Fintype.card I - m)!) fun T n => by
    simp only [mem_filter, mem_powersetCard_univ] at n
    simp [n.1, n.2, card_sdiff_of_subset], sum_const]
  split_ifs with h
  · rw [card_filter_powersetCard_subset _ _ _ (subset_univ _) h, coeff_rescale, coeff_exp, Finset.card_univ, ← choose_mul_factorial_mul_factorial (n := Fintype.card I - #J) (k := m - #J) (by omega),
      show Fintype.card I - #J - (m - #J) = Fintype.card I - m by omega]
    have : ((m - #J)! : K) ≠ 0 := cast_ne_zero.2 (factorial_ne_zero _)
    simp only [nsmul_eq_mul, smul_eq_mul, cast_mul, one_div, map_inv₀, map_natCast]
    field_simp
  · rw [filter_eq_empty_iff.2 fun T n e => h ((card_le_card e).trans_eq (mem_powersetCard_univ.1 n))]
    simp
def subsetSeriesOn (D : Finset (Finset I)) : (D → K) →ₗ[K] K⟦X⟧ := subsetSeries K I ∘ₗ Function.ExtendByZero.linearMap K Subtype.val
theorem subsetSeriesOn_apply (D : Finset (Finset I)) (a : D → K) : subsetSeriesOn D a = subsetSeries K I (Function.extend Subtype.val a 0) := rfl
omit [Fintype I] in
theorem extend_val_zero_eq {D : Finset (Finset I)} {a : D → K} {v : Finset I → K} (h : ∀ T : D, a T = v T) (k : ∀ T ∉ D, v T = 0) : Function.extend Subtype.val a 0 = v := funext fun T => by
  by_cases m : T ∈ D
  · exact (Subtype.val_injective.extend_apply a 0 ⟨T, m⟩).trans (h _)
  · rw [Function.extend_apply' _ _ _ fun ⟨t, e⟩ => m (e ▸ t.2), k T m]; rfl
theorem X_pow_dvd_subsetSeries_sub_exp_mul [CharZero K] (γ : K) {J : Finset I} (n : J ≠ ∅) :
    X ^ Fintype.card I ∣ subsetSeries K I (fun T => if J ⊆ T then γ ^ #(T \ J) else 0) - rescale γ (PowerSeries.exp K) * subsetSeries K I fun T => if J = T then 1 else 0 := by
  refine (mul_dvd_mul_iff_left X_ne_zero).1 ?_
  have f1 := X_mul_subsetSeries_add (fun T => if J ⊆ T then γ ^ #(T \ J) else 0)
  have f2 := X_mul_subsetSeries_add (fun T => if J = T then (1 : K) else 0)
  rw [sum_eq_single J (fun T _ o => by simp [o.symm]) (by simp), if_neg n, if_pos rfl, zero_mul, map_zero, add_zero, one_mul] at f2
  rw [if_neg (_root_.mt subset_empty.1 n), zero_mul, map_zero, add_zero] at f1
  rw [← _root_.pow_succ', mul_sub, mul_left_comm, f1, f2, mul_smul_comm]
  exact X_pow_dvd_sum_sub_rescale_exp γ J
theorem X_pow_dvd_subsetSeriesOn_mulVec_sub [CharZero K] {D : Finset (Finset I)} (up : ∀ J ∈ D, J ≠ ∅ ∧ ∀ T, J ⊆ T → T ∈ D) {γ : K} {ρ : Matrix D D K} (h : ∀ T J, ρ T J = if J.1 ⊆ T.1 then γ ^ #(T.1 \ J.1) else 0) (a : D → K) :
    X ^ Fintype.card I ∣ subsetSeriesOn D (ρ *ᵥ a) - rescale γ (PowerSeries.exp K) * subsetSeriesOn D a := by
  have := (subsetSeriesOn D ∘ₗ ρ.mulVecLin - LinearMap.mulLeft K (rescale γ (PowerSeries.exp K)) ∘ₗ subsetSeriesOn D).pi_apply_eq_sum_univ a
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, mulVecLin_apply, LinearMap.mulLeft_apply] at this
  rw [this]
  refine dvd_sum fun J _ => ?_
  rw [smul_eq_C_mul, subsetSeriesOn_apply, subsetSeriesOn_apply, extend_val_zero_eq (v := fun T => if J.1 ⊆ T then γ ^ #(T \ J.1) else 0) (fun T => by rw [← h]; simp [mulVec, dotProduct]) fun T m => if_neg fun s => m ((up _ J.2).2 T s),
    extend_val_zero_eq (v := fun T => if J.1 = T then 1 else 0) (fun T => if_congr Subtype.ext_iff rfl rfl) fun T m => if_neg fun (s : J.1 = T) => m (s ▸ J.2)]
  exact (X_pow_dvd_subsetSeries_sub_exp_mul γ (up _ J.2).1).mul_left _
theorem constantCoeff_subsetSeriesOn (i : I) (a : Icc {i} univ → K) (o) (h : o.1 = {i}) : constantCoeff (subsetSeriesOn _ a) = (Fintype.card I - 1)! * a o := by
  rw [subsetSeriesOn_apply, subsetSeries, Fintype.linearCombination_apply, map_sum, sum_eq_single o.1 (fun T _ n => ?_) (by simp), Subtype.val_injective.extend_apply, h]
  · simp [mul_comm]
  by_cases m : T ∈ Icc {i} univ
  · have := card_lt_card (((mem_Icc.1 m).1.lt_of_ne (h ▸ n.symm)))
    rw [card_singleton] at this
    split_ifs <;> simp [show #T - 1 ≠ 0 by omega]
  · rw [Function.extend_apply' _ _ _ fun ⟨t, e⟩ => m (e ▸ t.2)]; simp
theorem subsetSeriesOn_Ioc (v : Finset I → K) : subsetSeriesOn (Ioc ∅ univ) (fun T => v T.1) = subsetSeries K I v := by
  rw [subsetSeriesOn_apply, subsetSeries, Fintype.linearCombination_apply, Fintype.linearCombination_apply]
  refine sum_congr rfl fun T _ => ?_
  split_ifs with h
  · simp
  · exact congrArg (· • _) (Subtype.val_injective.extend_apply (fun T : Ioc ∅ univ => v T.1) _ ⟨T, mem_Ioc.2 ⟨bot_lt_iff_ne_bot.2 h, subset_univ _⟩⟩)
end
end ProPGrothendieck.VirtuallySolubleAction
