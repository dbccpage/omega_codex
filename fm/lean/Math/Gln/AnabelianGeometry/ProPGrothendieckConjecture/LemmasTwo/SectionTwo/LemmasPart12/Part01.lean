import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.PrimitiveRootExponent

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.G
open Multiplicative Filter Function PadicInt
theorem id_bd {α β γ : Type} (W : Ultrafilter α) (U : Ultrafilter β) (f : α → β → γ) (Q : γ → Prop) :
    (∀ᶠ z in (W.bind fun x => U.map (f x)).toFilter, Q z) ↔ ∀ᶠ x in W.toFilter, ∀ᶠ z in U.toFilter, Q (f x z) := Iff.rfl
theorem exists_iterated_product_ultrafilter (h : ℕ) : ∃ U : Ultrafilter (ℕ × (Fin h → ℕ)), (∀ Q : ℕ × (Fin h → ℕ) → Prop, (∀ t, ∀ᶠ m in atTop, Q (m, t)) → ∀ᶠ z in U.toFilter, Q z) ∧ ExponentFilterCondition (U : Filter (ℕ × (Fin h → ℕ))) := by
  induction h with
  | zero => exact ⟨(Ultrafilter.of atTop).map fun m => (m, Fin.elim0), fun Q h => Ultrafilter.of_le atTop (h Fin.elim0), inferInstance, fun _ i => i.elim0⟩
  | succ h ih =>
    obtain ⟨U, a, -, b⟩ := ih
    let V : Ultrafilter (ℕ × (Fin (h + 1) → ℕ)) := (Ultrafilter.of cofinite).bind fun x : ℕ => U.map fun z => (z.1, Fin.cons x z.2)
    have e : ∀ Q : ℕ × (Fin (h + 1) → ℕ) → Prop, (∀ᶠ z in V.toFilter, Q z) ↔ ∀ᶠ x in (Ultrafilter.of (cofinite : Filter ℕ)).toFilter, ∀ᶠ z in U.toFilter, Q (z.1, Fin.cons x z.2) := fun Q =>
      id_bd _ U (fun (x : ℕ) z => (z.1, (Fin.cons x z.2 : Fin (h + 1) → ℕ))) Q
    refine ⟨V, fun Q h => (e Q).2 (.of_forall fun x => a (fun z => Q (z.1, Fin.cons x z.2)) fun t => h (Fin.cons x t)), inferInstance, fun R i N H => ?_⟩
    obtain rfl | ⟨j, rfl⟩ := i.eq_zero_or_eq_succ
    · by_contra n
      have := ((e _).1 (Ultrafilter.eventually_not.2 n)).frequently.filter_mono (Ultrafilter.of_le cofinite)
      obtain ⟨A, s, c⟩ := (frequently_cofinite_iff_infinite.1 this).exists_subset_card_eq (N + 1)
      have u := (eventually_all_finset A).2 fun x m => s m
      have v := a (fun z => ∃ s ∈ A, R (z.1, Fin.cons s z.2)) fun t => by simpa only [Fin.update_cons_zero] using H (Fin.cons 0 t) A (by omega)
      obtain ⟨z, u, x, m, r⟩ := (u.and v).exists
      exact u x m r
    · refine (e R).2 (.of_forall fun x => b (fun z => R (z.1, Fin.cons x z.2)) j N fun t A c => (H (Fin.cons x t) A c).mono fun m => ?_)
      rintro ⟨s, m, r⟩
      exact ⟨s, m, by rwa [← Fin.cons_update] at r⟩
theorem id_holds : FirstTripodClaim := by
  refine ⟨fun h => (exists_iterated_product_ultrafilter (h + 1)).elim fun U u => ⟨_, u.2⟩, fun p _ h e c => ?_⟩
  obtain ⟨U, -, u⟩ := exists_iterated_product_ultrafilter (h + 1)
  have := u.1
  choose θ hθ using fun m : ℕ => HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] (p ^ (m + 1))
  let L : (Fin (h + 1) → ℕ) → PadicCoordinateGroup p (h + 1) → ℤ_[p] := fun t x => ∑ i, ((e i + p ^ c * t i : ℕ) : ℤ_[p]) * toAdd x i
  let ω : ℕ × (Fin (h + 1) → ℕ) → PadicCoordinateGroup p (h + 1) →* ℂ_[p] := fun z =>
    { toFun := fun x => AddChar.zmodChar (p ^ (z.1 + 1)) (hθ z.1).pow_eq_one (toZModPow (z.1 + 1) (L z.2 x))
      map_one' := by simp [L]
      map_mul' := fun x y => by
        rw [← AddChar.map_add_eq_mul, ← map_add]
        simp only [L, toAdd_mul, Pi.add_apply, mul_add, Finset.sum_add_distrib] }
  have lc : ∀ z, ω z ∈ VirtuallySolubleAction.FiniteOrderCharacters₂ p _ := fun z => ((AbsoluteGenusZero.isLocallyConstant_toZModPow₅ (z.1 + 1)).comp_continuous (f := L z.2)
    (continuous_finsetSum _ fun i _ => continuous_const.mul ((continuous_apply i).comp continuous_toAdd))).comp (AddChar.zmodChar (p ^ (z.1 + 1)) (hθ z.1).pow_eq_one)
  refine ⟨U.toFilter.map ω, ⟨inferInstance, eventually_map.2 (.of_forall lc), fun y n => eventually_map.2 ?_⟩, fun R r => eventually_map.2 ((r θ U hθ u).mono fun z k => k _ (lc z) fun i => ?_)⟩
  · obtain ⟨i, n⟩ : ∃ i, toAdd y i ≠ 0 := Function.ne_iff.1 fun k => n (toAdd.injective k)
    refine u.2 (fun z => ω z y ≠ 1) i 1 fun t A k => ?_
    obtain ⟨s, m, w⟩ : ∃ s ∈ A, L (update t i s) y ≠ 0 := by
      by_contra! w
      obtain ⟨s, m, s', m', d⟩ := Finset.one_lt_card.1 k
      have q := (w s m).trans (w s' m').symm
      simp only [L] at q
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ (Finset.mem_univ i), update_self, update_self,
        Finset.sum_congr rfl fun j x => by rw [update_of_ne (Finset.ne_of_mem_erase x), ← update_of_ne (Finset.ne_of_mem_erase x) s' t], add_left_inj] at q
      exact d (Nat.eq_of_mul_eq_mul_left (pow_pos (Fact.out : p.Prime).pos c) (Nat.add_left_cancel (Nat.cast_injective (mul_right_cancel₀ n q))))
    refine (eventually_ge_atTop (L (update t i s) y).valuation).mono fun k g => ⟨s, m, fun q => ?_⟩
    have q : θ k ^ (toZModPow (k + 1) (L (update t i s) y)).val = 1 := q
    have := Nat.eq_zero_of_dvd_of_lt ((hθ k).dvd_of_pow_eq_one _ q) (ZMod.val_lt _)
    rw [ZMod.val_eq_zero, ← RingHom.mem_ker, ker_toZModPow, mem_span_pow_iff_le_valuation _ w] at this
    omega
  · show AddChar.zmodChar _ (hθ z.1).pow_eq_one (toZModPow _ (L _ _)) = _
    rw [show L z.2 (ofAdd (Pi.single i 1)) = ((e i + p ^ c * z.2 i : ℕ) : ℤ_[p]) by simp [L, Pi.single_apply], map_natCast, AddChar.zmodChar_apply']
theorem id_of : FirstTripodClaim := id_holds
end ProPGrothendieck.MotivicMarkedExtensions.G
