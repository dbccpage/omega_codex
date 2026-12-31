import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Newforms.Steps
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open RamanujanSelberg Matrix
open scoped Classical Polynomial

noncomputable section
namespace GeneralLinearForms.Newforms
namespace Box
open GeneralLinearForms.SphericalZetaIntegral (hZ)
open GeneralLinearForms.SatakeSystemBackground (eulerFactorPolynomial)
open Equiv (Perm)

variable {m : ℕ}

def om (m : ℕ) : Fin (m + 1) → ℤ := fun i => m - i.val
def Alt (T : (Fin (m + 1) → ℤ) → ℂ) : Prop := ∀ ν (σ : Perm (Fin (m + 1))), T (ν ∘ σ) = (Perm.sign σ : ℤ) * T ν
def alt (S : (Fin (m + 1) → ℤ) → ℂ) (ν : Fin (m + 1) → ℤ) : ℂ := ∑ σ : Perm (Fin (m + 1)), (Perm.sign σ : ℤ) * S (ν ∘ σ - om m)
def p (β : Multiset ℂ) (r : ℕ) : ℂ := (-1) ^ r * β.esymm r
def Rec (β : Multiset ℂ) (N : ℕ) (T : (Fin (m + 1) → ℤ) → ℂ) : Prop :=
  ∀ (ν : Fin (m + 1) → ℤ) (i : Fin (m + 1)), 0 ≤ ν → ∑ r ∈ Finset.range (N + 1), p β r * T (ν + Pi.single i ((N : ℤ) - r)) = 0

theorem sgn2 (σ : Perm (Fin (m + 1))) : ((Perm.sign σ : ℤ) : ℂ) * (Perm.sign σ : ℤ) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp

theorem alt_alt (S : (Fin (m + 1) → ℤ) → ℂ) : Alt (alt S) := by
  intro ν τ
  rw [alt, alt, Finset.mul_sum, ← Equiv.sum_comp (Equiv.mulLeft τ) fun σ => ((Perm.sign τ : ℤ) : ℂ) * ((Perm.sign σ : ℤ) * S (ν ∘ σ - om m))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Equiv.coe_mulLeft, map_mul, Units.val_mul, Int.cast_mul, ← mul_assoc, sgn2, one_mul]
  rfl

theorem strict_iff (ν : Fin (m + 1) → ℤ) : StrictAnti ν ↔ Antitone (ν - om m) := by
  rw [Fin.strictAnti_iff_succ_lt, Fin.antitone_iff_succ_le]
  refine forall_congr' fun i => ?_
  simp only [om, Pi.sub_apply, Fin.val_succ, Fin.val_castSucc]
  omega

theorem alt_eq {S : (Fin (m + 1) → ℤ) → ℂ} (hS : ∀ x, ¬ Antitone x → S x = 0) {ν} (hν : Antitone ν) : alt S ν = S (ν - om m) := by
  rw [alt, Finset.sum_eq_single 1 (fun σ _ hσ => ?_) (by simp)]
  · simp
  · rw [hS _ fun h => hσ ?_, mul_zero]
    have h1 := (strict_iff _).2 h
    have h2 : ν ∘ σ = ν := Tuple.unique_antitone (τ := 1) h1.antitone hν
    have h3 := h1.injective
    rw [h2] at h3
    exact Equiv.ext fun i => h3 (congrFun h2 i)

theorem Alt.zero {T : (Fin (m + 1) → ℤ) → ℂ} (hT : Alt T) (P : ℤ → Prop) (h : ∀ ν, StrictAnti ν → (∀ i, P (ν i)) → T ν = 0)
    (ν) (hν : ∀ i, P (ν i)) : T ν = 0 := by
  by_cases hi : Function.Injective ν
  · have h1 : Antitone (ν ∘ Tuple.sort (-ν)) := fun a b hab => neg_le_neg_iff.1 (Tuple.monotone_sort (-ν) hab)
    have h2 := h _ (h1.strictAnti_of_injective (hi.comp (Equiv.injective _))) fun i => hν _
    rw [hT] at h2
    rw [← one_mul (T ν), ← sgn2 (Tuple.sort (-ν)), mul_assoc, h2, mul_zero]
  · obtain ⟨a, b, h1, h2⟩ := Function.not_injective_iff.1 hi
    have h3 := hT ν (Equiv.swap a b)
    have h4 : ν ∘ Equiv.swap a b = ν := funext fun i => Equiv.apply_swap_eq_self h1 i
    rw [h4, Perm.sign_swap h2] at h3
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at h3
    linear_combination h3 / 2

theorem sub_nonneg' {ν : Fin (m + 1) → ℤ} (h : StrictAnti ν) (h0 : 0 ≤ ν) : 0 ≤ ν - om m := fun i => by
  have h1 := (strict_iff _).1 h (Fin.le_last i)
  have h2 := h0 (Fin.last m)
  simp only [om, Pi.sub_apply, Fin.val_last, Pi.zero_apply] at *
  omega

theorem Rec.zero {β} {N : ℕ} {T : (Fin (m + 1) → ℤ) → ℂ} (hT : Rec β N T) (h : ∀ ν : Fin (m + 1) → ℤ, (∀ i, 0 ≤ ν i ∧ ν i < N) → T ν = 0) (ν) (hν : 0 ≤ ν) : T ν = 0 := by
  induction hs : (∑ i, ν i).toNat using Nat.strong_induction_on generalizing ν with
  | _ s ih =>
  by_cases hb : ∀ i, ν i < N
  · exact h ν fun i => ⟨hν i, hb i⟩
  push Not at hb
  obtain ⟨i, hi⟩ := hb
  have pos : ∀ r : ℤ, r ≤ N → 0 ≤ ν - Pi.single i r := fun r hr a => by
    have := hν a
    by_cases ha : a = i
    · subst ha; simp; omega
    · simpa [ha] using this
  have h1 := hT _ i (pos N le_rfl)
  rw [Finset.sum_range_succ', Finset.sum_eq_zero fun r hr => ?_] at h1
  · simpa [p, Proofs₂.JacobiTrudiLemmas.esymm0] using h1
  have hr' := Finset.mem_range.1 hr
  have e : ν - Pi.single i (N : ℤ) + Pi.single i ((N : ℤ) - (r + 1 : ℕ)) = ν - Pi.single i ((r + 1 : ℕ) : ℤ) := by
    rw [Pi.single_sub]; abel
  have h2 := pos (r + 1 : ℕ) (by omega)
  have h3 : 0 ≤ ∑ a, (ν - Pi.single i ((r + 1 : ℕ) : ℤ) : Fin (m + 1) → ℤ) a := Finset.sum_nonneg fun a _ => h2 a
  rw [e, ih _ ?_ _ h2 rfl, mul_zero]
  simp only [Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_pi_single', Finset.mem_univ, if_true] at h3 ⊢
  omega

theorem uniq {β} {j : ℕ} {T : (Fin (m + 1) → ℤ) → ℂ} (h1 : Alt T) (h2 : Rec β (m + 1 + j) T)
    (h : ∀ x : Fin (m + 1) → ℤ, Antitone x → 0 ≤ x → (∀ i, x i ≤ j) → T (x + om m) = 0) (ν) (hν : 0 ≤ ν) : T ν = 0 := by
  refine h2.zero (h1.zero (fun z => 0 ≤ z ∧ z < (m + 1 + j : ℕ)) fun ν hs hb => ?_) ν hν
  have ha := (strict_iff _).1 hs
  simpa using h _ ha (sub_nonneg' hs fun i => (hb i).1) fun i => by
    have h3 := ha (Fin.zero_le i)
    have h4 := (hb 0).2
    simp only [om, Pi.sub_apply, Fin.val_zero] at *
    omega

theorem sum_p {β : Multiset ℂ} {N : ℕ} (h : β.card ≤ N) (w : ℕ → ℂ) :
    ∑ r ∈ Finset.range (β.card + 1), p β r * w r = ∑ r ∈ Finset.range (N + 1), p β r * w r := by
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun r _ hr => ?_
  rw [p, Multiset.esymm, Multiset.powersetCard_eq_empty r (by simpa using hr)]
  simp

theorem coeff {A B : Type} (s : Finset A) (t : Finset B) (d : A → ℕ) (e : B → ℕ) (a : A → ℂ) (b : B → ℂ)
    (h : ∀ X : ℂ, ∑ i ∈ s, a i * X ^ d i = ∑ i ∈ t, b i * X ^ e i) (r : ℕ) :
    ∑ i ∈ s, (if d i = r then a i else 0) = ∑ i ∈ t, if e i = r then b i else 0 := by
  have : ∑ i ∈ s, Polynomial.monomial (d i) (a i) = ∑ i ∈ t, Polynomial.monomial (e i) (b i) :=
    Polynomial.funext fun X => by simpa [Polynomial.eval_finsetSum] using h X
  simpa [Polynomial.coeff_monomial] using congrArg (·.coeff r) this

theorem rec_of {β : Multiset ℂ} {j : ℕ} {S : (Fin (m + 1) → ℤ) → ℂ} {g : Fin (j + 1) → (Fin (m + 1) → ℤ) → ℂ} (hβ : β.card ≤ m + 1)
    (h : ∀ x X, 0 ≤ x → eulerFactorPolynomial β X * S x = ∑ H : Finset (Fin (m + 1)), (-X) ^ H.card * ∑ i : Fin (j + 1), X ^ i.val * g i (x + ind H)) :
    Rec β (m + 1 + j) S := by
  intro ν a hν
  have h1 : ∀ x, 0 ≤ x → ∀ r ∈ Finset.range (m + 1 + j + 1), p β r * S x =
      ∑ c : Fin (j + 1) × Finset (Fin (m + 1)), if c.2.card + c.1.val = r then (-1) ^ c.2.card * g c.1 (x + ind c.2) else 0 := fun x hx r hr => by
    rw [← coeff (Finset.range (m + 1 + j + 1)) _ id _ (fun r => p β r * S x) _ (fun X => ?_) r]
    · simp only [id, Finset.sum_ite_eq', hr, if_true]
    have h2 := h x X hx
    rw [Proofs₂.CompleteHomogeneousBounds.eul_sum] at h2
    erw [sum_p (N := m + 1 + j) (by omega)] at h2
    rw [Finset.sum_mul] at h2
    rw [Fintype.sum_prod_type_right]
    refine (Finset.sum_congr rfl fun _ _ => ?_).trans (h2.trans (Finset.sum_congr rfl fun H _ => ?_))
    · simp only [id]; ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => ?_
      rw [neg_pow]; ring
  rw [Finset.sum_congr rfl fun r hr => h1 _ (add_nonneg hν (Pi.single_nonneg.2 (by have := Finset.mem_range.1 hr; omega))) r hr,
    Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h2 : ∀ H : Finset (Fin (m + 1)), H.card + i.val ∈ Finset.range (m + 1 + j + 1) := fun H => by
    have := H.card_le_univ
    have := i.2
    simp at *; omega
  simp only [Finset.sum_ite_eq, h2, if_true]
  rw [← Finset.powerset_univ, ← Finset.insert_erase (Finset.mem_univ a), Finset.sum_powerset_insert (Finset.notMem_erase a _), ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun H hH => ?_
  have ha : a ∉ H := fun h => Finset.notMem_erase a _ (Finset.mem_powerset.1 hH h)
  rw [Finset.card_insert_of_notMem ha, pow_succ]
  have e : ν + Pi.single a (((m + 1 + j : ℕ) : ℤ) - (H.card + 1 + i.val : ℕ)) + ind (insert a H) =
      ν + Pi.single a (((m + 1 + j : ℕ) : ℤ) - (H.card + i.val : ℕ)) + ind H := by
    funext b
    by_cases hb : b = a
    · subst hb; simp [ind, ha]; ring
    · simp [ind, hb]
  rw [e]; ring

theorem alt_id {β : Multiset ℂ} {j : ℕ} {S : (Fin (m + 1) → ℤ) → ℂ} {g : Fin (j + 1) → (Fin (m + 1) → ℤ) → ℂ}
    (h0 : ∀ x, ¬ Antitone x → S x = 0 ∧ ∀ i, g i x = 0)
    (h : ∀ x X, Antitone x → 0 ≤ x → eulerFactorPolynomial β X * S x = ∑ H : Finset (Fin (m + 1)), (-X) ^ H.card * ∑ i : Fin (j + 1), X ^ i.val * g i (x + ind H))
    (x X) (hx : 0 ≤ x) : eulerFactorPolynomial β X * alt S x = ∑ H : Finset (Fin (m + 1)), (-X) ^ H.card * ∑ i : Fin (j + 1), X ^ i.val * alt (g i) (x + ind H) := by
  refine sub_eq_zero.1 (Alt.zero (T := fun x => eulerFactorPolynomial β X * alt S x - ∑ H : Finset (Fin (m + 1)), (-X) ^ H.card * ∑ i : Fin (j + 1), X ^ i.val * alt (g i) (x + ind H))
    (fun ν σ => ?_) (0 ≤ ·) (fun ν hs hν => ?_) x hx)
  · simp only [mul_sub, alt_alt S ν σ]
    rw [← Equiv.sum_comp σ.finsetCongr fun H => (-X) ^ H.card * ∑ i : Fin (j + 1), X ^ i.val * alt (g i) (ν + ind H), Finset.mul_sum, mul_left_comm]
    congr 1
    refine Finset.sum_congr rfl fun H _ => ?_
    have e : ν ∘ σ + ind H = (ν + ind (σ.finsetCongr H)) ∘ σ := by
      funext b; simp [ind]
    simp only [e, alt_alt _ _ σ, Finset.mul_sum, Equiv.finsetCongr_apply, Finset.card_map]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · have ha : ∀ H, Antitone (ν + ind H) := fun H => Fin.antitone_iff_succ_le.2 fun i => by
      have := Fin.strictAnti_iff_succ_lt.1 hs i
      simp only [Pi.add_apply, ind]
      split_ifs <;> omega
    simp only [alt_eq (fun x hx => (h0 x hx).1) hs.antitone, fun i H => alt_eq (fun x hx => (h0 x hx).2 i) (ha H), add_sub_right_comm]
    exact sub_eq_zero.2 (h _ X ((strict_iff _).1 hs) (sub_nonneg' hs hν))

def jt (β : Multiset ℂ) (ν : Fin (m + 1) → ℤ) : ℂ := (of fun a b : Fin (m + 1) => hZ β (ν a - om m b)).det

theorem jacobiTrudi_alternating (β : Multiset ℂ) : Alt (jt (m := m) β) := fun ν σ => by
  rw [jt, jt, ← det_permute]; rfl

theorem jacobiTrudi_recurrence {β : Multiset ℂ} (hβ : β.card ≤ m + 1) : Rec β (m + 1) (jt (m := m) β) := by
  intro ν a hν
  have e : ∀ r : ℕ, jt β (ν + Pi.single a (((m + 1 : ℕ) : ℤ) - r)) =
      cramer (of fun a b : Fin (m + 1) => hZ β (ν a - om m b))ᵀ (fun b => hZ β (ν a + 1 + b.val - r)) a := fun r => by
    rw [cramer_transpose_apply, jt]
    congr 1
    ext b c
    by_cases hb : b = a
    · subst hb; simp [om]; congr 1; ring
    · simp [hb]
  have z : ∑ r ∈ Finset.range (m + 1 + 1), p β r • (fun b : Fin (m + 1) => hZ β (ν a + 1 + b.val - r)) = 0 := by
    funext b
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [← sum_p hβ]
    exact Proofs₂.JacobiTrudiLemmas.sum_neg_one_pow_mul_esymm_mul_hZ_eq_zero β (by have : 0 ≤ ν a := hν a; omega)
  have := congrArg (fun w => cramer (of fun a b : Fin (m + 1) => hZ β (ν a - om m b))ᵀ w a) z
  simpa only [e, map_sum, map_smul, map_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using this

theorem jacobiTrudi_om_eq_one (β : Multiset ℂ) : jt β (om m) = 1 := by
  rw [jt, det_of_isUpperTriangular]
  · simp [Proofs₂.JacobiTrudiLemmas.hZ_zero_eq_one]
  · intro a b hab
    have : b.val < a.val := hab
    exact Proofs₂.JacobiTrudiLemmas.hZ_eq_zero_of_neg β (by simp only [om]; omega)

end Box
open Box in
theorem s_box : St_box := by
  intro m j β S g hβ h0 h
  have hr := rec_of hβ (alt_id h0 h)
  have he : ∀ x, Antitone x → alt S (x + om m) = S x := fun x hx => by
    rw [alt_eq (fun x hx => (h0 x hx).1) ((strict_iff _).2 (by simpa using hx)).antitone, add_sub_cancel_right]
  have hp : ∀ x : Fin (m + 1) → ℤ, 0 ≤ x → 0 ≤ x + om m := fun x hx => add_nonneg hx fun i => by
    have := i.2
    simp only [om, Pi.zero_apply]; omega
  refine ⟨fun hb x hx => ?_, fun hj x hx => ?_⟩
  · by_cases ha : Antitone x
    · rw [← he x ha]
      exact uniq (alt_alt S) hr (fun x a b c => (he x a).trans (hb x b c)) _ (hp x hx)
    · exact (h0 x ha).1
  · subst hj
    by_cases ha : Antitone x
    · have e : schur β x = jt β (x + om m) := by
        rw [schur, if_pos ha, jt]
        congr 1
        ext a b
        simp only [om, of_apply, Pi.add_apply]
        congr 1; ring
      rw [← he x ha, e]
      refine sub_eq_zero.1 (uniq (β := β) (j := 0) (T := fun ν => alt S ν - S 0 * jt β ν) (fun ν σ => ?_) (fun ν i hν => ?_) (fun x a b c => ?_) _ (hp x hx))
      · simp only [alt_alt S ν σ, jacobiTrudi_alternating β ν σ]; ring
      · simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm _ (S 0), ← Finset.mul_sum]
        rw [hr ν i hν]
        erw [jacobiTrudi_recurrence hβ ν i hν]
        simp
      · obtain rfl : x = 0 := le_antisymm (fun i => by simpa using c i) b
        simp only [he 0 a]
        rw [zero_add, jacobiTrudi_om_eq_one]; simp
    · rw [(h0 x ha).1, schur, if_neg ha, mul_zero]

end GeneralLinearForms.Newforms
