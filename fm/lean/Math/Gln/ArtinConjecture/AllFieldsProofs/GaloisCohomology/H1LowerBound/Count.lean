import Gln.ArtinConjecture.AllFieldsProofs.GaloisCohomology.H1LowerBound.CocycleReduction
set_option autoImplicit false
set_option maxHeartbeats 800000

open ArtinSoluble.P PadicHodge ArtinGalois.TateEulerIntegralRep
open scoped Classical

namespace ArtinGaloisProofs.TorsionH1LowerBound
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {H : Subgroup (Γ p)} {m n : ℕ} {R : Γ p → Matrix (Fin m) (Fin m) ℤ_[p]}
variable {c : Fin n → Γ p → Fin m → ℚ_[p]}

theorem cocycleCombination_add (k : ℕ) (a b : Fin n → ZMod (p ^ k)) (g : Γ p) :
    fk k H c (a + b) g = fk k H c a g + fk k H c b g := by
  simp [fk, add_smul, Finset.sum_add_distrib]

theorem cocycleCombination_neg (k : ℕ) (a : Fin n → ZMod (p ^ k)) (g : Γ p) : fk k H c (-a) g = -fk k H c a g := by
  simp [fk, neg_smul, Finset.sum_neg_distrib]

theorem kill_of_bd (hT : ∀ i, ∀ g ∈ H, ∀ l, ‖c i g l‖ ≤ 1) (e : ℕ)
    (hfar : ∀ a : Fin n → ℚ_[p], ‖a‖ = 1 → ¬ Near H R c ((p : ℝ)⁻¹ ^ e) a)
    (k : ℕ) (a : Fin n → ZMod (p ^ k)) (x : Fin m → ZMod (p ^ k))
    (h : ∀ g ∈ H, fk k H c a g = modPrimePowAction p k H R g x - x) : ∀ i, (p : ZMod (p ^ k)) ^ e * a i = 0 := by
  have hN := near_of_bd hT k a x h
  obtain ⟨A, hAd⟩ : ∃ A : Fin n → ℚ_[p], A = fun i => (((a i).val : ℤ_[p]) : ℚ_[p]) := ⟨_, rfl⟩
  rw [← hAd] at hN
  have hp0 : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast (Fact.out : p.Prime).pos)
  have key : ∀ i, ‖A i‖ * (p : ℝ)⁻¹ ^ e ≤ (p : ℝ)⁻¹ ^ k := by
    by_cases hA0 : A = 0
    · intro i; rw [hA0]; simp only [Pi.zero_apply, norm_zero, zero_mul]; positivity
    · obtain ⟨i0, hi0⟩ : ∃ i0, ∀ i, ‖A i‖ ≤ ‖A i0‖ := by
        have : Nonempty (Fin n) := by
          by_contra hne
          rw [not_nonempty_iff] at hne
          exact hA0 (funext fun i => (IsEmpty.false i).elim)
        exact Finite.exists_max (fun i => ‖A i‖)
      have hAi0 : A i0 ≠ 0 := by
        intro h0; apply hA0; funext i
        have := hi0 i
        rw [h0, norm_zero] at this
        exact norm_le_zero_iff.1 this
      have hnA : ‖A‖ = ‖A i0‖ :=
        le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hi0) (norm_le_pi_norm A i0)
      have hpos : 0 < ‖A i0‖ := norm_pos_iff.2 hAi0
      have h1 : ‖(A i0)⁻¹ • A‖ = 1 := by
        rw [norm_smul, hnA, norm_inv, inv_mul_cancel₀ hpos.ne']
      have h2 := near_smul (A i0)⁻¹ hN
      have h3 : ¬ (‖(A i0)⁻¹‖ * (p : ℝ)⁻¹ ^ k ≤ (p : ℝ)⁻¹ ^ e) := fun hle => hfar _ h1 (near_mono hle h2)
      rw [norm_inv, not_le] at h3
      intro i
      calc ‖A i‖ * (p : ℝ)⁻¹ ^ e ≤ ‖A i0‖ * (p : ℝ)⁻¹ ^ e :=
            mul_le_mul_of_nonneg_right (hi0 i) (by positivity)
        _ ≤ ‖A i0‖ * (‖A i0‖⁻¹ * (p : ℝ)⁻¹ ^ k) := mul_le_mul_of_nonneg_left h3.le hpos.le
        _ = (p : ℝ)⁻¹ ^ k := by rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
  intro i
  have h4 : ‖((p : ℤ_[p]) ^ e * ((a i).val : ℤ_[p]))‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
    rw [norm_mul, PadicInt.norm_p_pow, PadicInt.norm_def]
    have := key i
    rw [hAd] at this
    simpa [zpow_neg, zpow_natCast, inv_pow, mul_comm] using this
  have h5 := (PadicInt.norm_le_pow_iff_mem_span_pow _ k).1 h4
  rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_mul, map_pow, map_natCast, map_natCast,
    ZMod.natCast_zmod_val] at h5
  exact h5

def CoboundaryCombinationsModPow (k : ℕ) (H : Subgroup (Γ p)) (R : Γ p → Matrix (Fin m) (Fin m) ℤ_[p])
    (c : Fin n → Γ p → Fin m → ℚ_[p]) : AddSubgroup (Fin n → ZMod (p ^ k)) where
  carrier := {a | ∃ x, ∀ g ∈ H, fk k H c a g = modPrimePowAction p k H R g x - x}
  zero_mem' := ⟨0, fun g _ => by simp [fk]⟩
  add_mem' := fun ⟨x, hx⟩ ⟨y, hy⟩ => ⟨x + y, fun g hg => by rw [cocycleCombination_add, hx g hg, hy g hg, map_add]; abel⟩
  neg_mem' := fun ⟨x, hx⟩ => ⟨-x, fun g hg => by rw [cocycleCombination_neg, hx g hg, map_neg]; abel⟩

theorem count (hF : ArtinGalois.TateEulerCharacteristic.FinEuler p) (hI : IntRep p H R)
    (hc : ∀ i, ∀ a ∈ H, ∀ b ∈ H, c i (a * b) = c i a + ArtinGalois.TateEulerLimit.integralMatrixRep p R a (c i b))
    (hT : ∀ i, ∀ g ∈ H, ∀ l, ‖c i g l‖ ≤ 1) (hcont : ∀ i l, ContinuousOn (fun g => c i g l) H) (e : ℕ)
    (hfar : ∀ a : Fin n → ℚ_[p], ‖a‖ = 1 → ¬ Near H R c ((p : ℝ)⁻¹ ^ e) a) (k : ℕ) :
    p ^ (k * n) ≤ p ^ (e * n) * h1 p k H R := by
  have hZ := cocycleCombination_isCocycle hI hc hT hcont k
  let C : Set (Γ p → Fin m → ZMod (p ^ k)) := {h | ArtinSoluble.PoitouTate₃.Z1 (modPrimePowAction p k H R) H h}
  let r : C → C → Prop := fun x y => ArtinSoluble.PoitouTate₃.OneCoboundary (modPrimePowAction p k H R) H (x.1 - y.1)
  have hQ : h1 p k H R = Nat.card (Quot r) := rfl
  have hfin : Finite (Quot r) := (Nat.card_pos_iff.1 (hQ ▸ h1_pos hF hI k)).2
  let K := CoboundaryCombinationsModPow k H R c
  let F : (Fin n → ZMod (p ^ k)) → Quot r := fun a => Quot.mk r ⟨fk k H c a, hZ a⟩
  have hbd : ∀ x y, Relation.EqvGen r x y → r x y := by
    intro x y hxy
    induction hxy with
    | rel x y h => exact h
    | refl x => exact ⟨0, fun g _ => by simp⟩
    | symm x y _ ih =>
      obtain ⟨u, hu⟩ := ih
      refine ⟨-u, fun g hg => ?_⟩
      have := hu g hg
      simp only [Pi.sub_apply] at this ⊢
      calc y.1 g - x.1 g = -(x.1 g - y.1 g) := (neg_sub _ _).symm
        _ = modPrimePowAction p k H R g (-u) - -u := by rw [this, map_neg]; abel
    | trans x y z _ _ ih1 ih2 =>
      obtain ⟨u, hu⟩ := ih1
      obtain ⟨w, hw⟩ := ih2
      refine ⟨u + w, fun g hg => ?_⟩
      have h1 := hu g hg
      have h2 := hw g hg
      simp only [Pi.sub_apply] at h1 h2 ⊢
      calc x.1 g - z.1 g = (x.1 g - y.1 g) + (y.1 g - z.1 g) := by abel
        _ = modPrimePowAction p k H R g (u + w) - (u + w) := by rw [h1, h2, map_add]; abel
  have hrel : ∀ a b, F a = F b ↔ -a + b ∈ K := by
    intro a b
    constructor
    · intro hab
      obtain ⟨u, hu⟩ := hbd _ _ (Quot.eqvGen_exact hab)
      refine ⟨-u, fun g hg => ?_⟩
      have := hu g hg
      simp only [Pi.sub_apply] at this
      rw [cocycleCombination_add, cocycleCombination_neg, map_neg]
      calc -fk k H c a g + fk k H c b g = -(fk k H c a g - fk k H c b g) := by abel
        _ = _ := by rw [this]; abel
    · rintro ⟨u, hu⟩
      apply Quot.sound
      refine ⟨-u, fun g hg => ?_⟩
      have := hu g hg
      rw [cocycleCombination_add, cocycleCombination_neg] at this
      show fk k H c a g - fk k H c b g = _
      calc fk k H c a g - fk k H c b g = -(-fk k H c a g + fk k H c b g) := by abel
        _ = _ := by rw [this, map_neg]; abel
  let Φ : (Fin n → ZMod (p ^ k)) ⧸ K → Quot r := fun q =>
    Quotient.liftOn' q F (fun a b hab => (hrel a b).2 (QuotientAddGroup.leftRel_apply.1 hab))
  have hΦ : Function.Injective Φ := by
    intro q1 q2
    refine Quotient.inductionOn₂' q1 q2 fun a b h => ?_
    exact Quotient.sound' (QuotientAddGroup.leftRel_apply.2 ((hrel a b).1 h))
  have hk : ∀ a ∈ K, ∀ i, (p : ZMod (p ^ k)) ^ e * a i = 0 := fun a ⟨x, hx⟩ => kill_of_bd hT e hfar k a x hx
  have hcardK : Nat.card K ≤ p ^ (e * n) := by
    have hinj : Function.Injective (fun a : K => fun i =>
        (⟨a.1 i, hk a.1 a.2 i⟩ : {t : ZMod (p ^ k) // (p : ZMod (p ^ k)) ^ e * t = 0})) := by
      intro a b hab
      apply Subtype.ext
      funext i
      have := congrFun hab i
      simpa using congrArg Subtype.val this
    calc Nat.card K ≤ Nat.card (Fin n → {t : ZMod (p ^ k) // (p : ZMod (p ^ k)) ^ e * t = 0}) :=
          Nat.card_le_card_of_injective _ hinj
      _ = ∏ _i : Fin n, Nat.card {t : ZMod (p ^ k) // (p : ZMod (p ^ k)) ^ e * t = 0} := Nat.card_pi
      _ ≤ (p ^ e) ^ (Finset.univ : Finset (Fin n)).card :=
          Finset.prod_le_pow_card _ _ _ fun _ _ => card_kill k e
      _ = p ^ (e * n) := by rw [Finset.card_univ, Fintype.card_fin, pow_mul]
  have hG : Nat.card (Fin n → ZMod (p ^ k)) = p ^ (k * n) := by
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin, pow_mul]
  calc p ^ (k * n) = Nat.card (Fin n → ZMod (p ^ k)) := hG.symm
    _ = Nat.card ((Fin n → ZMod (p ^ k)) ⧸ K) * Nat.card K :=
        AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup K
    _ ≤ Nat.card (Quot r) * p ^ (e * n) := Nat.mul_le_mul (Nat.card_le_card_of_injective Φ hΦ) hcardK
    _ = p ^ (e * n) * h1 p k H R := by rw [hQ, mul_comm]

end
end ArtinGaloisProofs.TorsionH1LowerBound
