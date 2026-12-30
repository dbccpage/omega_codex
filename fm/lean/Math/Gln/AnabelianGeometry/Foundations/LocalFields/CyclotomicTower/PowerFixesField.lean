import Mathlib
import Gln.AnabelianGeometry.Foundations.LocalFields.PadicComplex.NormalClosure
noncomputable section
open Classical
namespace PadicSections.G.SectionDatumSenTheory

theorem G1_I_mul {l : ℕ} [Fact l.Prime] (k : FinitePadicSubfield l) (σ τ : Au l) (hσ : IsIsometryFixingField k σ) (hτ : IsIsometryFixingField k τ) :
    IsIsometryFixingField k (σ * τ) :=
  ⟨G0_E_isoMul σ τ hσ.1 hτ.1, fun a ha => by
    show σ (τ a) = a
    rw [hτ.2 a ha, hσ.2 a ha]⟩

theorem G1_I_inv {l : ℕ} [Fact l.Prime] (k : FinitePadicSubfield l) (σ : Au l) (hσ : IsIsometryFixingField k σ) : IsIsometryFixingField k σ⁻¹ :=
  ⟨G0_E_isoInv σ hσ.1, fun a ha => by
    show σ.symm a = a
    conv_lhs => rw [← hσ.2 a ha]
    exact σ.symm_apply_apply a⟩

theorem G1_I_pow {l : ℕ} [Fact l.Prime] (k : FinitePadicSubfield l) (σ : Au l) (hσ : IsIsometryFixingField k σ) (n : ℕ) :
    IsIsometryFixingField k (σ ^ n) := by
  induction n with
  | zero => exact ⟨fun z => rfl, fun a _ => rfl⟩
  | succ n ih => rw [pow_succ]; exact G1_I_mul k _ _ ih hσ

theorem isometric_aut_pow {l : ℕ} [Fact l.Prime] (σ : Au l) (hσ : Iso σ) (n : ℕ) : Iso (σ ^ n) := by
  induction n with
  | zero => exact fun z => rfl
  | succ n ih => rw [pow_succ]; exact G0_E_isoMul _ _ ih hσ

theorem G1_I_diff {l : ℕ} [Fact l.Prime] (k : FinitePadicSubfield l) (σ τ : Au l) {i j : ℕ} (hij : i < j)
    (hi : IsIsometryFixingField k (τ⁻¹ * σ ^ i)) (hj : IsIsometryFixingField k (τ⁻¹ * σ ^ j)) : IsIsometryFixingField k (σ ^ (j - i)) := by
  have e : (τ⁻¹ * σ ^ i)⁻¹ * (τ⁻¹ * σ ^ j) = σ ^ (j - i) := by
    rw [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left, inv_mul_eq_iff_eq_mul, ← pow_add,
      Nat.add_sub_cancel' hij.le]
  rw [← e]; exact G1_I_mul k _ _ (G1_I_inv k _ hi) hj

theorem exists_pow_fixing_of_isometric {l : ℕ} [Fact l.Prime] (k : FinitePadicSubfield l) :
    ∃ D : ℕ, 0 < D ∧ ∀ σ : Au l, Iso σ → IsIsometryFixingField k (σ ^ D) := by
  obtain ⟨k', hkk', -, T, -, hT2⟩ := exists_stable_field_transversal k
  refine ⟨T.card.factorial, Nat.factorial_pos _, fun σ hσ => ?_⟩
  have hrep : ∀ i : ℕ, ∃ τ, τ ∈ T ∧ IsIsometryFixingField k' (τ⁻¹ * σ ^ i) := fun i =>
    (hT2 (σ ^ i) (isometric_aut_pow σ hσ i)).exists
  choose rep hrepT hrepG using hrep
  let g : Fin (T.card + 1) → T := fun i => ⟨rep i, hrepT i⟩
  obtain ⟨i, j, hne, hg⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
  have hgr : rep i = rep j := congrArg Subtype.val hg
  have hm : ∃ m, 0 < m ∧ m ≤ T.card ∧ IsIsometryFixingField k' (σ ^ m) := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · refine ⟨j - i, Nat.sub_pos_of_lt h, by omega, ?_⟩
      exact G1_I_diff k' σ (rep i) h (hrepG i) (by rw [hgr]; exact hrepG j)
    · refine ⟨i - j, Nat.sub_pos_of_lt h, by omega, ?_⟩
      exact G1_I_diff k' σ (rep j) h (hrepG j) (by rw [← hgr]; exact hrepG i)
  obtain ⟨m, hm0, hmT, hmG⟩ := hm
  have hdvd : m ∣ T.card.factorial := Nat.dvd_factorial hm0 hmT
  obtain ⟨q, hq⟩ := hdvd
  have hG' : IsIsometryFixingField k' (σ ^ T.card.factorial) := by
    rw [hq, pow_mul]; exact G1_I_pow k' _ hmG q
  exact ⟨hG'.1, fun a ha => hG'.2 a (hkk' ha)⟩

end PadicSections.G.SectionDatumSenTheory
