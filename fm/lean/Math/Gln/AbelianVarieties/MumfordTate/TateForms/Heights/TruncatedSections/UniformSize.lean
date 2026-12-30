import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.TruncatedSections.CompletionOfField
import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.TruncatedSections.Terms
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.RegularFunctionSize

open MvPolynomial
noncomputable section
namespace MumfordTateTateForms.LU.S
open MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw

variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} {p : ℕ} [Fact p.Prime]

def hasUniformTowerSize (Φ : Raw K₀ n g) (K : IntermediateField ℚ ℂ) (s : ℕ) (f : RegK Φ K) : Prop :=
  ∀ N (X : Tow Φ K N), X.HasIntegralSize s ⟨f.1, X.le f.2⟩

theorem hasUniformTowerSize_mono (h : Std Φ K l) {s s' : ℕ} {f : RegK Φ K} (hf : hasUniformTowerSize Φ K s f) (hs : s ≤ s') :
    hasUniformTowerSize Φ K s' f := fun N X => (X.isSz h).mono (hf N X) hs

theorem hasUniformTowerSize_mul (h : Std Φ K l) {s s' : ℕ} {f f' : RegK Φ K} (hf : hasUniformTowerSize Φ K s f) (hf' : hasUniformTowerSize Φ K s' f') :
    hasUniformTowerSize Φ K (s + s') (f * f') := fun N X => (X.isSz h).mul (hf N X) (hf' N X)

theorem hasUniformTowerSize_one (h : Std Φ K l) : hasUniformTowerSize Φ K 0 (1 : RegK Φ K) := fun N X => (X.isSz h).one

theorem hasUniformTowerSize_zero (h : Std Φ K l) (s : ℕ) : hasUniformTowerSize Φ K s (0 : RegK Φ K) := fun N X => by
  have := (X.isSz h).sum (∅ : Finset Unit) (fun _ => 0) (fun _ => 1) s 0 (by simp) (by simp)
  simp only [Finset.sum_empty, add_zero] at this
  convert this using 1

theorem hasUniformTowerSize_natCast (h : Std Φ K l) {k N' : ℕ} (hN : N' ≤ 2 ^ k) : hasUniformTowerSize Φ K k (N' : RegK Φ K) := fun N X => by
  have := (X.isSz h).sum (Finset.univ : Finset Unit) (fun _ => (N' : ℤ)) (fun _ => 1) 0 k (fun _ _ => (X.isSz h).one)
    (by simp; exact_mod_cast hN)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul, zero_add] at this
  convert this using 1
  ext; simp

theorem hasUniformTowerSize_pow (h : Std Φ K l) {s : ℕ} {f : RegK Φ K} (hf : hasUniformTowerSize Φ K s f) (k : ℕ) :
    hasUniformTowerSize Φ K (k * s) (f ^ k) := by
  induction k with
  | zero => simpa using hasUniformTowerSize_one h
  | succ k ih => rw [pow_succ, add_mul, one_mul]; exact hasUniformTowerSize_mul h ih hf

theorem hasUniformTowerSize_prod (h : Std Φ K l) {J : Type} (A : Finset J) (s : J → ℕ) (f : J → RegK Φ K)
    (hf : ∀ j ∈ A, hasUniformTowerSize Φ K (s j) (f j)) : hasUniformTowerSize Φ K (∑ j ∈ A, s j) (∏ j ∈ A, f j) := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using hasUniformTowerSize_one h
  | insert a A ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact hasUniformTowerSize_mul h (hf a (Finset.mem_insert_self _ _)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem exists_hasUniformTowerSize (h : Std Φ K l) (f : RegK Φ K) : ∃ s, hasUniformTowerSize Φ K s f := by
  obtain ⟨s, hs⟩ := nice_reg h f.2
  exact ⟨s, fun N X => (hs N X).sz h⟩

theorem rat_of_coeff_hasUniformTowerSize (io : ℂ →+* ℂ_[p]) (φ : RegK Φ K →+* ℂ_[p]) (s : ℕ) {J : Type}
    (w : J → MvPolynomial (Fin n) ℂ_[p]) (u : RegK Φ K) (hu : φ u ≠ 0) (hus : hasUniformTowerSize Φ K s u)
    (hw : ∀ a β, (w a).coeff β ∈ closure (io '' K) ∧ ‖(w a).coeff β‖ ≤ (p : ℝ) ^ s ∧
      ∃ f, φ u * (w a).coeff β = φ f ∧ hasUniformTowerSize Φ K s f) : Rat Φ K io φ s w := by
  refine ⟨u, hu, fun a β => ?_⟩
  obtain ⟨h1, h2, f, h3, h4⟩ := hw a β
  exact ⟨h1, h2, f, h3, fun N X => ⟨hus N X, h4 N X⟩⟩

theorem cen_coeff_induction {Γ I : Type} {B : ℕ} {R : Type} [CommRing R] (P : R → Prop) (h0 : P 0) (h1 : P 1) (κ : ℕ)
    (g g' : Γ → R) (u : R) (hg : ∀ γ, P (g γ)) (hg' : ∀ γ, P (g' γ)) (hu : P u)
    (h2 : ∀ b : Fin B, P (2 ^ κ ^ (b.1 + 1))) (hgk : ∀ γ (b : Fin B), P (g γ ^ κ ^ (b.1 + 1)))
    (a : Ax Γ I B) (β : I →₀ ℕ) :
    P ((cen κ (fun γ => C (g γ)) (fun γ => C (g' γ)) (C u) X a : MvPolynomial I R).coeff β) := by
  classical
  have hC : ∀ c, P c → P ((C c : MvPolynomial I R).coeff β) := fun c hc => by
    rw [coeff_C]; split_ifs
    · exact hc
    · exact h0
  rcases a with ((⟨γ, b⟩ | _) | ⟨o, e⟩)
  · cases b
    · exact hC _ (hg' γ)
    · exact hC _ (hg γ)
  · exact hC _ hu
  · rcases o with _ | (γ | i)
    · have : (cen κ (fun γ => C (g γ)) (fun γ => C (g' γ)) (C u) X (Sum.inr (none, e)) : MvPolynomial I R) =
          C (2 ^ κ ^ (e.1 + 1)) := by simp [cen, map_pow, map_ofNat]
      rw [this]; exact hC _ (h2 e)
    · have : (cen κ (fun γ => C (g γ)) (fun γ => C (g' γ)) (C u) X (Sum.inr (some (.inl γ), e)) : MvPolynomial I R) =
          C (g γ ^ κ ^ (e.1 + 1)) := by simp [cen]
      rw [this]; exact hC _ (hgk γ e)
    · have : (cen κ (fun γ => C (g γ)) (fun γ => C (g' γ)) (C u) X (Sum.inr (some (.inr i), e)) : MvPolynomial I R) =
          X i ^ κ ^ (e.1 + 1) := by simp [cen]
      rw [this, X_pow_eq_monomial, coeff_monomial]; split_ifs
      · exact h1
      · exact h0

theorem exists_hasUniformTowerSize_prod_mul_inv (h : Std Φ K l) {J : Type} [Fintype J] [DecidableEq J] {F : Type} [Field F] (φ : RegK Φ K →+* F)
    (D : J → RegK Φ K) (s : J → ℕ) (hD : ∀ j, hasUniformTowerSize Φ K (s j) (D j)) (hD0 : ∀ j, φ (D j) ≠ 0) (j : J) :
    ∃ f, φ (∏ i, D i) * (φ (D j))⁻¹ = φ f ∧ hasUniformTowerSize Φ K (∑ i, s i) f := by
  refine ⟨∏ i ∈ Finset.univ.erase j, D i, ?_, hasUniformTowerSize_mono h (hasUniformTowerSize_prod h _ s D fun i _ => hD i)
    (Finset.sum_le_sum_of_subset (Finset.erase_subset _ _))⟩
  rw [← Finset.mul_prod_erase Finset.univ D (Finset.mem_univ j), map_mul, mul_comm, ← mul_assoc,
    inv_mul_cancel₀ (hD0 j), one_mul]

end MumfordTateTateForms.LU.S
