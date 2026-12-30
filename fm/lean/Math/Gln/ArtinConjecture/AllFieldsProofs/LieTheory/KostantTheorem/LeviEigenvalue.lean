import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KostantTheorem.LeviEigenvalueStatement
import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KostantTheorem.WedgeContraction
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsLemmas.KostantLeviBlockHighestWeight
open ArtinAllFieldsProofs.P3_11 ArtinAllFieldsProofs.P3_11.KosA ArtinAllFieldsProofs.P3_11.KosM

theorem quad_eq {W : Type} [AddCommGroup W] [Module ℂ W] {n : ℕ} (G : Fin n → Fin n → W → W)
    (m : Fin n → ℤ) (φ : W) (hs : ∀ x x' (c : ℂ) (w : W), G x x' (c • w) = c • G x x' w)
    (hrel : ∀ x1 x2 x3 x4, G x1 x2 (G x3 x4 φ) - G x3 x4 (G x1 x2 φ) =
      (if x2 = x3 then G x1 x4 φ else 0) - (if x4 = x1 then G x3 x2 φ else 0))
    (hd : ∀ x, G x x φ = (m x : ℂ) • φ) (hu : ∀ x x', x < x' → G x x' φ = 0) :
    ∑ x, ∑ x', G x x' (G x' x φ) =
      ((∑ x, m x ^ 2 + ∑ x, ∑ x', if x < x' then m x - m x' else 0 : ℤ) : ℂ) • φ := by
  have h0 : ∀ x x', G x x' 0 = 0 := fun x x' => by simpa using hs x x' 0 0
  have key : ∀ x x', G x x' (G x' x φ) =
      (((if x = x' then m x ^ 2 else 0) + (if x < x' then m x - m x' else 0) : ℤ) : ℂ) • φ := by
    intro x x'
    rcases lt_trichotomy x x' with h | h | h
    · have e := hrel x x' x' x
      rw [hu x x' h, h0, if_pos rfl, if_pos rfl, hd, hd, sub_zero] at e
      rw [e, if_neg (ne_of_lt h), if_pos h]
      push_cast
      module
    · subst h
      rw [hd, hs, hd, if_pos rfl, if_neg (lt_irrefl x)]
      push_cast
      module
    · rw [hu x' x h, h0, if_neg (ne_of_gt h), if_neg (lt_asymm h)]
      simp
  simp only [key, ← Finset.sum_smul, ← Int.cast_sum, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

theorem sum_pairs {a b : ℕ} (μ : Fin (a + b) → ℤ) :
    cval μ = (∑ x, μ (Fin.castAdd b x) ^ 2 + ∑ x, ∑ x',
        if x < x' then μ (Fin.castAdd b x) - μ (Fin.castAdd b x') else 0) +
      (∑ y, μ (Fin.natAdd a y) ^ 2 + ∑ y, ∑ y',
        if y < y' then μ (Fin.natAdd a y) - μ (Fin.natAdd a y') else 0) +
      ∑ x, ∑ y, (μ (Fin.castAdd b x) - μ (Fin.natAdd a y)) := by
  have h1 : ∀ x x' : Fin a, Fin.castAdd b x < Fin.castAdd b x' ↔ x < x' := fun x x' => by
    show (Fin.castAdd b x).val < (Fin.castAdd b x').val ↔ x.val < x'.val
    simp only [Fin.val_castAdd]
  have h2 : ∀ y y' : Fin b, Fin.natAdd a y < Fin.natAdd a y' ↔ y < y' := fun y y' => by
    show (Fin.natAdd a y).val < (Fin.natAdd a y').val ↔ y.val < y'.val
    simp only [Fin.val_natAdd]
    omega
  have h3 : ∀ (x : Fin a) (y : Fin b), Fin.castAdd b x < Fin.natAdd a y := fun x y => by
    simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
    omega
  have h4 : ∀ (x : Fin a) (y : Fin b), ¬ Fin.natAdd a y < Fin.castAdd b x := fun x y => lt_asymm (h3 x y)
  simp only [cval, Fin.sum_univ_add, h1, h2, h3, h4, if_true, if_false, Finset.sum_add_distrib,
    Finset.sum_const_zero]
  ring

variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem eps_smul {d : ℕ} (j : Fin d) (c : ℂ) (φ : Finset (Fin d) → V) : eps j (c • φ) = c • eps j φ := by
  funext S
  simp only [eps, Pi.smul_apply]
  split_ifs <;> simp [smul_comm c]

theorem iota_smul {d : ℕ} (j : Fin d) (c : ℂ) (φ : Finset (Fin d) → V) : iota j (c • φ) = c • iota j φ := by
  funext S
  simp only [iota, Pi.smul_apply]
  split_ifs <;> simp [smul_comm c]

variable {r a b : ℕ} (E : Fin r → Fin (a + b) → Fin (a + b) → Module.End ℂ V) (t : Fin r)

theorem firstLeviOperator_smul (x x' : Fin a) (c : ℂ) (φ : Finset (Fin (r * (a * b))) → V) :
    GxM E t x x' (c • φ) = c • GxM E t x x' φ := by
  funext S
  simp [GxM, eps_smul, iota_smul, smul_sub, Finset.smul_sum]

theorem secondLeviOperator_smul (y y' : Fin b) (c : ℂ) (φ : Finset (Fin (r * (a * b))) → V) :
    GyM E t y y' (c • φ) = c • GyM E t y y' φ := by
  funext S
  simp [GyM, eps_smul, iota_smul, smul_add, Finset.smul_sum]

end ArtinAllFieldsLemmas.KostantLeviBlockHighestWeight

open ArtinAllFieldsLemmas.KostantLeviBlockHighestWeight in
theorem ArtinAllFieldsProofs.P3_11.leviCasimirHighestWeightEigenvalue_holds : ArtinAllFieldsProofs.P3_11.LeviCasimirHighestWeightEigenvalue := by
  unfold ArtinAllFieldsProofs.P3_11.LeviCasimirHighestWeightEigenvalue
  intro hL V _ _ r a b E t μ φ hE hx hy hux huy
  have hl := hL ArtinAllFieldsProofs.P3_11.canonicalAnticommutationRelations_holds V r a b E t hE φ
  have qx := quad_eq (ArtinAllFieldsProofs.P3_11.KosM.GxM E t) (fun x => μ (Fin.castAdd b x)) φ (firstLeviOperator_smul E t) hl.1 hx hux
  have qy := quad_eq (ArtinAllFieldsProofs.P3_11.KosM.GyM E t) (fun y => μ (Fin.natAdd a y)) φ (secondLeviOperator_smul E t) hl.2 hy huy
  unfold ArtinAllFieldsProofs.P3_11.KosM.leviCasimirBlock
  rw [qx, qy, sum_pairs μ]
  simp only [hx, hy, ← sub_smul, ← Finset.sum_smul, ← add_smul]
  push_cast
  rfl
