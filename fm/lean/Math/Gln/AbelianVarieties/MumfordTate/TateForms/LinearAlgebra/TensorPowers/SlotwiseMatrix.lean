import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.TensorPowers.Defs

open Matrix

namespace MumfordTateTateForms

namespace ShearMatrices

variable {n r : ℕ} {S S' : Type} [CommRing S] [CommRing S']

def SlotwiseKroneckerMatrix (M : Fin r → Matrix (Fin n) (Fin n) S) : Matrix (Fin r → Fin n) (Fin r → Fin n) S :=
  Matrix.of fun x b => ∏ s, M s (x s) (b s)

lemma slotwisePower_eq_kroneckerFamily_mulVec (M : Fin r → Matrix (Fin n) (Fin n) S) (v : (Fin r → Fin n) → S) :
    slotwiseTensorAction M v = SlotwiseKroneckerMatrix M *ᵥ v := rfl

lemma kroneckerFamily_one : SlotwiseKroneckerMatrix (fun _ : Fin r => (1 : Matrix (Fin n) (Fin n) S)) = 1 := by
  ext f g
  simp only [SlotwiseKroneckerMatrix, of_apply, Matrix.one_apply]
  by_cases h : f = g
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨s, hs⟩ : ∃ s, f s ≠ g s := by
      by_contra hc; push_neg at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ s) (if_neg hs)

lemma kroneckerFamily_mul (M M' : Fin r → Matrix (Fin n) (Fin n) S) :
    SlotwiseKroneckerMatrix (fun s => M s * M' s) = SlotwiseKroneckerMatrix M * SlotwiseKroneckerMatrix M' := by
  ext f h
  simp only [SlotwiseKroneckerMatrix, of_apply, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]

lemma kroneckerFamily_smul (c : S) (M : Fin r → Matrix (Fin n) (Fin n) S) :
    SlotwiseKroneckerMatrix (fun s => c • M s) = c ^ r • SlotwiseKroneckerMatrix M := by
  ext f g
  simp [SlotwiseKroneckerMatrix, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma kroneckerFamily_transpose (M : Fin r → Matrix (Fin n) (Fin n) S) : SlotwiseKroneckerMatrix (fun s => (M s)ᵀ) = (SlotwiseKroneckerMatrix M)ᵀ := by
  ext f g
  simp [SlotwiseKroneckerMatrix]

lemma kroneckerFamily_map (f : S →+* S') (M : Fin r → Matrix (Fin n) (Fin n) S) :
    SlotwiseKroneckerMatrix (fun s => (M s).map f) = (SlotwiseKroneckerMatrix M).map f := by
  ext x y
  simp [SlotwiseKroneckerMatrix, map_prod]

def pe (k : ℕ) : Fin (2 * k) ≃ Fin k × Fin 2 where
  toFun s := (⟨s / 2, by omega⟩, ⟨s % 2, by omega⟩)
  invFun p := ⟨2 * p.1 + p.2, by omega⟩
  left_inv s := Fin.ext (by simp only [Fin.val_mk]; omega)
  right_inv p := by
    obtain ⟨a, b⟩ := p
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> simp only [Fin.val_mk] <;> omega

lemma prod_pairs {k : ℕ} (F : Fin (2 * k) → S) :
    ∏ s, F s = ∏ t : Fin k, F ⟨2 * t, by omega⟩ * F ⟨2 * t + 1, by omega⟩ := by
  rw [Fintype.prod_equiv (pe k) F (fun p => F ((pe k).symm p)) (fun s => by simp),
    Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [Fin.prod_univ_two]
  congr 1 <;> congr 1 <;> apply Fin.ext <;> simp [pe]

def pe2 (k : ℕ) : (Fin (2 * k) → Fin n) ≃ (Fin k → Fin n × Fin n) where
  toFun x t := (x ⟨2 * t, by omega⟩, x ⟨2 * t + 1, by omega⟩)
  invFun g s := if (s : ℕ) % 2 = 0 then (g ⟨s / 2, by omega⟩).1 else (g ⟨s / 2, by omega⟩).2
  left_inv x := by
    funext s
    simp only [Fin.val_mk]
    split_ifs with h
    · congr 1; exact Fin.ext (by simp only [Fin.val_mk]; omega)
    · congr 1; exact Fin.ext (by simp only [Fin.val_mk]; omega)
  right_inv g := by
    funext t
    have h1 : 2 * (t : ℕ) % 2 = 0 := by omega
    have h2 : ¬ (2 * (t : ℕ) + 1) % 2 = 0 := by omega
    have e1 : (⟨2 * (t : ℕ) / 2, by omega⟩ : Fin k) = t := Fin.ext (by simp only [Fin.val_mk]; omega)
    have e2 : (⟨(2 * (t : ℕ) + 1) / 2, by omega⟩ : Fin k) = t :=
      Fin.ext (by simp only [Fin.val_mk]; omega)
    simp only [Fin.val_mk, if_pos h1, if_neg h2, e1, e2, Prod.mk.eta]

lemma sum_pairs {k : ℕ} (f : Fin k → Fin n → Fin n → S) :
    ∑ x : Fin (2 * k) → Fin n, ∏ t : Fin k, f t (x ⟨2 * t, by omega⟩) (x ⟨2 * t + 1, by omega⟩) =
      ∏ t, ∑ a, ∑ b, f t a b := by
  have hR : ∏ t, ∑ a, ∑ b, f t a b = ∏ t, ∑ p : Fin n × Fin n, f t p.1 p.2 :=
    Finset.prod_congr rfl fun t _ => (Fintype.sum_prod_type' (f t)).symm
  rw [hR, Fintype.prod_sum]
  exact Fintype.sum_equiv (pe2 k) _ _ (fun x => rfl)

end ShearMatrices

end MumfordTateTateForms
