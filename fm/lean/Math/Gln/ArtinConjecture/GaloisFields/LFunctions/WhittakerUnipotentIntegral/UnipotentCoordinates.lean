import Gln.ArtinConjecture.GaloisFields.LFunctions.ElementaryDecomposition.UnipotentProduct
import Gln.ArtinConjecture.GaloisFields.LFunctions.WhittakerUnipotentIntegral.Integrability
import Gln.ArtinConjecture.GaloisFields.LFunctions.ElementaryZetaIntegral.Support
set_option autoImplicit false
open MeasureTheory Matrix LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z ArtinGalois.LocalZetaUnfolding
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.UnipotentIntegralEq
variable {x : LF} {n : ℕ}

theorem unip_single (p : UnipotentIndex n) (a : x.K) (r b : Fin n) :
    unip (Pi.single p a) r b = if r = b then 1 else if r = p.1.1 ∧ b = p.1.2 then a else 0 := by
  by_cases h1 : r = b
  · simp [unip, h1]
  · by_cases h2 : r < b
    · simp only [unip, of_apply, h1, h2, if_false, dif_pos]
      by_cases h3 : r = p.1.1 ∧ b = p.1.2
      · have : (⟨(r, b), h2⟩ : UnipotentIndex n) = p := Subtype.ext (Prod.ext h3.1 h3.2)
        rw [this, Pi.single_eq_same, if_pos h3]
      · rw [Pi.single_apply, if_neg, if_neg h3]
        intro h; apply h3; rw [← h]; exact ⟨rfl, rfl⟩
    · have hp := p.2
      simp only [unip, of_apply, h1, h2, if_false, dif_neg, not_false_eq_true]
      rw [if_neg]; rintro ⟨rfl, rfl⟩; exact h2 hp

theorem mul_unip_single (X : Matrix (Fin n) (Fin n) x.K) (p : UnipotentIndex n) (a : x.K) (r b : Fin n) :
    (X * unip (Pi.single p a)) r b = X r b + if b = p.1.2 then X r p.1.1 * a else 0 := by
  have hp : p.1.1 ≠ p.1.2 := ne_of_lt p.2
  rw [mul_apply]
  have e : ∀ l, X r l * unip (Pi.single p a) l b =
      (if l = b then X r l else 0) + (if l = p.1.1 then (if b = p.1.2 then X r l * a else 0) else 0) := by
    intro l
    rw [unip_single]
    by_cases h1 : l = b
    · subst h1
      have : ¬ (l = p.1.1 ∧ l = p.1.2) := fun h => hp (h.1.symm.trans h.2)
      by_cases h2 : l = p.1.1
      · simp [h2, hp]
      · simp [h2]
    · by_cases h2 : l = p.1.1
      · by_cases h3 : b = p.1.2 <;> simp [h2, h3, hp]
      · simp [h1, h2]
  rw [Finset.sum_congr rfl fun l _ => e l, Finset.sum_add_distrib]
  simp

theorem unip_single_mul (X : Matrix (Fin n) (Fin n) x.K) (p : UnipotentIndex n) (a : x.K) (r b : Fin n) :
    (unip (Pi.single p a) * X) r b = X r b + if r = p.1.1 then a * X p.1.2 b else 0 := by
  have hp : p.1.1 ≠ p.1.2 := ne_of_lt p.2
  rw [mul_apply]
  have e : ∀ l, unip (Pi.single p a) r l * X l b =
      (if r = l then X l b else 0) + (if l = p.1.2 then (if r = p.1.1 then a * X l b else 0) else 0) := by
    intro l
    rw [unip_single]
    by_cases h1 : r = l
    · subst h1
      by_cases h2 : r = p.1.2
      · have : r ≠ p.1.1 := fun h => hp (h.symm.trans h2)
        simp [h2, hp, hp.symm]
      · simp [h2]
    · by_cases h2 : l = p.1.2
      · by_cases h3 : r = p.1.1 <;> simp [h1, h2, h3, hp, hp.symm]
      · simp [h1, h2]
  rw [Finset.sum_congr rfl fun l _ => e l, Finset.sum_add_distrib]
  simp

theorem unipotentCharacter_single (D : Ms x) (p : UnipotentIndex n) (a : x.K) :
    psiN D (Pi.single p a) = (D.ψ (if p.1.1.val + 1 = p.1.2.val then a else 0) : ℂ) := by
  unfold psiN
  congr 2
  rw [Finset.sum_eq_single p.1.1]
  · rw [Finset.sum_eq_single p.1.2]
    · split_ifs with h
      · rw [unip_single, if_neg (ne_of_lt p.2), if_pos ⟨rfl, rfl⟩]
      · rfl
    · intro b _ hb
      split_ifs with h
      · rw [unip_single, if_neg, if_neg]
        · rintro ⟨_, h2⟩; exact hb h2
        · intro e; rw [e] at h; omega
      · rfl
    · simp
  · intro r _ hr
    refine Finset.sum_eq_zero fun b _ => ?_
    split_ifs with h
    · rw [unip_single, if_neg, if_neg]
      · rintro ⟨h2, _⟩; exact hr h2
      · intro e; rw [e] at h; omega
    · rfl
  · simp

end ArtinGaloisProofs.UnipotentIntegralEq

namespace ArtinGaloisProofs.UnipotentIntegralEq
variable {x : LF} {k : ℕ}

def qq (p : UnipotentIndex (k + 1)) : Fin (k + 1) := ⟨p.1.1.val + 1, by have h := p.2; have := p.1.2.isLt; rw [Fin.lt_def] at h; omega⟩
def qj (p : UnipotentIndex (k + 1)) (hp : p.1.2.val < k) : Fin (k + 1) := ⟨p.1.2.val + 1, by omega⟩
def pp (p : UnipotentIndex (k + 1)) (hp : p.1.2.val < k) : UnipotentIndex (k + 1) :=
  ⟨(qq p, qj p hp), by have h := p.2; rw [Fin.lt_def] at h ⊢; simp [qq, qj]; omega⟩

theorem cm_mul_last (c : Fin (k + 1) → x.K) (p : UnipotentIndex (k + 1)) (hp : p.1.2.val = k) (a : x.K) :
    cm c * unip (Pi.single p a) = cm (c + Pi.single (qq p) a) := by
  ext r b
  rw [mul_unip_single]
  have h1 : p.1.1.val < p.1.2.val := p.2
  simp only [cm, of_apply, Pi.add_apply, Pi.single_apply, qq, Fin.ext_iff]
  split_ifs <;> first | (exfalso; omega) | ring1 | (simp; done) | skip

theorem cm_mul_mid (c : Fin (k + 1) → x.K) (p : UnipotentIndex (k + 1)) (hp : p.1.2.val < k) (a : x.K) :
    cm c * unip (Pi.single p a) = unip (Pi.single (pp p hp) a) * cm (c + Pi.single (qq p) (-(a * c (qj p hp)))) := by
  ext r b
  rw [mul_unip_single, unip_single_mul]
  have h1 : p.1.1.val < p.1.2.val := p.2
  simp only [cm, of_apply, Pi.add_apply, Pi.single_apply, qq, qj, pp, Fin.ext_iff]
  split_ifs <;> first | (exfalso; omega) | ring1 | (simp; done) | skip

theorem unipotentCharacter_single_pp (D : Ms x) (p : UnipotentIndex (k + 1)) (hp : p.1.2.val < k) (a : x.K) :
    psiN D (Pi.single (pp p hp) a) = psiN D (Pi.single p a) := by
  rw [unipotentCharacter_single, unipotentCharacter_single]
  simp only [pp, qq, qj]
  congr 2
  simp

end ArtinGaloisProofs.UnipotentIntegralEq
