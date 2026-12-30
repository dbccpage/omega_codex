import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.CongruenceNeighbourhood
import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.DeepCentralCharacter
import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.TwistedRepresentation
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FamilyCount
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicAnalyticInputs

section eig
variable {F : Type} [Field F] [NumberField F] {n : ℕ} (w : RamanujanSelberg.Pl F) (φ' : RamanujanSelberg.G F n → ℂ)

def eigSub (hne : φ' ≠ 0) : Subgroup (GL (Fin n) (w.adicCompletion F)) where
  carrier := {g | ∃ c : ℂ, ∀ h, φ' (h * RamanujanSelberg.finitePlaceEmbedding w g) = c * φ' h}
  one_mem' := ⟨1, fun h => by simp⟩
  mul_mem' := by
    rintro a b ⟨c1, h1⟩ ⟨c2, h2⟩
    exact ⟨c2 * c1, fun h => by rw [map_mul, ← mul_assoc, h2, h1, mul_assoc]⟩
  inv_mem' := by
    rintro a ⟨c, hc⟩
    have hc0 : c ≠ 0 := by
      rintro rfl
      apply hne
      funext x
      have := hc (x * RamanujanSelberg.finitePlaceEmbedding w a⁻¹)
      rwa [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one, zero_mul] at this
    refine ⟨c⁻¹, fun h => ?_⟩
    have := hc (h * RamanujanSelberg.finitePlaceEmbedding w a⁻¹)
    rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] at this
    rw [this, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul]

def fixSub : Subgroup (GL (Fin n) (w.adicCompletion F)) where
  carrier := {g | ∀ h, φ' (h * RamanujanSelberg.finitePlaceEmbedding w g) = φ' h}
  one_mem' := fun h => by simp
  mul_mem' := by
    intro a b ha hb h
    rw [map_mul, ← mul_assoc, hb, ha]
  inv_mem' := by
    intro a ha h
    have := ha (h * RamanujanSelberg.finitePlaceEmbedding w a⁻¹)
    rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] at this
    exact this.symm

def eigVal (g : GL (Fin n) (w.adicCompletion F)) : ℂ :=
  if h : ∃ c : ℂ, ∀ x, φ' (x * RamanujanSelberg.finitePlaceEmbedding w g) = c * φ' x then h.choose else 0

theorem eigVal_spec (hne : φ' ≠ 0) (g : GL (Fin n) (w.adicCompletion F)) (hg : g ∈ eigSub w φ' hne) (h : RamanujanSelberg.G F n) :
    φ' (h * RamanujanSelberg.finitePlaceEmbedding w g) = eigVal w φ' g * φ' h := by
  have hg' : ∃ c : ℂ, ∀ x, φ' (x * RamanujanSelberg.finitePlaceEmbedding w g) = c * φ' x := hg
  unfold eigVal
  rw [dif_pos hg']
  exact hg'.choose_spec h

theorem eigVal_eq (hne : φ' ≠ 0) (g : GL (Fin n) (w.adicCompletion F)) {c : ℂ}
    (hc : ∀ h, φ' (h * RamanujanSelberg.finitePlaceEmbedding w g) = c * φ' h) : eigVal w φ' g = c := by
  obtain ⟨h0, hh0⟩ := Function.ne_iff.1 hne
  have a := eigVal_spec w φ' hne g ⟨c, hc⟩ h0
  rw [hc] at a
  exact (mul_right_cancel₀ hh0 a).symm

end eig

section cong
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

theorem v_unif_pow {w : RamanujanSelberg.Pl F} {ϖ : (w.adicCompletion F)ˣ} (h : RamanujanSelberg.Unif w ϖ) (m : ℕ) :
    Valued.v ((ϖ : w.adicCompletion F) ^ m) = WithZero.exp (-(m : ℤ)) := by
  rw [map_pow, show Valued.v (ϖ : w.adicCompletion F) = WithZero.exp (-1 : ℤ) from h, ← WithZero.exp_nsmul]
  congr 1
  simp

theorem cong_fix {w : RamanujanSelberg.Pl F} {ϖ : (w.adicCompletion F)ˣ} (hϖ : RamanujanSelberg.Unif w ϖ) {e : ℕ} (he : 2 ≤ e)
    (ψ₀ : AddChar (IsLocalRing.ResidueField (w.adicCompletionIntegers F)) ℂ)
    (β : Matrix (Fin n) (Fin n) (IsLocalRing.ResidueField (w.adicCompletionIntegers F))) (φ' : RamanujanSelberg.G F n → ℂ)
    (hlaw : ∀ (X : Matrix (Fin n) (Fin n) (w.adicCompletionIntegers F)) (g : GL (Fin n) (w.adicCompletion F)),
      g.val = 1 + (ϖ : w.adicCompletion F) ^ (e - 1) • X.map (fun y => (y : w.adicCompletion F)) →
      ∀ h, φ' (h * RamanujanSelberg.finitePlaceEmbedding w g) = ψ₀ (Matrix.trace (β * X.map (IsLocalRing.residue _))) * φ' h)
    (g : GL (Fin n) (w.adicCompletion F))
    (hg : ∀ i j, Valued.v (g.val i j - (1 : Matrix (Fin n) (Fin n) (w.adicCompletion F)) i j) ≤
      Valued.v (((ϖ ^ e : (w.adicCompletion F)ˣ)) : w.adicCompletion F)) :
    ∀ h, φ' (h * RamanujanSelberg.finitePlaceEmbedding w g) = φ' h := by
  set m := e - 1 with hm
  have hm1 : e = m + 1 := by omega
  have hp0 : ((ϖ : w.adicCompletion F) ^ m) ≠ 0 := pow_ne_zero _ (Units.ne_zero ϖ)
  have hbound : ∀ i j, Valued.v (((ϖ : w.adicCompletion F) ^ m)⁻¹ *
      (g.val i j - (1 : Matrix (Fin n) (Fin n) (w.adicCompletion F)) i j)) ≤ WithZero.exp (-1 : ℤ) := by
    intro i j
    have h1 := hg i j
    rw [Units.val_pow_eq_pow_val, v_unif_pow hϖ, hm1] at h1
    rw [map_mul, map_inv₀, v_unif_pow hϖ]
    calc (WithZero.exp (-(m : ℤ)))⁻¹ * Valued.v (g.val i j - (1 : Matrix (Fin n) (Fin n) _) i j)
        ≤ (WithZero.exp (-(m : ℤ)))⁻¹ * WithZero.exp (-((m + 1 : ℕ) : ℤ)) := by gcongr
      _ = WithZero.exp (-1 : ℤ) := by
        rw [← WithZero.exp_neg, ← WithZero.exp_add]
        congr 1
        push_cast
        ring
  have hle1 : WithZero.exp (-1 : ℤ) ≤ (1 : WithZero (Multiplicative ℤ)) := by decide
  let X : Matrix (Fin n) (Fin n) (w.adicCompletionIntegers F) := fun i j =>
    ⟨((ϖ : w.adicCompletion F) ^ m)⁻¹ * (g.val i j - (1 : Matrix (Fin n) (Fin n) (w.adicCompletion F)) i j),
      (hbound i j).trans hle1⟩
  have hgX : g.val = 1 + (ϖ : w.adicCompletion F) ^ (e - 1) • X.map (fun y => (y : w.adicCompletion F)) := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, ← hm]
    show g.val i j = (1 : Matrix (Fin n) (Fin n) (w.adicCompletion F)) i j + (ϖ : w.adicCompletion F) ^ m *
      (((ϖ : w.adicCompletion F) ^ m)⁻¹ * (g.val i j - (1 : Matrix (Fin n) (Fin n) (w.adicCompletion F)) i j))
    rw [← mul_assoc, mul_inv_cancel₀ hp0, one_mul]
    ring
  have hX0 : X.map (IsLocalRing.residue _) = 0 := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.map_apply, Matrix.zero_apply]
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      integers_isUnit_iff (x := LocalCorrespondence.lf w)]
    intro h1
    have := (hbound i j)
    have h2 : Valued.v ((X i j : w.adicCompletion F)) = 1 := h1
    rw [h2] at this
    exact absurd this (by decide)
  intro h
  rw [hlaw X g hgX h, hX0, Matrix.mul_zero, Matrix.trace_zero, AddChar.map_zero_eq_one, one_mul]

end cong

end ArtinGaloisProofs.FamilyCount
