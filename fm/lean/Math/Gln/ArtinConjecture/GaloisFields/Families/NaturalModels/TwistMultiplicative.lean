import Gln.ArtinConjecture.GaloisFields.Families.NaturalModels.CoefficientAlgebra
set_option autoImplicit false
open CategoryTheory Matrix NumberField TensorProduct
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeightModuleCoefficientChange
open ArtinGalois.Fam
open DworkFamily.St (Ql)

variable {B : Base} {D : Datum B} {c : Coef B}

theorem pPart_mul (u v : FiniteAdelicGL₁₁ D) : pPart D (u * v) = pPart D u * pPart D v := by
  funext w
  simp [pPart]

theorem eps_mul_or_bot {lam : RegularWeightTuple D} (W : LowestWeightDataChoice D lam) (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p) (ε : FiniteAdelicGL₁₁ D → (Ql B.p)ˣ)
    (εA : FiniteAdelicGL₁₁ D → f0.rangeˣ) (cc : ℕ)
    (hT : TwIsAct (WeylModuleLattice (CoeffIntegerSubring c) W) (Ql B.p) (fun u : LevelSubgroup D 0 cc => pPart D u.1) (fun u => ε u.1))
    (hε : ∀ u, ((εA u : f0.range) : Ql B.p) = (ε u : Ql B.p)) :
    (∀ u v : LevelSubgroup D 0 cc, εA (u * v).1 = εA u.1 * εA v.1) ∨ WeylModuleLattice (CoeffIntegerSubring c) W = ⊥ := by
  by_cases hb : WeylModuleLattice (CoeffIntegerSubring c) W = ⊥
  · exact Or.inr hb
  left
  intro u v
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  obtain ⟨hst, -, hmul⟩ := hT
  let L := (WeylModuleLattice (CoeffIntegerSubring c) W).subtype.liftBaseChange (Ql B.p)
  have h := congrArg (fun F => L (F ((1 : Ql B.p) ⊗ₜ[CoeffIntegerSubring c] (⟨x, hx⟩ : WeylModuleLattice (CoeffIntegerSubring c) W)))) (hmul u v)
  simp only [twAct, dif_pos (hst _), Module.End.mul_apply, LinearMap.smul_apply, LinearMap.baseChange_tmul,
    map_smul] at h
  have hL : ∀ z : WeylModuleLattice (CoeffIntegerSubring c) W, L ((1 : Ql B.p) ⊗ₜ[CoeffIntegerSubring c] z) = (z : AmbientWeightTensorSpace W) := fun z => by simp [L]
  rw [hL, hL] at h
  have h' : (ε (u * v).1 : Ql B.p) • WeylModulePadicRepresentation W (pPart D (u * v).1) x =
      (ε v.1 : Ql B.p) • (ε u.1 : Ql B.p) • WeylModulePadicRepresentation W (pPart D u.1) (WeylModulePadicRepresentation W (pPart D v.1) x) := h
  clear h
  have h := h'
  rw [smul_smul, Subgroup.coe_mul, pPart_mul, map_mul, Module.End.mul_apply] at h
  have hy : WeylModulePadicRepresentation W (pPart D u.1) (WeylModulePadicRepresentation W (pPart D v.1) x) ≠ 0 := by
    intro h0
    apply hx0
    have e : ∀ g : PadicGeneralLinearProduct D, ∀ z, WeylModulePadicRepresentation W g⁻¹ (WeylModulePadicRepresentation W g z) = z := fun g z => by
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    rw [← e (pPart D v.1) x, ← e (pPart D u.1) (WeylModulePadicRepresentation W (pPart D v.1) x), h0, map_zero, map_zero]
  have hs : (ε (u.1 * v.1) : Ql B.p) = ε u.1 * ε v.1 := by
    have h2 : ((ε (u.1 * v.1) : Ql B.p) - ε v.1 * ε u.1) • WeylModulePadicRepresentation W (pPart D u.1) (WeylModulePadicRepresentation W (pPart D v.1) x) = 0 := by
      have e := sub_smul (R := Ql B.p) (M := AmbientWeightTensorSpace W) (ε (u.1 * v.1) : Ql B.p) ((ε v.1 : Ql B.p) * ε u.1)
        (WeylModulePadicRepresentation W (pPart D u.1) (WeylModulePadicRepresentation W (pPart D v.1) x))
      exact e.trans (sub_eq_zero.2 h)
    rcases smul_eq_zero.1 h2 with h3 | h3
    · rw [sub_eq_zero] at h3
      rw [h3, mul_comm]
    · exact absurd h3 hy
  apply Units.ext
  apply Subtype.ext
  rw [Units.val_mul, Subring.coe_mul, hε, hε, hε]
  exact hs

end ArtinGaloisProofs.WeightModuleCoefficientChange
