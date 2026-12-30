import Gln.ArtinConjecture.GaloisFields.Families.Nebentypus.WeightLattice
import Gln.ArtinConjecture.GaloisFields.Families.Nebentypus.ProductLevelKernel
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.TwistedAction
import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.WeylModule.Main
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LowestWeightNebentypus
open DworkFamily.St (Fld Qb Zb Ql)
open ArtinGalois ArtinGalois.Fam ArtinGaloisProofs.NebentypusWeightPart

variable {B : Base} {D : Datum B}

theorem exists_integerUnit_coe_eq_mul {c : Coef B} (a b : Ql B.p) (ha : ∃ o : (CoeffIntegerSubring c)ˣ, ((o : CoeffIntegerSubring c) : Ql B.p) = a)
    (hb : ∃ o : (CoeffIntegerSubring c)ˣ, ((o : CoeffIntegerSubring c) : Ql B.p) = b) : ∃ o : (CoeffIntegerSubring c)ˣ, ((o : CoeffIntegerSubring c) : Ql B.p) = a * b := by
  obtain ⟨o, rfl⟩ := ha
  obtain ⟨o', rfl⟩ := hb
  exact ⟨o * o', by simp⟩

theorem exists_integerUnit_coe_eq_algebraicPart {c : Coef B} (hEp : ∀ (σ : D.K →+* Ql B.p) x, σ x ∈ c.Ep) (χ : Arith D) {cc : ℕ} (hcc : 1 ≤ cc)
    {u : FiniteAdelicGL₁₁ D} (hu : u ∈ LevelSubgroup D 0 cc) : ∃ o : (CoeffIntegerSubring c)ˣ, ((o : CoeffIntegerSubring c) : Ql B.p) = algebraicNebentypusPart χ u := by
  rw [algebraicPart_eq_finprod_nebentypusAlgebraicPart]
  refine finprod_induction (p := fun z => ∃ o : (CoeffIntegerSubring c)ˣ, ((o : CoeffIntegerSubring c) : Ql B.p) = z) ⟨1, rfl⟩ exists_integerUnit_coe_eq_mul fun w => ?_
  refine finprod_induction (p := fun z => ∃ o : (CoeffIntegerSubring c)ˣ, ((o : CoeffIntegerSubring c) : Ql B.p) = z) ⟨1, rfl⟩ exists_integerUnit_coe_eq_mul fun hw => ?_
  unfold NebentypusAlgebraicPart
  refine finprod_induction (p := fun z => ∃ o : (CoeffIntegerSubring c)ˣ, ((o : CoeffIntegerSubring c) : Ql B.p) = z) ⟨1, rfl⟩ exists_integerUnit_coe_eq_mul fun σ => ?_
  obtain ⟨hJ, hJi⟩ := J_of_levelSubgroup hcc hu hw
  have hv := entry_val_one hcc hJ hJi
  rw [← lowerBlockDet_eq_last_diagonal_entry] at hv
  have hx0 : lowerBlockDet D (D.N - 1) (atW D w u) ≠ 0 := ne_zero_of_v hv
  have h1 : σ.1 (lowerBlockDet D (D.N - 1) (atW D w u)) ∈ CoeffIntegerSubring c := continuous_embedding_mem_integers hEp σ.1 σ.2 hv.le
  have h2 : σ.1 (lowerBlockDet D (D.N - 1) (atW D w u))⁻¹ ∈ CoeffIntegerSubring c := continuous_embedding_mem_integers hEp σ.1 σ.2 (by rw [map_inv₀, hv, inv_one])
  let o0 : (CoeffIntegerSubring c)ˣ := ⟨⟨_, h1⟩, ⟨_, h2⟩, Subtype.ext (by
      show σ.1 _ * σ.1 _ = 1
      rw [← map_mul, mul_inv_cancel₀ hx0, map_one]), Subtype.ext (by
      show σ.1 _ * σ.1 _ = 1
      rw [← map_mul, inv_mul_cancel₀ hx0, map_one])⟩
  refine ⟨o0 ^ ((χ.m (rs D.hFK (σ.1.comp (algebraMap D.K (w.adicCompletion D.K)))) : ℤ) * eW w), ?_⟩
  have e : ((Units.map (CoeffIntegerSubring c).subtype.toMonoidHom (o0 ^ ((χ.m (rs D.hFK (σ.1.comp
      (algebraMap D.K (w.adicCompletion D.K)))) : ℤ) * eW w)) : (Ql B.p)ˣ) : Ql B.p) =
      ((Units.map (CoeffIntegerSubring c).subtype.toMonoidHom o0 : (Ql B.p)ˣ) : Ql B.p) ^ ((χ.m (rs D.hFK (σ.1.comp
      (algebraMap D.K (w.adicCompletion D.K)))) : ℤ) * eW w) := by
    rw [map_zpow, Units.val_zpow_eq_zpow_val]
  exact e

theorem integerUnit_coe_ne_zero {c : Coef B} (o : (CoeffIntegerSubring c)ˣ) : ((o : CoeffIntegerSubring c) : Ql B.p) ≠ 0 := by
  intro h
  have := congrArg (fun z : CoeffIntegerSubring c => (z : Ql B.p)) o.val_inv
  simp only [Subring.coe_mul, h, zero_mul, OneMemClass.coe_one] at this
  exact zero_ne_one this

def oU {c : Coef B} (hEp : ∀ (σ : D.K →+* Ql B.p) x, σ x ∈ c.Ep) (χ : Arith D) {cc : ℕ} (hcc : 1 ≤ cc) (u : FiniteAdelicGL₁₁ D) :
    (CoeffIntegerSubring c)ˣ :=
  if hu : u ∈ LevelSubgroup D 0 cc then Classical.choose (exists_integerUnit_coe_eq_algebraicPart hEp χ hcc hu) else 1

def epsA {c : Coef B} (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p) (o : FiniteAdelicGL₁₁ D → (CoeffIntegerSubring c)ˣ) (u : FiniteAdelicGL₁₁ D) : f0.rangeˣ :=
  Units.map f0.rangeRestrict.toMonoidHom (nebentypusInvUnit D c u) *
    (Units.map (f0.rangeRestrict.comp (algebraMap c.O (LevelWeightDiamondAlgebra D c 0))).toMonoidHom (o u))⁻¹

def eps {c : Coef B} (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p) (o : FiniteAdelicGL₁₁ D → (CoeffIntegerSubring c)ˣ) (u : FiniteAdelicGL₁₁ D) : (Ql B.p)ˣ :=
  Units.map f0.range.subtype.toMonoidHom (epsA f0 o u)

theorem eps_val {c : Coef B} {χ : Arith D} {f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p} (hE : EvS χ 0 f0) (o : FiniteAdelicGL₁₁ D → (CoeffIntegerSubring c)ˣ)
    (u : FiniteAdelicGL₁₁ D) : (eps f0 o u : Ql B.p) = f0 (nebentypusInvUnit D c u : LevelWeightDiamondAlgebra D c 0) * ((o u : CoeffIntegerSubring c) : Ql B.p)⁻¹ := by
  have e1 : ∀ o' : c.O, f0 (algebraMap c.O (LevelWeightDiamondAlgebra D c 0) o') = o' := fun o' => hE.1.1 o'
  show f0.range.subtype.toMonoidHom ((epsA f0 o u : f0.rangeˣ) : f0.range) = _
  unfold epsA
  rw [Units.val_mul, map_mul, map_units_inv]
  show f0 (nebentypusInvUnit D c u : LevelWeightDiamondAlgebra D c 0) * (f0 (algebraMap c.O (LevelWeightDiamondAlgebra D c 0) ((o u : CoeffIntegerSubring c) : c.O)))⁻¹ = _
  rw [e1]

end ArtinGaloisProofs.LowestWeightNebentypus
