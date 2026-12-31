import Gln.AnabelianGeometry.Foundations.Adeles.LevelNorm.LevelInclusion

namespace PadicSections
namespace G

open Classical B ProSigmaTower SigmaPlaceStabilizerConj FunctionFieldLFunctionRoots

section
variable {K K' : Type} [Field K] [Field K'] [Algebra K K']

def valuationSubringMapOver (O : ValuationSubring K) (O' : ValuationSubring K')
    (h : O'.comap (algebraMap K K') = O) : O →+* O' :=
  ((algebraMap K K').comp O.subtype).codRestrict O' fun a =>
    ValuationSubring.mem_comap.mp (show (a : K) ∈ O'.comap (algebraMap K K') by rw [h]; exact a.2)

theorem valuationSubringMapOver_val (O : ValuationSubring K) (O' : ValuationSubring K')
    (h : O'.comap (algebraMap K K') = O) (a : O) :
    ((valuationSubringMapOver O O' h a : O') : K') = algebraMap K K' a := rfl

instance valuationSubringMapOver_loc (O : ValuationSubring K) (O' : ValuationSubring K')
    (h : O'.comap (algebraMap K K') = O) : IsLocalHom (valuationSubringMapOver O O' h) := by
  refine ⟨fun a ha => ?_⟩
  rw [ValuationSubring.valuation_eq_one_iff, valuationSubringMapOver_val] at ha
  have a0 : (a : K) ≠ 0 := by
    intro h0; rw [h0, map_zero, map_zero] at ha; exact zero_ne_one ha
  have h2 : (a : K)⁻¹ ∈ O'.comap (algebraMap K K') := by
    rw [ValuationSubring.mem_comap, ← ValuationSubring.valuation_le_one_iff, map_inv₀,
      map_inv₀, ha, inv_one]
  have h1 : (a : K)⁻¹ ∈ O := h ▸ h2
  refine ⟨⟨a, ⟨(a : K)⁻¹, h1⟩, Subtype.ext (mul_inv_cancel₀ a0), Subtype.ext (inv_mul_cancel₀ a0)⟩, rfl⟩

noncomputable def residueFieldMapOver₂ (O : ValuationSubring K) (O' : ValuationSubring K')
    (h : O'.comap (algebraMap K K') = O) :
    IsLocalRing.ResidueField O →+* IsLocalRing.ResidueField O' :=
  IsLocalRing.ResidueField.map (valuationSubringMapOver O O' h)

noncomputable def residueDegreeOver (O : ValuationSubring K) (O' : ValuationSubring K')
    (h : O'.comap (algebraMap K K') = O) : ℕ :=
  letI := (residueFieldMapOver₂ O O' h).toAlgebra
  Module.finrank (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField O')

noncomputable def residueNormOver (O : ValuationSubring K) (O' : ValuationSubring K')
    (h : O'.comap (algebraMap K K') = O) :
    IsLocalRing.ResidueField O' →* IsLocalRing.ResidueField O :=
  letI := (residueFieldMapOver₂ O O' h).toAlgebra
  Algebra.norm (IsLocalRing.ResidueField O)

end

def NormOrderAndResidueUnramified : Prop :=
  ∀ (K K' : Type) [Field K] [Field K'] [Algebra K K'], FiniteDimensional K K' →
    Algebra.IsSeparable K K' →
  ∀ O : ValuationSubring K, IsDiscreteValuationRing O → Finite (IsLocalRing.ResidueField O) →
  ∀ t : K, O.valuation t < 1 → (∀ a : K, O.valuation a < 1 → O.valuation a ≤ O.valuation t) →
  ∀ (S : Finset (ValuationSubring K')) (hS : ∀ O', O' ∈ S ↔ O'.comap (algebraMap K K') = O),
  (∀ O' ∈ S, IsDiscreteValuationRing O' ∧ O'.valuation (algebraMap K K' t) < 1 ∧
    ∀ a : K', O'.valuation a < 1 → O'.valuation a ≤ O'.valuation (algebraMap K K' t)) →
  ∀ (a' : K') (o : ValuationSubring K' → ℤ), a' ≠ 0 →
    (∀ O' ∈ S, O'.valuation a' = O'.valuation (algebraMap K K' t) ^ (o O')) →
    O.valuation (Algebra.norm K a') =
      O.valuation t ^ (∑ O' ∈ S.attach, (residueDegreeOver O O'.1 ((hS O'.1).1 O'.2) : ℤ) * o O'.1) ∧
    ∀ (b : O) (b' : (O' : ValuationSubring K') → O'),
      (b : K) = Algebra.norm K a' *
        t ^ (-(∑ O' ∈ S.attach, (residueDegreeOver O O'.1 ((hS O'.1).1 O'.2) : ℤ) * o O'.1)) →
      (∀ O' ∈ S, (b' O' : K') = a' * algebraMap K K' t ^ (-(o O'))) →
      IsLocalRing.residue O b =
        ∏ O' ∈ S.attach, residueNormOver O O'.1 ((hS O'.1).1 O'.2) (IsLocalRing.residue O'.1 (b' O'.1))

def DeeperLevelFiniteSeparable : Prop :=
    ∀ (p q : ℕ) (g : ℤ) (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    (ps : primeToPTower k L A p ≃+* primeToPTower k L A p), TowerConverseHypotheses p q g ps →
    ∀ (_ : MulAction (primeToPGaloisGroup k L A p) (primeToPTowerPlaces k L A p))
      (V : FrobeniusGroupData k (primeToPGaloisGroup k L A p) (primeToPTowerPlaces k L A p)), IsTowerGroupData (q := q) ps V →
    ∀ (N : Subgroup (primeToPGaloisGroup k L A p)) (j : ℕ), V.Lev N j →
    ∀ (F : Type) (_ : Field F) (_ : Fintype F) (_ : Algebra F (levelFixedField₂ ps V N j))
      (e : V.orbitPlaces (V.levelSubgroup₃ N j) ≃ HPlace F (levelFixedField₂ ps V N j)), IsLevelFieldData (q := q) ps V N j F e →
    ∀ (m : ℕ) (_ : V.Lev N (j * m)) (F' : Type) (_ : Field F') (_ : Fintype F')
      (_ : Algebra F' (levelFixedField₂ ps V N (j * m)))
      (e' : V.orbitPlaces (V.levelSubgroup₃ N (j * m)) ≃ HPlace F' (levelFixedField₂ ps V N (j * m))),
      IsLevelFieldData (q := q) ps V N (j * m) F' e' →
    letI : Algebra (levelFixedField₂ ps V N j) (levelFixedField₂ ps V N (j * m)) := (levelFieldInclusion (ps := ps) V N j m).toAlgebra
    FiniteDimensional (levelFixedField₂ ps V N j) (levelFixedField₂ ps V N (j * m)) ∧
      Algebra.IsSeparable (levelFixedField₂ ps V N j) (levelFixedField₂ ps V N (j * m))

end G
end PadicSections
