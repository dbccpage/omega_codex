import Mathlib
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.Statement
import Gln.Functoriality.SmallRank.Statements.CuspForms.Statement
import Gln.Functoriality.SmallRank.Statements.GaloisRepresentations.ConjugateSelfDual
import Gln.Functoriality.SmallRank.Statements.ArtinConjecture.Statement
open NumberField IsDedekindDomain Polynomial Filter DworkFamily.St
noncomputable section
namespace AutomorphyLiftingRestated
variable {l n : ℕ} [Fact l.Prime]

abbrev PadicAlgClosureIntegers₂ (l : ℕ) [Fact l.Prime] : ValuationSubring (Ql l) :=
  (Valued.v : Valuation (Ql l) NNReal).valuationSubring
abbrev ResidueFieldPadicAlgClosure (l : ℕ) [Fact l.Prime] : Type := IsLocalRing.ResidueField (PadicAlgClosureIntegers₂ l)

def up (r : AbsGaloisRat → GL (Fin n) (PadicAlgClosureIntegers₂ l)) : Rep l n := fun g => Matrix.GeneralLinearGroup.map (PadicAlgClosureIntegers₂ l).subtype (r g)
def bar (r : AbsGaloisRat → GL (Fin n) (PadicAlgClosureIntegers₂ l)) (g : AbsGaloisRat) : GL (Fin n) (ResidueFieldPadicAlgClosure l) :=
  Matrix.GeneralLinearGroup.map (IsLocalRing.residue (PadicAlgClosureIntegers₂ l)) (r g)

def Adequate (H : Subgroup (GL (Fin n) (ResidueFieldPadicAlgClosure l))) : Prop :=
  (∀ φ : H →* Multiplicative (ResidueFieldPadicAlgClosure l), φ = 1) ∧
  (∀ c : H → Matrix (Fin n) (Fin n) (ResidueFieldPadicAlgClosure l),
    (∀ g h : H, ∃ t : ResidueFieldPadicAlgClosure l, c (g * h) - (c g + g.1.val * c h * (g.1⁻¹).val) = t • 1) →
    ∃ m : Matrix (Fin n) (Fin n) (ResidueFieldPadicAlgClosure l), ∀ g : H, ∃ t : ResidueFieldPadicAlgClosure l, c g - (g.1.val * m * (g.1⁻¹).val - m) = t • 1) ∧
  Submodule.span (ResidueFieldPadicAlgClosure l) {x : Matrix (Fin n) (Fin n) (ResidueFieldPadicAlgClosure l) | ∃ h ∈ H, (orderOf h).Coprime l ∧ x = h.val} = ⊤

def heckeP {F : Fld} [NumberField F] (n : ℕ) (v : RamanujanSelberg.Pl F) (a : Multiset ℂ) : ℂ[X] :=
  (a.map fun z => X - C ((Real.sqrt (RamanujanSelberg.q v) : ℂ) ^ (n - 1) * z)).prod

structure Setting (F : Fld) [NumberField F] [IsCMField F] (ι : Ql l ≃+* ℂ) (f : RamanujanSelberg.Form F)
    (r : AbsGaloisRat → GL (Fin f.n) (PadicAlgClosureIntegers₂ l)) : Prop where
  two : 2 ≤ f.n
  reg : UnitaryTraceFormula.RegAlg f
  conjSelfDual₂ : UnitaryTraceFormula.ConjSelfDual f
  rep : IsRep F (up r)
  pol : ∀ s : AbsGaloisRat, (∀ x : F, s (x : Qb) = ((IsCMField.complexConj F x : F) : Qb)) → ∃ Y : GL (Fin f.n) (Ql l),
    ∀ g ∈ DworkFamily.St.Gal F, (up r (s * g * s⁻¹)).val =
      (eps l g)⁻¹ ^ (f.n - 1) • (Y.val * ((up r g)⁻¹).val.transpose * Y⁻¹.val)
  unr : ∀ᶠ v : RamanujanSelberg.Pl F in cofinite, ∀ P : Ideal Zb, P.IsMaximal → v.asIdeal = P.under (𝓞 F) →
    ∀ g ∈ Ine P ⊓ DworkFamily.St.Gal F, r g = 1
  cong : ∀ᶠ v : RamanujanSelberg.Pl F in cofinite, ∃ a, RamanujanSelberg.Sat v f.φ a ∧ ∀ P : Ideal Zb, P.IsMaximal →
    v.asIdeal = P.under (𝓞 F) → ∀ g, IsFrob F P g → ∀ i,
      ‖(up r g⁻¹).val.charpoly.coeff i - ι.symm ((heckeP f.n v a).coeff i)‖ < 1
  adequate₃ : Adequate (Subgroup.closure (bar r '' (DworkFamily.St.Gal (F ⊔ cyc l) : Subgroup AbsGaloisRat)))

def Aut (F : Fld) [NumberField F] [IsCMField F] (ι : Ql l ≃+* ℂ) (u : ℕ) (ρ : Rep l n) : Prop :=
  ∃ (hn : 0 < n) (φ : RamanujanSelberg.G F n → ℂ) (hφ : RamanujanSelberg.IsCuspForm φ), UnitaryTraceFormula.ConjSelfDual ⟨n, hn, φ, hφ⟩ ∧
    (∀ τ : F →+* ℂ, RamanujanSelberg.HasInfinitesimalCharacter τ φ ((Multiset.range n).map fun k : ℕ => (u : ℂ) * (((n : ℂ) - 1) / 2 - k))) ∧
    ∀ᶠ v : RamanujanSelberg.Pl F in cofinite, ∃ a, RamanujanSelberg.Sat v φ a ∧ ∀ P : Ideal Zb, P.IsMaximal →
      v.asIdeal = P.under (𝓞 F) → ∀ g, IsFrob F P g →
        (ρ g⁻¹).val.charpoly = (heckeP n v a).map ι.symm.toRingHom

def LiftG : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ)
  (f : RamanujanSelberg.Form F) (r : AbsGaloisRat → GL (Fin f.n) (PadicAlgClosureIntegers₂ l)) (u : ℕ) (a : ℤ), Setting F ι f r →
  Odd u → ¬ l ∣ f.n * u → (l = 2 → ∃ x : F, x ^ 2 = -1) → 2 * a = ((f.n : ℤ) - 1) * (1 - u) →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → (r '' (Ine P ⊓ DworkFamily.St.Gal F : Subgroup AbsGaloisRat)).Finite) →
  (∀ (P : Ideal Zb) (j : Qb →+* Ql l), Ind j P →
    (∃ H ≤ localGaloisSubgroup j F P, IsCrystallineRep H (pullbackToLocalGalois j (up r))) ∧ IsDeRhamLocalRep (localGaloisSubgroup j F P) (pullbackToLocalGalois j (up r)) ∧
    ∀ γ, HasHodgeTateWeightMultiset (localGaloisSubgroup j F P) (pullbackToLocalGalois j (up r)) γ ((Multiset.range f.n).map fun i : ℕ => a + i * u)) →
  Aut F ι u (up r)

def LiftB : Prop := ∀ n : ℕ, 2 ≤ n → ∃ C : ℕ, ∀ (F : Fld) [NumberField F] [IsCMField F] (l : ℕ) [Fact l.Prime]
  (ι : Ql l ≃+* ℂ) (f : RamanujanSelberg.Form F) (r : AbsGaloisRat → GL (Fin f.n) (PadicAlgClosureIntegers₂ l)), f.n = n → C < l →
  ((Ideal.span {(l : ℤ)}).primesOver (𝓞 F)).ncard = Module.finrank ℚ F → Setting F ι f r →
  (∀ τ : F →+* ℂ, RamanujanSelberg.HasInfinitesimalCharacter τ f.φ ((Multiset.range f.n).map fun k : ℕ => ((f.n : ℂ) - 1) / 2 - k)) →
  (∀ v : RamanujanSelberg.Pl F, (l : 𝓞 F) ∈ v.asIdeal → ∃ a, RamanujanSelberg.Sat v f.φ a) →
  (∀ (P : Ideal Zb) (j : Qb →+* Ql l), Ind j P → IsCrystallineRep (localGaloisSubgroup j F P) (pullbackToLocalGalois j (up r)) ∧
    ∀ γ, ∃ M, HasHodgeTateWeightMultiset (localGaloisSubgroup j F P) (pullbackToLocalGalois j (up r)) γ M ∧ ∀ i ∈ M, 0 ≤ i ∧ i ≤ (n : ℤ) - 1) →
  Aut F ι 1 (up r)
end AutomorphyLiftingRestated
