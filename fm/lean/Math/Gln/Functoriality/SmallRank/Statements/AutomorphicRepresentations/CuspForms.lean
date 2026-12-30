import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.AutomorphicModel
import Gln.Functoriality.SmallRank.Assembly.AutomorphicComparison.GlobalStatement
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
noncomputable section
namespace AutomorphicRepresentationsGL.T
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
def Inv : Prop := ∀ (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι] [DecidableEq ι]
  [LinearOrder ι] (π : Cusp K ι), SymplecticTransfer.IsRightInvariantSpace π.1 ∧ π.1 ≠ ⊥ ∧
  (∀ φ ∈ π.1, Continuous φ ∧ ∀ γ g, φ (rationalToAdelicGL₄ K ι γ * g) = φ g) ∧ (∀ s s', Cen π.1 s → Cen π.1 s' → s = s')
def conjFunctionSubmodule {X : Type} (V : Submodule ℂ (X → ℂ)) : Submodule ℂ (X → ℂ) := Submodule.span ℂ (star '' (V : Set _))
def Cusps : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π : Cusp K (Fin n)),
  IsCusp (π.1.map (LinearMap.funLeft ℂ ℂ adelicOuterInvolution)) ∧ π.dual.dual = π ∧ IsCusp (conjFunctionSubmodule π.1) ∧
  (∀ χ : Hecke K, IsCusp (π.1.map (mulFn fun g => χ.χ (adelicDet g)))) ∧
  (∀ z : ℂ, IsCusp (π.1.map (mulFn fun g => (abI (adelicDet g) : ℂ) ^ z))) ∧
  (π.Unitary → π.dual.Unitary) ∧ (0 < n → ∃ x : ℝ, (π.twAbs x).Unitary)
def HeckeAbs : Prop := ∀ (K : Type) [Field K] [NumberField K],
  (∀ z : ℂ, ∃ χ : Hecke K, ∀ x, (χ.χ x : ℂ) = (abI x : ℂ) ^ z) ∧
  ∀ χ : Hecke K, (∃ r : ℝ, ∀ x, ‖(χ.χ x : ℂ)‖ = abI x ^ r) ∧
    ∀ v, Continuous (χ.loc v) ∧ ∀ x, χ.loc v x = χ.χ (localIdeleEmbedding₂ v x)
def Conj : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (σ : K ≃+* L)
  (n : ℕ), (∃! e : GA K (Fin n) ≃ₜ* GA L (Fin n), Along σ e) ∧
  ∀ π : Cusp L (Fin n), ∃! π' : Cusp K (Fin n), IsConj σ π' π
def GL1CuspFormsAreHeckeCharacters : Prop := CharCusp ∧ ∀ (K : Type) [Field K] [NumberField K] (π : Cusp K (Fin 1)),
  ∃! χ : Hecke K, π.IsChar χ
def CentralCharacterExistsUnique : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π : Cusp K (Fin n)), 0 < n →
  ∃! ω : Hecke K, π.IsCC ω
def LocalComponentsAdmissible : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π : Cusp K (Fin n)) (v : Pl K),
  π.IsLoc v (π.loc v) ∧ SymplecticTransfer.Admis (π.loc v).π ∧ (∀ ρ, π.IsLoc v ρ → IsIsomorphicRep ρ (π.loc v)) ∧
  (∀ χ : Hecke K, (π.tw χ).IsLoc v (twC (π.loc v) ((χ.loc v).comp GeneralLinearGroup.det))) ∧
  (∀ z : ℂ, (π.twAbs z).IsLoc v ((π.loc v).tw z)) ∧
  (∀ ω, π.IsCC ω → IsLocalCentralCharacter (π.loc v) (ω.loc v)) ∧
  (∀ ρ : Rp (GLv (Fin n) v), (∃ e : ρ.Y ≃ₗ[ℂ] (π.loc v).Y, ∀ g y,
    e (ρ.π g y) = (π.loc v).π (SymplecticTransfer.starGL g) (e y)) → π.dual.IsLoc v ρ) ∧
  (π.Unitary → ∀ π' : Cusp K (Fin n), π'.1 = conjFunctionSubmodule π.1 → IsDual (π.loc v) (π'.loc v))
def LocInf : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π : Cusp K (Fin n)),
  (∀ w, (∀ φ, HasRealParameter (jR w) π.1 φ ↔ φ = π.parR w) ∧ π.dual.parR w = SymmetricPowerDeduction.Loc.dualP (l := WeilDeligneTheory.locR) (π.parR w) ∧
    (∀ π' : Cusp K (Fin n), π'.1 = conjFunctionSubmodule π.1 →
      π'.parR w = (π.parR w).map fun a => (a.1.dual, a.2)) ∧
    (∀ (χ : Hecke K) (e : Bool) (t x : ℝ), (∀ y : ℝˣ, (χ.χ (adelicDet (jR w
        (GeneralLinearGroup.scalar (Fin 1) y))) : ℂ) = chR e.toNat (x + t * Complex.I) y) →
      (π.tw χ).parR w = SymmetricPowerDeduction.Loc.tenP (l := WeilDeligneTheory.locR) (π.parR w) {(.inl (e, t), x)}) ∧
    ∀ ω, π.IsCC ω → (ω.χ (adelicDet (jR w (GeneralLinearGroup.scalar (Fin 1) (-1)))) : ℂ) =
      (-1) ^ (SymmetricPowerDeduction.detSign (π.parR w)).val) ∧
  ∀ w, (∀ φ, HasComplexParameter (jC w) π.1 φ ↔ φ = π.parC w) ∧ π.dual.parC w = (π.parC w).map (fun a => (-a.1, -a.2)) ∧
    (∀ (χ : Hecke K) (k : ℤ) (u : ℂ), (∀ y : ℂˣ, (χ.χ (adelicDet (jC w
        (GeneralLinearGroup.scalar (Fin 1) y))) : ℂ) = chC k u y) →
      (π.tw χ).parC w = (π.parC w).map fun a => (a.1 + k, a.2 + u)) ∧
    ∀ ω, π.IsCC ω → ∀ y : ℂˣ, (ω.χ (adelicDet (jC w (GeneralLinearGroup.scalar (Fin 1) y))) : ℂ) =
      chC ((π.parC w).map (·.1)).sum ((π.parC w).map (·.2)).sum y
def ComplexConjLocalComponents : Prop := ∀ (K : Type) [Field K] [NumberField K] [IsCMField K] (n : ℕ) (π : Cusp K (Fin n)),
  ∀ w, (π.cj (IsCMField.complexConj K).toRingEquiv).parC w = (π.parC w).map fun a => (-a.1, a.2)
def LocConj : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] (σ : K ≃+* L)
  (n : ℕ) (π' : Cusp K (Fin n)) (π : Cusp L (Fin n)) (v : Pl K) (w : Pl L), IsConj σ π' π →
  (∀ a : 𝓞 K, a ∈ v.asIdeal ↔ RingOfIntegers.mapRingHom σ.toRingHom a ∈ w.asIdeal) →
  ∃ c : Fv K v ≃+* Fv L w, Isometry c ∧ (∀ a, c (AdelicSymplecticBasics.toV v a) = AdelicSymplecticBasics.toV w (σ a)) ∧
    π'.IsLoc v ⟨(π.loc w).Y, (π.loc w).π.comp (GeneralLinearGroup.map c.toRingHom)⟩
open Classical in
def Cmp : Prop := ∀ (K : Type) [Field K] [NumberField K] [IsTotallyReal K] (S0 : Finset (Pl K))
  (ι : Type) [Fintype ι] [DecidableEq ι] [LinearOrder ι] (n : ℕ) (e : Fin n ≃o ι),
  ∃ (E : GA K (Fin n) ≃ₜ* SymplecticTransfer.AdelicGL K S0 ι) (C : SymplecticTransfer.CuspFin K S0 ι → ℝ → Cusp K (Fin n)),
    (∀ γ, E (rationalToAdelicGL₄ K _ γ) = SymplecticTransfer.rationalToAdelicGL₃ (Units.map (Matrix.reindexAlgEquiv K K e.toEquiv).toMulEquiv.toMonoidHom γ)) ∧
    (∀ g, SymplecticTransfer.abDet (E g) = abI (adelicDet g)) ∧
    (∀ w (g : GL (Fin n) ℝ), (E (jR w g)).2 = 1 ∧ ∀ a b, (E (jR w g)).1.val (e a) (e b) =
      (fun w' => if w' = w.1 then g.val a b else (1 : Matrix (Fin n) (Fin n) ℝ) a b,
        (1 : Matrix (Fin n) (Fin n) _) a b)) ∧
    (∀ (v : SymplecticTransfer.Pf K S0) g, (E (finitePlaceEmbeddingGL v.1 g)).1 = 1 ∧ SymplecticTransfer.EmbAt v
      (Units.map (Matrix.reindexAlgEquiv (Fv K v.1) (Fv K v.1) e.toEquiv).toMulEquiv.toMonoidHom g) (E (finitePlaceEmbeddingGL v.1 g)).2) ∧
    (∀ ρ t, (C ρ t).Unitary ∧ C ρ t = (C ρ 0).twAbs (t * Complex.I) ∧ Cen (C ρ 0).1 0 ∧
      (∀ φ, φ ∈ (C ρ 0).1 ↔ Cen (Submodule.span ℂ {φ}) 0 ∧ ∃ φ' ∈ ρ.ρ, ∀ g : SymplecticTransfer.G1 K S0 ι,
        φ' g = φ (E.symm g.1)) ∧
      ∀ v (c : SymplecticTransfer.LocComp ρ v), (C ρ 0).IsLoc v.1 (reidx e.toEquiv (AutomorphicComparison.localComponentRep c))) ∧
    (0 < n → ∀ π : Cusp K (Fin n), π.Unitary → ∃ ρ t, C ρ t = π)
end AutomorphicRepresentationsGL.T
