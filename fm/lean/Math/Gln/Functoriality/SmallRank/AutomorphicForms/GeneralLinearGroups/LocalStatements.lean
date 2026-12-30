import Gln.Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.GlobalStatements
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.HarrisTaylorStatement
import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.HypothesisBundles
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open scoped Pointwise Classical
noncomputable section
namespace AutomorphicRepresentationsGL
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo)
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc
def RankinSelbergLFactorExists : Prop := ∀ (x : Pt) (n m : ℕ) (ρ : Rp (GLv (Fin n) x.v)) (ρ' : Rp (GLv (Fin m) x.v)) ψ,
  0 < n → 0 < m → ρ.Good → ρ'.Good → GoodPsi x ψ → Generic ρ ψ → Generic ρ' ψ → ∃ P, LF ρ ρ' ψ P
def RankinSelbergFunctionalEquationLt : Prop := ∀ (x : Pt) (n m : ℕ) (ρ ρd : Rp (GLv (Fin n) x.v)) (ρ' ρd' : Rp (GLv (Fin m) x.v)) ψ P Pd,
  0 < m → m < n → ρ.Good → ρ'.Good → ρd.Good → ρd'.Good → IsDual ρ ρd → IsDual ρ' ρd' → GoodPsi x ψ →
  Generic ρ ψ → Generic ρ' ψ → LF ρ ρ' ψ P → LF ρd ρd' ψ⁻¹ Pd → ∃ ε : ℂ → ℂ,
  ∀ W ∈ Wh ρ ψ, ∀ W' ∈ Wh ρ' ψ⁻¹, ∀ e e', Quot x.v P (PsiJ ψ 0 W W') e →
    Quot x.v Pd (PsiJ ψ (n - m - 1) (SymplecticTransfer.rt (partialLongWeylElement₂ n m x.v) (tilde W)) (tilde W')) e' →
    ∀ s, e' (1 - s) = centralCharacterNegOne ρ' ^ (n - 1) * ε s * e s
def LocalRankinSelbergEqualRankFE : Prop := ∀ (x : Pt) (n : ℕ) (ρ ρd ρ' ρd' : Rp (GLv (Fin n) x.v)) ψ P Pd,
  0 < n → ρ.Good → ρ'.Good → ρd.Good → ρd'.Good → IsDual ρ ρd → IsDual ρ' ρd' → GoodPsi x ψ →
  Generic ρ ψ → Generic ρ' ψ → LF ρ ρ' ψ P → LF ρd ρd' ψ⁻¹ Pd → ∃ ε : ℂ → ℂ,
  ∀ W ∈ Wh ρ ψ, ∀ W' ∈ Wh ρ' ψ⁻¹, ∀ Φ ∈ SymplecticTransfer.SchwartzBruhatSpace n x.v, ∀ e e', Quot x.v P (PsiE W W' Φ) e →
    Quot x.v Pd (PsiE (tilde W) (tilde W') (hat ψ Φ)) e' → ∀ s, e' (1 - s) = centralCharacterNegOne ρ' ^ (n - 1) * ε s * e s
section seg
variable {K : Type} [Field K] [NumberField K] {v : AdelicSymplecticBasics.Pl K} {n : ℕ}
structure Sg (v : AdelicSymplecticBasics.Pl K) where
  m : ℕ
  σ : Rp (GLv (Fin m) v)
  k : ℕ
  sc : SC σ
def Sg.Mem (Δ : Sg v) (d : ℕ) (τ : Rp (GLv (Fin d) v)) : Prop :=
  ∃ (e : Fin d ≃ Fin Δ.m) (i : ℕ), i ≤ Δ.k ∧ IsIsomorphicRep (reidx e (Δ.σ.tw (i - Δ.k / 2))) τ
def Sg.Sub (Δ Δ' : Sg v) : Prop := ∀ d τ, Δ.Mem d τ → Δ'.Mem d τ
def Sg.Linked (Δ Δ' : Sg v) : Prop :=
  ¬ Δ.Sub Δ' ∧ ¬ Δ'.Sub Δ ∧ ∃ Δ'' : Sg v, ∀ d τ, Δ''.Mem d τ ↔ Δ.Mem d τ ∨ Δ'.Mem d τ
def IsSegmentQuotientFamily (β : SymplecticTransfer.Blocks n) (π : ∀ i, Rp (GLv (β.B i) v)) (Δ : Fin β.r → Sg v) : Prop :=
  ∀ i, IsSeg (Δ i).σ (Δ i).k (reindexToFin (π i))
end seg
def SegmentProductGenericity : Prop := ∀ (x : Pt) (n : ℕ) (β : SymplecticTransfer.Blocks n) (π : ∀ i, Rp (GLv (β.B i) x.v)) Δ, IsSegmentQuotientFamily β π Δ →
  (∀ ψ, GoodPsi x ψ → ∃ Λ ≠ 0, WhF (parabolicProduct β π) ψ Λ) ∧ (IrrFn (ParabolicInducedSpace β π 0) ↔ ∀ i j, ¬ (Δ i).Linked (Δ j))
def GenericEqUnlinkedSegmentProduct : Prop := ∀ (x : Pt) (n : ℕ) (ρ : Rp (GLv (Fin n) x.v)) ψ, 0 < n → ρ.Good → GoodPsi x ψ → Generic ρ ψ →
  ∃ (β : SymplecticTransfer.Blocks n) (π : _) (Δ : _), IsSegmentQuotientFamily β π Δ ∧ (∀ i j, ¬ (Δ i).Linked (Δ j)) ∧ IsIsomorphicRep (parabolicProduct β π) ρ
def ZelevinskyDiscreteSeriesSegmentClassification : Prop := ∀ (x : Pt) (ι : Type) [Fintype ι] [DecidableEq ι] (ρ : Rp (GLv ι x.v)), Nonempty ι →
  ρ.Good → ((∃ δ : SymplecticTransfer.SqInt x.v ι, IsIsomorphicRep ρ (AutomorphicComparison.squareIntegrableRep δ)) ↔
    ∃ Δ : Sg x.v, IsSeg Δ.σ Δ.k (reindexToFin ρ) ∧ ∀ ω, IsLocalCentralCharacter Δ.σ ω → ∀ z, ‖(ω z : ℂ)‖ = 1)
def BoundTowardsRamanujanFinitePlaces : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π : Cusp K (Fin n)) (v : AdelicSymplecticBasics.Pl K),
  0 < n → π.Unitary → ∃ (𝔣 : SymplecticTransfer.Fam n v) (s : Fin 𝔣.β.r → ℝ), Antitone s ∧
    Quo (𝔣.InducedFamilySpace fun i => s i) (π.loc v) ∧ ∀ i, |s i| ≤ 1 / 2 - 1 / ((n : ℝ) ^ 2 + 1)
def WLiftH {k k' : Fld} [NumberField k] [NumberField k'] {n m r : ℕ} (π : Cusp k (Fin n))
    (Pi : Fin r → Cusp k' (Fin m)) : Prop := ∃ B : Finset ℕ, ∀ P hP, Off B P →
  ∃ (t : Fin n → ℂ) (t' : Fin r → Fin m → ℂ), HeckeM (π.loc (ptk k P hP).v) t ∧
    (∀ j, HeckeM ((Pi j).loc (ptk k' P hP).v) (t' j)) ∧ (ms t).map (· ^ relativeResidueDegree₂ k k' P) = ∑ j, ms (t' j)
def RecInd (y : Pt) {n m : ℕ} (β : SymplecticTransfer.Blocks n) (e : ∀ j, β.B j ≃ Fin m) (Pi : Fin β.r → Cusp y.k (Fin m))
    (φ : Par y) : Prop := ∀ ρ, Rp.Good ρ → Quo (ParabolicInducedSpace β (fun j => reidx (e j) ((Pi j).loc y.v)) 0) ρ → rec' y _ ρ = φ
def CyclicBaseChangeLocalParameters : Prop := ∀ (k k' : Fld) [NumberField k] [NumberField k'] (d : ℕ) s σ η (C : CycExt k k' d s σ η),
  d.Prime → ∀ (n m : ℕ) (β : SymplecticTransfer.Blocks n) (e : ∀ j, β.B j ≃ Fin m) (π : Cusp k (Fin n))
    (Pi : Fin β.r → Cusp k' (Fin m)), 0 < m → π.Unitary → (∀ j, (Pi j).Unitary) → WLiftH π Pi →
  (∀ P hP, RecInd (ptk k' P hP) β e Pi (resP (ptk k P hP) (ptk k' P hP) 1 (π.par (ptk k P hP)))) ∧
  (∀ φ, π.parameterAtEmbedding (φ.comp (incl C.le)) = ∑ j, (Pi j).parameterAtEmbedding φ) ∧
  ∀ (w' : RP k') (w : RP k), w'.1.comap (incl C.le) = w.1 → π.parR w = ∑ j, (Pi j).parR w'
end AutomorphicRepresentationsGL
end
end
section
open NumberField
noncomputable section
namespace AutomorphicRepresentationsGL
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory LocalHarmonicAnalysis
def CyclicBaseChangeExistenceDescent : Prop := ∀ (k k' : Fld) [NumberField k] [NumberField k'] (d : ℕ) s σ η, CycExt k k' d s σ η → d.Prime →
  (∀ (n : ℕ) (π : Cusp k (Fin n)), 0 < n → π.Unitary → ¬ CuspIsometricEquivalent π (π.tw η) →
    ∃ π' : Cusp k' (Fin n), π'.Unitary ∧ WLiftH π ![π'] ∧ CuspIsometricEquivalent π' (π'.cj σ)) ∧
  (∀ (n : ℕ) (π' : Cusp k' (Fin n)), 0 < n → π'.Unitary → CuspIsometricEquivalent π' (π'.cj σ) →
    (∃ π : Cusp k (Fin n), π.Unitary ∧ WLiftH π ![π']) ∧ ∀ π₁ π₂ : Cusp k (Fin n), π₁.Unitary → π₂.Unitary →
      WLiftH π₁ ![π'] → WLiftH π₂ ![π'] → ∃ i : ℕ, CuspIsometricEquivalent π₂ ((fun π => π.tw η)^[i] π₁)) ∧
  ∀ (m : ℕ) (π' : Cusp k' (Fin m)), 0 < m → π'.Unitary → ¬ CuspIsometricEquivalent π' (π'.cj σ) → ∃ π : Cusp k (Fin (m * d)),
    π.Unitary ∧ WLiftH π (fun j : Fin d => π'.cj (σ ^ j.val : k' ≃+* k').symm) ∧ CuspIsometricEquivalent π (π.tw η)
def CyclicBaseChangeSelfTwistExistence : Prop := ∀ (k k' : Fld) [NumberField k] [NumberField k'] (d : ℕ) s σ η, CycExt k k' d s σ η → d.Prime →
  ∀ (n : ℕ) (π : Cusp k (Fin n)), 0 < n → π.Unitary → CuspIsometricEquivalent π (π.tw η) → ∃ (m : ℕ) (π' : Cusp k' (Fin m)),
    n = m * d ∧ π'.Unitary ∧ ¬ CuspIsometricEquivalent π' (π'.cj σ) ∧ WLiftH π fun j : Fin d => π'.cj (σ ^ j.val : k' ≃+* k').symm
end AutomorphicRepresentationsGL
end
end
