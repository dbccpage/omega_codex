import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.FinitePlaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.LocalParameters
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open scoped Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL
open AutomorphicComparison (Rp GLv)
open SymmetricPowerDeduction.Loc WeilDeligneTheory
def reidx {A : Type} [CommRing A] {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    (e : ι' ≃ ι) (ρ : Rp (GL ι A)) : Rp (GL ι' A) :=
  ⟨ρ.Y, ρ.π.comp (Units.map (Matrix.reindexAlgEquiv A A e).toMulEquiv.toMonoidHom)⟩
abbrev RecFun (x : Pt) : Type 1 :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι], Rp (GLv ι x.v) → Par x
structure IsRec (x : Pt) (r : RecFun x) : Prop where
  iso : ∀ ι [Fintype ι] [DecidableEq ι] ι' [Fintype ι'] [DecidableEq ι'] (e : ι' ≃ ι) ρ ρ',
    Rp.Good ρ → IsIsomorphicRep (reidx e ρ) ρ' → r ι ρ = r ι' ρ'
  inj : ∀ ι [Fintype ι] [DecidableEq ι] ρ ρ', Rp.Good ρ → Rp.Good ρ' → r ι ρ = r ι ρ' → IsIsomorphicRep ρ ρ'
  dim : ∀ ι [Fintype ι] [DecidableEq ι] ρ, Rp.Good ρ → parameterDim (r ι ρ) = Fintype.card ι
  surj : ∀ ι [Fintype ι] [DecidableEq ι] (φ : Par x), parameterDim φ = Fintype.card ι →
    ∃ ρ, Rp.Good ρ ∧ r ι ρ = φ
  gl1 : ∀ χ : x.Kˣ →* ℂˣ, Continuous χ →
    r (Fin 1) (twC (triv _) (χ.comp GeneralLinearGroup.det)) = parameterOfQuasicharacter x χ
  pair : ∀ (n m : ℕ) (ρ : Rp (GLv (Fin n) x.v)) (ρ' : Rp (GLv (Fin m) x.v)) ψ P Pd ε, 0 < n → 0 < m →
    ρ.Good → ρ'.Good → GoodPsi x ψ → Generic ρ ψ → Generic ρ' ψ → HasPairLAndEpsilonFactors ρ ρ' ψ P Pd ε → ∀ s : ℂ,
      P.eval ((SymplecticTransfer.qv x.v : ℂ) ^ (-s)) = ParameterLFactorInv (tenP (r _ ρ) (r _ ρ')) s ∧
      Pd.eval ((SymplecticTransfer.qv x.v : ℂ) ^ (-s)) = ParameterLFactorInv (dualP (tenP (r _ ρ) (r _ ρ'))) s ∧
      ε s = epsPsi x ψ (tenP (r _ ρ) (r _ ρ')) s
  tw : ∀ ι [Fintype ι] [DecidableEq ι] ρ (χ : x.Kˣ →* ℂˣ), Rp.Good ρ → Continuous χ →
    r ι (twC ρ (χ.comp GeneralLinearGroup.det)) = tenP (r ι ρ) (parameterOfQuasicharacter x χ)
  cc : ∀ ι [Fintype ι] [DecidableEq ι] ρ ω (n : ℕ) (σ : x.W →* Mat n ℂ), Rp.Good ρ → IsLocalCentralCharacter ρ ω →
    Smooth σ → ch σ = chP x (r ι ρ) → ∀ w, (σ w).det = ω (weilReciprocityMap x w)
  dual : ∀ ι [Fintype ι] [DecidableEq ι] ρ ρ', Rp.Good ρ → Rp.Good ρ' → IsDual ρ ρ' →
    r ι ρ' = dualP (r ι ρ)
  sc : ∀ ι [Fintype ι] [DecidableEq ι] [LinearOrder ι] ρ, Nonempty ι → Rp.Good ρ →
    (SCusp ρ ↔ ∃ a t, r ι ρ = {((a, 0), t)})
  seg : ∀ (n : ℕ) (β : SymplecticTransfer.Blocks n) (π : ∀ i, Rp (GLv (β.B i) x.v)) a (t : ℝ) ρ, 0 < n →
    (∀ i, (π i).Good ∧ r _ (π i) = {((a, 0), t)}) → Rp.Good ρ →
    AutomorphicComparison.Quo (AutomorphicComparison.ParabolicInducedSpace β π fun i => -rhoB β.r i) ρ → r _ ρ = {((a, β.r - 1), t)}
  lang : ∀ (n : ℕ) (β : SymplecticTransfer.Blocks n) (π : ∀ i, Rp (GLv (β.B i) x.v)) (a : Fin β.r → IrrF x × ℝ) ρ,
    (∀ i, (π i).Good ∧ r _ (π i) = {a i}) → (∀ i j, i < j → ¬ ZelevinskySegmentPrecedes (l := locOf x) (a i) (a j)) →
    Rp.Good ρ → AutomorphicComparison.Quo (AutomorphicComparison.ParabolicInducedSpace β π 0) ρ → r _ ρ = ∑ i, {a i}
def resP (x y : Pt) (s : CharactersWithLocalConditions.G) (φ : Par x) : Par y :=
  φ.bind fun a => (restrictIndecomposable x y s a.1).map fun c => (c, a.2)
def IsRecs (r : ∀ x : Pt, RecFun x) : Prop := (∀ x, IsRec x (r x)) ∧
  ∀ (x y : Pt) (s : CharactersWithLocalConditions.G) (c : x.K ≃+* y.K), y.P = s • x.P → Continuous c →
    (∀ a : x.k, ∃ b : y.k, (b : CharactersWithLocalConditions.Qb) = s a ∧ c (algebraMap x.k x.K a) = algebraMap y.k y.K b) →
    (∀ b : y.k, ∃ a : x.k, (b : CharactersWithLocalConditions.Qb) = s a) →
    ∀ ι [Fintype ι] [DecidableEq ι] (ρ : Rp (GLv ι y.v)), ρ.Good →
      r y ι ρ = resP x y s (r x ι ⟨ρ.Y, ρ.π.comp (GeneralLinearGroup.map c.toRingHom)⟩)
def LocalLanglandsGL : Prop := ∃ r, IsRecs r
def rec' : ∀ x : Pt, RecFun x := Classical.epsilon IsRecs
def JPSSRankinSelbergLocalFactors : Prop := ∀ (x : Pt) (n m : ℕ) (ρ : Rp (GLv (Fin n) x.v)) (ρ' : Rp (GLv (Fin m) x.v)) ψ,
  0 < n → 0 < m → ρ.Good → ρ'.Good → GoodPsi x ψ → Generic ρ ψ → Generic ρ' ψ →
  ∃ P Pd ε, HasPairLAndEpsilonFactors ρ ρ' ψ P Pd ε
def Cusp.par (x : Pt) {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] (π : Cusp x.k ι) : Par x :=
  rec' x ι (π.loc x.v)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def FiniteAdelicGLAwayFrom (S : Finset (AdelicSymplecticBasics.Pl K)) (n : ℕ) : Subgroup (GL (Fin n) (FiniteAdeles₄ K)) :=
  ⨅ v ∈ S, (GeneralLinearGroup.map (ev v)).ker
structure FlathDecomposition (π : Cusp K (Fin n)) : Prop where
  ne : ∃ φ ∈ π.fin, φ ≠ 0
  fin : ∀ v, ∃ ρ : Rp (GLv (Fin n) v), ρ.Good ∧ SymplecticTransfer.Admis ρ.π ∧ π.fin ⊆ Submodule.span ℂ
    {φ | ∃ j : ρ.Y →ₗ[ℂ] (GA K (Fin n) → ℂ), (∀ y, j y ∈ π.fin) ∧
      (∀ g y, j (ρ.π g y) = SymplecticTransfer.rt (finitePlaceEmbeddingGL v g) (j y)) ∧ φ ∈ j.range}
  re : ∀ w, ∃ M, IsIrreducibleAdmissibleLieKModule M ∧ π.fin ⊆ Submodule.span ℂ {φ | ∃ T, IsGKModuleMap (jR w) M π.1 T ∧
    (∀ f ∈ M, T f ∈ π.fin) ∧ φ ∈ M.map T}
  co : ∀ w, ∃ M, IsIrreducibleAdmissibleLieKModule M ∧ π.fin ⊆ Submodule.span ℂ {φ | ∃ T, IsGKModuleMap (jC w) M π.1 T ∧
    (∀ f ∈ M, T f ∈ π.fin) ∧ φ ∈ M.map T}
  unr : ∀ᶠ v in cofinite, ∀ ρ, π.IsLoc v ρ → ρ.Sph
  part : ∀ S : Finset (AdelicSymplecticBasics.Pl K), ∃ ρ : Rp (FiniteAdelicGLAwayFrom S n), ρ.Good ∧ ∃ j : ρ.Y →ₗ[ℂ] (GA K (Fin n) → ℂ),
    j ≠ 0 ∧ (∀ y, j y ∈ π.fin) ∧ ∀ g y, j (ρ.π g y) = SymplecticTransfer.rt (1, g.1) (j y)
def FlathTheorem : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π : Cusp K (Fin n)), FlathDecomposition π
def Langlands : Prop := ∀ n : ℕ,
  ((∀ M : Submodule ℂ (GL (Fin n) ℝ → ℂ), IsIrreducibleAdmissibleLieKModule M → ∃! φ, HasRealParameter (MonoidHom.id _) M φ) ∧
    ∀ (M M' : Submodule ℂ (GL (Fin n) ℝ → ℂ)) φ, IsIrreducibleAdmissibleLieKModule M → IsIrreducibleAdmissibleLieKModule M' → HasRealParameter (MonoidHom.id _) M φ →
      HasRealParameter (MonoidHom.id _) M' φ → Maps (MonoidHom.id _) M M') ∧
  (∀ M : Submodule ℂ (GL (Fin n) ℂ → ℂ), IsIrreducibleAdmissibleLieKModule M → ∃! φ, HasComplexParameter (MonoidHom.id _) M φ) ∧
    ∀ (M M' : Submodule ℂ (GL (Fin n) ℂ → ℂ)) φ, IsIrreducibleAdmissibleLieKModule M → IsIrreducibleAdmissibleLieKModule M' → HasComplexParameter (MonoidHom.id _) M φ →
      HasComplexParameter (MonoidHom.id _) M' φ → Maps (MonoidHom.id _) M M'
end AutomorphicRepresentationsGL
