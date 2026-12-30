import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.RankOneStatements
open NumberField IsDedekindDomain Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnitaryCasselmanShalika₂
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis.Jac LocalHarmonicAnalysis.CasselmanShalikaSymplectic WhittakerFunctionals
variable {F : Type} [Field F] [NumberField F] {v : Pl F} [StarRing (Fv F v)] [NormedStarGroup (Fv F v)] {n : ℕ}
  {V : Type} [AddCommGroup V] [Module ℂ V]
def hρU (μ : Fin n → ℤ) : ℤ := ∑ i : Fin n, ((n : ℤ) - i) * μ i
def IwahoriTranslationOperator {π : Representation ℂ (OddUnitaryAtPlace n v) V} (hs : Smooth π) (μ : Fin n → ℤ) : Module.End ℂ (fx π (UnitaryIwahori n v)) :=
  ((qv v : ℂ) ^ hρU μ) • LinearMap.codRestrict _ (ej hs I_cpt ∘ₗ π (tU μ) ∘ₗ (fx π (UnitaryIwahori n v)).subtype)
    fun _ => ej_mem_fx hs I_cpt _
def IwahoriFixedVectorsFixedBy (π : Representation ℂ (OddUnitaryAtPlace n v) V) (g : OddUnitaryAtPlace n v) : Submodule ℂ (fx π (UnitaryIwahori n v)) :=
  LinearMap.ker ((π g - 1) ∘ₗ (fx π (UnitaryIwahori n v)).subtype)
structure HeckeRelationHypotheses (π : Representation ℂ (OddUnitaryAtPlace n v) V) (hs : Smooth π) (ψ : AddChar (Fv F v) Circle) (Λ : V →ₗ[ℂ] ℂ)
    (θ : (Fin n → ℤ) → Module.End ℂ (fx π (UnitaryIwahori n v))) : Prop where
  un : IsOddUnramifiedInvolution v
  ur : Unram v ψ
  st : ∀ x, ψ (star x) = ψ x
  wh : ∀ u ∈ OddUnitaryBorelRadical n (Fv F v), ∀ z, Λ (π u z) = chU ψ u * Λ z
  add : ∀ μ ν y, θ (μ + ν) y = θ μ (θ ν y)
  zero : ∀ y, θ 0 y = y
  dom : ∀ μ, Antitone μ → 0 ≤ lastZ μ → θ μ = IwahoriTranslationOperator hs μ
def StHeckeA : Prop := ∀ (F : Type) [Field F] [NumberField F] (v : Pl F) [StarRing (Fv F v)] [NormedStarGroup (Fv F v)]
  (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (OddUnitaryAtPlace n v) V) (hs : Smooth π) ψ Λ θ,
  FiniteDimensional ℂ (fx π (UnitaryIwahori n v)) → HeckeRelationHypotheses π hs ψ Λ θ → ∀ (i j : Fin n) (h : (Sum.inl i : SymplecticIndex₂ n) ≠ Sum.inl j)
  (e : (Sum.inl j : SymplecticIndex₂ n) ≠ (Sum.inl i : SymplecticIndex₂ n).swap), (j : ℕ) = i + 1 →
  (∀ z : Fin n → ℤ, z i = z j → ∀ y ∈ IwahoriFixedVectorsFixedBy π (sA h e), θ z y ∈ IwahoriFixedVectorsFixedBy π (sA h e)) ∧
  ∀ y ∈ IwahoriFixedVectorsFixedBy π (sA h e), θ (Pi.single i 1) y + θ (Pi.single j 1) y ∈ IwahoriFixedVectorsFixedBy π (sA h e) ∧ Λ (θ (Pi.single j 1) y : V) = 0
def StHeckeB : Prop := RankOneDatumShortAndAffineRoot → ∀ (F : Type) [Field F] [NumberField F] (v : Pl F) [StarRing (Fv F v)]
  [NormedStarGroup (Fv F v)] (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (OddUnitaryAtPlace n v) V)
  (hs : Smooth π) ψ Λ θ, FiniteDimensional ℂ (fx π (UnitaryIwahori n v)) → HeckeRelationHypotheses π hs ψ Λ θ → ∀ i : Fin n, (i : ℕ) + 1 = n →
  (∀ z : Fin n → ℤ, z i = 0 → ∀ y ∈ IwahoriFixedVectorsFixedBy π (mA (Sum.inl i) 1 one_ne_zero), θ z y ∈ IwahoriFixedVectorsFixedBy π (mA (Sum.inl i) 1 one_ne_zero)) ∧
  ∀ y ∈ IwahoriFixedVectorsFixedBy π (mA (Sum.inl i) 1 one_ne_zero), θ (Pi.single i 1) y + θ (-Pi.single i 1) y ∈ IwahoriFixedVectorsFixedBy π (mA (Sum.inl i) 1 one_ne_zero) ∧
    Λ (θ (-Pi.single i 1) y : V) = 0
def StInj : Prop := RankOneDatumShortAndAffineRoot → ∀ (F : Type) [Field F] [NumberField F] (v : Pl F) [StarRing (Fv F v)]
  [NormedStarGroup (Fv F v)] (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (OddUnitaryAtPlace n v) V)
  (hs : Smooth π), IsOddUnramifiedInvolution v → ∀ (μ : Fin n → ℤ), ∀ y ∈ fx π (UnitaryIwahori n v), ej hs I_cpt (π (tU μ) y) = 0 → y = 0
end UnitaryLift.UnitaryCasselmanShalika₂
