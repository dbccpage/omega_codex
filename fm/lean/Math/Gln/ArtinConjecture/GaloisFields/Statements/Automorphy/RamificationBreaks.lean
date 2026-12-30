import Gln.ArtinConjecture.GaloisFields.Statements.Families.DataSlopesBreaks
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Towers.Defs
import Gln.ArtinConjecture.GaloisFields.Statements.Automorphy.MainTheoremsDescent
import Gln.ArtinConjecture.GaloisFields.Statements.GaloisDeformations.NewtonPolygonLifts
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.PotentialDiagonalisability.Statement
set_option autoImplicit false
open scoped NumberField Matrix Classical Polynomial
open NumberField DworkFamily.St ArtinGalois.Data ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton
open ArtinGalois.BEnd (StepAt SameBreaks)
noncomputable section
namespace ArtinGalois.BMid
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def LemmaB5_2 : Prop := ∀ (p b κ : ℕ) [Fact p.Prime] (k : Fld) (P : Ideal Zb) (U U' : Rep p (2 * b + 1)), IsPadicPlace p k P → 0 < κ →
  IsPotentiallyCrystallineAt k P U → IsPotentiallyCrystallineAt k P U' → StepAt k P b κ U → StepAt k P b κ U' → Approx k P U U' → SameBreaks k P κ U U'
def PropB5_3 : Prop := ∀ (p b κ : ℕ) [Fact p.Prime] (k : Fld) (P : Ideal Zb) (U U' : Rep p (2 * b + 1)), IsPadicPlace p k P → 0 < κ →
  IsPotentiallyCrystallineAt k P U → IsPotentiallyCrystallineAt k P U' → StepAt k P b κ U → StepAt k P b κ U' → SameBreaks k P κ U U' → Approx k P U U'

def castRepDimension {m : ℕ} (h : m = n) (r : Rep p n) : Rep p m := h ▸ r
def LemmaB3_1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (κ : ℕ) (F Mf : Fld) (r : Rep p p)
  (ψ : Rep p 1) (s : Fin p → AbsGaloisRat), 0 < κ → d2.kp ≤ F → TotReal F → ∀ [NumberField ↥(d2.k ⊔ F)] [IsCMField ↥(d2.k ⊔ F)],
  IsRep (d2.k ⊔ F) r → IsConjugateSelfDual₃ (d2.k ⊔ F) r → HasStepHodgeTateWeights (d2.k ⊔ F) d3.b κ r → CycExt p (d2.k' ⊔ F) Mf → Cosets (d2.k' ⊔ F) Mf s →
  IsRep Mf ψ → (∀ P, Over p P → ∀ j : Qb →+* Ql p, Ind j P → IsDeRhamLocalRep (localGaloisSubgroup j Mf P) (pullbackToLocalGalois j ψ)) →
  AutomorphyLiftingStatement.Iso (Gal (d2.k' ⊔ F)) r (IndRep s Mf ψ) →
  ∃ (f : RamanujanSelberg.Form ↥(d2.k ⊔ F)) (h : f.n = p), ArtinGalois.Aut.Polarised f ∧ ArtinGalois.Aut.Step (κ : ℤ) f ∧ ArtinGalois.Aut.Belongs d3.ι f (castRepDimension h r)
section base
variable {d1 : I1} {d2 : I2 d1} (d3 : I3 p d1 d2) [IsCMField d2.k]
structure Base (κ : ℕ) (Sf : Finset (RamanujanSelberg.Pl d2.k)) (f : RamanujanSelberg.Form d2.k) (r : Rep p f.n) : Prop where
  ne : Sf.Nonempty
  conj : ∀ w ∈ Sf, ∀ w', UnitaryTraceFormula.IsConjugatePlace w w' → w' ∈ Sf
  off : ∀ w ∈ Sf, (p : 𝓞 d2.k) ∉ w.asIdeal
  split : ∀ w ∈ Sf, ∀ P : Ideal Zb, P.IsMaximal → w.asIdeal = P.under (𝓞 d2.k) → DecompositionGroupAt P ⊓ Gal d2.kp ≤ Gal d2.k'
  pol : ArtinGalois.Aut.Polarised f
  rank : f.n = p
  step : ArtinGalois.Aut.Step (κ : ℤ) f
  bel : ArtinGalois.Aut.Belongs d3.ι f r
  red : RedIs d2.k r d3.residualCharpoly
  sc : ∀ w ∈ Sf, ArtinGalois.Aut.IsSupercuspidalAt w f.φ
  unr : ∀ w ∉ Sf, ArtinGalois.Aut.Unr w f.φ
  baseBreakIffEqOne : ∀ j : Qb →+* Ql p, Ind j d3.v0 → ∀ i, Break (localGaloisSubgroup j d2.k d3.v0) (pullbackToLocalGalois j r) κ i ↔ i = 1
end base
def LemmaB3_2 : Prop := ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (κ : ℕ) [IsCMField d2.k],
  0 < κ → p ^ 2 - 1 ∣ κ → ∃ Sf f r, Base d3 κ Sf f r
def BreakUnit : Prop := ∀ (p b κ i f : ℕ) [Fact p.Prime] (H : Subgroup (Γ p)) (U : LocalGaloisMatrixFunction p (2 * b + 1)) r (γ : Γ p), 0 < κ →
  IsCrystallineRep H U → (∀ τ, HasHodgeTateWeightMultiset H U τ (stepWeights b κ)) → PadicHodge.IsWeilDeligneRepOf H U r 0 → γ ∈ H → 0 < f → PadicHodge.Deg γ 0 f → 0 < i → i < 2 * b + 1 →
  let c : PadicAlgClosure p := (p : PadicAlgClosure p) ^ (f * (κ * i * (2 * b + 1 - i) / 2)) * (((r γ).charpoly.roots).map (·⁻¹)).esymm i
  ‖c‖ ≤ 1 ∧ (‖c‖ = 1 ↔ Break H U κ i)
def CountAlg : Prop := ∀ (p : ℕ) [Fact p.Prime] (E : LocalLiftingRing.Cf p) (Δ : Type) [Group Δ] [Finite Δ] (H : Subgroup Δ)
  (θ : H →* (LocalLiftingRing.OE E)ˣ) (d : ℕ) (e : (Fin d → MonoidAlgebra (LocalLiftingRing.OE E) Δ) →ₗ[MonoidAlgebra (LocalLiftingRing.OE E) Δ]
    (Fin d → MonoidAlgebra (LocalLiftingRing.OE E) Δ)), FiniteDimensional ℚ_[p] E → IsPGroup p Δ → e ∘ₗ e = e →
  Module.finrank (LocalLiftingRing.OE E) (Submodule.span (LocalLiftingRing.OE E)
      {x | e x = x ∧ ∀ h : H, MonoidAlgebra.of (LocalLiftingRing.OE E) Δ h • x = (θ h : LocalLiftingRing.OE E) • x}) =
    H.index * Module.finrank (LocalLiftingRing.OE E) (Submodule.span (LocalLiftingRing.OE E)
      {x | e x = x ∧ ∀ g : Δ, MonoidAlgebra.of (LocalLiftingRing.OE E) Δ g • x = x})

def PropB6_1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (δ s : Qb) (T T' : Finset ℕ) (Fs F₀ : Fld) (V : Finset (Ideal Zb)) (E : LocalLiftingRing.Cf p)
  (r : AbsGaloisRat → GL (Fin p) (OO E)) (D : LocalLiftingRing.CompleteNoetherianLocalAlgebra E) (x₀ x₁ : D.R →ₐ[LocalLiftingRing.OE E] LocalLiftingRing.OE E) ρl (j : ℕ), 7 ≤ p → p ∉ T → (∀ l ∈ T, l.Prime) →
  FiniteDimensional ℚ Fs → compositumField δ s F₀ ≤ Fs → Ok δ s F₀ → FiniteDimensional ℚ_[p] E → Places p δ s F₀ V → IsLift δ s F₀ r →
  UnrOff δ F₀ (fun P => (p : Zb) ∈ P) r → Fam (kF δ F₀) V (LocalLiftingRing.push (p0 E) r) (LocalLiftingRing.push (p1 E) r) D x₀ x₁ ρl → 1 ≤ j →
  let 𝔞 : Ideal D.R := RingHom.ker x₀ ⊓ RingHom.ker x₁
  let J : Ideal D.R := 𝔞 ⊓ IsLocalRing.maximalIdeal D.R ^ j
  ∃ (m : ℕ) (t : ℕ → Fld) (r' : AbsGaloisRat → GL (Fin p) (D.R ⧸ J)), Tower p T T' Fs F₀ m t ∧ Ok δ s (t m) ∧ IsLift δ s (t m) r' ∧
    AtPt (Gal (t m)) J r' (x₀ : D.R →+* LocalLiftingRing.OE E) (LocalLiftingRing.push (p0 E) r) ∧
    AtPt (Gal (t m)) J r' (x₁ : D.R →+* LocalLiftingRing.OE E) (LocalLiftingRing.push (p1 E) r) ∧
    UnrOff δ (t m) (fun P => (p : Zb) ∈ P) r' ∧ Std δ F₀ (t m) V ρl (Ideal.Quotient.mk J) r' ∧
    ∀ X : Matrix (Fin p) (Fin p) (D.R ⧸ J), (∀ a b, X a b ∈ 𝔞.map (Ideal.Quotient.mk J)) →
      ∃ g ∈ Gal (kF δ (t m)), (r' g).val = 1 + X

section out
variable {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5} {d7 : I7 d6} {d8 : I8 d7}
structure AtData {d9 : I9 d8} (d10 : AuxiliaryFieldDatum d9) (S : NewtonLiftingData p) (x₀ x₁ : S.B.R →ₐ[LocalLiftingRing.OE S.E] LocalLiftingRing.OE S.E)
    (r₀ r₁ : AbsGaloisRat → GL (Fin p) (LocalLiftingRing.OE S.E)) : Prop where
  δ : S.δ = Data.sq (-(d2.q1 : ℚ))
  s : S.s = Data.sq (d2.l1 : ℚ)
  F : S.F = d9.F
  W : S.W = d1.L ⊔ d2.k ⊔ d10.Ω
  V : ∀ P ∈ S.V, LieOverSamePlace d2.E P d3.P
  pts : Pts S x₀ x₁ r₀ r₁
  l0 : IsLift S.δ S.s S.F r₀
  l1 : IsLift S.δ S.s S.F r₁
  i0 : AutomorphyLiftingStatement.Iso (Gal (d2.k ⊔ d9.F)) d8.r0 (LocalLiftingRing.push (toPadicAlgClosure S.E) r₀)
  i1 : ∃ h : p = d4.f.n, AutomorphyLiftingStatement.Iso (Gal (d2.k ⊔ d9.F)) (castRepDimension h d4.r) (LocalLiftingRing.push (toPadicAlgClosure S.E) r₁)
  crys : ∀ P ∈ S.V, IsCrystallineArtinianQuotients S.E S.B.R (kF S.δ S.F₀) P (S.ρl P)
def Setup (d8 : I8 d7) : Prop := ∃ d9 : I9 d8, ∀ d10 : AuxiliaryFieldDatum d9, ∃ S x₀ x₁ r₀ r₁, AtData d10 S x₀ x₁ r₀ r₁
def FullEx {d9 : I9 d8} (d10 : AuxiliaryFieldDatum d9) : Prop := ∀ S x₀ x₁ r₀ r₁, AtData d10 S x₀ x₁ r₀ r₁ →
  ∃ gs₀ : Finset AbsGaloisRat, (∀ g ∈ gs₀, Data.Refl d9.F (d9.K ⊔ d10.Ω) d2.ω g ∧ General (p := p) d2.E g) ∧
    ∀ d11 : ReflectionTowerDatum d10, gs₀ ⊆ d11.gs → ∀ Q : ℕ → FrobeniusTameData d11.gs, (∀ m g, (Q m).P g = d11.q g m) → (∀ m, (Q m).Ok p m d9.F) →
      ∀ᶠ m in Filter.atTop, S.Full (Q m).φ
def LinkAt (d8 : I8 d7) : Prop := ∃ d9 : I9 d8, ∀ d10 : AuxiliaryFieldDatum d9, ∃ S x₀ x₁ r₀ r₁, AtData d10 S x₀ x₁ r₀ r₁ ∧
  ∃ gs₀ : Finset AbsGaloisRat, (∀ g ∈ gs₀, Data.Refl d9.F (d9.K ⊔ d10.Ω) d2.ω g ∧ General (p := p) d2.E g) ∧
    ∀ d11 : ReflectionTowerDatum d10, gs₀ ⊆ d11.gs → ∀ Q : ℕ → FrobeniusTameData d11.gs, (∀ m g, (Q m).P g = d11.q g m) → (∀ m, (Q m).Ok p m d9.F) →
      ∃ ρ, IsLink S x₀ x₁ r₀ r₁ Q ρ
end out
def AllData (X : ∀ (p : ℕ) [Fact p.Prime] (d1 : I1) (d2 : I2 d1) (d3 : I3 p d1 d2) (d4 : I4 d3) (d5 : I5 d4) (d6 : I6 d5)
    (d7 : I7 d6), I8 d7 → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] d1 d2 d3 d4 d5 d6 d7 d8, X p d1 d2 d3 d4 d5 d6 d7 d8
def SetupAll : Prop := AllData fun _ _ _ _ _ _ _ _ _ d8 => Setup d8
def FullAll : Prop := AllData fun _ _ _ _ _ _ _ _ _ d8 => ∀ (d9 : I9 d8) (d10 : AuxiliaryFieldDatum d9), FullEx d10
def LinkAll : Prop := AllData fun _ _ _ _ _ _ _ _ _ d8 => LinkAt d8
end ArtinGalois.BMid
