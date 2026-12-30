import Gln.Functoriality.SmallRank.Statements.AutomorphyLifting.LocalHypotheses

open scoped NumberField Pointwise Matrix
open IsDedekindDomain CharactersWithLocalConditions

namespace AutomorphyLiftingStatement
namespace World
variable {m : ℕ} (W : World m)

def Adm (F E₀ : Fld) {l : ℕ} [Fact l.Prime] (R : Rep m (Ol l)) : Prop :=
  IsRep (Gal (F ⊔ E₀)) R ∧ Polar F E₀ R ∧
    ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram (F ⊔ E₀) P (gen R)

structure AutomorphyTheorems : Prop where
  bc222 : ∀ (F F' E₀ : Fld) (l : ℕ) [Fact l.Prime] ι (R : Rep m (Ol l)), TR F → TR F' → ImaginaryQuadratic E₀ →
    SolStep F F' → Adm F E₀ R → Irr (Gal (F' ⊔ E₀)) (gen R) →
    (W.Auto F E₀ l ι R ↔ W.Auto F' E₀ l ι R)
  big421 : ∀ (F E₀ : Fld) (l : ℕ) [Fact l.Prime] ι (R : Rep m (Ol l)) π, W.RC F E₀ π →
    2 * (m + 1) < l → NoZeta l (F ⊔ E₀) → Adm F E₀ R →
    (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
      W.pd l (F ⊔ E₀) P R ∧ W.unr π P ∧ W.pd l (F ⊔ E₀) P (W.r π l ι)) →
    Iso (Gal (F ⊔ E₀)) (red R) (red (W.r π l ι)) → Irr (Gal (F ⊔ E₀) ⊓ Gal (cyc l)) (red R) →
    W.Auto F E₀ l ι R
  lev : ∀ (F E₀ : Fld) (l : ℕ) [Fact l.Prime] ι π (T : Finset (Ideal Zb))
    (ρ : Ideal Zb → Rep m (Ol l)), W.RC F E₀ π →
    (∀ P : Ideal Zb, P.IsMaximal → Ine P ⊓ Gal F ≤ Gal E₀) → 2 * (m + 1) < l →
    (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal E₀) → NoZeta l (F ⊔ E₀) →
    (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → W.pd l (F ⊔ E₀) P (W.r π l ι)) →
    Irr (Gal (F ⊔ E₀) ⊓ Gal (cyc l)) (red (W.r π l ι)) →
    (∀ P ∈ T, P.IsMaximal ∧ SplitAt P F E₀) → (∀ P ∈ T, ∀ P' ∈ T, Same F P P' → P = P') →
    (∀ P : Ideal Zb, P.IsMaximal → ((l : Zb) ∈ P ∨ ¬ W.unr π P) → ∃ P' ∈ T, Same F P' P) →
    (∀ P ∈ T, IsRep (loc (F ⊔ E₀) P) (ρ P) ∧
      Iso (loc (F ⊔ E₀) P) (red (ρ P)) (red (W.r π l ι)) ∧
      ((l : Zb) ∈ P → W.pd l (F ⊔ E₀) P (ρ P))) →
    ∃ π', W.RC F E₀ π' ∧ Iso (Gal (F ⊔ E₀)) (red (W.r π' l ι)) (red (W.r π l ι)) ∧
      (∀ P : Ideal Zb, P.IsMaximal → (∀ P' ∈ T, ¬ Same F P' P) → W.unr π' P) ∧
      ∀ P ∈ T, W.simB l (F ⊔ E₀) P (W.r π' l ι) (ρ P)
  same_l : ∀ F E₀ π (l : ℕ) [Fact l.Prime] ι P P', W.RC F E₀ π → Same F P P' →
    (W.pd l (F ⊔ E₀) P (W.r π l ι) → W.pd l (F ⊔ E₀) P' (W.r π l ι)) ∧
    (W.eta l (F ⊔ E₀) P (W.r π l ι) → W.eta l (F ⊔ E₀) P' (W.r π l ι))
  sp_st : ∀ π, W.Pol π → ∀ (l : ℕ) [Fact l.Prime] ι (P : Ideal Zb), P.IsMaximal → (l : Zb) ∉ P →
    W.sp l (W.fld π) P (W.r π l ι) → W.st π P
  den : ∀ F E₀ π (N : Fld), W.RC F E₀ π → FiniteDimensional ℚ N → F ⊔ E₀ ≤ N →
    (∃ B : Finset ℕ, ∀ (l : ℕ) [Fact l.Prime] ι, l ∉ B → Irr (Gal N) (gen (W.r π l ι))) →
    ∃ 𝓛, HasDirichletDensityOne 𝓛 ∧ ∀ (l : ℕ) [Fact l.Prime] ι, l ∈ 𝓛 → Irr (Gal N ⊓ Gal (cyc l)) (red (W.r π l ι))
  seed : ∀ (F E₀ N : Fld), TR F → ImaginaryQuadratic E₀ → FiniteDimensional ℚ N → F ⊔ E₀ ≤ N →
    ∃ (M : Fld) (π₀ : W.Cusp), FiniteDimensional ℚ M ∧ GalOver (F ⊔ E₀) M ∧ LinearlyDisjointFromGalois (F ⊔ E₀) N M ∧
      W.RC F E₀ π₀ ∧ W.w0 π₀ ∧ ∀ (l : ℕ) [Fact l.Prime] ι,
      (∀ N' : Fld, FiniteDimensional ℚ N' → F ⊔ E₀ ≤ N' → LinearlyDisjointFromGalois (F ⊔ E₀) N' M →
        Irr (Gal N') (gen (W.r π₀ l ι))) ∧
      ∀ F' : Fld, TR F' → F ≤ F' → LinearlyDisjointFromGalois (F ⊔ E₀) (F' ⊔ E₀) M → W.Auto F' E₀ l ι (W.r π₀ l ι)
  ac_up : ∀ F E₀ τ, TR F → ImaginaryQuadratic E₀ → W.fld τ = F → τ ≠ W.tw E₀ τ →
    ∃ π, W.fld π = F ⊔ E₀ ∧ W.bc τ π ∧ W.cj π = π
  ac_down : ∀ F E₀ π, TR F → ImaginaryQuadratic E₀ → W.fld π = F ⊔ E₀ → W.cj π = π → ∃ τ, W.fld τ = F ∧ W.bc τ π
  ac_fibre : ∀ F E₀ τ τ' π, TR F → ImaginaryQuadratic E₀ → W.fld π = F ⊔ E₀ → W.fld τ = F → W.fld τ' = F →
    W.bc τ π → W.bc τ' π → τ' = τ ∨ τ' = W.tw E₀ τ
  baseChange_dual₂ : ∀ τ π, W.bc τ π → W.bc (W.dual τ) (W.dual π)
  baseChange_unique₃ : ∀ τ π π', W.bc τ π → W.bc τ π' → W.fld π = W.fld π' → π = π'
  fld_dual : ∀ τ, W.fld (W.dual τ) = W.fld τ
  baseChange_galoisRep : ∀ F E₀ τ π, W.SD F τ → W.RC F E₀ π → W.bc τ π → ∀ (l : ℕ) [Fact l.Prime] ι,
    Iso (Gal (F ⊔ E₀)) (gen (W.r τ l ι)) (gen (W.r π l ι))
  ω_dual : ∀ τ φ, W.ω (W.dual τ) φ = (W.ω τ φ)⁻¹
  ω_tw : ∀ F E₀ τ φ, TR F → ImaginaryQuadratic E₀ → W.fld τ = F →
    W.ω (W.tw E₀ τ) φ (-1) = (-1) ^ m * W.ω τ φ (-1)
  tw_sd : ∀ F E₀ τ, W.SD F τ → ImaginaryQuadratic E₀ → W.SD F (W.tw E₀ τ) ∧ ∀ (l : ℕ) [Fact l.Prime] ι,
    ∃ X : GL (Fin m) (Ql l), ∀ g ∈ Gal F,
      (g ∈ Gal E₀ → gen (W.r (W.tw E₀ τ) l ι) g = X * gen (W.r τ l ι) g * X⁻¹) ∧
      (g ∉ Gal E₀ → gen (W.r (W.tw E₀ τ) l ι) g = -(X * gen (W.r τ l ι) g * X⁻¹))
  smo : ∀ F E₀ π (l : ℕ) [Fact l.Prime] ι, W.RC F E₀ π → ∀ s ∈ Gal F, s ∉ Gal E₀ →
    Iso (Gal (F ⊔ E₀)) (gen (W.r π l ι)) (fun g => gen (W.r π l ι) (s * g * s⁻¹)) → W.cj π = π

def IrreducibleOverFiniteExtensions : Prop :=
  ∀ F τ (l : ℕ) [Fact l.Prime] ι (N : Fld), W.SD F τ → Irr (Gal F) (gen (W.r τ l ι)) →
    FiniteDimensional ℚ N → F ≤ N → Irr (Gal N) (gen (W.r τ l ι))

def AutomorphyLiftingAt (l : ℕ) [Fact l.Prime] (X : Fld → Fld → Rep m (Ol l) → Rep m (Ol l) → Prop) : Prop :=
  ∀ (F E₀ : Fld) ι (R : Rep m (Ol l)) π, X F E₀ R (W.r π l ι) → W.RC F E₀ π → Adm F E₀ R →
    Iso (Gal (F ⊔ E₀)) (red R) (red (W.r π l ι)) →
    Adequate (red R '' (Gal (F ⊔ E₀) ⊓ Gal (cyc l) : Subgroup G)) →
    (∀ P : Ideal Zb, P.IsMaximal → ((l : Zb) ∈ P ∨ ¬ Unram (F ⊔ E₀) P (gen R) ∨ ¬ W.unr π P) →
      W.sim l (F ⊔ E₀) P R (W.r π l ι)) → W.Auto F E₀ l ι R

def AutomorphyLiftingAllPrimes : Prop := ∀ (l : ℕ) [Fact l.Prime], W.AutomorphyLiftingAt l fun _ _ _ _ => True

structure Odd (pcr : LocPred m) : Prop where
  stable : Stable pcr
  of_cris : ∀ (l : ℕ) [Fact l.Prime] k P ρ, W.cris l k P ρ → pcr l k P ρ
  potentiallyCrystalline_of_type : ∀ (l : ℕ) [Fact l.Prime] k P ρ q θ, W.pct l k P ρ q θ → pcr l k P ρ
  tho17 : ∀ (l : ℕ) [Fact l.Prime], W.AutomorphyLiftingAt l fun F E₀ R R' => ∀ P : Ideal Zb, P.IsMaximal →
    (l : Zb) ∈ P → pcr l (F ⊔ E₀) P R ∧ pcr l (F ⊔ E₀) P R'
  tho12 : ∀ (F E₀ : Fld) (l : ℕ) [Fact l.Prime] ι (R : Rep m (Ol l)) π, l ≠ 2 →
    NoZeta l (F ⊔ E₀) → W.RC F E₀ π → W.w0 π → Adm F E₀ R →
    Iso (Gal (F ⊔ E₀)) (red R) (red (W.r π l ι)) →
    Adequate (red R '' (Gal (F ⊔ E₀) ⊓ Gal (cyc l) : Subgroup G)) →
    (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → W.st π P ∧
      ∃ χ, Flag (loc (F ⊔ E₀) P) R χ ∧ ∀ g ∈ Ine P ⊓ Gal (F ⊔ E₀), χ g = 1) → W.Auto F E₀ l ι R
  automorphyLiftingOddPrime : ∀ (l : ℕ) [Fact l.Prime], 2 < l → ¬ l ∣ m → W.AutomorphyLiftingAt l fun F E₀ _ _ => NoZeta l (F ⊔ E₀)
  two : ∀ [Fact (Nat.Prime 2)], W.AutomorphyLiftingAt 2 fun _ _ _ _ => True

def ResidualImageAdequate (J : ℕ) : Prop :=
  ∀ (D : Data) (F K Kt : Fld), D.Ok m → F ≤ D.F → F ≤ K → K ≤ Kt → FiniteDimensional ℚ Kt →
    GalOver F Kt → (∀ i, J < D.t i ∧ F.relfinrank Kt < D.t i ∧ 23 ^ m ^ 2 < D.t i) →
    ∀ π, W.InSteinbergTypeClass D π → ∀ (l : ℕ) [Fact l.Prime] ι,
      Irr (Gal (K ⊔ D.F ⊔ D.E₀) ⊓ Gal (cyc l)) (red (W.r π l ι)) ∧
      Adequate (red (W.r π l ι) '' (Gal (K ⊔ D.F ⊔ D.E₀) ⊓ Gal (cyc l) : Subgroup G))

def UnitaryHeckeAlgebraExists : Prop :=
  ∀ (D : Data) [NumberField ↥(D.F ⊔ D.E₀)] [NumberField.IsCMField ↥(D.F ⊔ D.E₀)]
    (C : AdConj ↥(D.F ⊔ D.E₀)) (V : Finset (Pl ↥(D.F ⊔ D.E₀))) (ζ : ℂ), D.Ok m →
    IsPrimitiveRoot ζ (D.t 0 * D.t 1) →
    (∀ v ∈ V, conjPlace _ v ≠ v ∧ ∀ P : Ideal Zb, P.IsMaximal → P.under (𝓞 ↥(D.F ⊔ D.E₀)) = v.asIdeal →
      ¬ IsOverSetOrRamified D.F D.S₁ P ∧ ∀ i, ¬ Same D.F (D.w i) P) →
    ∃ (B Γ : Type) (_ : DivisionRing B) (_ : Algebra ↥(D.F ⊔ D.E₀) B) (_ : StarRing B) (_ : Group Γ)
      (_ : TopologicalSpace Γ) (A : Adelic m (D.t 0) (D.t 1) ζ ↥(D.F ⊔ D.E₀) C V B Γ)
      (eig : W.Cusp → (A.alg →ₐ[CellEstimates.HeckeCongruences.cyc ζ] ℂ)),
      (∀ φ, ∃ π, W.InSteinbergTypeClass D π ∧ eig π = φ) ∧
      (∀ (σ : ℂ ≃ₐ[CellEstimates.HeckeCongruences.cyc ζ] ℂ) π, W.InSteinbergTypeClass D π →
        eig (W.act σ.toRingEquiv π) = (σ : ℂ →ₐ[CellEstimates.HeckeCongruences.cyc ζ] ℂ).comp (eig π)) ∧
      ∃ B₀ : Finset ℕ, ∀ (P : Ideal Zb) φ, P.IsMaximal → Off B₀ P → IsFrob D.F P φ → φ ∈ Gal D.E₀ →
        ∃ a, ∀ π, W.InSteinbergTypeClass D π → ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ), (l : Zb) ∉ P →
          ι (gen (W.r π l ι) φ⁻¹).val.trace = eig π a

structure Inputs (J : ℕ) (Q : ℕ → ℕ) : Prop where
  cheb : Chebotarev
  a21 : ExtensionWithPrescribedCompletions
  pt : PoitouTate
  chebDen : ChebDen
  classCheb : ClassCheb
  hermite : Hermite
  ind : IndLift m
  compat : W.GaloisRepCompatibility
  loc : W.Local Q
  printed : W.AutomorphyTheorems
  l12 : W.IrreducibleOverFiniteExtensions
  p92 : W.ResidualImageAdequate J
  p63 : W.UnitaryHeckeAlgebraExists

def Bounds (m J : ℕ) (Q : ℕ → ℕ) (D : Data) (F K Kt : Fld) : Prop :=
  F ≤ D.F ∧ F ≤ K ∧ K ≤ Kt ∧ TR K ∧ FiniteDimensional ℚ Kt ∧ GalOver F Kt ∧
    ∀ i, (J < D.t i ∧ F.relfinrank Kt < D.t i ∧ 23 ^ m ^ 2 < D.t i) ∧ Q (D.t i) < D.q i

def NoOddPrimeRootOfUnity (N : Fld) : Prop := ∀ l : ℕ, l.Prime → l ≠ 2 → NoZeta l N

def CongruentBaseChangeTransfer (J : ℕ) (Q : ℕ → ℕ) (X : Fld → Prop) : Prop :=
  ∀ (D : Data) (F K Kt : Fld), D.Ok m → Bounds m J Q D F K Kt → X (K ⊔ D.F ⊔ D.E₀) →
    ∀ π π', W.InSteinbergTypeClass D π → W.InSteinbergTypeClass D π' →
    ∀ (l : ℕ) [Fact l.Prime] ι, Iso (Gal (D.F ⊔ D.E₀)) (red (W.r π l ι)) (red (W.r π' l ι)) →
    W.Good K D.F D.E₀ π' → W.Good K D.F D.E₀ π

end World

def BaseChangeOfInputs : Prop :=
  ∀ (m : ℕ) (W : World m) (J : ℕ) (Q : ℕ → ℕ), m.Prime → m ≠ 2 → W.Inputs J Q →
    (W.AutomorphyLiftingAllPrimes → W.CongruentBaseChangeTransfer J Q (fun _ => True) ∧ W.SelfDualTotallyRealBaseChange) ∧
    ∀ pcr, W.Odd pcr → W.CongruentBaseChangeTransfer J Q World.NoOddPrimeRootOfUnity ∧ W.SelfDualTotallyRealBaseChange

end AutomorphyLiftingStatement
