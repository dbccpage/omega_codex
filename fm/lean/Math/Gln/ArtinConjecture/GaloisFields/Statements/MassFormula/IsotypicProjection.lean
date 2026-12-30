import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.ResidueIdentity
import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.AdmissibleTranslations
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

def IsFormOfMember {Tw : Tower2 k} {n : ℕ} {i : ArtinGalois.PW.Fam Tw} (τ : ArtinGalois.PW.Mem Tw i) (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) : Prop :=
  ∃ hφ, Tw.Member i.1 τ.1 ⟨2 * n + 1, Nat.succ_pos _, φ, hφ⟩

def Iso {Tw : Tower2 k} {n : ℕ} {i : ArtinGalois.PW.Fam Tw} (τ : ArtinGalois.PW.Mem Tw i) (ψ : RamanujanSelberg.G k (2 * n + 1) → ℂ) : Prop :=
  RamanujanSelberg.IsCuspForm ψ ∧ ∃ φ, IsFormOfMember τ φ ∧ ∀ w ∉ Tw.S, ∀ x : GL (Fin (2 * n + 1)) (w.adicCompletion k),
    ∃ c : ℂ, RamanujanSelberg.hecke w x φ = c • φ ∧ RamanujanSelberg.hecke w x ψ = c • ψ

def wtS {Tw : Tower2 k} {n : ℕ} {i : ArtinGalois.PW.Fam Tw} (g : GlobalChoices k) (v : (places k).V) (h : (places k).split v)
    (Φv : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qs v h).x.K → ℂ) (τ : ArtinGalois.PW.Mem Tw i) : ℂ :=
  if hb : ∃ b : ℂ, ∃ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (σ₁ σ₂ : LocalCorrespondence.Irr (g.Qs v h).x (2 * n + 1)), IsFormOfMember τ φ ∧
      ArtinGalois.Aut.Loc (g.Qs v h).w φ σ₁ ∧ σ₁.IsDual σ₂ ∧ (g.Qs v h).Bv Φv σ₁ σ₂ b then hb.choose else 0

def wtP {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} (g : GlobalChoices k) {i : ArtinGalois.PW.Fam Tw}
    (Φs : ∀ v h, Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qs v h).x.K → ℂ) (τ : ArtinGalois.PW.Mem Tw i) : ℂ :=
  ∏ v : (W0 T Tw n gc).S, if h : (places k).split v.1 then wtS g v.1 h (Φs v.1 h) τ else 0

def LocData {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {Tw : Tower2 k} {n : ℕ} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k} {κ : ℕ} {O : ℝ}
    (S : Sys T Tw n gc g κ O) (i : ArtinGalois.PW.Fam Tw) (f : ∀ v : (places k).V, grp n ((places k).split v) → ℂ)
    (Φs : ∀ v h, Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qs v h).x.K → ℂ)
    (Φi : ∀ v h, Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qi v h).x.K → ℂ) : Prop := let W := W0 T Tw n gc
  (∀ x, ∏ᶠ v, f v (x v) = mono (fun p => W.x i p x) 0) ∧ (∀ᶠ v in Filter.cofinite, f v = 1) ∧
    (∀ s, g.InAdelicSymmetricSpace s → S.Φf i 0 s = ∏ᶠ v, if h : (places k).split v then Φs v h (cpt (g.Qs v h).w s).val
      else Φi v h (cpt (g.Qi v h).w s).val) ∧
    (∀ᶠ v in Filter.cofinite, ∀ s : RamanujanSelberg.G k (2 * n + 1), g.InAdelicSymmetricSpace s → cpt v.1 s ∈ RamanujanSelberg.KO v.1 _ →
      (if h : (places k).split v then Φs v h (cpt (g.Qs v h).w s).val else Φi v h (cpt (g.Qi v h).w s).val) = 1) ∧
    (∀ v h, ∃ (ω : _) (E : SplitWhittakerFamily (g.Qs v h) (2 * n) (Φs v h)), (g.Qs v h).Test ω (Φs v h) ∧ (∀ o, (E.τ₁ o).IsDual (E.τ₂ o)) ∧
      if v ∈ W.S then (∀ o, E.f o = 1 ∧ Φs v h = (g.Qs v h).SplitTestFunctionOfWhittaker (E.W₁ o) (E.W₂ o) ∧ ∀ t ∈ i.2.1, ∀ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) hφ,
          Tw.Member i.1 t ⟨2 * n + 1, Nat.succ_pos _, φ, hφ⟩ → ArtinGalois.Aut.Loc (g.Qs v h).w φ (E.τ₁ o))
      else ∃ p : E.Ω → grp n ((places k).split v), Measurable p ∧ E.μ.map p = W.hμ v ∧ ∀ o, E.f o = f v (p o) ∧
        IsUnramifiedWithPowerSums (E.τ₁ o) fun m => (((W.ζ i v : ℂ) • (p o).val.val) ^ m).trace) ∧
    (∀ v h, ∃ (ω : _) (E : ArtinGalois.EllipticWhittakerLocal.Fam (g.Qi v h) (2 * n) (Φi v h)), (g.Qi v h).Test ω (Φi v h) ∧
      ∃ p : E.Ω → grp n ((places k).split v), Measurable p ∧ E.μ.map p = W.hμ v ∧ ∀ o, E.f o = f v (p o) ∧
        IsUnramifiedWithPowerSums (E.τ o) fun m => ((p o).val.val ^ m).trace)

def Proj : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀ : ℕ, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
  ∀ (S : Sys T Tw n gc g κ O) i, ∃ ψ : ArtinGalois.PW.Mem Tw i → RamanujanSelberg.G k (2 * n + 1) → ℂ, (∀ τ, Iso τ (ψ τ)) ∧
    (∀ x, g.θ (S.Φ i 0) x = ∑ᶠ τ, ψ τ x) ∧
    ∀ μ, IsSupportedOffS T Tw n gc μ → (g.Z _).WhittakerCoefficientAt (g.θ (S.Φ i μ)) 1 =
      ∑ᶠ τ : ArtinGalois.PW.Mem Tw i, (g.Z _).WhittakerCoefficientAt (ψ τ) 1 * mon T Tw n gc i μ ((W0 T Tw n gc).ev i τ).2

def Glob : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀ : ℕ, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
  ∀ S : Sys T Tw n gc g κ O, ∃ a : ℂ, ∀ i f Φs Φi, LocData S i f Φs Φi →
    ∀ ψ : ArtinGalois.PW.Mem Tw i → RamanujanSelberg.G k (2 * n + 1) → ℂ, (∀ τ, Iso τ (ψ τ)) → (∀ x, g.θ (S.Φ i 0) x = ∑ᶠ τ, ψ τ x) →
    ∀ τ (π : Form k), Match T gc Tw n i τ π →
      (g.Z _).WhittakerCoefficientAt (ψ τ) 1 * (((W0 T Tw n gc).Res π : ℝ) : ℂ) = a * AsC (W0 T Tw n gc) 1 π 0 * wtP (T := T) (gc := gc) g Φs τ

def AtS : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀ : ℕ, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
  ∀ (S : Sys T Tw n gc g κ O) i f Φs Φi, LocData S i f Φs Φi → ∀ B : ℝ, (∃ b : (W0 T Tw n gc).S → ℝ,
    (∀ v : (W0 T Tw n gc).S, ∃ (h : (places k).split v.1) (E : SplitWhittakerFamily (g.Qs v.1 h) (2 * n) (Φs v.1 h)) (o : E.Ω),
        Φs v.1 h = (g.Qs v.1 h).SplitTestFunctionOfWhittaker (E.W₁ o) (E.W₂ o) ∧ (g.Qs v.1 h).Bv (Φs v.1 h) (E.τ₁ o) (E.τ₂ o) (b v)) ∧
      B = ∏ v : (W0 T Tw n gc).S, b v) → ∀ τ : ArtinGalois.PW.Mem Tw i, wtP (T := T) (gc := gc) g Φs τ = B

end ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces

namespace ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces
def ResidueIdentityAndPositivity : Prop := ArtinGalois.PW.A4true → ArtinGalois.AsaiFamilyMasses.L1D → ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces.ResId ∧ ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces.ResPos ∧ ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces.MassUniq
def IsotypicProjectionOfAdmissible : Prop := ArtinGalois.AutomorphicHeckeAnalysis.Sp.ThC → ArtinGalois.AutomorphicHeckeAnalysis.Sp.ThetaTranslateAdmissible → ArtinGalois.AutomorphicHeckeAnalysis.Sp.CuspFormFiniteEigenSum → ArtinGalois.AutomorphicHeckeAnalysis.Sp.ThetaComponentMemFamily → Proj
def XAtS : Prop := AtS
def J : Prop := ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces.ResId → ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces.ResPos → ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces.MassUniq → Proj → AtS → Glob → ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces.YId
end ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces
