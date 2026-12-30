import Mathlib
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasure.ExistenceStatement
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.KatzMeasure.Coordinates.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Matrix NumberField IsDedekindDomain
open ArtinSoluble.X.Katz
open ArtinSoluble.Z.K (padicEmb Induces)
open scoped Classical
namespace ArtinAllFieldsProofs.Z.X
open ArtinAllFieldsProofs.Z

section
variable {p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (E : Type) [Field E] [NumberField E] (ιE : E →+* ℂ)

def IsStdX (X : ArtinSoluble.Z.K.CMTypeData E p) : Prop := X.ι = ι ∧ X.Φ = {ιE} ∧ X.b = 1

def EmbeddingInducedPlaces : Set (RamanujanSelberg.Pl E) := places ι ({ιE} : Finset (E →+* ℂ))

variable (K : Type) [Field K] [NumberField K] [Algebra E K]

abbrev TypeEmbeddingIndex : Type := ↥(Φ E ιE K) × Fin 1 × Fin 1

end

section coords
variable {p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) {E : Type} [Field E] [NumberField E] (ιE : E →+* ℂ)
  {K : Type} [Field K] [NumberField K] [Algebra E K] {n : Type} [Fintype n] [DecidableEq n]
  (B : ArtinSoluble.X.Katz.MatrixCoordinates₂.Bases E K n 1) (X : ArtinSoluble.Z.K.CMTypeData E p)

def embeddingMatrix : Matrix (TypeEmbeddingIndex E ιE K) (n × X.Φ) ℂ := .of fun i a =>
  if i.1.1.comp (algebraMap E K) = a.2.1 then i.1.1 (B.b a.1 0 0) else 0

def dualBasisMatrix₂ : Matrix (TypeEmbeddingIndex E ιE K) (n × X.Φ) ℂ := .of fun i a =>
  if i.1.1.comp (algebraMap E K) = a.2.1 then i.1.1 (B.d a.1 0 0) else 0

def liftK (α : Fra (Φ E ιE K) 1) : ArtinSoluble.Z.K.Frac (TypeEmbeddingIndex E ιE K) := fun z u =>
  ∑ᶠ (l : GL (Fin 1) K) (_ : ∀ i : TypeEmbeddingIndex E ιE K, z i = i.1.1 (l.val i.2.1 i.2.2)), α l fun σ => .of fun i j => u (σ, j, i)

def conv (c : ℂ) (α : Fra (Φ E ιE K) 1) : ArtinSoluble.Z.K.Frac (n × X.Φ) := fun x u =>
  c * liftK ιE α (embeddingMatrix ιE B X *ᵥ x) (dualBasisMatrix₂ ιE B X *ᵥ u)

def cA : ℂ := if h : Nonempty (n × X.Φ ≃ TypeEmbeddingIndex E ιE K) then ((embeddingMatrix ιE B X).submatrix h.some id).det⁻¹ else 0

def metricSubfieldCoords (v : GL (Fin 1) K × GL (Fin 1) K) : Matrix (n × X.Φ) (n × X.Φ) ℂ :=
  (embeddingMatrix ιE B X)ᵀ * ArtinSoluble.L.Op.metric (.refl _) (Φ E ιE K) v * (embeddingMatrix ιE B X).map star

def w0 : ℂ_[p] := ι (cA ιE B X * B.vol (EmbeddingInducedPlaces ι E ιE))

def cocycleTestFunction (h : SquareMatrix₂ 1 (ArtinGalois.Z.FiniteAdeles₈ K) → ℂ) (Q : (K →+* ℂ) → MvPolynomial (Fin 1 × Fin 1) ℂ) (y : SquareMatrix₂ 1 (ArtinGalois.Z.FiniteAdeles₈ K)) : ℂ_[p] :=
  ι (h y) * ∏ σ, ev ι (y.map (padicEmb ι σ)) (Q σ)

def CocycleSupportCondition (T : Set (RamanujanSelberg.Pl K)) (a a' : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1) (h : SquareMatrix₂ 1 (ArtinGalois.Z.FiniteAdeles₈ K) → ℂ) : Prop :=
  ∀ y, h y ≠ 0 → ∃ x, (∀ w, ArtinGalois.Z.cpt w x ∈ RamanujanSelberg.KO w 1) ∧ Reads (places ι .univ) T x (pull T a a' y)

structure CfgFor (a a' : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1) (G : ArtinSoluble.Z.K.Config E n) (eV : (GL (Fin 1) K × GL (Fin 1) K) ≃ G.V)
    (eΓ : (↥(MatrixCoordinates₂.stab a) × ↥(MatrixCoordinates₂.stab a')) ≃* G.Γ) : Prop where
  smul : ∀ g x, eΓ g • eV x = eV ((g.1.1, g.2.1) * x)
  rho : ∀ g, G.ρ (eΓ g) = B.ρ (g.1.1, g.2.1)
  w₁ : Induces ι (ComplexEmbedding.conjugate ιE) G.w₁
  w₂ : Induces ι ιE G.w₂
  supp : ∀ x, x ∈ G.supp ↔ ∃ y : ArtinGalois.Z.FiniteAdelicGeneralLinear₂ K 1, (∀ w, ArtinGalois.Z.cpt w y ∈ RamanujanSelberg.KO w 1) ∧
    Reads (places ι .univ) (P ι E ιE K) y (pull (P ι E ιE K) a a' (B.pt (EmbeddingInducedPlaces ι E ιE) x))

end coords
end ArtinAllFieldsProofs.Z.X
