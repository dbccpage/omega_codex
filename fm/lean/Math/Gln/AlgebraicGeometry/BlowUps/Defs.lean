import Gln.AlgebraicGeometry.Flattening.Defs
import Gln.AlgebraicGeometry.Flattening.Chow.Defs
import Gln.AlgebraicGeometry.Flattening.Chow.HomogeneousCoordinates

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace BlowUps

variable {k : Type u} [Field k] {X : Scheme.{u}} {τ : Type u}

def Gen (g : X ⟶ Spec (.of k)) (U : X.Opens) (t : τ → Γ(X, U)) : Prop :=
  Subring.closure (Set.range (g.appLE ⊤ U le_top).hom ∪ Set.range t) = ⊤

def Ratio [IsIntegral X] (x : τ → X.functionField) (c : τ) (U : X.Opens) [Nonempty U]
    (t : τ → Γ(X, U)) : Prop :=
  x c ≠ 0 ∧ ∀ e, X.germToFunctionField U (t e) * x c = x e

def Weak [IsIntegral X] (g : X ⟶ Spec (.of k)) (x : τ → X.functionField) : Prop :=
  ∀ p : X, ∃ (c : τ) (U : X.Opens) (_ : Nonempty U) (t : τ → Γ(X, U)),
    p ∈ U ∧ IsAffineOpen U ∧ Ratio x c U t ∧ Gen g U t

structure Strong [IsIntegral X] (g : X ⟶ Spec (.of k)) (x : τ → X.functionField)
    (W : τ → X.affineOpens) (t : ∀ c, τ → Γ(X, (W c).1)) : Prop where
  cover : ∀ p : X, ∃ c, p ∈ (W c).1
  inter : ∀ c a, X.basicOpen (t c a) = (W c).1 ⊓ (W a).1
  gen : ∀ c, Gen g (W c).1 (t c)
  ratio : ∀ (c : τ) [Nonempty (W c).1], Ratio x c (W c).1 (t c)

def Forms [IsIntegral X] (x : τ → X.functionField) (W : τ → X.affineOpens) (J : X.IdealSheafData)
    {σ : Type u} (d : ℕ) (G : σ → X.functionField) : Prop :=
  ∀ (c : τ) [Nonempty (W c).1], ∃ s : σ → Γ(X, (W c).1),
    (∀ l, X.germToFunctionField (W c).1 (s l) * x c ^ d = G l) ∧ Ideal.span (Set.range s) = J.ideal (W c)

def ChartsOfProjective : Prop := ∀ (k : Type u) [Field k] (X : Scheme.{u}) [IsIntegral X] (g : X ⟶ Spec (.of k)),
  FlatteningTheory.IsHProjective g → ∃ (τ : Type u) (_ : Finite τ) (x : τ → X.functionField) (W : τ → X.affineOpens)
    (t : ∀ c, τ → Γ(X, (W c).1)), Strong g x W t

def IdealGeneratorsOnCharts : Prop := ∀ (k : Type u) [Field k] (X : Scheme.{u}) [IsIntegral X] [IsLocallyNoetherian X]
  (g : X ⟶ Spec (.of k)) (τ : Type u) [Finite τ] (x : τ → X.functionField) (W : τ → X.affineOpens)
  (t : ∀ c, τ → Γ(X, (W c).1)), Strong g x W t → ∀ J : X.IdealSheafData,
  ∃ (σ : Type u) (_ : Finite σ) (d : ℕ) (G : σ → X.functionField), Forms x W J d G

def ChartsOfBlowUp : Prop := ∀ (k : Type u) [Field k] (X X' : Scheme.{u}) [IsIntegral X] [IsIntegral X']
  (g : X ⟶ Spec (.of k)) (τ : Type u) (x : τ → X.functionField) (W : τ → X.affineOpens)
  (t : ∀ c, τ → Γ(X, (W c).1)), Strong g x W t → ∀ (J : X.IdealSheafData) (σ : Type u) (d : ℕ)
  (G : σ → X.functionField), Forms x W J d G → ∀ b : X' ⟶ X, FlatteningTheory.HasCharts J b →
  ∃ y : τ × σ → X'.functionField, Weak (b ≫ g) y

def ClosedImmersionIntoProj : Prop := ∀ (k : Type u) [Field k] (X : Scheme.{u}) [IsIntegral X] (g : X ⟶ Spec (.of k))
  [IsProper g] (τ : Type u) [Finite τ] (x : τ → X.functionField), Weak g x → FlatteningTheory.IsHProjective g

def BlowUpPreservesProjective : Prop := ∀ (k : Type u) [Field k] (X X' : Scheme.{u}) [IsIntegral X] [IsIntegral X']
  (g : X ⟶ Spec (.of k)) (J : X.IdealSheafData) (b : X' ⟶ X),
  FlatteningTheory.IsHProjective g → FlatteningTheory.IsBlowup J b → FlatteningTheory.IsHProjective (b ≫ g)

theorem blowUpPreservesProjective_of_charts (hB : FlatteningTheory.HeadBlowup.{u}) (h1 : ChartsOfProjective.{u}) (h2 : IdealGeneratorsOnCharts.{u}) (h3 : ChartsOfBlowUp.{u}) (h4 : ClosedImmersionIntoProj.{u}) :
    BlowUpPreservesProjective.{u} := by
  intro k _ X X' _ _ g J b hg hb
  haveI : IsProper g := by
    obtain ⟨n, i, hi, rfl⟩ := hg
    infer_instance
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian g
  obtain ⟨hc, -, hp⟩ := (hB X J).2 X' b hb
  haveI : IsProper b := hp fun V => by
    haveI := IsLocallyNoetherian.component_noetherian V
    exact IsNoetherian.noetherian _
  obtain ⟨τ, _, x, W, t, hS⟩ := h1 k X g hg
  obtain ⟨σ, _, d, G, hG⟩ := h2 k X g τ x W t hS J
  obtain ⟨y, hy⟩ := h3 k X X' g τ x W t hS J σ d G hG b hc
  exact h4 k X' (b ≫ g) (τ × σ) y hy

end BlowUps
