module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaForms.Defs
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaRing.Grading
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaRing.Coefficients.Basic

@[expose] public section

namespace AbcNumberFields.ThetaHeights.Relations

open MvPolynomial

def Bounded (s : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ s ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ 2 ^ s

variable {g M : ℕ}

def Related (s : ℕ) {ι D : Type} (H : Set D) (F : ι → D → ℂ) : Prop :=
  ∃ P : MvPolynomial ι ℤ, P ≠ 0 ∧ Bounded s P ∧ ∀ d ∈ H, aeval (fun i => F i d) P = 0

def FormRelated (s M k : ℕ) (u : Matrix (Fin g) (Fin g) ℂ → ℂ) : Prop := ∀ f : Frame g M,
  Related s {d : ℂ × Matrix (Fin g) (Fin g) ℂ | Siegel d.2} fun (o : Option (Option (SiegelIndex g))) d =>
    o.elim (d.1 ^ k * u d.2) fun i => d.1 * thetaConstant M d.2 (f i)

def RelationsAt (g M s : ℕ) : Prop := (∀ a : Characteristic g M, FormRelated s M 1 fun τ => thetaConstant M τ a) ∧
  (∀ f : Frame g M, FormRelated s M (frameDegree g) fun τ => frameJacobian M τ f) ∧
  (∀ E : Fin g → Characteristic g M, FormRelated s M (g + 2) fun τ => gradientDeterminant M τ E) ∧
  ∀ (f : Frame g M) (c : Fin (g + 2) → Characteristic g M),
    Related s {d : (ℂ × ℂ) × Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) | Siegel d.2.1}
      (Sum.elim (fun i d => d.1.1 * thetaConstant M d.2.1 (f i)) fun j d => d.1.2 * thetaFunction M d.2.1 d.2.2 (c j))

def RelationsWith (M₀ G : ℕ → ℕ) : Prop :=
  ∀ g, 0 < M₀ g ∧ ∀ M, 0 < M → M₀ g ∣ M → RelationsAt g M (G (g + M))

def SlopeVanishing (g M C : ℕ) : Prop :=
  ∀ (d : ℕ) (F : BaseRing g), F ∈ formSpan g M d →
    (∀ (Γ : ThetaSymmetry g M) (G : BaseRing g), G ∈ formSpan g M d → Γ.pullback G = F →
      ∀ m, exponentTrace m ≤ (C : ℤ) * (d + 1) → seriesCoeff M d m G = 0) → F = 0

def SiegelVanishingWithSlope (level : ℕ → ℕ) (slope : ℕ → ℕ → ℕ) : Prop :=
  ∀ g, 0 < level g ∧ 4 ∣ level g ∧ ∀ M, 0 < M → level g ∣ M → SlopeVanishing g M (slope g M)

abbrev TwistKey (g M : ℕ) : Type :=
  Equiv.Perm (Characteristic g M) × (Characteristic g M → ZMod (8 * M ^ 2)) × ZMod (8 * M ^ 2) × ZMod (8 * M ^ 2)

def relDim (g : ℕ) : ℕ := g * (g + 1) / 2

def keyCount (g M : ℕ) : ℕ := (M ^ (2 * g)).factorial * (8 * M ^ 2) ^ (M ^ (2 * g)) * (8 * M ^ 2) ^ 2

def systemSide (g M r k C : ℕ) : ℕ := 2 * keyCount g M * (8 * M ^ 2) * (3 * C * k * r) ^ relDim g

def systemWeight (g M r k C : ℕ) : ℕ := r * k * (systemSide g M r k C - 1)

def systemEntry (g M r k H E C : ℕ) : ℕ :=
  2 ^ (relDim g * r) * (2 ^ relDim g * H) ^ systemWeight g M r k C *
    (C * (systemWeight g M r k C + 1) + 1) ^ ((E + relDim g) * systemWeight g M r k C + relDim g * r)

def systemHeight (g M r k H E C : ℕ) : ℕ :=
  systemSide g M r k C ^ (r - 1) * systemSide g M r k C ^ (r - 1) * (systemEntry g M r k H E C + 1)

def formSize (g M k H E C δ : ℕ) : ℕ :=
  systemWeight g M (relDim g + 2) k C +
    systemHeight g M (relDim g + 2) k H E C * δ ^ systemWeight g M (relDim g + 2) k C

def gradientDetCoeffSize (g : ℕ) : ℕ := g.factorial * 2 ^ ((relDim g + g + 1) * (2 * g + 4))

def gradientDetGrowthExponent (g : ℕ) : ℕ := (relDim g + 1) * (2 * g + 4)

def frameDeg (g : ℕ) : ℕ := relDim g + 1 + 2 * (g + 1)

def frameH (g : ℕ) : ℕ := (relDim g + 1).factorial * 2 ^ ((relDim g + g + 1) * (2 * frameDeg g + 2 * relDim g + 4))

def frameE (g : ℕ) : ℕ := (relDim g + 1) * (2 * frameDeg g + 2 * relDim g + 4)

def levelSize (slope : ℕ → ℕ → ℕ) (g M : ℕ) : ℕ :=
  formSize g M 1 (2 ^ g) 0 (max 1 (slope g M)) 1 +
    formSize g M (frameDeg g) (frameH g) (frameE g) (max 1 (slope g M)) (M ^ (2 * relDim g)) +
    formSize g M (g + 2) (gradientDetCoeffSize g) (gradientDetGrowthExponent g) (max 1 (slope g M)) (M ^ g) +
    formSize (g + 1) M 1 (2 ^ (g + 1)) 0 (max 1 (slope (g + 1) M)) 1

def relationsLevel (level : ℕ → ℕ) (g : ℕ) : ℕ := level g * level (g + 1)

def relationsSize (slope : ℕ → ℕ → ℕ) (t : ℕ) : ℕ :=
  ∑ g ∈ Finset.range (t + 2), ∑ M ∈ Finset.range (t + 1), levelSize slope g M

end AbcNumberFields.ThetaHeights.Relations
