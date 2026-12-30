import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.RankOneKatzMeasure.Defs
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.Statement
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.C.KatzMeasureRankOne
open ArtinSoluble ArtinSoluble.Z Pointwise

def TrivExists : Prop := LocalCorrespondence.LLC → ∀ π : Form, π.N = 1 → ∃ π₀ : Form, π₀.G = π.G ∧ ArtinAllFieldsProofs.Z.G.IsTriv π₀

def PadicAvatarExists : Prop := ∀ {p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (π : Form), π.N = 1 → ∃ χ, π.IsPadicAvatar ι χ

def PadicAvatarDiv : Prop := LocalCorrespondence.LLC → ∀ {p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (α β : Form) (χ ψ : GQ → ℂ_[p]),
  α.G = β.G → α.IsPadicAvatar ι χ → β.IsPadicAvatar ι ψ → ∃ γ : Form, γ.G = α.G ∧ γ.IsPadicAvatar ι (χ / ψ)

def ConjExists : Prop := LocalCorrespondence.LLC → ∀ (π : Form) (a : GQ), π.N = 1 → ∃ π' : Form, π.IsConj a π' ∧ π'.N = 1

def IsKatzAtPrimesOverP : Prop := ∀ {p : ℕ} [Fact p.Prime] (B : Base p), B.IsStd → ArtinAllFieldsProofs.Z.G.KatzMeasureTheorem B → LocalCorrespondence.LLC → TrivExists → PadicAvatarExists → PadicAvatarDiv →
  ∀ (π : Form) S, π.N = 1 → π.G ≤ B.E → B.IsModulus false π.G S (B.P false) →
    B.IsKatz false π S (B.P false) (B.katzThetaMeasure false π S (B.P false))

def KatzPT : Prop := ∀ {p : ℕ} [Fact p.Prime] (B : Base p), B.IsStd → ArtinAllFieldsProofs.Z.G.KatzMeasureTheorem B → LocalCorrespondence.LLC → TrivExists → PadicAvatarExists → PadicAvatarDiv → ConjExists →
  ∀ (π : Form) S, π.N = 1 → π.G ≤ B.E → B.IsModulus true π.G S (B.P true) →
    B.IsKatz true π S (B.P true) (B.katzThetaMeasure true π S (B.P true))

def KatzInterpolationSigma : Prop := ∀ {p : ℕ} [Fact p.Prime] (B : Base p), B.IsStd → ArtinAllFieldsProofs.Z.G.KatzMeasureTheorem B → LocalCorrespondence.LLC → TrivExists → PadicAvatarExists → PadicAvatarDiv →
  ∀ (π : Form) S T, π.N = 1 → π.G ≤ B.E → B.IsModulus false π.G S T →
    B.IsKatz false π S T (B.katzThetaMeasure false π S T)

def KatzInterpolationSigmaBar : Prop := ∀ {p : ℕ} [Fact p.Prime] (B : Base p), B.IsStd → ArtinAllFieldsProofs.Z.G.KatzMeasureTheorem B → LocalCorrespondence.LLC → TrivExists → PadicAvatarExists → PadicAvatarDiv → ConjExists →
  ∀ (π : Form) S T, π.N = 1 → π.G ≤ B.E → B.IsModulus true π.G S T →
    B.IsKatz true π S T (B.katzThetaMeasure true π S T)

def UniqueF : Prop := ∀ {p : ℕ} [Fact p.Prime] (B : Base p), B.IsStd → ArtinAllFieldsProofs.Z.G.KatzMeasureTheorem B → LocalCorrespondence.LLC → TrivExists → PadicAvatarExists → PadicAvatarDiv →
  ∀ (π : Form) S, π.N = 1 → π.G ≤ B.E → B.IsModulus false π.G S (B.P false) →
    ∀ θ, B.IsKatz false π S (B.P false) θ → ∀ f, IsFn π.G S f → θ f = B.katz false π S f

def UniqueT : Prop := ∀ {p : ℕ} [Fact p.Prime] (B : Base p), B.IsStd → ArtinAllFieldsProofs.Z.G.KatzMeasureTheorem B → LocalCorrespondence.LLC → TrivExists → PadicAvatarExists → PadicAvatarDiv → ConjExists →
  ∀ (π : Form) S, π.N = 1 → π.G ≤ B.E → B.IsModulus true π.G S (B.P true) →
    ∀ θ, B.IsKatz true π S (B.P true) θ → ∀ f, IsFn π.G S f → θ f = B.katz true π S f

def Rational : Prop := ∀ {p : ℕ} [Fact p.Prime] (B : Base p), B.IsStd → ArtinAllFieldsProofs.Z.G.KatzMeasureTheorem B → LocalCorrespondence.LLC → TrivExists → PadicAvatarExists → PadicAvatarDiv → ConjExists → ArtinAllFieldsProofs.Z.G.GlobalClassFieldTheory →
  ∀ star (π : Form) S, π.N = 1 → π.G ≤ B.E → B.IsModulus star π.G S (B.P star) →
    ∀ F : Subfield ℂ_[p], IsClosed (F : Set ℂ_[p]) → WittSubring p ≤ F.toSubring →
    (∀ v ∉ S, π.Unr v ∧ ∀ i, (π.H B.ι v).coeff i ∈ F) →
    ∀ f, IsFn π.G S f → (∀ g ∈ π.G, f g ∈ WittSubring p) → B.katz star π S f ∈ F

def NatDegree : Prop := ∀ {p : ℕ} [Fact p.Prime] (B : Base p), LocalCorrespondence.LLC →
  ∀ (π : Form) v, π.N = 1 → (π.H B.ι v).natDegree ≤ π.N

def KatzNormRelationSigma : Prop := ∀ {p : ℕ} [Fact p.Prime] (B : Base p), B.IsStd → ArtinAllFieldsProofs.Z.G.KatzMeasureTheorem B → LocalCorrespondence.LLC → TrivExists → PadicAvatarExists → PadicAvatarDiv →
  ∀ (π : Form) S, π.N = 1 → π.G ≤ B.E → B.IsModulus false π.G S (B.P false) →
    ∀ v ∉ S, ∀ φ, IsFrob π.G v φ → ∀ f, IsFn π.G S f →
    B.katz false π (S ∪ primeOf π.G v) f =
      ∑ i ∈ Finset.range (π.N + 1), (π.H B.ι v).coeff i * B.katz false π S fun g => f (φ ^ i * g)

def KatzNormRelationSigmaBar : Prop := ∀ {p : ℕ} [Fact p.Prime] (B : Base p), B.IsStd → ArtinAllFieldsProofs.Z.G.KatzMeasureTheorem B → LocalCorrespondence.LLC → TrivExists → PadicAvatarExists → PadicAvatarDiv → ConjExists →
  ∀ (π : Form) S, π.N = 1 → π.G ≤ B.E → B.IsModulus true π.G S (B.P true) →
    ∀ v ∉ S, ∀ φ, IsFrob π.G v φ → ∀ f, IsFn π.G S f →
    B.katz true π (S ∪ primeOf π.G v) f =
      ∑ i ∈ Finset.range (π.N + 1), (π.H B.ι v).coeff i * B.katz true π S fun g => f (φ ^ i * g)

def Twist : Prop := ∀ {p : ℕ} [Fact p.Prime] (B : Base p), B.IsStd → ArtinAllFieldsProofs.Z.G.KatzMeasureTheorem B → LocalCorrespondence.LLC → TrivExists → PadicAvatarExists → PadicAvatarDiv → ConjExists →
  ∀ star (π : Form) S, π.N = 1 → π.G ≤ B.E → B.IsModulus star π.G S (B.P star) →
    ∀ χ π', IsChar π.G S χ → π.IsTwist B.ι χ π' → ∀ f, IsFn π.G S f →
    B.katz star π' S f = B.katz star π S (χ * f)

def Extension : Prop := ∀ {p : ℕ} [Fact p.Prime] (B : Base p), B.IsStd → ArtinAllFieldsProofs.Z.G.KatzMeasureTheorem B → LocalCorrespondence.LLC → TrivExists → PadicAvatarExists → PadicAvatarDiv → ConjExists →
  ∀ star (G G₁ : Subgroup GQ), G ≤ B.E → G₁ ≤ G → ∃ u : ℂ_[p], u ^ 4 = 1 ∧
    ∀ (π π₁ : Form) S χ, π.N = 1 → π₁.N = 1 → π.G = G → π₁.G = G₁ → B.IsModulus star G S (B.P star) →
      IsChar G S χ → π.IsBC π₁ → ∀ (I : Type) [Fintype I] (α : I → GQ → ℂ_[p]), Fintype.card I = G₁.relIndex G →
        (∀ i, IsChar G S (α i) ∧ ∀ g ∈ G₁, α i g = 1) → (∀ i j, i ≠ j → ∃ g ∈ G, α i g ≠ α j g) →
        B.katz star π₁ S χ = u ^ π.N * ∏ i, B.katz star π S (χ * α i)

def Conj : Prop := ∀ {p : ℕ} [Fact p.Prime] (B : Base p), B.IsStd → ArtinAllFieldsProofs.Z.G.KatzMeasureTheorem B → LocalCorrespondence.LLC → TrivExists → PadicAvatarExists → PadicAvatarDiv → ConjExists →
  ∀ star (π : Form) S, π.N = 1 → π.G ≤ B.E → B.IsModulus star π.G S (B.P star) →
    ∀ a π' star', π.IsConj a π' → (a ∈ B.E ↔ star' = star) → ∀ f, IsFn π'.G (a • S) f →
    B.katz star' π' (a • S) f = B.katz star π S fun g => f (a * g * a⁻¹)

theorem rankOneKatzMeasure_of_katzMeasureTheorem₂ (hKF : KatzInterpolationSigma) (hKT : KatzInterpolationSigmaBar) (hUF : UniqueF) (hUT : UniqueT) (hR : Rational) (hD : NatDegree)
    (hNF : KatzNormRelationSigma) (hNT : KatzNormRelationSigmaBar) (hT : Twist) (hE : Extension) (hC : Conj)
    (hL : LocalCorrespondence.LLC) (hF : ArtinAllFieldsProofs.Z.G.GlobalClassFieldTheory) (hTr : TrivExists) (hAv : PadicAvatarExists) (hDv : PadicAvatarDiv) (hCj : ConjExists)
    {p : ℕ} [Fact p.Prime] (B : Base p) (hs : B.IsStd) (h : ArtinAllFieldsProofs.Z.G.KatzMeasureTheorem B) : ArtinAllFieldsProofs.C.RankOneKatzMeasure B where
  isKatz star := by cases star; exacts [hKF B hs h hL hTr hAv hDv, hKT B hs h hL hTr hAv hDv hCj]
  unique star := by cases star; exacts [hUF B hs h hL hTr hAv hDv, hUT B hs h hL hTr hAv hDv hCj]
  rational := hR B hs h hL hTr hAv hDv hCj hF
  natDegree := hD B hL
  norm star := by cases star; exacts [hNF B hs h hL hTr hAv hDv, hNT B hs h hL hTr hAv hDv hCj]
  twist := hT B hs h hL hTr hAv hDv hCj
  extension := hE B hs h hL hTr hAv hDv hCj
  conj := hC B hs h hL hTr hAv hDv hCj

end ArtinAllFieldsProofs.C.KatzMeasureRankOne
