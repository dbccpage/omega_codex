module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.JetSections.JetLifts

@[expose] public section

namespace AbcNumberFields.ThetaHeights.Section

open MvPolynomial

def Datum.Marking.RankBound {g n n' : ℕ} {ι B S R K J L : Type} [CommRing B] [CommRing S]
    [CommRing R] [CommRing K] [Algebra B S] [Algebra R K] {𝒟 : Datum g n n' ι B S R K}
    (μ : 𝒟.Marking J L) (r : ℕ) : Prop :=
  ∀ (z : Fin (r + 1) → 𝒟.sections n) (γ : Fin (r + 1) → L),
    (Matrix.of fun i j => μ.form (γ i) (𝒟.differential (z j))).det = 0

def MinorsVanish : Prop :=
  ∀ (A κ η : Type) [CommRing A] [Fintype κ] [DecidableEq κ] [Fintype η] [DecidableEq η]
    (j : η ↪ κ) (M : Matrix κ κ A),
    (∀ ρ : η → κ, (M.submatrix ρ j).det = 0) → M.det = 0

def MinorInvariance : Prop :=
  ∀ (g n n' r : ℕ) (ι B S R K J L A : Type) [CommRing B] [CommRing S] [CommRing R]
    [CommRing K] [Algebra B S] [Algebra R K] [CommRing A] (𝒟 : Datum g n n' ι B S R K)
    (μ : 𝒟.Marking J L) (y : R →+* A) (β : Fin r → J) (γ : Fin g ⊕ Fin r → L)
    (u u' : Fin g → L → A), μ.RankBound r →
    (∀ a, u a - u' a ∈ Submodule.span A (Set.range fun z => μ.values y (𝒟.differential z))) →
      μ.minorAt y β γ u = μ.minorAt y β γ u'

def MinorInvarianceOf : Prop := MinorsVanish → MinorInvariance

def RankBoundOfRank : Prop :=
  ∀ (g n n' r : ℕ) (ι B S R K J L : Type) [CommRing B] [CommRing S] [CommRing R] [IsDomain R]
    [CommRing K] [Algebra B S] [Algebra R K] (𝒟 : Datum g n n' ι B S R K) (μ : 𝒟.Marking J L),
    Module.rank R (𝒟.sections n) ≤ r + 1 → μ.RankBound r

def Evaluation : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' r : ℕ) (ι B S R K B' S' R' K' J L σ : Type) [CommRing B]
    [CommRing S] [CommRing R] [CommRing K] [Algebra B S] [Algebra R K] [CommRing B'] [CommRing S']
    [CommRing R'] [CommRing K'] [Algebra B' S'] [Algebra R' K'] [CharP R p]
    [CharP R' p] [CharP K' p] [Fintype σ] [DecidableEq σ] (𝒟 : Datum g n n' ι B S R K)
    (𝒟' : Datum g n n' ι B' S' R' K') (φ : 𝒟.TargetMap 𝒟') (μ : 𝒟.Marking J L)
    (μ' : 𝒟'.Marking J L) (u v : R') (f : σ → B) (W : B) (F : WeakFrame ℤ f W) (δ : B → R)
    (ϖ₀ : Fin g → 𝒟.forms) (ϖ : σ → Fin g → 𝒟.forms) (δ' : B → R') (ϖ' : Fin g → 𝒟'.forms)
    (β : Fin r → J) (γ : Fin g ⊕ Fin r → L), μ'.RankBound r →
    μ.Compatible μ' φ u v → IsJet p 𝒟.base 1 δ → 𝒟.HasFrameForms p F δ ϖ₀ ϖ →
    IsJet p (φ.onCoeff.comp 𝒟.base) 1 δ' → φ.HasForms p 1 δ' ϖ' →
      eval₂ φ.onCoeff (fun i => δ' (f i)) (μ.polynomial β γ ϖ₀ ϖ) =
        u ^ r * v ^ (g + r) * φ.matrix.det ^ p * φ.onCoeff (𝒟.base W) ^ (p * g) *
          μ'.minorAt (RingHom.id R') β γ fun a => μ'.values (RingHom.id R') (ϖ' a)

def EvaluationOf : Prop := FrameJets → Transport → MinorLinear → MinorInvariance → Evaluation

def FramePolynomialProportionality : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g n n' r : ℕ) (ι B S R K J L σ A : Type) [CommRing B] [CommRing S]
    [CommRing R] [CommRing K] [Algebra B S] [Algebra R K] [CharP R p] [CharP K p]
    [Fintype σ] [DecidableEq σ] [CommRing A] (𝒟 : Datum g n n' ι B S R K) (μ : 𝒟.Marking J L)
    (f f' : σ → B) (W W' : B) (F : WeakFrame ℤ f W) (F' : WeakFrame ℤ f' W') (δ : B → R)
    (ϖ₀ ϖ₀' : Fin g → 𝒟.forms) (ϖ ϖ' : σ → Fin g → 𝒟.forms) (y : R →+* A) (η : B → A)
    (β : Fin r → J) (γ : Fin g ⊕ Fin r → L), μ.RankBound r →
    IsJet p 𝒟.base 1 δ → 𝒟.HasFrameForms p F δ ϖ₀ ϖ → 𝒟.HasFrameForms p F' δ ϖ₀' ϖ' →
    IsJet p (y.comp 𝒟.base) 1 η →
      y (𝒟.base W') ^ (p * g) * eval₂ y (fun i => η (f i)) (μ.polynomial β γ ϖ₀ ϖ) =
        y (𝒟.base W) ^ (p * g) * eval₂ y (fun i => η (f' i)) (μ.polynomial β γ ϖ₀' ϖ')

def FramePolynomialProportionalityOf : Prop :=
  FrameJets → Transport → MinorLinear → MinorInvariance → FramePolynomialProportionality

def ConstantFunext : Prop :=
  ∀ (k G σ : Type) [Field k] [Infinite k] [CommRing G] [Algebra k G] (P Q : MvPolynomial σ G),
    (∀ t : σ → k, eval (fun i => algebraMap k G (t i)) P = eval (fun i => algebraMap k G (t i)) Q)
      → P = Q

def Translation : Prop :=
  ∀ (k T σ : Type) [Field k] [Infinite k] [CommRing T] [Algebra k T] (P : MvPolynomial σ T)
    (a : σ → T), (∀ z : k, aeval (fun i => X i + C (z • a i)) P = P) →
      ∀ (S : Type) [CommRing S] (x : T →+* S) (t : σ → S) (z : S),
        eval₂ x (fun i => t i + z * x (a i)) P = eval₂ x t P

def TranslationOf : Prop := ConstantFunext → Translation

end AbcNumberFields.ThetaHeights.Section
