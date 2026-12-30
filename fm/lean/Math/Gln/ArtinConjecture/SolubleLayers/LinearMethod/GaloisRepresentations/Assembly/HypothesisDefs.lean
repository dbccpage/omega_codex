import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Systems.KuriharaFormsDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Selmer.SplittingDefs
noncomputable section
namespace ArtinSoluble.L.Rep
open Lines Polynomial IsLocalRing
open Fix (Lev 𝔸 univ chi lower at')
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {Λ R ι : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] [CommRing R]
  [Fintype ι] [DecidableEq ι] {S : Lev D.K}
variable {X : ArtinSoluble.R.Slice D.toR} [X.Principal]

instance : CA.IsCNL X.Λ := {}
instance : CA.IsCNL X.Λbar := {}

variable (X) in
structure HeckeLaws : Prop where
  H_coeff_zero : ∀ w ∉ D.pR, (X.H w).coeff 0 = 1
  H_natDegree : ∀ w ∉ D.pR, (X.H w).natDegree ≤ p
  H_c : ∀ w ∉ D.pR, (X.H w).reflect p = .C ((X.H w).coeff p) * X.H (D.c • w)
  Hplus_spec : ∀ q : Marked p, q.w ∈ D.R → q.IsOver D.K → (X.Hplus q).coeff 0 = 1 ∧
    (X.Hplus q).natDegree ≤ p / 2 + 1 ∧ (X.Hplus q).map (residue X.Λ) = (1 - .X) ^ (p / 2 + 1)
  Hminus_spec : ∀ q : Marked p, q.w ∈ D.R → q.IsOver D.K → (X.Hminus q).coeff 0 = 1 ∧
    (X.Hminus q).natDegree ≤ p / 2 ∧ (X.Hminus q).map (residue X.Λ) = (1 + .X) ^ (p / 2)
  H_axis : ∀ w ∉ D.pR, ∀ φ : D.GK, w.IsFrob D.K φ → (X.H w).map (Ideal.Quotient.mk X.𝔓) = (X.V φ).charpolyRev
  δ_axis : ∀ q : Marked p, q.w ∈ D.R → q.IsOver D.K → X.δ q - 1 ∈ X.𝔓
  δ_pow : ∀ q : Marked p, q.w ∈ D.R → q.IsOver D.K → X.δ q ^ p ^ X.n = 1
  pivot : ∀ Z, IsPrimeSet D.K.toSubgroup Z → ∃ w ∉ Z ∪ D.R, D.Good w ∧ w.IsDeep D.K ∧ ∃ γ : D.GK, w.IsFrob D.K γ ∧
    D.B.ell γ = 0 ∧ ↑γ ∈ D.Kω ∧ (X.H w).eval 1 = 0 ∧ (X.H w).derivative.eval 1 ∉ X.𝔓

variable (X S) in
abbrev axisRep (b : Bool) : MatRep D.GK (ZMod p) (𝔸 D.B X.Λbar S) := tw (.id _) b (X.V.base _)

namespace Sys
def IsTrue (θ : Sys D X.Λ) : Prop :=
  ∀ S : Lev D.K, D.IsGoodModulus S.S → (S.S \ pPlaces p).Nonempty →
  ∃ c : Fin (half D.K (ZMod p)) → _, Indep (K := D.K) (Iwasawa X.Λbar (Torus D.K.toSubgroup S.S)) (axisRep S X θ.b) c ∧
    ∀ (T : Lev D.K) (h : S.S ⊆ T.S), (∀ w ∈ T.S, w ∉ pPlaces p → w.IsDeep D.K) →
    ∃ (M : GModel (K := D.K) (Iwasawa X.Λbar (Torus D.K.toSubgroup T.S)) (axisRep T X θ.b) T.S (T.S \ pPlaces p) _) (c' : _),
      (∀ k, c' k ∈ cycles (K := D.K) (axisRep T X θ.b) ∧ Chain.map (lower D.B h) (c' k) = c k) ∧
      Associated (Fix.push D.B T T le_rfl subset_rfl (Ideal.Quotient.mk X.𝔓) (θ.Θ T)) (M.det c')

def Vanishes (θ : Sys D Λ) (τ φ : D.GK) (δ : Λ) (P : Polynomial Λ) : Prop :=
  ∀ S : Lev D.K, D.IsGoodModulus S.S → AreTame S ![(τ : 𝔾 p), φ] →
    θ.Θ S ∈ Ideal.span {algebraMap Λ _ δ * (univ D.B Λ S τ).1 - 1, at' D.B S φ (P.comp (C (D.branch Λ θ.b φ : Λ) * .X))}

def Flips (θ : Sys D X.Λ) : Prop :=
  ∃ S₀, D.IsGoodModulus S₀ ∧ ∀ S : Lev D.K, S₀ ⊆ S.S → D.IsGoodModulus S.S → D.CStable S.S →
    ∃ F : 𝔸 D.B X.Λ S ≃ₐ[X.Λ] 𝔸 D.B X.Λ S, Associated (F (θ.Θ S)) (θ.Θ S) ∧
      (∀ a : Iwasawa X.Λ (Torus D.K.toSubgroup S.S), ∃ a' : Iwasawa X.Λ (Torus D.K.toSubgroup S.S), F (algebraMap _ _ a) = algebraMap _ _ a') ∧
      ∀ g : D.GK, F (univ D.B X.Λ S g) = algebraMap ℤ_[p] X.Λ (eps p g) • (univ D.B X.Λ S (D.cK g)⁻¹).1

def Shears (θ : Sys D X.Λ) (μ : System D.K.toSubgroup (BoundaryRing D X.Λ)) : Prop :=
  ∃ F : ∀ S : Lev D.K, 𝔸 D.B X.Λ S →+* Iwasawa (BoundaryRing D X.Λ) (Torus D.K.toSubgroup S.S),
  (∀ (S T : Lev D.K) (h : S.S ⊆ T.S) a, F S (lower D.B h a) = Iwasawa.push _ (Torus.map (Cl.map le_rfl h)) (F T a)) ∧
  (∀ S : Lev D.K, ∃ F₀ : Iwasawa X.Λ (Torus D.K.toSubgroup S.S) →+* Iwasawa (Iwasawa X.Λ D.Γ) (Torus D.K.toSubgroup S.S),
    ∀ a, F S (algebraMap _ _ a) = Iwasawa.mapCoeff _ (algebraMap _ _) (F₀ a)) ∧
  ∀ S : Lev D.K, D.R ⊆ S.S → (∀ w ∈ S.S, w ∉ pPlaces p → w.IsDeep D.K) →
    Associated (F S (θ.Θ S)) (Iwasawa.push _ (Torus.ofCl _ S.S) (μ.meas S.S)) ∧
    (∀ a, F S (algebraMap X.Λ _ a) = algebraMap _ _ (algebraMap X.Λ (BoundaryRing D X.Λ) a)) ∧
    ∀ g : D.GK, F S (univ D.B X.Λ S g) = algebraMap (BoundaryRing D X.Λ) _ (algebraMap ℤ_[p] X.Λ (D.sqrtEps g) • ((edgeΓ D).univ X.Λ (D.toΓ g)).1) *
      Iwasawa.of _ (toTorus _ S.S g)
end Sys

structure Laws (θ : Bool → Sys D X.Λ) : Prop extends HeckeLaws X where
  H_eq : ∀ b, (θ b).H = X.H
  b_eq : ∀ b, (θ b).b = b
  isTrue : ∀ b, (θ b).IsTrue
  through : ∀ b, Fix.Through D.toR (θ b).Θ
  vanishes : ∀ b, ∀ w ∈ D.R, ∀ τ φ : D.GK, Marked.IsOver ⟨w, τ, φ⟩ D.K →
    (θ b).Vanishes τ φ (cond b (X.δ ⟨w, τ, φ⟩) 1) (cond b X.Hminus X.Hplus ⟨w, τ, φ⟩)
  flips : (θ false).Flips

structure Imports (θ : Bool → Bool → Sys D X.Λ) : Prop where
  laws : ∀ s, Laws (θ s)
  bundles : ∃ (Y : SelmerModules X) (μ : _) (_ : Split Y μ), ∀ s b, (θ s b).Shears (μ s b)

end ArtinSoluble.L.Rep
