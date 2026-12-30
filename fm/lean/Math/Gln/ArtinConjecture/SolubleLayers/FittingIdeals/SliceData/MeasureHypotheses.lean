import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Slice
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Defs

noncomputable section
namespace ArtinSoluble.R
open IsLocalRing Iwasawa

variable {p : ℕ} [Fact p.Prime] {D : Setting p}

structure Slice.Laws (X : Slice D) : Prop where
  H_smul : ∀ w ∉ D.pR, ∀ g ∈ D.K, X.H (g • w) = X.H w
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
  truth : ∀ t b S, D.IsModulus S → Associated (mapCoeff _ (Ideal.Quotient.mk X.𝔓) (X.Θ t b S))
    ((D.univ X.V b S).SelmerDeterminant (Iwasawa X.Λbar (Cl D.K.toSubgroup S)) (D.side t) S)
  Z1 : ∀ t b, (X.sys t b).NormRel D.pR
  Z1_layer : ∀ t (L : D.Layer), L.Safe → (X.layerMeasureSystem t L).NormRel D.pR
  Z1_clean : ∀ t (L : D.Layer), L.Safe → L.Clean X.n → (X.layerMeasureSystem t L).NormRel (pPlaces p)
  LayerPolynomial_split : ∀ L : D.Layer, L.Safe → ∀ w ∉ D.pR, w.Split D.K L.U → X.HL L w = X.H w
  HL_axis : ∀ L : D.Layer, L.Safe → ∀ w ∉ pPlaces p, (w ∈ D.R → L.Clean X.n) → ∀ φ : D.GK, w.IsFrob L.U φ →
    (X.HL L w).map (Ideal.Quotient.mk X.𝔓) = (X.V φ).charpolyRev
  Z2 : ∀ t S, D.IsModulus S →
    Associated (push X.Λ (Cl.map (K := D.K.toSubgroup) (⊤ : D.Layer).le_K (subset_refl S)) (X.ΘL t ⊤ S))
      (X.Θ t false S * X.Θ t true S)
  Z3 : ∀ t (L B : D.Layer) (h : L ≤ B), L.Safe → ∀ S, IsLevel B.U S → D.R ⊆ S → UnramOutside B.U L.U S →
    (p : Iwasawa X.Λ (Cl B.U.toSubgroup S)) ∣
      push X.Λ (Cl.map (K := B.U.toSubgroup) (L := L.U.toSubgroup) h (subset_refl S)) (X.ΘL t L S) -
        X.ΘL t B S ^ L.U.toSubgroup.relIndex B.U
  Z4 : ∀ t b S, D.IsModulus S → ∀ (q : Marked p) (hq : q.IsOver D.K), q.w ∈ D.R →
    IsFreeFamily p ![cl D.K S q.τ, cl D.K S q.φ] →
    X.Θ t b S ∈ Ideal.span {of X.Λ (cl D.K S q.τ) - 1,
      Polynomial.aeval (of X.Λ (cl D.K S q.φ)) (D.eulerPoly b ⟨q.φ, hq.isFrob.1⟩ (X.Hplus q))} ∧
    X.Θ t b S ∈ Ideal.span {algebraMap X.Λ _ (X.δ q) * of X.Λ (cl D.K S q.τ) - 1,
      Polynomial.aeval (of X.Λ (cl D.K S q.φ)) (D.eulerPoly b ⟨q.φ, hq.isFrob.1⟩ (X.Hminus q))}
  Z5 : ∀ t S (hS : D.IsGoodModulus S) (hc : D.CStable S),
    Associated (X.Θ t false S) (push X.Λ (D.clFlip hS.stable hc) (X.Θ t false S))

end ArtinSoluble.R
