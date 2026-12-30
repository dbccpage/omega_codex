import Gln.ArtinConjecture.GaloisFields.LFunctions.SquareIntegralRepresentation.TermFamilies
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Flat
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.A9 ArtinGalois.HankelTransformContinuation

set_option linter.unusedSectionVars false

structure SeparatedTermData (P : Places) where
  Fs : Finset (I4 P)
  d : I4 P → ℂ
  s₁ : I4 P → Shape P
  s₂ : I4 P → Shape P
  l₁ : ℂ
  l₂ : ℂ
  sg : ℂ

def termKindData {B : Base} (SY : Finset (B.P →₀ ℕ)) (Y : ℝ) : Fin 4 → SeparatedTermData B.toPlaces
  | 0 => ⟨dF SY, fourfoldCutoffWeight Y, dS₁, dS₂, 1, 1, 1⟩
  | 1 => ⟨F1 B.toPlaces, d1, s0, s0, 1, 0, -1⟩
  | 2 => ⟨F1 B.toPlaces, d1, s0, s0, 0, 1, -1⟩
  | 3 => ⟨F1 B.toPlaces, d1, s0, s0, 0, 0, 1⟩

theorem norm_termKindData_fst_le_one {B : Base} (SY : Finset (B.P →₀ ℕ)) (Y : ℝ) (q : Fin 4) : ‖(termKindData SY Y q).l₁‖ ≤ 1 := by
  fin_cases q <;> simp [termKindData]
theorem norm_termKindData_snd_le_one {B : Base} (SY : Finset (B.P →₀ ℕ)) (Y : ℝ) (q : Fin 4) : ‖(termKindData SY Y q).l₂‖ ≤ 1 := by
  fin_cases q <;> simp [termKindData]

section world
variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (vdm : Bool) {h : ℕ} (ψ : Fin h → Option B.Form)
  (η : Fin h → ℝ → ℂ) (j : ℤ) (e₂ e₄ : ℝ)

def Ftf (f : W.Pt i → ℂ) (ν₁ ν₂ : B.P →₀ ℕ) (z : W.Pt i) : ℂ :=
  f z * (ee (β W c i e₂) z ν₁ * conj (ee (β W c i e₂) z ν₂))

def TermOnShiftedLines (y' : ℝ) (u u' : ℂ) (f : W.Pt i → ℂ) (Θ₀ : B.P → ℂ) (κ : SeparatedTermData B.toPlaces) (ν₁ ν₂ : B.P →₀ ℕ)
    (t : LineParameters h × LineParameters h) : ℂ :=
  ProductMonomialIntegrand (side W i vdm ψ η j e₄ y' u) (side W i vdm ψ η j e₄ y' u') κ.Fs κ.d κ.s₁ κ.s₂ ν₁ ν₂ t *
    D (b1 (side W i vdm ψ η j e₄ y' u) (side W i vdm ψ η j e₄ y' u') κ.l₁ κ.l₂ t) Θ₀ *
    W.mean i (Ftf W c i e₂ f ν₁ ν₂) (Θ₀ + b1 (side W i vdm ψ η j e₄ y' u) (side W i vdm ψ η j e₄ y' u') κ.l₁ κ.l₂ t)

theorem bb_eq_sum_phi_mul_beta (hn : ∀ p : B.P, 2 ≤ nm p) (P₀ : Finset B.P)
    (hP₀ : ∀ p, p ∈ P₀ ↔ W.X i ^ (1 / 2 : ℝ) < nm p ∧ (nm p : ℝ) ≤ W.X i ^ c.A) (y' : ℝ) (u : ℂ) (t : LineParameters h)
    (z : W.Pt i) :
    ArtinGalois.CoefficientwiseIntegralClaims.bb W c i y' e₂ u t z = ∑ p ∈ P₀, ArtinGalois.MonomialIntegralShift.φp W i y' u t p * β W c i e₂ p z := by
  unfold ArtinGalois.CoefficientwiseIntegralClaims.bb bias
  rw [tsum_eq_sum (s := P₀)]
  · refine Finset.sum_congr rfl fun p hp => ?_
    have h0 : (0 : ℝ) < nm p := by exact_mod_cast (by have := hn p; omega : 0 < nm p)
    simp only [sh, part, if_pos (And.intro h0 ((hP₀ p).1 hp).2)]
    rfl
  · intro p hp
    rw [hP₀, not_and_or] at hp
    rcases hp with hp | hp
    · have : β W c i e₂ p z = 0 := by unfold β; rw [if_neg hp]
      rw [this, mul_zero]
    · simp [sh, part, hp]

theorem pow_div_factorial_eq_sum_monomials (hn : ∀ p : B.P, 2 ≤ nm p) (P₀ : Finset B.P)
    (hP₀ : ∀ p, p ∈ P₀ ↔ W.X i ^ (1 / 2 : ℝ) < nm p ∧ (nm p : ℝ) ≤ W.X i ^ c.A) (y' : ℝ) (u : ℂ) (t : LineParameters h)
    (z : W.Pt i) (k : ℕ) :
    (-1) ^ k / (k.factorial : ℂ) * ArtinGalois.CoefficientwiseIntegralClaims.bb W c i y' e₂ u t z ^ k =
      ∑ ν ∈ P₀.finsuppAntidiag k, mono (ArtinGalois.MonomialIntegralShift.φp W i y' u t) ν * ee (β W c i e₂) z ν := by
  rw [bb_eq_sum_phi_mul_beta W c i e₂ hn P₀ hP₀]
  have e : (-1) ^ k / (k.factorial : ℂ) * (∑ p ∈ P₀, ArtinGalois.MonomialIntegralShift.φp W i y' u t p * β W c i e₂ p z) ^ k =
      (k.factorial : ℂ)⁻¹ * (∑ p ∈ P₀, -(ArtinGalois.MonomialIntegralShift.φp W i y' u t p * β W c i e₂ p z)) ^ k := by
    rw [Finset.sum_neg_distrib, neg_pow]; ring
  rw [e, sum_pow_div_factorial_eq_sum_mono]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [show (fun p => -(ArtinGalois.MonomialIntegralShift.φp W i y' u t p * β W c i e₂ p z)) =
    fun p => ArtinGalois.MonomialIntegralShift.φp W i y' u t p * -β W c i e₂ p z by funext p; ring, mono_mul]
  unfold ee; ring

end world
end ArtinGaloisProofs.A6Flat
