import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.ZetaContinuation
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000
open NumberField Filter Topology Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.PsiContinuation
open ArtinGalois.AutomorphicHeckeAnalysis ArtinGalois.AutomorphicHeckeAnalysis.MatchedResidues ArtinGalois.AutomorphicHeckeAnalysis.Pl
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AsaiFamilyMasses

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
variable (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants)

def OpenPolyStrip (m : ℕ) (a0 a1 : ℝ) : Set (Fin m → ℂ) := Set.pi Set.univ fun _ => {z : ℂ | a0 < z.re ∧ z.re < a1}

lemma isOpen_OpenPolyStrip (m : ℕ) (a0 a1 : ℝ) : IsOpen (OpenPolyStrip m a0 a1) := by
  apply isOpen_set_pi Set.finite_univ
  intro a _
  exact (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)

lemma differentiable_append {m m' : ℕ} (s : Fin m' → ℂ) :
    Differentiable ℂ (fun u : Fin m → ℂ => Fin.append (-s) u) := by
  rw [differentiable_pi]
  intro j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp only [Fin.append_left]; exact differentiable_const _
  · simp only [Fin.append_right]; exact differentiable_apply j

lemma dOn_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {s : Set E} {ι : Type*} (u : Finset ι)
    (f : ι → E → ℂ) (h : ∀ i ∈ u, DifferentiableOn ℂ (f i) s) : DifferentiableOn ℂ (fun x => ∏ i ∈ u, f i x) s := by
  classical
  induction u using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact differentiableOn_const 1
  | insert a u ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem differentiableOn_continuedIntegrand (R : ℕ) (i : Fam Tw) {m m' : ℕ} (π : Fin m → Form k) (x : Fin m → ℂ) (π' : Fin m' → Form k)
    (s : Fin m' → ℂ) (a0 a1 σ : ℝ)
    (hAs : ∀ a, DifferentiableOn ℂ (AsC (W0 T Tw n gc) 1 (π a)) {z | a0 < z.re})
    (hD1 : ∀ a b, Differentiable ℂ (DEz (W0 T Tw n gc) (π a) (conjugateDualForm (π b))))
    (hD2 : ∀ a b, Differentiable ℂ (DEz (W0 T Tw n gc) (π a) (π' b)))
    (hE : ∀ a, Differentiable ℂ (eps Tw i (π a)))
    (hE0 : ∀ a (z : ℂ), a0 < z.re → z.re < a1 → eps Tw i (π a) z ≠ 0)
    (hP : ∀ a b, DifferentiableOn ℂ
      (fun z => exp (-pr (sh ((W0 T Tw n gc).dat (π a)) z) ((W0 T Tw n gc).dat (π' b)))) {z | 0 < z.re})
    (hPs : ∀ b, 0 < a0 + (s b).re)
    (hM : DifferentiableOn ℂ (ContinuedDifferenceMean T Tw n gc R i 1 π' (Fin.append (fun a => conjugateDualForm (π' a)) π))
      {z | ∃ σ ≥ (0 : ℝ), Reg (th R) σ z})
    (hσ : 0 ≤ σ) (hs : ∀ j, |(s j).re - σ| < th R / 8) (hs2 : ∀ j, -σ - th R / 8 < -(s j).re)
    (ha0 : -σ - th R / 8 ≤ a0) :
    DifferentiableOn ℂ (PsiE T Tw n gc R i π x π' s) (OpenPolyStrip m a0 a1) := by
  have hU : ∀ u ∈ OpenPolyStrip m a0 a1, ∀ a, a0 < (u a).re ∧ (u a).re < a1 := fun u hu a => hu a (Set.mem_univ a)
  unfold PsiE
  dsimp only
  refine DifferentiableOn.mul (DifferentiableOn.mul (DifferentiableOn.mul (DifferentiableOn.mul
    (DifferentiableOn.mul (DifferentiableOn.mul ?_ ?_) ?_) ?_) ?_) ?_) ?_
  · have hf : Differentiable ℂ (fun u : Fin m → ℂ => ∑ a, (u a ^ 2 + x a * u a)) := by fun_prop
    exact hf.cexp.differentiableOn
  · apply dOn_prod; intro a _
    exact ((hAs a).comp (differentiable_apply a).differentiableOn (fun u hu => (hU u hu a).1)).const_mul 2
  · apply dOn_prod; intro a _; apply dOn_prod; intro b _
    by_cases hab : a < b
    · simp only [hab, if_true]
      refine DifferentiableOn.mul ?_ ?_
      · by_cases h2 : π a = conjugateDualForm (π b)
        · simp only [h2, if_true]; exact differentiableOn_const _
        · simp only [h2, if_false]
          exact ((differentiable_apply a).add (differentiable_apply b)).differentiableOn
      · exact ((hD1 a b).comp ((differentiable_apply a).add (differentiable_apply b))).differentiableOn
    · simp only [hab, if_false]; exact differentiableOn_const _
  · apply dOn_prod; intro a _; apply dOn_prod; intro b _
    by_cases hab : a ≠ b ∧ π a = π b
    · simp only [if_pos hab]
      have hf : Differentiable ℂ (fun u : Fin m → ℂ => u a - u b) := by fun_prop
      exact hf.differentiableOn
    · simp only [hab, if_false]; exact differentiableOn_const _
  · refine DifferentiableOn.inv ?_ ?_
    · apply dOn_prod; intro a _
      exact ((hE a).comp (differentiable_apply a)).differentiableOn
    · intro u hu
      rw [Finset.prod_ne_zero_iff]
      intro a _
      exact hE0 a (u a) (hU u hu a).1 (hU u hu a).2
  · apply dOn_prod; intro a _; apply dOn_prod; intro b _
    refine DifferentiableOn.mul ?_ ?_
    · exact ((hD2 a b).comp ((differentiable_apply a).sub_const (s b))).differentiableOn
    · refine (hP a b).comp ((differentiable_apply a).add_const (s b)).differentiableOn ?_
      intro u hu
      show 0 < (u a + s b).re
      rw [add_re]
      linarith [(hU u hu a).1, hPs b]
  · refine hM.comp ((differentiable_const s).prodMk (differentiable_append s)).differentiableOn ?_
    intro u hu
    refine ⟨σ, hσ, ?_, ?_⟩
    · intro j; exact hs j
    · intro j
      show -σ - th R / 8 < (Fin.append (-s) u j).re
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simp only [Fin.append_left, Pi.neg_apply, neg_re]
        have := hs2 j
        simpa using this
      · simp only [Fin.append_right]
        linarith [(hU u hu j).1]

theorem continuedIntegrand_eq_mul_poleProduct (R : ℕ) (i : Fam Tw) {m m' : ℕ} (π : Fin m → Form k) (x : Fin m → ℂ) (π' : Fin m' → Form k)
    (s : Fin m' → ℂ) (u : Fin m → ℂ)
    (hA : (∏ a, 2 * AsC (W0 T Tw n gc) 1 (π a) (u a)) *
      (∏ a, ∏ b, if a < b then (if π a = conjugateDualForm (π b) then 1 else u a + u b) *
        DEz (W0 T Tw n gc) (π a) (conjugateDualForm (π b)) (u a + u b) else 1) =
      (∏ a, ∏ b, if a ≤ b then u a + u b else 1) * Apm 1 (bd T Tw n gc π u))
    (hB : (∏ a, ∏ b, DEz (W0 T Tw n gc) (π a) (π' b) (u a - s b) *
      exp (-pr (sh ((W0 T Tw n gc).dat (π a)) (u a + s b)) ((W0 T Tw n gc).dat (π' b)))) =
      D (bd T Tw n gc π u) (ShiftedDualDifferenceSum T Tw n gc π' s) * MatchedPoleProduct π π' s u) :
    PsiE T Tw n gc R i π x π' s u = TestMeanIntegrand T Tw n gc R i π x π' s u * MatchedPoleProduct π π' s u := by
  simp only [PsiE, TestMeanIntegrand, wt, g0]
  rw [hB]
  have e : ∀ (e1 A2 A3 A4 Ei Z MG : ℂ), e1 * A2 * A3 * A4 * Ei * Z * MG = e1 * (A2 * A3) * A4 * Ei * Z * MG :=
    fun _ _ _ _ _ _ _ => by ring
  rw [e, hA]
  ring

lemma X_pos (i : Fam Tw) : 0 < (W0 T Tw n gc).X i := by
  show 0 < (W0 T Tw n gc).T i ^ (W0 T Tw n gc).N
  apply pow_pos
  show 0 < Tw.T i.1
  unfold Tower.T
  apply Finset.prod_pos
  intro w _
  apply pow_pos
  unfold RamanujanSelberg.q
  exact_mod_cast Nat.pos_of_ne_zero (fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h))

end ArtinGaloisProofs.PsiContinuation
