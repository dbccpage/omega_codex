import Gln.ArtinConjecture.GaloisFields.LFunctions.ExceptionalZero.EntireContinuation
import Gln.ArtinConjecture.GaloisFields.LFunctions.ExceptionalZero.GramPositivity
import Gln.ArtinConjecture.GaloisFields.LFunctions.ExceptionalZero.EntireConjugateSymmetry
import Gln.ArtinConjecture.GaloisFields.LFunctions.ExceptionalZero.ShiftedPairs
set_option autoImplicit false
open NumberField Complex Filter Topology Metric
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a4e
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places

variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
  {hS : Setting k k' L K}

theorem primePowerNorm_pos_of_twist (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (p : (base T).P) : 0 < nm p := by
  unfold nm
  apply pow_pos
  show 0 < Ideal.absNorm _
  exact Nat.pos_of_ne_zero (fun h => (p.1.1.1.ne_bot) (Ideal.absNorm_eq_zero_iff.1 h))

theorem cond_nonneg (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (π : (base T).Form) : 0 ≤ (base T).cond π := by
  show 0 ≤ ArtinGalois.AutomorphicAnalyticInputs.cond π.out.1
  unfold ArtinGalois.AutomorphicAnalyticInputs.cond
  apply mul_nonneg
  · exact finprod_nonneg fun v => by unfold RamanujanSelberg.q; positivity
  · exact Finset.prod_nonneg fun τ _ => Multiset.prod_nonneg fun z hz => by
      obtain ⟨w, _, rfl⟩ := Multiset.mem_map.1 hz
      positivity

theorem rank_pos (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (π : (base T).Form) : 1 ≤ (base T).rank π := π.out.1.pos

def pairEntireFunction {B : Base} (W : TowerWithFamilies B) (π π' : B.Form) : ℂ → ℂ :=
  if h : ∃ g, ArtinGalois.AsaiFamilyMasses.IsEntireRankinSelbergExtension W π π' g then h.choose else 0

theorem isEntireRankinSelbergExtension_gfun {B : Base} (W : TowerWithFamilies B) (π π' : B.Form) (h : ∃ g, ArtinGalois.AsaiFamilyMasses.IsEntireRankinSelbergExtension W π π' g) :
    ArtinGalois.AsaiFamilyMasses.IsEntireRankinSelbergExtension W π π' (pairEntireFunction W π π') := by
  unfold pairEntireFunction; rw [dif_pos h]; exact h.choose_spec

theorem isEntireRankinSelbergExtension_ne {B : Base} (W : TowerWithFamilies B) (π π' : B.Form) (g : ℂ → ℂ) (hg : ArtinGalois.AsaiFamilyMasses.IsEntireRankinSelbergExtension W π π' g)
    (z : ℂ) (hz : 0 < z.re) : g z ≠ 0 := by
  rw [hg.2 z hz]
  refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
  split_ifs
  · intro h; rw [h] at hz; simp at hz
  · exact one_ne_zero

theorem summable_norm_sh_twist_sq {B : Places} (d : B.P → ℂ) (hq : ∀ p : B.P, 0 < nm p) (s : ℝ)
    (hd : ∀ y > (0 : ℝ), Summable fun p => ‖sh d y p‖ ^ 2) :
    ∀ y > (0 : ℝ), Summable fun p => ‖sh (sh d (s * I)) y p‖ ^ 2 := by
  intro y hy
  refine (hd y hy).congr fun p => ?_
  rw [sh_sh d hq]
  unfold sh
  rw [norm_mul, norm_mul, norm_primePowerNorm_cpow_neg p (hq p), norm_primePowerNorm_cpow_neg p (hq p)]
  simp

theorem shiftedGramFunction_eq_of_re_pos {B : Base} (W : TowerWithFamilies B) (hq : ∀ p : B.P, 0 < nm p) (p : Fin 3 → B.Form) (t : Fin 3 → ℝ)
    (hde : ∀ i j, ArtinGalois.AsaiFamilyMasses.IsEntireRankinSelbergExtension W (p i) (p j) (pairEntireFunction W (p i) (p j))) (i j : Fin 3) (w : ℂ) (hw : 0 < w.re) :
    ShiftedGramFunction (pairEntireFunction W) p t i j w = D (sh (sh (W.dat (p i)) ((t i : ℂ) * I)) w) (st (sh (W.dat (p j)) ((t j : ℂ) * I))) := by
  rw [D_twist _ _ hq]
  unfold ShiftedGramFunction hh
  have hu : 0 < (w + ((t i - t j : ℝ) : ℂ) * I).re := by simpa using hw
  rw [(hde i j).2 _ hu]
  push_cast
  by_cases h : p i = p j
  · try simp only [h, if_true]
    have hne : w + ((t i : ℂ) - t j) * I ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp at this; linarith
    field_simp
  · try simp only [h, if_false]
    simp

theorem shiftedGramFunction_neg_logDeriv_posSemidef {B : Base} (W : TowerWithFamilies B) (hq : ∀ p : B.P, 0 < nm p) (p : Fin 3 → B.Form) (t : Fin 3 → ℝ)
    (hde : ∀ i j, ArtinGalois.AsaiFamilyMasses.IsEntireRankinSelbergExtension W (p i) (p j) (pairEntireFunction W (p i) (p j)))
    (hsum : ∀ i, ∀ y > (0 : ℝ), Summable fun q => ‖sh (W.dat (p i)) y q‖ ^ 2) (x : ℝ) (hx : 0 < x)
    (c : Fin 3 → ℝ) : 0 ≤ ∑ i, ∑ j, c i * c j * (-(logDeriv (ShiftedGramFunction (pairEntireFunction W) p t i j) x)).re := by
  have h := gram_pos (fun i => sh (W.dat (p i)) ((t i : ℂ) * I)) hq
    (fun i => summable_norm_sh_twist_sq _ hq (t i) (hsum i)) x hx c
  have heq : ∀ i j, logDeriv (ShiftedGramFunction (pairEntireFunction W) p t i j) x =
      logDeriv (fun w => D (sh (sh (W.dat (p i)) ((t i : ℂ) * I)) w) (st (sh (W.dat (p j)) ((t j : ℂ) * I)))) x := by
    intro i j
    have : {w : ℂ | 0 < w.re} ∈ 𝓝 (x : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simpa using hx)
    have hev : ShiftedGramFunction (pairEntireFunction W) p t i j =ᶠ[𝓝 (x : ℂ)]
        fun w => D (sh (sh (W.dat (p i)) ((t i : ℂ) * I)) w) (st (sh (W.dat (p j)) ((t j : ℂ) * I))) := by
      filter_upwards [this] with w hw
      exact shiftedGramFunction_eq_of_re_pos W hq p t hde i j w hw
    exact (logDeriv_congr_nhds hev).eq_of_nhds
  simp only [heq]
  exact h
end ArtinGaloisProofs.a4e
