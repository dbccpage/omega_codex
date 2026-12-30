import Gln.ArtinConjecture.GaloisFields.MeasureTheory.FiniteProductMean.MonomialIntegral
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Complex Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.FinitePlacesProduct
open ArtinGalois.AutomorphicHeckeAnalysis.Lc ArtinGalois.AutomorphicHeckeAnalysis.Lf ArtinGalois.AsaiFamilyMasses ArtinGalois.PW ArtinGalois.AW ArtinGalois.AW.Places DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.L6 ArtinGaloisProofs.LocalTraceVariables

theorem prod_meas {B : Base} (W : TowerWithFamilies B) (P : Finset B.V) (u : (v : P) → grp W.n (B.split v) → ℂ)
    (hu : ∀ v, Continuous (u v)) : Measurable fun g : W.K => ∏ v : P, u v (g v) := by
  have hb : ∀ v : B.V, BorelSpace (grp W.n (B.split v)) := fun v => ⟨rfl⟩
  exact Finset.measurable_prod _ fun v _ => (hu v).measurable.comp (measurable_pi_apply _)

theorem prod_bdd {B : Base} (W : TowerWithFamilies B) (P : Finset B.V) (u : (v : P) → grp W.n (B.split v) → ℂ)
    (hu : ∀ v, ∃ C : ℝ, ∀ y, ‖u v y‖ ≤ C) : ∃ C : ℝ, ∀ g : W.K, ‖∏ v : P, u v (g v)‖ ≤ C := by
  choose C hC using hu
  refine ⟨∏ v : P, max (C v) 0, fun g => ?_⟩
  rw [norm_prod]
  exact Finset.prod_le_prod₀ (fun v _ => norm_nonneg _) fun v _ => (hC v _).trans (le_max_left _ _)

theorem int_mul {B : Base} (W : TowerWithFamilies B) (hp : ∀ v, IsProbabilityMeasure (W.hμ v)) (i : W.Fam) (l : ℝ)
    (hfb : ∀ f ∈ W.LenK i l, ∃ C : ℝ, ∀ g, ‖f g‖ ≤ C) (f : W.K → ℂ) (hf : f ∈ W.LenK i l) (Ψ : W.K → ℂ)
    (hΨ : Measurable Ψ) (hΨb : ∃ C : ℝ, ∀ g, ‖Ψ g‖ ≤ C) : Integrable (fun g => f g * Ψ g) W.μK := by
  have : IsProbabilityMeasure W.μK := by
    have := hp
    unfold TowerWithFamilies.μK
    infer_instance
  obtain ⟨C1, h1⟩ := hfb f hf
  obtain ⟨C2, h2⟩ := hΨb
  refine bdd_int _ _ ((measurable_lengthFiltration W i l f hf).mul hΨ) (max C1 0 * max C2 0) fun g => ?_
  rw [norm_mul]
  exact mul_le_mul ((h1 g).trans (le_max_left _ _)) ((h2 g).trans (le_max_left _ _)) (norm_nonneg _)
    (le_max_right _ _)

theorem phi_on {B : Base} (W : TowerWithFamilies B) (hp : ∀ v, IsProbabilityMeasure (W.hμ v)) (P : Finset B.V)
    (φ : (v : B.V) → ℕ → grp W.n (B.split v) → ℂ) (hφc : ∀ v j, Continuous (φ v j))
    (hon : ∀ v j k, ∫ g, φ v j g * conj (φ v k g) ∂W.hμ v = if j = k then 1 else 0) (t s : P → ℕ) :
    ∫ g, (∏ v : P, φ v (t v) (g v)) * conj (∏ v : P, φ v (s v) (g v)) ∂W.μK = if t = s then 1 else 0 := by
  have := hp
  have hb : ∀ v : B.V, BorelSpace (grp W.n (B.split v)) := fun v => ⟨rfl⟩
  have e : ∀ g : W.K, (∏ v : P, φ v (t v) (g v)) * conj (∏ v : P, φ v (s v) (g v)) =
      ∏ v : P, (fun y => φ v (t v) y * conj (φ v (s v) y)) (g v) := by
    intro g
    rw [map_prod, ← Finset.prod_mul_distrib]
  simp only [e]
  refine (int_prod' W.hμ P (fun v y => φ v (t v) y * conj (φ v (s v) y))
    (fun v => ((hφc v _).mul (Complex.continuous_conj.comp (hφc v _))).measurable)).trans ?_
  simp only [hon]
  by_cases h : t = s
  · subst h; simp
  · obtain ⟨v, hv⟩ := Function.ne_iff.1 h
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv])

theorem supp_in {B : Base} (W : TowerWithFamilies B) (hq : ∀ v, 2 ≤ B.q v) (l : ℝ) (P : Finset B.V)
    (hP : ∀ v, (B.q v : ℝ) ≤ l → v ∉ W.S → v ∈ P) (μ : B.P →₀ ℕ) (hS : ∀ p ∈ μ.support, pl p ∉ W.S)
    (hlen : (len μ : ℝ) ≤ l) : ∀ p ∈ μ.support, pl p ∈ P := by
  intro p hp
  refine hP _ ?_ (hS p hp)
  have h1 := residueCard_place_le_norm p
  have h2 := norm_le_length_of_two_le hq μ p hp
  have : ((B.q (pl p) : ℕ) : ℝ) ≤ (len μ : ℝ) := by exact_mod_cast h1.trans h2
  linarith

theorem coef_zero {B : Base} (W : TowerWithFamilies B) (hp : ∀ v, IsProbabilityMeasure (W.hμ v)) (hq : ∀ v, 2 ≤ B.q v)
    (i : W.Fam) (l : ℝ) (hfb : ∀ f ∈ W.LenK i l, ∃ C : ℝ, ∀ g, ‖f g‖ ≤ C) (P : Finset B.V)
    (hP : ∀ v, (B.q v : ℝ) ≤ l → v ∉ W.S → v ∈ P)
    (φ : (v : B.V) → ℕ → grp W.n (B.split v) → ℂ) (dg : B.V → ℕ → ℕ) (hφc : ∀ v j, Continuous (φ v j))
    (hφb : ∀ v j, ∃ C : ℝ, ∀ g, ‖φ v j g‖ ≤ C)
    (horth : ∀ v e, ∀ h ∈ LocPoly W.n (B.split v) (W.ζ i v : ℂ) e, ∀ j, e < dg v j → ∫ g, h g * φ v j g ∂W.hμ v = 0)
    (t : P → ℕ) (ht : l < ∏ v : P, ((B.q v : ℝ) ^ dg v (t v))) :
    ∀ f ∈ W.LenK i l, ∫ g, f g * ∏ v : P, φ v (t v) (g v) ∂W.μK = 0 := by
  have hΦm := prod_meas W P (fun v => φ v (t v)) (fun v => hφc v _)
  have hΦb := prod_bdd W P (fun v => φ v (t v)) (fun v => hφb v _)
  intro f hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨μ, hS, hlen, rfl⟩ := hx
    have hsupp := supp_in W hq l P hP μ hS hlen
    have hb : ∀ v : B.V, BorelSpace (grp W.n (B.split v)) := fun v => ⟨rfl⟩
    rw [mono_int W hp i P μ hsupp _ (fun v => (hφc v _).measurable)]
    by_contra hne
    have hall : ∀ v : P, dg v (t v) ≤ localWeightedDegree (nuOf v μ) := by
      intro v
      by_contra h
      push Not at h
      exact hne (Finset.prod_eq_zero (Finset.mem_univ v) (horth v _ _ (lmono_mem _ _ _ _) _ h))
    have hle : ∏ v : P, ((B.q v : ℝ) ^ dg v (t v)) ≤ l := by
      calc ∏ v : P, ((B.q v : ℝ) ^ dg v (t v)) ≤ ∏ v : P, ((B.q v : ℝ) ^ localWeightedDegree (nuOf v μ)) := by
            refine Finset.prod_le_prod₀ (fun v _ => by positivity) fun v _ => ?_
            exact pow_le_pow_right₀ (by have := hq v; exact_mod_cast (by omega : 1 ≤ B.q v)) (hall v)
        _ = (len μ : ℝ) := by
            rw [len_eq P μ hsupp]
            push_cast
            exact Finset.prod_coe_sort P (fun v => (B.q v : ℝ) ^ localWeightedDegree (nuOf v μ))
        _ ≤ l := hlen
    linarith
  | zero => simp
  | add x y hx hy ihx ihy =>
    have e : (fun g => (x + y) g * ∏ v : P, φ v (t v) (g v)) =
        fun g => x g * ∏ v : P, φ v (t v) (g v) + y g * ∏ v : P, φ v (t v) (g v) := by
      funext g; simp only [Pi.add_apply]; ring
    rw [e, integral_add (int_mul W hp i l hfb x hx _ hΦm hΦb) (int_mul W hp i l hfb y hy _ hΦm hΦb), ihx, ihy,
      add_zero]
  | smul a x hx ih =>
    have e : (fun g => (a • x) g * ∏ v : P, φ v (t v) (g v)) = fun g => a * (x g * ∏ v : P, φ v (t v) (g v)) := by
      funext g; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [e, integral_const_mul, ih, mul_zero]
end ArtinGaloisProofs.FinitePlacesProduct
