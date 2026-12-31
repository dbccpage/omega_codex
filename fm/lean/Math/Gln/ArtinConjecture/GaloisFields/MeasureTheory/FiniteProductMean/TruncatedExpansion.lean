import Gln.ArtinConjecture.GaloisFields.MeasureTheory.FiniteProductMean.CoefficientVanishing
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Complex Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.FinitePlacesProduct
open ArtinGalois.AutomorphicHeckeAnalysis.Lc ArtinGalois.AutomorphicHeckeAnalysis.Lf ArtinGalois.AsaiFamilyMasses ArtinGalois.PW ArtinGalois.AW ArtinGalois.AW.Places DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.L6 ArtinGaloisProofs.LocalTraceVariables

theorem nrm_sq {B : Base} (W : TowerWithFamilies B) (f : W.K → ℂ) : W.integralLpNorm 2 f ^ 2 = ∫ g, ‖f g‖ ^ 2 ∂W.μK := by
  unfold TowerWithFamilies.integralLpNorm
  simp only [Real.rpow_two]
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun g => by positivity)]

theorem bessel_w {B : Base} (W : TowerWithFamilies B) (hp : ∀ v, IsProbabilityMeasure (W.hμ v)) (i : W.Fam) (l : ℝ)
    (hfb : ∀ f ∈ W.LenK i l, ∃ C : ℝ, ∀ g, ‖f g‖ ≤ C) (P : Finset B.V)
    (φ : (v : B.V) → ℕ → grp W.n (B.split v) → ℂ) (hφc : ∀ v j, Continuous (φ v j))
    (hφb : ∀ v j, ∃ C : ℝ, ∀ g, ‖φ v j g‖ ≤ C)
    (hon : ∀ v j k, ∫ g, φ v j g * conj (φ v k g) ∂W.hμ v = if j = k then 1 else 0)
    (T : Finset (P → ℕ)) (f : W.K → ℂ) (hf : f ∈ W.LenK i l) :
    ∑ t ∈ T, ‖∫ g, f g * ∏ v : P, φ v (t v) (g v) ∂W.μK‖ ^ 2 ≤ W.integralLpNorm 2 f ^ 2 := by
  have : IsProbabilityMeasure W.μK := by
    have := hp
    unfold TowerWithFamilies.μK
    infer_instance
  have hm : ∀ t : P → ℕ, Measurable fun g : W.K => conj (∏ v : P, φ v (t v) (g v)) := fun t =>
    Complex.continuous_conj.measurable.comp (prod_meas W P (fun v => φ v (t v)) (fun v => hφc v _))
  have hbd : ∀ t : P → ℕ, ∃ C : ℝ, ∀ g : W.K, ‖conj (∏ v : P, φ v (t v) (g v))‖ ≤ C := by
    intro t
    obtain ⟨C, hC⟩ := prod_bdd W P (fun v => φ v (t v)) (fun v => hφb v _)
    exact ⟨C, fun g => by rw [Complex.norm_conj]; exact hC g⟩
  have hmem : ∀ t : P → ℕ, MemLp (fun g : W.K => conj (∏ v : P, φ v (t v) (g v))) 2 W.μK := fun t =>
    bdd_memLp _ _ (hm t) _ (hbd t).choose_spec
  obtain ⟨Cf, hCf⟩ := hfb f hf
  have hfm : MemLp f 2 W.μK := bdd_memLp _ _ (measurable_lengthFiltration W i l f hf) Cf hCf
  have h := bessel W.μK T (fun t g => conj (∏ v : P, φ v (t v) (g v))) hmem
    (fun t s => by simp only [Complex.conj_conj]; convert phi_on W hp P φ hφc hon t s) f hfm
  simp only [Complex.conj_conj] at h
  rw [nrm_sq]
  refine le_trans (le_of_eq ?_) h
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 2
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  exact mul_comm _ _

theorem wdeg_nuOf_le_floor {B : Base} (hq : ∀ v, 2 ≤ B.q v) (P : Finset B.V) (μ : B.P →₀ ℕ)
    (hsupp : ∀ p ∈ μ.support, pl p ∈ P) (v : B.V) (hv : v ∈ P) (l : ℝ) (hlen : (len μ : ℝ) ≤ l) :
    localWeightedDegree (nuOf v μ) ≤ ⌊l⌋₊ := by
  have h1 : B.q v ^ localWeightedDegree (nuOf v μ) ≤ len μ := by
    rw [len_eq P μ hsupp]
    exact Finset.single_le_prod' (f := fun w => B.q w ^ localWeightedDegree (nuOf w μ))
      (fun w _ => Nat.one_le_pow _ _ (by have := hq w; omega)) hv
  have h2 : localWeightedDegree (nuOf v μ) < 2 ^ localWeightedDegree (nuOf v μ) := Nat.lt_two_pow_self
  have h3 : 2 ^ localWeightedDegree (nuOf v μ) ≤ B.q v ^ localWeightedDegree (nuOf v μ) := Nat.pow_le_pow_left (hq v) _
  refine Nat.le_floor ?_
  have : (localWeightedDegree (nuOf v μ) : ℝ) ≤ (len μ : ℝ) := by exact_mod_cast (h2.trans_le (h3.trans h1)).le
  linarith

theorem agree_w {B : Base} (W : TowerWithFamilies B) (hp : ∀ v, IsProbabilityMeasure (W.hμ v)) (hq : ∀ v, 2 ≤ B.q v)
    (i : W.Fam) (l : ℝ) (hfb : ∀ f ∈ W.LenK i l, ∃ C : ℝ, ∀ g, ‖f g‖ ≤ C) (P : Finset B.V)
    (hP : ∀ v, (B.q v : ℝ) ≤ l → v ∉ W.S → v ∈ P)
    (φ : (v : B.V) → ℕ → grp W.n (B.split v) → ℂ) (dg : B.V → ℕ → ℕ) (hφc : ∀ v j, Continuous (φ v j))
    (hφb : ∀ v j, ∃ C : ℝ, ∀ g, ‖φ v j g‖ ≤ C)
    (horth : ∀ v e, ∀ h ∈ LocPoly W.n (B.split v) (W.ζ i v : ℂ) e, ∀ j, e < dg v j → ∫ g, h g * φ v j g ∂W.hμ v = 0)
    (cc : (v : P) → PlaceSide (B.split v) → ℕ+ → ℂ)
    (hcc : ∀ v : P, Summable fun sk : PlaceSide (B.split v) × ℕ+ => ‖cc v sk.1 sk.2‖) (C : (v : P) → ℕ → ℂ)
    (hloc : ∀ (v : P) e, ∀ h ∈ LocPoly W.n (B.split v) (W.ζ i v : ℂ) e,
      ∫ g, h g * LocalFactorOnLocalGroup W.n (B.split v) (W.ζ i v : ℂ) (cc v) g ∂W.hμ v = ∑' j, C v j * ∫ g, h g * φ v j g ∂W.hμ v)
    (J : (v : P) → Finset ℕ) (hJ : ∀ (v : P) j, j ∉ J v → ⌊l⌋₊ < dg v j) :
    ∀ f ∈ W.LenK i l, ∫ g, f g * ∏ v : P, LocalFactorOnLocalGroup W.n (B.split v) (W.ζ i v : ℂ) (cc v) (g v) ∂W.μK =
      ∑ t ∈ Fintype.piFinset J, (∏ v : P, C v (t v)) * ∫ g, f g * ∏ v : P, φ v (t v) (g v) ∂W.μK := by
  have hb : ∀ v : B.V, BorelSpace (grp W.n (B.split v)) := fun v => ⟨rfl⟩
  have hpc : ∀ v : P, Continuous (LocalFactorOnLocalGroup W.n (B.split v) (W.ζ i v : ℂ) (cc v)) := fun v =>
    continuous_localFactorOnLocalGroup _ _ _ (Circle.norm_coe _) _ (hcc v)
  have hΨm := prod_meas W P (fun v : P => LocalFactorOnLocalGroup W.n (B.split v) (W.ζ i v : ℂ) (cc v)) hpc
  have hΨb := prod_bdd W P (fun v : P => LocalFactorOnLocalGroup W.n (B.split v) (W.ζ i v : ℂ) (cc v))
    (fun v => ⟨_, norm_localFactorOnLocalGroup_le _ _ _ (Circle.norm_coe _) _ (hcc v)⟩)
  have hΦm : ∀ t : P → ℕ, Measurable fun g : W.K => ∏ v : P, φ v (t v) (g v) := fun t =>
    prod_meas W P (fun v => φ v (t v)) (fun v => hφc v _)
  have hΦb : ∀ t : P → ℕ, ∃ C : ℝ, ∀ g : W.K, ‖∏ v : P, φ v (t v) (g v)‖ ≤ C := fun t =>
    prod_bdd W P (fun v => φ v (t v)) (fun v => hφb v _)
  intro f hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨μ, hS, hlen, rfl⟩ := hx
    have hsupp := supp_in W hq l P hP μ hS hlen
    rw [mono_int W hp i P μ hsupp _ (fun v => (hpc v).measurable)]
    have hv : ∀ v : P, ∫ y, localMonomial W.n (B.split v) (W.ζ i v) (nuOf v μ) y *
        LocalFactorOnLocalGroup W.n (B.split v) (W.ζ i v : ℂ) (cc v) y ∂W.hμ v =
        ∑ j ∈ J v, C v j * ∫ y, localMonomial W.n (B.split v) (W.ζ i v) (nuOf v μ) y * φ v j y ∂W.hμ v := by
      intro v
      rw [hloc v _ _ (lmono_mem _ _ _ _)]
      refine tsum_eq_sum fun j hj => ?_
      rw [horth v _ _ (lmono_mem _ _ _ _) j (lt_of_le_of_lt (wdeg_nuOf_le_floor hq P μ hsupp v v.2 l hlen) (hJ v j hj)),
        mul_zero]
    rw [Finset.prod_congr rfl fun v _ => hv v, Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [mono_int W hp i P μ hsupp _ (fun v => (hφc v _).measurable), ← Finset.prod_mul_distrib]
  | zero => simp
  | add x y hx hy ihx ihy =>
    have e : ∀ Ψ : W.K → ℂ, (fun g => (x + y) g * Ψ g) = fun g => x g * Ψ g + y g * Ψ g := by
      intro Ψ; funext g; simp only [Pi.add_apply]; ring
    rw [e, integral_add (int_mul W hp i l hfb x hx _ hΨm hΨb) (int_mul W hp i l hfb y hy _ hΨm hΨb), ihx, ihy,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [e, integral_add (int_mul W hp i l hfb x hx _ (hΦm t) (hΦb t)) (int_mul W hp i l hfb y hy _ (hΦm t) (hΦb t)),
      mul_add]
  | smul a x hx ih =>
    have e : ∀ Ψ : W.K → ℂ, (fun g => (a • x) g * Ψ g) = fun g => a * (x g * Ψ g) := by
      intro Ψ; funext g; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [e, integral_const_mul, ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [e, integral_const_mul]
    ring
end ArtinGaloisProofs.FinitePlacesProduct
