import Gln.AnabelianGeometry.TeichmullerForms.Hecke.HodgeNorm
import Gln.AnabelianGeometry.TeichmullerForms.Hecke.AbelCharts

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Hecke
open SiegelZilberPink Filter Topology Matrix Metric
open scoped Matrix.Norms.Elementwise ComplexConjugate

namespace Extremal
variable {g g' : ℕ}

structure DiscChart where
  domain : Set ℂ
  dim : ℕ
  weight : ℕ
  count : ℕ
  τ : ℂ → Pt dim
  z : Fin (count + 1) → ℂ × ℂ → Fin dim → ℂ
  isOpen : IsOpen domain
  isPreconnected : IsPreconnected domain
  subset : domain ⊆ ball 0 1
  weight_pos : 0 < weight
  mem : ∀ {s}, s ∈ domain → τ s ∈ siegel dim
  analyticAt_τ : ∀ {s}, s ∈ domain → AnalyticAt ℂ τ s
  analyticAt_z : ∀ {s u}, s ∈ domain → u ∈ ball (0 : ℂ) 2 → ∀ i, AnalyticAt ℂ (z i) (s, u)
  generates : ∀ s ∈ domain, ∀ i (c : Fin dim → ℂ),
    (∀ u ∈ ball (0 : ℂ) 2, c ⬝ᵥ deriv (fun u => z i (s, u)) u = 0) → c = 0

theorem mem_ball_two {u : ℂ} (h : u ∈ closedBall (0 : ℂ) 1) : u ∈ ball (0 : ℂ) 2 :=
  closedBall_subset_ball one_lt_two h

theorem hasDerivAt_dotProduct {f k : ℂ → Fin g → ℂ} {f' k' : Fin g → ℂ} {s : ℂ} (hf : HasDerivAt f f' s)
    (hk : HasDerivAt k k' s) : HasDerivAt (fun t => f t ⬝ᵥ k t) (f' ⬝ᵥ k s + f s ⬝ᵥ k') s := by
  simp only [dotProduct, ← Finset.sum_add_distrib]
  exact .fun_sum fun i _ => (hasDerivAt_pi.1 hf i).fun_mul (hasDerivAt_pi.1 hk i)

section integrals
variable (p q : SymplecticIndex g → ℂ) {z : ℂ × ℂ → Fin g → ℂ} {y : ℂ × ℂ}

variable (z) in
def abelianIntegral (y : ℂ × ℂ) : ℂ := ((p + y.1 • q) ∘ Sum.inl) ⬝ᵥ z y

variable (z) in
def defectAt (y : ℂ × ℂ) : ℂ :=
  rho y.1 * derivFst (abelianIntegral p q z) y - conj (abelianIntegral (star q) (star p) z y) +
    conj y.1 * abelianIntegral p q z y

variable (hz : AnalyticAt ℂ z y)
include hz

theorem analyticAt_abelianIntegral : AnalyticAt ℂ (abelianIntegral p q z) y :=
  Finset.analyticAt_fun_sum (f := fun i (y : ℂ × ℂ) => (p (.inl i) + y.1 * q (.inl i)) * z y i) .univ fun i _ =>
    (analyticAt_const.add (analyticAt_fst.mul analyticAt_const)).mul (analyticAt_pi_iff.1 hz i)

theorem hasDerivAt_slice : HasDerivAt (fun u => z (y.1, u)) (fderiv ℂ z y (0, 1)) y.2 :=
  hz.differentiableAt.hasFDerivAt.comp_hasDerivAt y.2 ((hasDerivAt_const y.2 y.1).prodMk (hasDerivAt_id y.2))

theorem derivSnd_abelianIntegral :
    derivSnd (abelianIntegral p q z) y = ((p + y.1 • q) ∘ Sum.inl) ⬝ᵥ fderiv ℂ z y (0, 1) :=
  (hasDerivAt_dotProduct (hasDerivAt_const y.2 ((p + y.1 • q) ∘ Sum.inl)) (hasDerivAt_slice hz)).deriv.trans
    (by rw [zero_dotProduct, zero_add])

theorem defectAt_eq : defectAt p q z y = ((p + y.1 • q) ∘ Sum.inl) ⬝ᵥ ((rho y.1 : ℂ) • fderiv ℂ z y (1, 0)) +
    conj (((star q + y.1 • star p) ∘ Sum.inl) ⬝ᵥ (star (z y) - z y)) := by
  have hℓ : HasDerivAt (fun t : ℂ => (p + t • q) ∘ Sum.inl) (q ∘ Sum.inl) y.1 :=
    hasDerivAt_pi.2 fun i => (hasDerivAt_mul_const (q (.inl i))).const_add (p (.inl i))
  have hw : HasDerivAt (fun t => z (t, y.2)) (fderiv ℂ z y (1, 0)) y.1 :=
    hz.differentiableAt.hasFDerivAt.comp_hasDerivAt y.1 ((hasDerivAt_id y.1).prodMk (hasDerivAt_const y.1 y.2))
  rw [defectAt, show derivFst (abelianIntegral p q z) y = _ from (hasDerivAt_dotProduct hℓ hw).deriv]
  simp only [abelianIntegral, dotProduct, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, ofReal_rho]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp
  ring

theorem derivSnd_and_defectAt_combination (p' q' : SymplecticIndex g → ℂ) (c c' : ℂ) :
    derivSnd (abelianIntegral (c • p + c' • p') (c • q + c' • q') z) y =
        c * derivSnd (abelianIntegral p q z) y + c' * derivSnd (abelianIntegral p' q' z) y ∧
      defectAt (c • p + c' • p') (c • q + c' • q') z y = c * defectAt p q z y + c' * defectAt p' q' z y := by
  simp only [derivSnd_abelianIntegral _ _ hz, defectAt_eq _ _ hz, dotProduct, map_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  constructor <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> simp <;> ring

theorem continuousAt_derivSnd_and_defectAt :
    ContinuousAt (fun w : ((SymplecticIndex g → ℂ) × (SymplecticIndex g → ℂ)) × ℂ × ℂ =>
      (derivSnd (abelianIntegral w.1.1 w.1.2 z) w.2, defectAt w.1.1 w.1.2 z w.2)) ((p, q), y) := by
  have hd (v) := (hz.fderiv.continuousAt.clm_apply (continuousAt_const (y := v))).snd' (x := (p, q))
  have hc : Continuous fun w : (((SymplecticIndex g → ℂ) × (SymplecticIndex g → ℂ)) × ℂ × ℂ) × (Fin g → ℂ) × (Fin g → ℂ) × (Fin g → ℂ) =>
      (((w.1.1.1 + w.1.2.1 • w.1.1.2) ∘ Sum.inl) ⬝ᵥ w.2.2.2,
        ((w.1.1.1 + w.1.2.1 • w.1.1.2) ∘ Sum.inl) ⬝ᵥ ((rho w.1.2.1 : ℂ) • w.2.2.1) +
          conj (((star w.1.1.2 + w.1.2.1 • star w.1.1.1) ∘ Sum.inl) ⬝ᵥ (star w.2.1 - w.2.1))) := by
    simp only [dotProduct, Function.comp_apply, Pi.add_apply, Pi.smul_apply, Pi.star_apply, Pi.sub_apply]
    fun_prop
  refine (hc.continuousAt.comp (continuousAt_id.prodMk
    (hz.continuousAt.snd'.prodMk ((hd (1, 0)).prodMk (hd (0, 1)))))).congr ?_
  filter_upwards [hz.eventually_analyticAt.prod_inr_nhds (p, q)] with w hw
  rw [derivSnd_abelianIntegral _ _ hw, defectAt_eq _ _ hw]
  rfl

end integrals

theorem hodgeNormSq_eq_norm {τ : Pt g} (hτ : τ ∈ siegel g) {ℓ : SymplecticIndex g → ℂ} (h : ℓ ᵥ* omR τ = 0) :
    hodgeNormSq ℓ = ‖(ℓ ∘ Sum.inl) ⬝ᵥ (τ - bar τ) *ᵥ star (ℓ ∘ Sum.inl)‖ := by
  rw [hodgeNormSq, symplecticForm_eq_sum (σ := fun i j => conj (τ i j)) h
    fun i => by simp [apply_inr_eq h, hτ.1.apply i], ← norm_neg]
  simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  simp [bar]
  ring

def pullback (α : Matrix (SymplecticIndex g) (SymplecticIndex g') ℚ) (ℓ : SymplecticIndex g → ℂ) : SymplecticIndex g' → ℂ := ℓ ᵥ* α.map (Rat.cast : ℚ → ℂ)

theorem pullback_add_smul (α : Matrix (SymplecticIndex g) (SymplecticIndex g') ℚ) (p q : SymplecticIndex g → ℂ) (s : ℂ) :
    pullback α p + s • pullback α q = pullback α (p + s • q) := by
  simp only [pullback, add_vecMul, smul_vecMul]

theorem star_pullback (α : Matrix (SymplecticIndex g) (SymplecticIndex g') ℚ) (ℓ : SymplecticIndex g → ℂ) : star (pullback α ℓ) = pullback α (star ℓ) := by
  ext; simp [pullback, vecMul, dotProduct]

theorem pullback_vecMul_periodRight {σ : Pt g} {τ : Pt g'} {α} (hα : IsRationalHom τ σ α) {ℓ : SymplecticIndex g → ℂ}
    (hℓ : ℓ ᵥ* omR σ = 0) : pullback α ℓ ᵥ* omR τ = 0 := by
  rw [pullback, ← comp_inl_vecMul_periodLeft hℓ, vecMul_vecMul, vecMul_vecMul, ← Matrix.mul_assoc, hα, vecMul_zero]

namespace DiscChart
variable (D D' : DiscChart)

def IsPair (p q : SymplecticIndex D.dim → ℂ) : Prop :=
  ∀ s ∈ D.domain, (p + s • q) ᵥ* omR (D.τ s) = 0 ∧ (star q + s • star p) ᵥ* omR (D.τ s) = 0

def Compatible : Prop := ∀ s ∈ D.domain, s ∈ D'.domain →
  IsCoveredBy D.weight (D.τ s) (fun i u => D.z i (s, u)) D'.weight (D'.τ s) fun i u => D'.z i (s, u)

variable {D D'} {p q : SymplecticIndex D.dim → ℂ} {s u : ℂ}

theorem isPair_of_frequently (hs : s ∈ D.domain)
    (h : ∃ᶠ t in 𝓝[≠] s, (p + t • q) ᵥ* omR (D.τ t) = 0 ∧ (star q + t • star p) ᵥ* omR (D.τ t) = 0) :
    D.IsPair p q := by
  have key (p q : SymplecticIndex D.dim → ℂ) : AnalyticOnNhd ℂ (fun t => (p + t • q) ᵥ* omR (D.τ t)) D.domain := fun t ht =>
    analyticAt_pi_iff.2 fun j => Finset.analyticAt_fun_sum (f := fun i t => (p i + t * q i) * omR (D.τ t) i j) .univ
      fun i _ => (analyticAt_const.add (analyticAt_id.mul analyticAt_const)).mul (by
        cases i with
        | inl i => exact analyticAt_matrix.1 (D.analyticAt_τ ht) i j
        | inr i => exact analyticAt_const (v := (1 : Pt D.dim) i j))
  exact fun t ht =>
    ⟨(key _ _).eqOn_zero_of_preconnected_of_frequently_eq_zero D.isPreconnected hs (h.mono fun _ h => h.1) ht,
      (key _ _).eqOn_zero_of_preconnected_of_frequently_eq_zero D.isPreconnected hs (h.mono fun _ h => h.2) ht⟩

namespace IsPair
variable (h : D.IsPair p q)
include h

theorem symm : D.IsPair (star q) (star p) := fun s hs => by simpa only [star_star] using (h s hs).symm

theorem combination {p' q' : SymplecticIndex D.dim → ℂ} (h' : D.IsPair p' q') (c c' : ℂ) :
    D.IsPair (c • p + c' • p') (c • q + c' • q') := fun s hs => by
  have e := h s hs
  have e' := h' s hs
  simp only [star_add, star_smul, add_vecMul, smul_vecMul] at e e' ⊢
  constructor
  · linear_combination (norm := module) c • e.1 + c' • e'.1
  · linear_combination (norm := module) star c • e.2 + star c' • e'.2

variable (hs : s ∈ D.domain)
include hs

open Polynomial in
theorem relations : symplecticForm p (star q) = 0 ∧ symplecticForm q (star p) = 0 ∧
    symplecticForm q (star q) = -symplecticForm p (star p) := by
  have := Polynomial.eq_zero_of_infinite_isRoot (C (symplecticForm p (star q)) +
    monomial 1 (symplecticForm q (star q) + symplecticForm p (star p)) + monomial 2 (symplecticForm q (star p)))
    ((infinite_of_mem_nhds s (D.isOpen.mem_nhds hs)).mono fun t ht => by
      have := symplecticForm_eq_zero (D.mem ht) (h t ht).1 (h t ht).2
      rw [symplecticForm_add_smul] at this
      simp only [Set.mem_ofPred_eq, IsRoot, eval_add, eval_C, eval_monomial]
      linear_combination this)
  exact ⟨by simpa [coeff_monomial] using congrArg (coeff · 0) this,
    by simpa [coeff_monomial] using congrArg (coeff · 2) this,
    eq_neg_of_add_eq_zero_left (by simpa [coeff_monomial] using congrArg (coeff · 1) this)⟩

theorem hodgeNormSq_eq : hodgeNormSq (p + s • q) = hodgeNormSq p * rho s := by
  obtain ⟨h1, h2, h3⟩ := h.relations hs
  rw [hodgeNormSq, hodgeNormSq, ← Complex.norm_of_nonneg (rho_pos (D.subset hs)).le, ← norm_mul, star_add,
    star_smul, symplecticForm_add_smul, h1, h2, h3, ofReal_rho, Complex.star_def]
  exact congrArg _ (by ring)

theorem hodgeNormSq_star_eq : hodgeNormSq (star q + s • star p) = hodgeNormSq p * rho s := by
  rw [h.symm.hodgeNormSq_eq hs, hodgeNormSq, hodgeNormSq, star_star, ← neg_eq_iff_eq_neg.2 (h.relations hs).2.2]
  simp only [symplecticForm_eq, neg_sub, mul_comm (q _)]

theorem eq_smul : p = (rho s : ℂ)⁻¹ • (((p + s • q) ∘ Sum.inl) ᵥ* omL (D.τ s) -
    s • star (((star q + s • star p) ∘ Sum.inl) ᵥ* omL (D.τ s))) := by
  rw [comp_inl_vecMul_periodLeft (h s hs).1, comp_inl_vecMul_periodLeft (h s hs).2,
    eq_inv_smul_iff₀ (mod_cast (rho_pos (D.subset hs)).ne'), ofReal_rho]
  simp only [star_add, star_smul, star_star, Complex.star_def]
  module

theorem comp_inl_ne_zero (hp : p ≠ 0) : (p + s • q) ∘ Sum.inl ≠ 0 := fun h0 => by
  have : p + s • q = 0 := by rw [← comp_inl_vecMul_periodLeft (h s hs).1, h0, zero_vecMul]
  rw [← hodgeNormSq_eq_zero (D.mem hs) (h s hs).1, h.hodgeNormSq_eq hs, ← h.hodgeNormSq_star_eq hs,
    hodgeNormSq_eq_zero (D.mem hs) (h s hs).2] at this
  exact hp ((h.eq_smul hs).trans (by rw [h0, this]; simp))

theorem isolated (hu : u ∈ ball (0 : ℂ) 2) (hp : p ≠ 0) (i) :
    ∀ᶠ v in 𝓝[≠] u, derivSnd (abelianIntegral p q (D.z i)) (s, v) ≠ 0 := by
  refine not_frequently.1 fun hf => h.comp_inl_ne_zero hs hp (D.generates s hs i _ fun v hv => ?_)
  rw [(hasDerivAt_slice (D.analyticAt_z hs hv i)).deriv, ← derivSnd_abelianIntegral p q (D.analyticAt_z hs hv i)]
  exact AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (fun v hv => (analyticAt_derivSnd (analyticAt_abelianIntegral p q (D.analyticAt_z hs hv i))).curry_right)
    (convex_ball _ _).isPreconnected hu hf hv

theorem norm_defectAt_le (hu : u ∈ ball (0 : ℂ) 2) (i) : ‖defectAt p q (D.z i) (s, u)‖ ≤ √(hodgeNormSq p * rho s) *
    (coefficientBound (D.τ s) * (‖(rho s : ℂ) • fderiv ℂ (D.z i) (s, u) (1, 0)‖ + 2 * ‖D.z i (s, u)‖)) := by
  grw [defectAt_eq _ _ (D.analyticAt_z hs hu i), norm_add_le, Complex.norm_conj,
    norm_dotProduct_le (D.mem hs) (h s hs).1 le_rfl, norm_dotProduct_le (D.mem hs) (h s hs).2 (norm_sub_le _ _)]
  rw [h.hodgeNormSq_eq hs, h.hodgeNormSq_star_eq hs, norm_star]
  exact le_of_eq (by ring)

theorem ne_zero_of_defectAt (hu : u ∈ ball (0 : ℂ) 2) {i} (h0 : defectAt p q (D.z i) (s, u) ≠ 0) : p ≠ 0 := by
  rintro rfl
  exact h0 (by simpa [hodgeNormSq, symplecticForm] using h.norm_defectAt_le hs hu i)

end IsPair

variable (D) in
def pairs (R : ℝ) : Set ((SymplecticIndex D.dim → ℂ) × (SymplecticIndex D.dim → ℂ)) := {w | D.IsPair w.1 w.2 ∧ D.weight * hodgeNormSq w.1 ≤ R}

theorem hodgeNormSq_le {R : ℝ} {w} (h : w ∈ D.pairs R) : hodgeNormSq w.1 ≤ R :=
  (le_mul_of_one_le_left (norm_nonneg _) (Nat.one_le_cast.2 D.weight_pos)).trans h.2

theorem isCompact_pairs (hs : s ∈ D.domain) (R : ℝ) : IsCompact (D.pairs R) := by
  have hK := isCompact_univ_pi fun i => isCompact_closedBall (0 : ℂ) (√(R * rho s) * √(((D.τ s).map Complex.im)⁻¹ i i))
  have hL := (hK.prod hK).image (f := fun c => (rho s : ℂ)⁻¹ • (c.1 ᵥ* omL (D.τ s) - s • star (c.2 ᵥ* omL (D.τ s))))
    (by fun_prop)
  refine (hL.prod (hL.image continuous_star)).of_isClosed_subset ?_ fun w hw => ?_
  · simp only [pairs, IsPair, Set.ofPred_and, Set.ofPred_forall, hodgeNormSq, symplecticForm]
    exact .inter (isClosed_iInter fun _ => isClosed_iInter fun _ => .inter (isClosed_eq (by fun_prop) continuous_const)
      (isClosed_eq (by fun_prop) continuous_const)) (isClosed_le (by fun_prop) continuous_const)
  have key {ℓ} (h : ℓ ᵥ* omR (D.τ s) = 0) (e : hodgeNormSq ℓ = hodgeNormSq w.1 * rho s) : ℓ ∘ Sum.inl ∈
      Set.univ.pi fun i => closedBall (0 : ℂ) (√(R * rho s) * √(((D.τ s).map Complex.im)⁻¹ i i)) := fun i _ => by
    have := rho_pos (D.subset hs)
    exact mem_closedBall_zero_iff.2 ((norm_apply_inl_le (D.mem hs) h i).trans (by grw [e, hodgeNormSq_le hw]))
  have h1 := key (hw.1 s hs).1 (hw.1.hodgeNormSq_eq hs)
  have h2 := key (hw.1 s hs).2 (hw.1.hodgeNormSq_star_eq hs)
  exact ⟨⟨(_, _), ⟨h1, h2⟩, (hw.1.eq_smul hs).symm⟩, star w.2,
    ⟨(_, _), ⟨h2, h1⟩, by simpa only [star_star, Function.comp_def] using (hw.1.symm.eq_smul hs).symm⟩, star_star _⟩

theorem Compatible.exists_defectAt_eq (hD : D.Compatible D') {R : ℝ} (hw : (p, q) ∈ D.pairs R) (hp : p ≠ 0)
    (hs : s ∈ D.domain) (hs' : s ∈ D'.domain) (hu : u ∈ ball (0 : ℂ) 2) {i}
    (hcrit : derivSnd (abelianIntegral p q (D.z i)) (s, u) = 0) {V : Set (ℂ × ℂ)} (hV : V ∈ 𝓝 (s, u)) :
    ∃ y ∈ V, ∃ w ∈ D'.pairs R, ∃ j, ∃ v ∈ closedBall (0 : ℂ) 1,
      derivSnd (abelianIntegral w.1 w.2 (D'.z j)) (y.1, v) = 0 ∧
        defectAt w.1 w.2 (D'.z j) (y.1, v) = defectAt p q (D.z i) y := by
  have h : D.IsPair p q := hw.1
  have : Countable (Matrix (SymplecticIndex D.dim) (SymplecticIndex D'.dim) ℚ) := inferInstanceAs (Countable (_ → _ → ℚ))
  obtain ⟨⟨α, n, j⟩, ⟨t, u, v⟩, ⟨⟨hV, ⟨ht, ht'⟩, hu⟩, hv, -, hc, -, hℓ⟩, hf⟩ := exists_frequently_fst_ne (s := s)
    (fun (k : Matrix (SymplecticIndex D.dim) (SymplecticIndex D'.dim) ℚ × (SymplecticIndex D.dim → ℚ) × Fin (D'.count + 1)) (w : ℂ × ℂ × ℂ) =>
      (w.1, w.2.1) ∈ V ∩ (D.domain ∩ D'.domain) ×ˢ ball 0 2 ∧ w.2.2 ∈ closedBall (0 : ℂ) 1 ∧
      derivSnd (abelianIntegral p q (D.z i)) (w.1, w.2.1) = 0 ∧
      derivSnd (abelianIntegral (pullback k.1 p) (pullback k.1 q) (D'.z k.2.2)) (w.1, w.2.2) = 0 ∧
      IsRationalHom (D'.τ w.1) (D.τ w.1) k.1 ∧ ∀ ℓ, ℓ ᵥ* omR (D.τ w.1) = 0 →
        D'.weight * hodgeNormSq (pullback k.1 ℓ) = D.weight * hodgeNormSq ℓ ∧ (ℓ ∘ Sum.inl) ⬝ᵥ D.z i (w.1, w.2.1) =
          (pullback k.1 ℓ ∘ Sum.inl) ⬝ᵥ D'.z k.2.2 (w.1, w.2.2) + ℓ ⬝ᵥ fun l => (k.2.1 l : ℂ)) (by
    filter_upwards [eventually_exists_zero (analyticAt_derivSnd (analyticAt_abelianIntegral p q
      (D.analyticAt_z hs hu i))) hcrit (h.isolated hs hu hp i) (inter_mem hV (prod_mem_nhds
        ((D.isOpen.inter D'.isOpen).mem_nhds ⟨hs, hs'⟩) (isOpen_ball.mem_nhds hu)))] with t ⟨u, hm, hc⟩
    obtain ⟨⟨ht : t ∈ _, ht' : t ∈ _⟩, hu : u ∈ _⟩ := hm.2
    obtain ⟨α, M, hα, hM, hcov⟩ := hD t ht ht'
    obtain ⟨j, v, hv, n, k, hk, e, e'⟩ := hcov i u hu
    have hom : IsRationalHom (D'.τ t) (D.τ t) α := by
      rw [IsRationalHom, hα, Matrix.mul_assoc]; simp [omL, omR, fromCols_mul_fromRows]
    have hinl {ℓ} (hℓ : ℓ ᵥ* omR (D.τ t) = 0) : pullback α ℓ ∘ Sum.inl = (ℓ ∘ Sum.inl) ᵥ* M := by
      conv_lhs => rw [pullback, ← comp_inl_vecMul_periodLeft hℓ, vecMul_vecMul, hα]
      simp [omL]
    have hz := D.analyticAt_z ht hu i
    have hz' := D'.analyticAt_z ht' (mem_ball_two hv) j
    refine ⟨(α, n, j), (u, v), hm, hv, hc, ?_, hom, fun ℓ hℓ => ⟨?_, ?_⟩⟩ <;> dsimp only at e e' ⊢
    · rw [(hasDerivAt_slice hz).deriv, (hasDerivAt_slice hz').deriv] at e'
      rw [derivSnd_abelianIntegral _ _ hz, e', dotProduct_smul, smul_eq_zero_iff_right hk, dotProduct_mulVec] at hc
      rwa [derivSnd_abelianIntegral _ _ hz', pullback_add_smul, hinl (h t ht).1]
    · rw [hodgeNormSq_eq_norm (D.mem ht) hℓ, hodgeNormSq_eq_norm (D'.mem ht') (pullback_vecMul_periodRight hom hℓ), hinl hℓ,
        star_vecMul, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
      simpa only [smul_mulVec, dotProduct_smul, norm_smul, Complex.norm_natCast] using
        congrArg (fun A => ‖(ℓ ∘ Sum.inl) ⬝ᵥ A *ᵥ star (ℓ ∘ Sum.inl)‖) hM.symm
    · rw [e, dotProduct_add, dotProduct_mulVec, dotProduct_mulVec, comp_inl_vecMul_periodLeft hℓ, hinl hℓ])
  dsimp only at hV ht ht' hu hv hc hℓ hf
  have h' : D'.IsPair (pullback α p) (pullback α q) := isPair_of_frequently ht' (frequently_nhdsWithin_iff.2
    ((continuous_fst.tendsto (t, u, v)).frequently (hf.mono fun w ⟨⟨hm, _, _, _, hom, _⟩, hne⟩ => ⟨by
      simp only [star_pullback, pullback_add_smul]
      exact (h w.1 hm.2.1.1).imp (pullback_vecMul_periodRight hom) (pullback_vecMul_periodRight hom), hne⟩)))
  have hval {p q : SymplecticIndex D.dim → ℂ} {t u v : ℂ} (e : ((p + t • q) ∘ Sum.inl) ⬝ᵥ D.z i (t, u) =
      (pullback α (p + t • q) ∘ Sum.inl) ⬝ᵥ D'.z j (t, v) + (p + t • q) ⬝ᵥ fun l => (n l : ℂ)) :
      abelianIntegral p q (D.z i) (t, u) = abelianIntegral (pullback α p) (pullback α q) (D'.z j) (t, v) +
        ((p ⬝ᵥ fun l => (n l : ℂ)) + t * (q ⬝ᵥ fun l => (n l : ℂ))) := by
    rwa [← pullback_add_smul, add_dotProduct p, smul_dotProduct] at e
  refine ⟨(t, u), hV, (pullback α p, pullback α q), ⟨h', le_of_eq_of_le ?_ hw.2⟩, j, v, hv, hc, ?_⟩
  · have := (hℓ _ (h t ht).1).1
    rw [← pullback_add_smul, h.hodgeNormSq_eq ht, h'.hodgeNormSq_eq ht', ← mul_assoc, ← mul_assoc] at this
    exact mul_right_cancel₀ (rho_pos (D.subset ht)).ne' this
  have hd := derivFst_eq_add (analyticAt_abelianIntegral p q (D.analyticAt_z ht hu i))
    (analyticAt_abelianIntegral _ _ (D'.analyticAt_z ht' (mem_ball_two hv) j)) (hval (hℓ _ (h t ht).1).2)
    (hf.mono fun w ⟨⟨hm, _, a, b, _, c⟩, hne⟩ => ⟨hne, a, b, hval (c _ (h w.1 hm.2.1.1).1).2⟩)
  have hconj (ℓ : SymplecticIndex D.dim → ℂ) : conj (star ℓ ⬝ᵥ fun l => (n l : ℂ)) = ℓ ⬝ᵥ fun l => (n l : ℂ) := by
    simp [dotProduct]
  simp only [defectAt, hd, hval (hℓ _ (h t ht).1).2, hval (hℓ _ (h t ht).2).2, star_pullback, map_add, map_mul,
    hconj, ofReal_rho]
  ring

end DiscChart
end Extremal
end MainClauses.AnabelianReciprocity.Forms.Hecke
