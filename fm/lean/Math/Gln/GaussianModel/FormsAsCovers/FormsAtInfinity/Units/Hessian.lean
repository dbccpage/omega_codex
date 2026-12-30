import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Units.SecondJets
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Units.Defs
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.FockAnticommutation

noncomputable section

set_option maxSynthPendingDepth 3

namespace FormsAsCovers.Infinity.Unit

open Set Filter Topology Complex

variable {n : ℕ} {x : Point n} {h : Point n → ℝ} {κ : ℝ}

def periodMap (n : ℕ) : Vec n × Vec n →ₗ[ℂ] Point n := .inr ℂ _ _

def slideMap (x : Point n) : Vec n × Vec n →ₗ[ℂ] Point n :=
  ⟨⟨fun w => (fun i k => w.1 i * x.2.2 k + x.2.1 i * w.2 k, 0), fun _ _ => by ext <;> simp; ring⟩, fun _ _ => by ext <;> simp; ring⟩

theorem slideMap_apply (x : Point n) (w) : slideMap x w = (fun i k => w.1 i * x.2.2 k + x.2.1 i * w.2 k, 0) := rfl

theorem periodMap_apply (w) : periodMap n w = (0, w) := rfl

def spin (c d : ℂ) : Point n →L[ℝ] Point n :=
  LinearMap.toContinuousLinearMap ⟨⟨fun y => (0, c • y.2.1, d • y.2.2), by simp⟩, fun r y => by simp [smul_comm r]⟩

theorem spin_apply (c d) (y : Point n) : spin c d y = (0, c • y.2.1, d • y.2.2) := rfl

structure FlatJet (x : Point n) (J : Jets (Point n)) : Prop where
  symm : ∀ u v, J.2 u v = J.2 v u
  laplace : ∀ w, J.2 (slideMap x w) (slideMap x w) + J.2 (I • slideMap x w) (I • slideMap x w) + J.2 (periodMap n w) (periodMap n w) + J.2 (I • periodMap n w) (I • periodMap n w) = 0
  mixed : ∀ w v, J.2 (periodMap n v) (slideMap x w) - J.2 (I • periodMap n v) (I • slideMap x w) = J.2 (periodMap n w) (slideMap x v) - J.2 (I • periodMap n w) (I • slideMap x v)
  first : ∀ c d : ℂ, c.re = 0 → d.re = 0 → J.1 (spin c d x) = 0
  second : ∀ c d : ℂ, (c + d).re = 0 → ∀ u, J.2 u (spin c d x) + J.1 (spin c d u) = 0

def flatJets (x : Point n) : Submodule ℝ (Jets (Point n)) where
  carrier := {J | FlatJet x J}
  zero_mem' := by constructor <;> simp
  add_mem' a b := by
    constructor <;> simp only [Prod.fst_add, Prod.snd_add, ContinuousLinearMap.add_apply]
    exacts [fun u v => by rw [a.1 u v, b.1 u v], fun w => by linarith [a.2 w, b.2 w], fun w v => by linarith [a.3 w v, b.3 w v],
      fun c d p q => by linarith [a.4 c d p q, b.4 c d p q], fun c d p u => by linarith [a.5 c d p u, b.5 c d p u]]
  smul_mem' k _ a := by
    constructor <;> simp only [Prod.smul_fst, Prod.smul_snd, ContinuousLinearMap.smul_apply, smul_eq_mul]
    exacts [fun u v => by rw [a.1 u v], fun w => by linear_combination k * a.2 w, fun w v => by linear_combination k * a.3 w v,
      fun c d p q => by linear_combination k * a.4 c d p q, fun c d p u => by linear_combination k * a.5 c d p u]

theorem fderiv_spin (w : HasWeight κ h) (s : DifferentiableAt ℝ h x) (ne : x.2.1 ≠ 0) {c d : ℂ} (e : (c + d).re = 0) : fderiv ℝ h x (spin c d x) = κ * c.re := by
  have d0 (c : ℂ) (v : Vec n) : HasDerivAt (fun s : ℝ => exp (s • c) • v) (c • v) 0 := by simpa using (((hasDerivAt_id (0 : ℝ)).smul_const c).cexp.smul_const v)
  have d1 : HasDerivAt (fun s : ℝ => rescale (exp (s • c)) (exp (s • d)) x) (spin c d x) 0 := (hasDerivAt_const _ x.1).prodMk ((d0 c x.2.1).prodMk (d0 d x.2.2))
  refine (s.hasFDerivAt.comp_hasDerivAt_of_eq 0 d1 (by simp [rescale])).unique (((hasDerivAt_const_mul (κ * c.re)).const_add (h x)).congr_of_eventuallyEq (.of_forall fun s => ?_))
  rw [Function.comp, w _ _ (by rw [← exp_add, norm_exp, ← smul_add, smul_re, e]; simp) x ne, norm_exp]; simp; ring

theorem exists_coefficient {ι : Type} [Fintype ι] [DecidableEq ι] (i k : ι) : ∃ C : ExteriorFockSpace ι →L[ℂ] ℂ, ∀ c d, C (wedge c (wedge d exteriorUnit)) =
    (if i = c then if k = d then 1 else 0 else 0) - if k = c then if i = d then 1 else 0 else 0 := by
  refine ⟨ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) ∅ ∘L contract k ∘L contract i, fun c d => ?_⟩
  have e (a b : ι) (w) : contract a (wedge b w) = (if a = b then 1 else 0 : ℂ) • w - wedge b (contract a w) := by simp [eq_sub_iff_add_eq, ExteriorFockSpace.contract_wedge]
  simp only [ContinuousLinearMap.comp_apply, e, ExteriorFockSpace.contract_exteriorUnit, map_zero, sub_zero, map_sub, map_smul]
  split_ifs <;> simp [exteriorUnit]

theorem closed_entries {w : Point n → ExteriorFockSpace (Idx n)} {A S : Period n → Point n → ℂ} {A' S' : Period n → Point n →L[ℝ] ℂ} (dA : ∀ b, HasFDerivAt (A b) (A' b) x)
    (dS : ∀ b, HasFDerivAt (S b) (S' b) x) (z : D₁ w x = 0) (e : ∀ᶠ y in 𝓝 x, w y = ∑ b, ((2⁻¹ * A b y) • wedge (.inr b) exteriorUnit - (2⁻¹ * S b y) • wedge (.inl b) exteriorUnit)) (a b) :
    A' b (dir a) - I * A' b (I • dir a) + (S' a (slide x b) + I * S' a (I • slide x b)) = 0 ∧ S' b (dir a) - I * S' b (I • dir a) = S' a (dir b) - I * S' a (I • dir b) := by
  have d (v) : fderiv ℝ w x v = ∑ b, ((2⁻¹ * A' b v) • wedge (.inr b) exteriorUnit - (2⁻¹ * S' b v) • wedge (.inl b) exteriorUnit) := by
    rw [((HasFDerivAt.fun_sum (u := .univ) fun b _ => (((dA b).const_mul 2⁻¹).smul_const (wedge (.inr b) exteriorUnit : ExteriorFockSpace (Idx n))).fun_sub
      (((dS b).const_mul 2⁻¹).smul_const (wedge (.inl b) exteriorUnit : ExteriorFockSpace (Idx n)))).congr_of_eventuallyEq e).fderiv, ContinuousLinearMap.sum_apply]; rfl
  obtain ⟨C, hC⟩ := exists_coefficient (ι := Idx n) (.inl a) (.inr b); obtain ⟨D, hD⟩ := exists_coefficient (ι := Idx n) (.inl a) (.inl b)
  have k1 := congrArg C z; have k2 := congrArg D z
  simp only [D₁, dHol, dAnti, d, map_sum, (wedge _).map_smul, (wedge _).map_add, (wedge _).map_sub, C.map_smul, C.map_add, C.map_sub, D.map_smul, D.map_add, D.map_sub, hC, hD] at k1 k2
  simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_sub, mul_add] at k1 k2
  exact ⟨by linear_combination 4 * k1, by linear_combination -4 * k2⟩

theorem hessian_entries (s : ContDiffAt ℝ 2 h x) (z : hessian (fun y => (h y : ℂ)) x = 0) {Q} (hQ : (jet h x).2 = Q) (a b : Period n) :
    (Q (dir a) (dir b) + Q (I • dir a) (I • dir b) + I * (Q (dir a) (I • dir b) - Q (I • dir a) (dir b)) +
      (Q (slide x b) (slide x a) + Q (I • slide x b) (I • slide x a) + I * (Q (I • slide x b) (slide x a) - Q (slide x b) (I • slide x a))) : ℂ) = 0 ∧
    (Q (dir a) (slide x b) - Q (I • dir a) (I • slide x b) - I * (Q (I • dir a) (slide x b) + Q (dir a) (I • slide x b)) : ℂ) =
      Q (dir b) (slide x a) - Q (I • dir b) (I • slide x a) - I * (Q (I • dir b) (slide x a) + Q (dir b) (I • slide x a)) := by
  obtain ⟨d1, d2⟩ := hasFDerivAt_two s
  rw [show fderiv ℝ (fderiv ℝ h) x = Q from hQ] at d2
  clear hQ; generalize fderiv ℝ h = f at d1 d2
  have lin (c : ℂ) (y : Point n) (b) : slide (c • y) b = c • slide y b := by cases b <;> ext <;> simp [slide] <;> ring
  have comm : slide (dir a) b = slide (dir b) a := by cases a <;> cases b <;> ext <;> simp [slide, dir]
  obtain ⟨L, hL⟩ : ∃ L : Period n → Point n →L[ℝ] Point n, ∀ b y, L b y = slide y b :=
    ⟨fun b => (LinearMap.restrictScalars ℝ (S := ℂ) ⟨⟨(slide · b), fun _ _ => by cases b <;> ext <;> simp [slide] <;> ring⟩, fun _ _ => lin _ _ _⟩).toContinuousLinearMap, fun _ _ => rfl⟩
  have d3 {g : Point n → Point n} {g' : Point n →L[ℝ] Point n} (d : HasFDerivAt g g' x) := ofRealCLM.hasFDerivAt.comp x (d2.clm_apply d)
  obtain ⟨k1, k2⟩ := closed_entries (fun b => (d3 (hasFDerivAt_const (dir b) x)).add ((d3 (hasFDerivAt_const (I • dir b) x)).const_mul I))
    (fun b => (d3 (L b).hasFDerivAt).sub ((d3 (I • L b).hasFDerivAt).const_mul I)) z (d1.mono fun y d => by
      have e : fderiv ℝ (fun y => (h y : ℂ) • (exteriorUnit : ExteriorFockSpace (Idx n))) y = _ := ((ofRealCLM.hasFDerivAt.comp y d).smul_const exteriorUnit).fderiv
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [dAnti, dHol, e, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, ofRealCLM_apply, (wedge _).map_smul, (wedge _).map_add, (wedge _).map_sub,
        Pi.sub_apply, Pi.add_apply, Function.comp, ContinuousLinearMap.smul_apply, hL]
      module) a b
  simp [hL, lin, comm, smul_smul] at k1 k2
  have := I_sq
  clear * - k1 k2 this
  constructor <;> grind

theorem flatJet_of_hessian (w : HasWeight κ h) (s : ContDiffAt ℝ 2 h x) (ne : x.2.1 ≠ 0) (z : hessian (fun y => (h y : ℂ)) x = 0) : FlatJet x (jet h x) := by
  obtain ⟨d1, d2⟩ := hasFDerivAt_two s
  have symm : ∀ u v, (jet h x).2 u v = (jet h x).2 v u := s.isSymmSndFDerivAt (by simp)
  have key := hessian_entries s z rfl
  obtain ⟨e, e1, e2⟩ : ∃ e : Module.Basis (Period n) ℂ (Vec n × Vec n), (∀ a, periodMap n (e a) = dir a) ∧ ∀ a, slideMap x (e a) = slide x a :=
    ⟨(Pi.basisFun ℂ _).prod (Pi.basisFun ℂ _), fun a => by cases a <;> simp [periodMap_apply, dir], fun a => by cases a <;> simp [slideMap_apply, slide, Prod.ext_iff]⟩
  refine ⟨symm, ?_, ?_, fun c d p q => (fderiv_spin w d1.self_of_nhds.differentiableAt ne (by simp [p, q])).trans (by simp [p]), fun c d p u => ?_⟩
  rotate_right
  · have := (d2.clm_apply (spin c d).hasFDerivAt).unique ((hasFDerivAt_const (κ * c.re) x).congr_of_eventuallyEq
      ((d1.and (continuous_snd.fst.continuousAt.eventually_ne ne)).mono fun y k => fderiv_spin w k.1.differentiableAt k.2 p))
    exact (add_comm _ _).trans (DFunLike.congr_fun this u)
  all_goals
    generalize (jet h x).2 = Q at symm key ⊢
    obtain ⟨B, hB⟩ : ∃ B : (Vec n × Vec n →ₗ[ℂ] Point n) → (Vec n × Vec n →ₗ[ℂ] Point n) → Vec n × Vec n →ₗ[ℝ] Vec n × Vec n →ₗ[ℝ] ℝ, ∀ f g u v, B f g u v = Q (f u) (g v) :=
      ⟨fun f g => Q.toLinearMap₁₂.compl₁₂ (f.restrictScalars ℝ) (g.restrictScalars ℝ), fun _ _ _ _ => rfl⟩
  · have : B (slideMap x) (slideMap x) + B (I • slideMap x) (I • slideMap x) + B (periodMap n) (periodMap n) + B (I • periodMap n) (I • periodMap n) = 0 := by
      refine LinearMap.ext_basis (basisOneI.smulTower e) (basisOneI.smulTower e) fun ⟨i, a⟩ ⟨k, b⟩ => ?_
      obtain ⟨p, q⟩ := Complex.ext_iff.1 (key a b).1
      simp at p q
      fin_cases i <;> fin_cases k <;> simp [hB, e1, e2, smul_smul] <;>
        linarith [symm (slide x a) (slide x b), symm (I • slide x a) (slide x b), symm (slide x a) (I • slide x b), symm (I • slide x a) (I • slide x b)]
    exact fun w => by simpa [hB] using LinearMap.congr_fun₂ this w w
  · have : B (periodMap n) (slideMap x) - B (I • periodMap n) (I • slideMap x) = (B (periodMap n) (slideMap x) - B (I • periodMap n) (I • slideMap x)).flip := by
      refine LinearMap.ext_basis (basisOneI.smulTower e) (basisOneI.smulTower e) fun ⟨i, a⟩ ⟨k, b⟩ => ?_
      obtain ⟨p, q⟩ := Complex.ext_iff.1 (key a b).2
      simp at p q
      fin_cases i <;> fin_cases k <;> simp [hB, e1, e2, smul_smul] <;> linarith
    exact fun w v => by simpa [hB] using LinearMap.congr_fun₂ this v w

end FormsAsCovers.Infinity.Unit
