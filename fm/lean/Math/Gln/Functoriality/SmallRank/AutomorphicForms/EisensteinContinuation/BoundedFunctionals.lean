import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.Basic
import Gln.Functoriality.SmallRank.AutomorphicForms.EisensteinContinuation.WeierstrassFactorisation
section
open MeasureTheory Filter Topology
noncomputable section
namespace EisensteinContinuation
lemma ent_zero {g : ℂ → ℂ} (hg : Differentiable ℂ g) {a : ℝ} (h : ∀ s : ℂ, a < s.re → g s = 0) (s : ℂ) :
    g s = 0 := by
  have ho : IsOpen {s : ℂ | a < s.re} := isOpen_lt continuous_const Complex.continuous_re
  exact (hg.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ ((a + 1 : ℝ) : ℂ))
    (mem_of_superset (ho.mem_nhds (by simp)) fun s hs => h s hs) (Set.mem_univ s)
lemma fd_cont {X : Type} (W : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ W] {Ψ : ℂ → X → ℂ}
    (hΨ : ∀ x, Differentiable ℂ fun s => Ψ s x) {a : ℝ} (h : ∀ s : ℂ, a < s.re → Ψ s ∈ W) :
    ∃ (k : ℕ) (μ : Fin k → ℂ → ℂ) (f : Fin k → X → ℂ), (∀ j, Differentiable ℂ (μ j) ∧ f j ∈ W) ∧
      ∀ s, Ψ s = ∑ j, μ j s • f j := by
  let b := Module.finBasis ℂ W
  let ev : X → W →ₗ[ℂ] ℂ := fun x => (LinearMap.proj x).comp W.subtype
  have top : Submodule.span ℂ (Set.range ev) = ⊤ := by
    refine Submodule.span_eq_top_of_ne_zero fun z hz => ?_
    by_contra hh; push Not at hh
    exact hz (Subtype.ext (funext fun x => hh _ ⟨x, rfl⟩))
  have : ∀ j, ∃ c : X →₀ ℂ, (c.sum fun x a => a • ev x) = b.coord j := fun j =>
    (Finsupp.mem_span_range_iff_exists_finsupp).1 (top ▸ Submodule.mem_top)
  choose c hc using this
  have hd : ∀ j, Differentiable ℂ fun s => ∑ x ∈ (c j).support, c j x * Ψ s x := fun j =>
    Differentiable.fun_sum fun x _ => (hΨ x).const_mul _
  refine ⟨_, fun j s => ∑ x ∈ (c j).support, c j x * Ψ s x, fun j => b j, fun j => ⟨hd j, (b j).2⟩,
    fun s => funext fun x => ?_⟩
  rw [← sub_eq_zero]
  refine ent_zero (g := fun s => Ψ s x - (∑ j, (∑ x ∈ (c j).support, c j x * Ψ s x) • (b j : X → ℂ)) x)
    ((hΨ x).sub ?_) (a := a) (fun s hs => ?_) s
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Differentiable.fun_sum fun j _ => (hd j).mul_const _
  · have e : ∀ j, ∑ x ∈ (c j).support, c j x * Ψ s x = b.repr ⟨_, h s hs⟩ j := fun j => by
      rw [← b.coord_apply, ← hc j, Finsupp.sum, LinearMap.sum_apply]; rfl
    have := congrArg (fun w : W => (w : X → ℂ)) (b.sum_repr ⟨_, h s hs⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at this
    simp only [e, this, sub_self]
namespace Data
variable {X : Type} {d : Data X}
def IsModerateGrowthBoundedFunctional (d : Data X) (ℓ : (X → ℂ) → ℂ) : Prop := ∀ r,
  (∀ φ ∈ d.𝒞, ∀ φ' ∈ d.𝒞, ∀ B B', d.Bd r B φ → d.Bd r B' φ' → ∀ c : ℂ, ℓ (φ + c • φ') = ℓ φ + c • ℓ φ') ∧
  ∃ C, ∀ φ ∈ d.𝒞, ∀ B, d.Bd r B φ → ‖ℓ φ‖ ≤ C * B
theorem IsModerateGrowthBoundedFunctional.diff (hH : StHol) (hb : d.Basic) {ℓ} (h : d.IsModerateGrowthBoundedFunctional ℓ) {G : ℂ → X → ℂ}
    (hG : ∀ s₀, Good d.𝒞 d.nrm s₀ G) : Differentiable ℂ fun s => ℓ (G s) := by
  intro s₀
  obtain ⟨δ, hδ, h1, h2, B, r, h3⟩ := hG s₀
  exact (hH X d hb ℂ r ℓ (h r).1 (h r).2 _ G B Metric.isOpen_ball h1 fun s hs => ⟨h2 s hs, h3 s hs⟩).differentiableAt
    (Metric.ball_mem_nhds _ hδ)
theorem Basic.isModerateGrowthBoundedFunctional_constantTerm (hb : d.Basic) (j x) : d.IsModerateGrowthBoundedFunctional fun φ => d.constantTerm₂ j φ x := fun r =>
  ⟨fun φ h φ' h' _ _ _ _ c => by beta_reduce; rw [hb.constantTerm_add₂ j h (d.𝒞.smul_mem c h'), constantTerm_smul₂]; rfl,
    (hb.exists_norm_constantTerm_le_mul j x r).imp fun _ h φ _ B hB => h φ B hB⟩
theorem Basic.isModerateGrowthBoundedFunctional_peterssonInner (hb : d.Basic) {c} (hc : d.IsRapidlyDecreasingCusp c) : d.IsModerateGrowthBoundedFunctional fun φ => d.ip φ c := fun r =>
  ⟨fun φ h φ' h' _ _ a a' e => by
    beta_reduce; rw [hb.peterssonInner_add_left h a (d.𝒞.smul_mem e h') (a'.smul e) hc, peterssonInner_smul_left]; rfl, hb.exists_norm_peterssonInner_le_mul r hc⟩
theorem Hecke.heckeOperator_iterate_add (hh : d.Hecke) (h i) {φ φ'} (a : φ ∈ d.𝒢) (a' : φ' ∈ d.𝒢) :
    (d.R h)^[i] (φ + φ') = (d.R h)^[i] φ + (d.R h)^[i] φ' := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [Function.iterate_succ_apply', ih, hh.add h _ (hh.hecke_iterate_mem_ambientSpace h i a) _ (hh.hecke_iterate_mem_ambientSpace h i a')]
theorem Hecke.heckeOperator_iterate_smul (hh : d.Hecke) (h i) (c : ℂ) (φ) : (d.R h)^[i] (c • φ) = c • (d.R h)^[i] φ := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [Function.iterate_succ_apply', ih, hh.smul]
theorem Hecke.exists_weightedL2Norm_heckeOperator_iterate_le (hh : d.Hecke) (h i r) : ∃ C, 0 ≤ C ∧ ∀ φ, d.InWeightedL2 r φ →
    d.weightedL2Norm r ((d.R h)^[i] φ) ≤ C * d.weightedL2Norm r φ := by
  induction i with
  | zero => exact ⟨1, zero_le_one, fun φ _ => by simp⟩
  | succ i ih =>
    obtain ⟨C, hC, ih⟩ := ih
    obtain ⟨C', h'⟩ := hh.bdd h r
    refine ⟨|C'| * C, by positivity, fun φ a => ?_⟩
    rw [Function.iterate_succ_apply', mul_assoc]
    exact (h' _ (hh.iterate_E h i a)).2.trans (mul_le_mul (le_abs_self _) (ih φ a) (nE_nonneg _ _) (abs_nonneg _))
theorem isModerateGrowthBoundedFunctional_hecke_iterate (hb : d.Basic) (hh : d.Hecke) (h i x) : d.IsModerateGrowthBoundedFunctional fun φ => (d.R h)^[i] φ x := fun r => by
  refine ⟨fun φ a φ' a' _ _ _ _ c => by
    beta_reduce; rw [hh.heckeOperator_iterate_add h i (hb.C_le a) (d.𝒢.smul_mem c (hb.C_le a')), hh.heckeOperator_iterate_smul]; rfl, ?_⟩
  cases i with
  | zero => exact ⟨d.nrm x ^ r, fun φ _ B hB => (hB x).trans_eq (mul_comm _ _)⟩
  | succ i =>
    obtain ⟨C, r', h1⟩ := hh.pt h r
    obtain ⟨C₂, c2, h2⟩ := hh.exists_weightedL2Norm_heckeOperator_iterate_le h i r
    obtain ⟨C₃, c3, h3⟩ := hb.nE_le r
    refine ⟨|C| * (C₂ * C₃) * d.nrm x ^ r', fun φ a B hB => ?_⟩
    have e := hb.inE a hB
    beta_reduce
    rw [Function.iterate_succ_apply']
    refine (h1 _ (hh.iterate_E h i e) x).trans ?_
    have i1 : d.weightedL2Norm r ((d.R h)^[i] φ) ≤ C₂ * (C₃ * B) :=
      (h2 φ e).trans (mul_le_mul_of_nonneg_left (h3 φ B (hB.nonneg hb x) hB) c2)
    have i2 := mul_le_mul (le_abs_self C) i1 (nE_nonneg _ _) (abs_nonneg _)
    calc _ ≤ |C| * (C₂ * (C₃ * B)) * d.nrm x ^ r' := mul_le_mul_of_nonneg_right i2 (hb.npos x r').le
      _ = _ := by ring
def EisensteinFlatSectionLinearMap (hA : EisensteinConvergence) (hf : d.Facts) {s : ℂ} (hs : d.ρ < s.re) : d.𝒲 →ₗ[ℂ] X → ℂ where
  toFun w := d.EisensteinSum (d.flatSection s w)
  map_add' a b := by
    funext x
    simp only [EisensteinSum, Submodule.coe_add, flatSection_add, Pi.add_apply, mul_add]
    exact (hA X d hf a a.2 s hs x).tsum_add (hA X d hf b b.2 s hs x)
  map_smul' c a := by
    funext x
    simp only [EisensteinSum, Submodule.coe_smul, flatSection_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [← tsum_mul_left]; exact tsum_congr fun _ => by ring
theorem iterate_eis (hf : d.Facts) (h i) {s : ℂ} (hs : d.ρ < s.re) {w} (hw : w ∈ d.𝒲) : ∃ w' ∈ d.𝒲,
    (d.R h)^[i] (d.flatSection s w) = d.flatSection s w' ∧ (d.R h)^[i] (d.EisensteinSum (d.flatSection s w)) = d.EisensteinSum (d.flatSection s w') := by
  induction i with
  | zero => exact ⟨w, hw, rfl, rfl⟩
  | succ i ih =>
    obtain ⟨w', h1, h2, h3⟩ := ih
    refine ⟨_, hf.hecke.W h s w' h1, ?_, ?_⟩ <;>
      simp only [Function.iterate_succ_apply', h2, h3, flatSection_flatSection, add_neg_cancel, flatSection_zero, hf.hecke.eis h s hs w' h1]
theorem flatSection_sum_smul {ι : Type} (s : ℂ) (t : Finset ι) (c : ι → ℂ) (f : ι → X → ℂ) :
    d.flatSection s (∑ i ∈ t, c i • f i) = ∑ i ∈ t, c i • d.flatSection s (f i) := by
  funext x; simp only [flatSection_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem q_eis (hA : EisensteinConvergence) (hf : d.Facts) (h) {s : ℂ} (hs : d.ρ < s.re) {w} (hw : w ∈ d.𝒲) (m : ℕ) (q : ℕ → ℂ)
    (hq : ∑ i ∈ Finset.range m, q i • (d.R h)^[i] (d.flatSection s w) = 0) :
    ∑ i ∈ Finset.range m, q i • (d.R h)^[i] (d.EisensteinSum (d.flatSection s w)) = 0 := by
  choose w' h1 h2 h3 using fun i => iterate_eis hf h i hs hw
  simp only [h2, ← flatSection_sum_smul] at hq
  have h0 : ∑ i ∈ Finset.range m, q i • (⟨w' i, h1 i⟩ : d.𝒲) = 0 := by
    have := congrArg (d.flatSection (-s)) hq
    rw [flatSection_flatSection, neg_add_cancel, flatSection_zero] at this
    apply Subtype.ext
    simp only [Submodule.coe_sum, Submodule.coe_smul, this]
    funext x; simp [flatSection_apply]
  have := congrArg (EisensteinFlatSectionLinearMap hA hf hs) h0
  rw [map_sum, map_zero] at this
  simp only [h3, ← this, map_smul]; rfl
theorem eis_bd (hE : StEis) (hf : d.Facts) {x₁ x₂ : ℝ} (h₁ : d.ρ < x₁) (h₂ : d.ρ < x₂) : ∃ r : ℝ, ∀ w ∈ d.𝒲,
    (∀ x, DifferentiableOn ℂ (fun s => d.EisensteinSum (d.flatSection s w) x) {s | x₁ < s.re ∧ s.re < x₂}) ∧
    ∃ B, ∀ s : ℂ, x₁ < s.re → s.re < x₂ → d.Bd r B (d.EisensteinSum (d.flatSection s w)) := by
  obtain ⟨r, hr⟩ := hE X d hf x₁ h₁ x₂ h₂
  refine ⟨r, fun w hw => ?_⟩
  obtain ⟨a, B, b⟩ := hr w hw {s | x₁ < s.re ∧ s.re < x₂} (fun s t => Complex.exp (s * t))
    ((isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const))
    (fun t => by fun_prop) fun s hs t => by
      rw [Complex.norm_exp]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      rcases le_total 0 t with ht | ht
      · exact (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hs.2.le ht)).trans
          (le_add_of_nonneg_left (Real.exp_pos _).le)
      · exact (Real.exp_le_exp.2 (mul_le_mul_of_nonpos_right hs.1.le ht)).trans
          (le_add_of_nonneg_right (Real.exp_pos _).le)
  exact ⟨a, B, fun s a b' => b s ⟨a, b'⟩⟩
end Data
end EisensteinContinuation
end
end
section
open MeasureTheory Filter Topology
noncomputable section
namespace EisensteinContinuation
open Data
theorem eisensteinContinuation_of_convergence (hA : EisensteinConvergence) (hS : StStrip) (hQ : StQ) (hH : StHol) (h54 : ConstantTermVanishingCriterion) (hE : StEis) : EisensteinContinuation₂ := by
  intro X d hf f hf1
  have hb := hf.basic
  have hh := hf.hecke
  have hfW : f ∈ d.𝒲 := Submodule.mem_sup_left hf1
  have hρ := hb.ρ_nonneg
  have hS' := hS X d hf f hfW
  choose! e he using hS'
  have opn : ∀ a b : ℝ, IsOpen {s : ℂ | a < s.re ∧ s.re < b} := fun a b =>
    (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)
  obtain ⟨D, Et, hD, hD0, hG, hV⟩ := glue X d.𝒞 d.nrm (d.ρ + 2) {s | d.ρ + 1 < s.re ∧ s.re < d.ρ + 2}
    (fun s => d.EisensteinSum (d.flatSection s f)) e hb.nrm_ge (opn _ _) ⟨((d.ρ + 3 / 2 : ℝ) : ℂ), by
      simp only [Set.mem_ofPred_eq, Complex.ofReal_re]; constructor <;> linarith⟩
    (fun s hs => abs_lt.2 ⟨by linarith [hs.1], hs.2⟩)
    fun R hR => ⟨fun s hs => (he R hR).1 s hs.1 hs.2, (he R hR).2⟩
  have hEt : ∀ x, Differentiable ℂ fun s => Et s x := fun x s => ((hG s).an.self_of_nhds x).differentiableAt
  have hC : ∀ s, Et s ∈ d.𝒞 ∧ ∃ r B, d.Bd r B (Et s) := fun s => by
    obtain ⟨δ, hδ, -, h2, B, r, h3⟩ := hG s
    exact ⟨h2 s (Metric.mem_ball_self hδ), r, B, h3 s (Metric.mem_ball_self hδ)⟩
  have right : ∀ s : ℂ, d.ρ + 1 < s.re → Et s = D s • d.EisensteinSum (d.flatSection s f) := by
    intro s hs
    funext x
    obtain ⟨r, hr⟩ := eis_bd hE hf (x₁ := d.ρ + 1) (x₂ := s.re + 2) (by linarith) (by linarith)
    have o := opn (d.ρ + 1) (s.re + 2)
    have a : AnalyticOnNhd ℂ (fun s => D s * d.EisensteinSum (d.flatSection s f) x) {t | d.ρ + 1 < t.re ∧ t.re < s.re + 2} :=
      (hD.differentiableOn.mul ((hr f hfW).1 x)).analyticOnNhd o
    exact ((hEt x).differentiableOn.analyticOnNhd o).eqOn_of_preconnected_of_eventuallyEq a
      ((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)).isPreconnected
      (z₀ := ((d.ρ + 3 / 2 : ℝ) : ℂ)) (by simp only [Set.mem_ofPred_eq, Complex.ofReal_re]; constructor <;> linarith)
      (mem_of_superset ((opn (d.ρ + 1) (d.ρ + 2)).mem_nhds (by
        simp only [Set.mem_ofPred_eq, Complex.ofReal_re]; constructor <;> linarith))
        fun t ht => congrFun (hV t ht) x) ⟨hs, by linarith⟩
  have lt1 : ∀ {s : ℂ}, d.ρ + 1 < s.re → d.ρ < s.re := fun h => by linarith
  have cP : ∀ {s : ℂ}, d.ρ < s.re → ∀ w ∈ d.𝒲,
      d.constantTerm₂ d.p (d.EisensteinSum (d.flatSection s w)) = d.flatSection s w + d.IntertwiningOperator (d.flatSection s w) := fun hs w hw =>
    hf.bruhat.ctP _ (adm_exp hs) w hw
  have cQ : ∀ {s : ℂ}, d.ρ < s.re → ∀ w ∈ d.𝒲, ∀ j ≠ d.p, d.constantTerm₂ j (d.EisensteinSum (d.flatSection s w)) = 0 := fun hs w hw =>
    hf.bruhat.ctQ _ (adm_exp hs) w hw
  have fd := hf.sec.fd
  have fd2 : FiniteDimensional ℂ d.𝒲₂ := Submodule.finiteDimensional_of_le (S₂ := d.𝒲) le_sup_right
  have hM : ∀ s : ℂ, d.ρ + 1 < s.re → d.constantTerm₂ d.p (Et s) - D s • d.flatSection s f = D s • d.IntertwiningOperator (d.flatSection s f) := by
    intro s hs
    rw [right s hs, constantTerm_smul₂, cP (lt1 hs) f hfW, smul_add, add_sub_cancel_left]
  obtain ⟨k, μ, f', hμ, hΨ⟩ := fd_cont d.𝒲₂ (Ψ := fun s => d.flatSection s (d.constantTerm₂ d.p (Et s) - D s • d.flatSection s f))
    (fun x => by
      have := (hb.isModerateGrowthBoundedFunctional_constantTerm d.p x).diff hH hb hG
      simp only [flatSection_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      fun_prop) (a := d.ρ + 1) fun s hs => by
      rw [hM s hs, flatSection_smul]; exact d.𝒲₂.smul_mem _ (hf.bruhat.M₁ s (lt1 hs) f hf1)
  have hΨ' : ∀ s, d.constantTerm₂ d.p (Et s) - D s • d.flatSection s f = d.flatSection (-s) (∑ j, μ j s • f' j) := fun s => by
    rw [← hΨ s, flatSection_flatSection, neg_add_cancel, flatSection_zero]
  refine ⟨D, Et, k, μ, f', d.ρ + 1, hD, hD0, hμ, hG, fun s hs => ⟨right s hs,
    hf.bruhat.int _ (adm_exp (lt1 hs)) f hfW, by rw [← hM s hs, hΨ', flatSection_sum_smul]⟩, fun s hs => ?_⟩
  have hs' : d.ρ < (-s).re := by rw [Complex.neg_re]; linarith
  have w2 : ∑ j, μ j s • f' j ∈ d.𝒲₂ := Submodule.sum_mem _ fun j _ => d.𝒲₂.smul_mem _ (hμ j).2
  have wW : ∑ j, μ j s • f' j ∈ d.𝒲 := Submodule.mem_sup_right w2
  have lin : ∑ j, μ j s • d.EisensteinSum (d.flatSection (-s) (f' j)) = d.EisensteinSum (d.flatSection (-s) (∑ j, μ j s • f' j)) := by
    have := map_sum (EisensteinFlatSectionLinearMap hA hf hs') (fun j => μ j s • (⟨f' j, Submodule.mem_sup_right (hμ j).2⟩ : d.𝒲))
      Finset.univ
    simp only [map_smul] at this
    refine this.symm.trans ?_
    simp only [EisensteinFlatSectionLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_sum, Submodule.coe_smul]
  rw [lin]
  have hP := hΨ' s
  generalize ∑ j, μ j s • f' j = w at w2 wW hP
  have eC : d.EisensteinSum (d.flatSection (-s) w) ∈ d.𝒞 := hf.bruhat.mem _ (adm_exp hs') w wW
  obtain ⟨r₁, B₁, b₁⟩ := (hC s).2
  obtain ⟨r₂, B₂, b₂⟩ : ∃ r B, d.Bd r B (d.EisensteinSum (d.flatSection (-s) w)) := by
    obtain ⟨r, hr⟩ := eis_bd hE hf (x₁ := d.ρ + 1) (x₂ := (-s).re + 1) (by linarith) (by linarith)
    obtain ⟨B, hB⟩ := (hr w wW).2
    exact ⟨r, B, hB _ (by rw [Complex.neg_re]; linarith) (lt_add_one _)⟩
  replace b₁ := b₁.mono hb (le_max_left r₁ r₂) le_rfl
  replace b₂ := b₂.mono hb (le_max_right r₁ r₂) le_rfl
  set φ := Et s - d.EisensteinSum (d.flatSection (-s) w) with hφ
  have φE : d.InWeightedL2 (max r₁ r₂) φ := hb.inE (d.𝒞.sub_mem (hC s).1 eC) (b₁.sub b₂)
  obtain ⟨m, q, qd, qz, m0, qi⟩ := hQ X d hf
  obtain ⟨h, q0⟩ := qi s
  have q1 : ∑ i ∈ Finset.range m, q h i s • (d.R h)^[i] (Et s) = 0 := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    refine ent_zero (g := fun s => ∑ i ∈ Finset.range m, q h i s * (d.R h)^[i] (Et s) x)
      (Differentiable.fun_sum fun i _ => (qd h i).mul ((isModerateGrowthBoundedFunctional_hecke_iterate hb hh h i x).diff hH hb hG))
      (a := d.ρ + 1) (fun t ht => ?_) s
    have := congrFun (q_eis hA hf h (lt1 ht) hfW m _ (qz h t f hfW).1) x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    simp only [right t ht, hh.heckeOperator_iterate_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm _ (D t), ← Finset.mul_sum,
      this, mul_zero]
  have q2 := q_eis hA hf h hs' wW m _ (qz h s w wW).2
  have q3 : ∑ i ∈ Finset.range m, q h i s • (d.R h)^[i] φ = 0 := by
    have : ∀ i, (d.R h)^[i] φ = (d.R h)^[i] (Et s) - (d.R h)^[i] (d.EisensteinSum (d.flatSection (-s) w)) := fun i => by
      rw [hφ, sub_eq_add_neg, ← neg_one_smul ℂ, hh.heckeOperator_iterate_add h i (hb.C_le (hC s).1)
        (d.𝒢.smul_mem _ (hb.C_le eC)), hh.heckeOperator_iterate_smul, neg_one_smul, sub_eq_add_neg]
    simp only [this, smul_sub, Finset.sum_sub_distrib, q1, q2, sub_self]
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  set χ := ∑ i ∈ Finset.range m, (-(q h 0 s)⁻¹ * q h (i + 1) s) • (d.R h)^[i] φ with hχ
  have χE : d.InWeightedL2 (max r₁ r₂) χ :=
    (d.WeightedFunctionSubmodule (max r₁ r₂)).sum_mem fun i _ => (d.WeightedFunctionSubmodule _).smul_mem _ (hh.iterate_E h i φE)
  have Rχ : d.R h χ = φ := by
    rw [hχ, hh.sum h _ _ fun i _ => d.𝒢.smul_mem _ (hh.hecke_iterate_mem_ambientSpace h i (hb.C_le φE.1))]
    simp only [hh.smul, ← Function.iterate_succ_apply' (d.R h), mul_smul, ← Finset.smul_sum]
    rw [Finset.sum_range_succ', add_eq_zero_iff_eq_neg] at q3
    simp only [Nat.succ_eq_add_one]
    rw [q3, Function.iterate_zero_apply, neg_smul, smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ q0, one_smul]
  rw [← sub_eq_zero, ← hφ, ← Rχ]
  refine h54 X d hf s (by linarith) (D s • f - d.flatSection (-s) (d.IntertwiningOperator (d.flatSection (-s) w)))
    (d.𝒲.sub_mem (d.𝒲.smul_mem _ hfW) (Submodule.mem_sup_left (hf.bruhat.M₂ _ hs' w w2))) h _ χ χE
    (fun j hj => ?_) ?_ fun c hc => ?_
  · rw [Rχ, hφ, hb.constantTerm_sub j (hC s).1 eC, cQ hs' w wW j hj, sub_zero]
    funext x
    exact ent_zero ((hb.isModerateGrowthBoundedFunctional_constantTerm j x).diff hH hb hG) (a := d.ρ + 1) (fun t ht => by
      simp only [right t ht, constantTerm_smul₂, cQ (lt1 ht) f hfW j hj, smul_zero, Pi.zero_apply]) s
  · rw [Rχ, hφ, hb.constantTerm_sub _ (hC s).1 eC, cP hs' w wW, sub_eq_iff_eq_add.1 hP, sub_eq_add_neg (D s • f),
      ← neg_one_smul ℂ (d.flatSection (-s) (d.IntertwiningOperator _)), flatSection_add, flatSection_smul, flatSection_smul, flatSection_flatSection, add_neg_cancel, flatSection_zero,
      neg_one_smul]
    abel
  · have i1 : d.ip (Et s) c = 0 := ent_zero ((hb.isModerateGrowthBoundedFunctional_peterssonInner hc).diff hH hb hG) (a := d.ρ + 1) (fun t ht => by
      simp only [right t ht, peterssonInner_smul_left, hf.bruhat.unfoldingOrthogonalCusp t (lt1 ht) f hfW c hc, mul_zero]) s
    rw [Rχ, hφ, sub_eq_add_neg, ← neg_one_smul ℂ, hb.peterssonInner_add_left (hC s).1 b₁ (d.𝒞.smul_mem _ eC) (b₂.smul _) hc,
      peterssonInner_smul_left, i1, hf.bruhat.unfoldingOrthogonalCusp _ hs' w wW c hc, mul_zero, add_zero]
end EisensteinContinuation
end
end
