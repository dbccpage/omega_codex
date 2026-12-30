import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.StrongMultiplicityOne.Orthogonality
open NumberField Filter RamanujanSelberg Matrix MeasureTheory
open scoped ComplexConjugate InnerProductSpace
noncomputable section
namespace GeneralLinearForms.MultOne
variable {k : Type} [Field k] [NumberField k] {n : ℕ}
open GeneralLinearForms.RankinSelbergDefinitions (AdelicBoundedContinuous RightTranslationOperator₂ IsCuspidalFunction₂ IsInvariantRationalUnipotentFromRow Lev IsModulus₂ AdeleTopologyProperties IsChar)
open GeneralLinearForms.ConverseTheoremPreliminaries (IsPositiveScalarInvariant mu0 cv)
open GeneralLinearForms.GodementJacquet (ip n2)
open GeneralLinearForms.ClassicalMaassForms (Good tw)
variable [AdeleTopologyProperties k]

namespace BipolarTranslateSpan
open TranslateOrthogonality
theorem hb {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (S : Submodule ℂ E) (x : E)
    (h : ∀ l : E →L[ℂ] ℂ, (∀ s ∈ S, l s = 0) → l x = 0) : x ∈ closure (S : Set E) := by
  by_contra hx
  have : IsClosed (S.topologicalClosure : Set E) := S.isClosed_topologicalClosure
  have h0 : S.topologicalClosure.mkQ x ≠ 0 := fun e => hx ((Submodule.Quotient.mk_eq_zero _).1 e)
  obtain ⟨l, hl⟩ := SeparatingDual.exists_ne_zero (R := ℂ) h0
  refine hl (h (l.comp ⟨S.topologicalClosure.mkQ, continuous_quot_mk⟩) fun s hs => ?_)
  have : S.topologicalClosure.mkQ s = 0 := (Submodule.Quotient.mk_eq_zero _).2 (S.le_topologicalClosure hs)
  show l (S.topologicalClosure.mkQ s) = 0
  rw [this, map_zero]
def boundedTranslateSpan (A : Set (AdelicBoundedContinuous k n)) : Submodule ℂ (AdelicBoundedContinuous k n) := Submodule.span ℂ {w | ∃ a ∈ A, ∃ y, w = RightTranslationOperator₂ y a}
theorem coe_mem_gen_of_mem_boundedTranslateSpan {A : Set (AdelicBoundedContinuous k n)} {u : AdelicBoundedContinuous k n} (h : u ∈ boundedTranslateSpan A) : ⇑u ∈ gen (fns A) := by
  induction h using Submodule.span_induction with
  | mem x hx => obtain ⟨a, ha, y, rfl⟩ := hx; exact Submodule.subset_span ⟨a, ⟨a, ha, rfl⟩, y, rfl⟩
  | zero => exact Submodule.zero_mem _
  | add x y _ _ a b => exact Submodule.add_mem _ a b
  | smul c x _ a => exact Submodule.smul_mem _ c a
theorem exists_mem_boundedTranslateSpan_coe_eq {A : Set (AdelicBoundedContinuous k n)} {u : G k n → ℂ} (h : u ∈ gen (fns A)) : ∃ u' ∈ boundedTranslateSpan A, ⇑u' = u := by
  induction h using Submodule.span_induction with
  | mem x hx => obtain ⟨_, ⟨a, ha, rfl⟩, y, rfl⟩ := hx; exact ⟨RightTranslationOperator₂ y a, Submodule.subset_span ⟨a, ha, y, rfl⟩, rfl⟩
  | zero => exact ⟨0, Submodule.zero_mem _, rfl⟩
  | add x y _ _ a b => obtain ⟨x, a, rfl⟩ := a; obtain ⟨y, b, rfl⟩ := b; exact ⟨x + y, Submodule.add_mem _ a b, rfl⟩
  | smul c x _ a => obtain ⟨x, a, rfl⟩ := a; exact ⟨c • x, Submodule.smul_mem _ c a, rfl⟩
theorem boundedTranslateSpan_subset {A V : Set (AdelicBoundedContinuous k n)} (hV : IsCarrierOfGoodSubmodule V) (hA : A ⊆ V) {u : AdelicBoundedContinuous k n} (h : u ∈ boundedTranslateSpan A) : u ∈ V := by
  obtain ⟨P, hP, rfl⟩ := hV
  refine (Submodule.span_le.2 ?_ : boundedTranslateSpan A ≤ P) h
  rintro _ ⟨a, ha, y, rfl⟩; exact hP.2.1 a (hA ha) y
theorem approx {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (T : AdelicBoundedContinuous k n →ₗ[ℂ] E) {A : Set (AdelicBoundedContinuous k n)} {w : AdelicBoundedContinuous k n}
    (hT : ∀ l : E →L[ℂ] ℂ, ∃ Λ : AdelicBoundedContinuous k n →L[ℂ] ℂ, Reg Λ ∧ ∀ w, Λ w = l (T w))
    (hw : ∀ Λ, Reg Λ → (∀ a ∈ A, cf Λ a = 0) → Λ w = 0) {ε : ℝ} (hε : 0 < ε) : ∃ u ∈ boundedTranslateSpan A, ‖T (u - w)‖ < ε := by
  have := hb ((boundedTranslateSpan A).map T) (T w) fun l hl => by
    obtain ⟨Λ, r, e⟩ := hT l
    rw [← e]
    refine hw Λ r fun a ha => funext fun y => ?_
    rw [cf, e]
    exact hl _ ⟨_, Submodule.subset_span ⟨a, ha, y, rfl⟩, rfl⟩
  obtain ⟨_, ⟨u, hu, rfl⟩, d⟩ := Metric.mem_closure_iff.1 this ε hε
  exact ⟨u, hu, by rwa [map_sub, ← dist_eq_norm, dist_comm]⟩
theorem exists_convolution₂ {M} {α : G k n → ℝ} (h : KernelsHeckeCharacters.Ker M α) (w : AdelicBoundedContinuous k n) : ∃ w' : AdelicBoundedContinuous k n, ⇑w' = cv α w ∧
    (∀ P, Good P → w ∈ P → w' ∈ P) ∧ ∀ Λ, Reg Λ → cf Λ w' = cv α (cf Λ w) := by
  have c : Continuous fun y => (α y : ℂ) := Complex.continuous_ofReal.comp h.cont
  have s : HasCompactSupport fun y => (α y : ℂ) := h.cpt.comp_left (g := fun x : ℝ => (x : ℂ)) rfl
  refine ⟨GeneralLinearForms.Proofs₂.GlobalArchimedeanVectors_cjC.cb (c.integrable_of_hasCompactSupport s) measurable_id w, rfl,
    fun P hP hw => hP.2.2 w hw _ c s _ fun _ => rfl, fun Λ r => funext ((r w).2 _ c s _ fun _ => rfl)⟩
theorem partA (hn : 0 < n) {V : Set (AdelicBoundedContinuous k n)} (hZ : V ⊆ CentralInvariantCuspForms) (hV : IsCarrierOfGoodSubmodule V) (Λ : AdelicBoundedContinuous k n →L[ℂ] ℂ) (r : Reg Λ) (h : ∃ w ∈ V, Λ w ≠ 0) :
    ∃ M α, KernelsHeckeCharacters.Ker M α ∧ ∃ p ∈ V, p ≠ 0 ∧ ∀ w ∈ V, ip w p = cv α (cv α (cf Λ w)) 1 := by
  obtain ⟨P, hP, rfl⟩ := hV
  obtain ⟨w₀, h₀, hΛ⟩ := h
  obtain ⟨M, α, -, b, c⟩ := exists_kernel_conv_three_ne_zero (cf Λ w₀) 1 (r w₀).1 (by rwa [matrixCoeff_one])
  obtain ⟨p, hp, e⟩ := GeneralLinearForms.Main.Top.global_archimedean_vectors_aux_two k n M α P Λ hn b hP.1 fun w hw =>
    have ⟨w', e, m, _⟩ := exists_convolution₂ b w
    ⟨(hZ hw).1, (hZ hw).2, w', m P hP hw, e⟩
  have key : ∀ w ∈ P, ip w p = cv α (cv α (cf Λ w)) 1 := fun w hw => by
    obtain ⟨w1, e1, -, r1⟩ := exists_convolution₂ b w
    obtain ⟨w2, e2, -, r2⟩ := exists_convolution₂ b w1
    rw [e w hw w2 (by rw [e2, e1]), ← matrixCoeff_one, r2 Λ r, r1 Λ r]
  refine ⟨M, α, b, p, hp, fun h0 => c ?_, key⟩
  obtain ⟨w1, -, m, r1⟩ := exists_convolution₂ b w₀
  rw [← r1 Λ r, ← key w1 (m P hP h₀), h0, inner_coe_zero_right]
section
variable [IsFiniteMeasure (mu0 k n)]
theorem inn (D : Lp ℂ 2 (mu0 k n)) (w : AdelicBoundedContinuous k n) : ⟪D, BoundedContinuousFunction.toLp 2 (mu0 k n) ℂ w⟫_ℂ = ip w D := by
  rw [L2.inner_def, ip]
  refine integral_congr_ae ((BoundedContinuousFunction.coeFn_toLp 2 (mu0 k n) ℂ w).mono fun x hx => ?_)
  simp only [hx, RCLike.inner_apply]
theorem ipJ (w w' : AdelicBoundedContinuous k n) : ip w w' = ⟪BoundedContinuousFunction.toLp 2 (mu0 k n) ℂ w', BoundedContinuousFunction.toLp 2 (mu0 k n) ℂ w⟫_ℂ := by
  rw [inn, ip, ip]
  refine integral_congr_ae ((BoundedContinuousFunction.coeFn_toLp 2 (mu0 k n) ℂ w').mono fun x hx => ?_)
  simp only [hx]
theorem n2J (w : AdelicBoundedContinuous k n) : n2 w = ‖BoundedContinuousFunction.toLp 2 (mu0 k n) ℂ w‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← inner_self_eq_normSq, ipJ, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
theorem cs (w w' : AdelicBoundedContinuous k n) : ‖ip w w'‖ ^ 2 ≤ n2 w' * n2 w := by
  rw [ipJ, n2J, n2J, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
end
end BipolarTranslateSpan
open TranslateOrthogonality BipolarTranslateSpan in
theorem bipolarKernelExistence_of_regularity (hn : 0 < n) (hr : St_reg k n) (_hp : St_perp k n) : BipolarKernelExistence k n := by
  refine fun V hZ hV => ⟨partA hn hZ hV, fun A hA h0 w hw => ?_⟩
  have kill : ∀ Λ, Reg Λ → (∀ a ∈ A, cf Λ a = 0) → Λ w = 0 := fun Λ r h => by
    by_contra hne
    obtain ⟨M, α, -, p, hp, p0, e⟩ := partA hn hZ hV Λ r ⟨w, hw, hne⟩
    refine p0 (h0 ⟨hp, hZ hp, fun a ha => orth_symm hn (hZ (hA ha)) (hZ hp) fun y => ?_⟩)
    have : cf Λ (RightTranslationOperator₂ y a) = 0 := funext fun g => by rw [cf_rightTranslate, h a ha]; rfl
    rw [e _ (rightTranslate_mem_of_isCarrierOfGoodSubmodule hV (hA ha) y), this]
    simp [cv]
  refine ⟨kill, fun C hC ε hε => ?_, fun ε hε => ?_⟩
  · have : CompactSpace C := isCompact_iff_compactSpace.1 hC
    obtain ⟨u, hu, d⟩ := approx (E := C(C, ℂ)) ⟨⟨fun w => w.toContinuousMap.restrict C, fun _ _ => rfl⟩, fun _ _ => rfl⟩ (hr.2.1 C) kill hε
    exact ⟨u, coe_mem_gen_of_mem_boundedTranslateSpan hu, fun g hg => lt_of_le_of_lt (ContinuousMap.norm_coe_le_norm ((u - w).toContinuousMap.restrict C) (⟨g, hg⟩ : C)) d⟩
  · have := fin (k := k) hn
    obtain ⟨u, hu, d⟩ := approx (BoundedContinuousFunction.toLp 2 (mu0 k n) ℂ).toLinearMap (fun l => by
      obtain ⟨D, rfl⟩ := (InnerProductSpace.toDual ℂ _).surjective l
      obtain ⟨Λ, r, e⟩ := reg_ip' hn hr D ((Lp.memLp D).integrable one_le_two)
      exact ⟨Λ, r, fun w => by rw [e, ← inn]; rfl⟩) kill (Real.sqrt_pos.2 hε)
    refine ⟨u, coe_mem_gen_of_mem_boundedTranslateSpan hu, ?_⟩
    show n2 ⇑(u - w) < ε
    rw [n2J]
    exact (Real.lt_sqrt (norm_nonneg _)).1 d

end GeneralLinearForms.MultOne
