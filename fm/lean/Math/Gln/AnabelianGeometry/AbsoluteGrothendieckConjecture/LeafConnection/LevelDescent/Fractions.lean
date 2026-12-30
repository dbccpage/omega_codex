import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.LevelZeroModule.Specialisation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.Collected

set_option autoImplicit false

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelDescent
open AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] {m : ℕ}

structure isUltrametricMulNormOn (O : Subring (PS m CC)) (ν : PS m CC → ℝ) : Prop where
  nn : ∀ f, 0 ≤ ν f
  mul : ∀ f ∈ O, ∀ g ∈ O, ν (f * g) = ν f * ν g
  add : ∀ f ∈ O, ∀ g ∈ O, ν (f + g) ≤ max (ν f) (ν g)
  neg : ∀ f, ν (-f) = ν f
  pos : ∀ f ∈ O, f ≠ 0 → 0 < ν f
  zero : ν 0 = 0

def isBoundedFraction (O : Subring (PS m CC)) (ν : PS m CC → ℝ) (x : LeafSeriesFractionField m CC) (K : ℝ) : Prop :=
  ∃ f g : PS m CC, f ∈ O ∧ g ∈ O ∧ g ≠ 0 ∧ x * ik g = ik f ∧ ν f ≤ K * ν g

variable {O : Subring (PS m CC)} {ν : PS m CC → ℝ}

theorem isBoundedFraction_neg (V : isUltrametricMulNormOn O ν) {x : LeafSeriesFractionField m CC} {K : ℝ} (h : isBoundedFraction O ν x K) : isBoundedFraction O ν (-x) K := by
  obtain ⟨f, g, hf, hg, g0, e, b⟩ := h
  exact ⟨-f, g, O.neg_mem hf, hg, g0, by rw [map_neg, neg_mul, e], by rwa [V.neg]⟩

theorem ultrametricMulNorm_one (V : isUltrametricMulNormOn O ν) : ν 1 = 1 := by
  have h1 := V.mul 1 O.one_mem 1 O.one_mem
  have h2 := V.pos 1 O.one_mem one_ne_zero
  rw [mul_one] at h1
  exact mul_left_cancel₀ h2.ne' (by rw [← h1, mul_one])

theorem ultrametricMulNorm_pow (V : isUltrametricMulNormOn O ν) {f : PS m CC} (hf : f ∈ O) (n : ℕ) : ν (f ^ n) = ν f ^ n := by
  induction n with
  | zero => simpa using ultrametricMulNorm_one V
  | succ n ih => rw [pow_succ, V.mul _ (O.pow_mem hf n) _ hf, ih, pow_succ]

theorem nonneg_of_isBoundedFraction (V : isUltrametricMulNormOn O ν) {x : LeafSeriesFractionField m CC} {K : ℝ} (h : isBoundedFraction O ν x K) : 0 ≤ K := by
  obtain ⟨f, g, -, hg, g0, -, b⟩ := h
  exact nonneg_of_mul_nonneg_left ((V.nn f).trans b) (V.pos g hg g0)

theorem isBoundedFraction_mono (V : isUltrametricMulNormOn O ν) {x : LeafSeriesFractionField m CC} {K K' : ℝ} (h : isBoundedFraction O ν x K) (hK : K ≤ K') :
    isBoundedFraction O ν x K' := by
  obtain ⟨f, g, hf, hg, g0, e, b⟩ := h
  exact ⟨f, g, hf, hg, g0, e, b.trans (mul_le_mul_of_nonneg_right hK (V.nn g))⟩

theorem fraction_bound_toFraction (V : isUltrametricMulNormOn O ν) {f : PS m CC} (hf : f ∈ O) {K : ℝ} (hK : ν f ≤ K) : isBoundedFraction O ν (ik f) K :=
  ⟨f, 1, hf, O.one_mem, one_ne_zero, by simp, by rwa [ultrametricMulNorm_one V, mul_one]⟩

theorem isBoundedFraction_zero (V : isUltrametricMulNormOn O ν) {K : ℝ} (hK : 0 ≤ K) : isBoundedFraction O ν 0 K := by
  simpa using fraction_bound_toFraction V O.zero_mem (K := K) (by rwa [V.zero])

theorem isBoundedFraction_of_mul_eq (V : isUltrametricMulNormOn O ν) {x : LeafSeriesFractionField m CC} {f g : PS m CC} (hf : f ∈ O) (hg : g ∈ O) (g0 : g ≠ 0)
    (e : x * ik g = ik f) : isBoundedFraction O ν x (ν f / ν g) :=
  ⟨f, g, hf, hg, g0, e, by rw [div_mul_cancel₀ _ (V.pos g hg g0).ne']⟩

theorem isBoundedFraction_div (V : isUltrametricMulNormOn O ν) {f g : PS m CC} (hf : f ∈ O) (hg : g ∈ O) (g0 : g ≠ 0) :
    isBoundedFraction O ν (ik f / ik g) (ν f / ν g) := isBoundedFraction_of_mul_eq V hf hg g0 (div_mul_cancel₀ _ (toFraction_ne_zero g0))

theorem isBoundedFraction_mul (V : isUltrametricMulNormOn O ν) {x y : LeafSeriesFractionField m CC} {K L : ℝ} (h : isBoundedFraction O ν x K) (h' : isBoundedFraction O ν y L) :
    isBoundedFraction O ν (x * y) (K * L) := by
  have hK := nonneg_of_isBoundedFraction V h
  obtain ⟨f, g, hf, hg, g0, e, b⟩ := h
  obtain ⟨f', g', hf', hg', g0', e', b'⟩ := h'
  refine ⟨f * f', g * g', O.mul_mem hf hf', O.mul_mem hg hg', mul_ne_zero g0 g0', ?_, ?_⟩
  · rw [map_mul, map_mul, ← e, ← e']; ring
  · rw [V.mul _ hf _ hf', V.mul _ hg _ hg']
    calc ν f * ν f' ≤ (K * ν g) * (L * ν g') := mul_le_mul b b' (V.nn _) (mul_nonneg hK (V.nn _))
      _ = _ := by ring

theorem isBoundedFraction_add (V : isUltrametricMulNormOn O ν) {x y : LeafSeriesFractionField m CC} {K : ℝ} (h : isBoundedFraction O ν x K) (h' : isBoundedFraction O ν y K) :
    isBoundedFraction O ν (x + y) K := by
  obtain ⟨f, g, hf, hg, g0, e, b⟩ := h
  obtain ⟨f', g', hf', hg', g0', e', b'⟩ := h'
  refine ⟨f * g' + f' * g, g * g', O.add_mem (O.mul_mem hf hg') (O.mul_mem hf' hg), O.mul_mem hg hg',
    mul_ne_zero g0 g0', ?_, ?_⟩
  · rw [map_add, map_mul, map_mul, map_mul, ← e, ← e']; ring
  · refine (V.add _ (O.mul_mem hf hg') _ (O.mul_mem hf' hg)).trans (max_le ?_ ?_)
    · rw [V.mul _ hf _ hg', V.mul _ hg _ hg', ← mul_assoc]
      exact mul_le_mul_of_nonneg_right b (V.nn _)
    · rw [V.mul _ hf' _ hg, V.mul _ hg _ hg', mul_comm (ν g), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right b' (V.nn _)

theorem isBoundedFraction_sub (V : isUltrametricMulNormOn O ν) {x y : LeafSeriesFractionField m CC} {K : ℝ} (h : isBoundedFraction O ν x K) (h' : isBoundedFraction O ν y K) :
    isBoundedFraction O ν (x - y) K := by
  rw [sub_eq_add_neg]; exact isBoundedFraction_add V h (isBoundedFraction_neg V h')

theorem isBoundedFraction_sum (V : isUltrametricMulNormOn O ν) {ι : Type} (s : Finset ι) (x : ι → LeafSeriesFractionField m CC) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ i ∈ s, isBoundedFraction O ν (x i) K) : isBoundedFraction O ν (∑ i ∈ s, x i) K :=
  Finset.sum_induction x (fun y => isBoundedFraction O ν y K) (fun _ _ => isBoundedFraction_add V) (isBoundedFraction_zero V hK) h

theorem Fr_indep (V : isUltrametricMulNormOn O ν) {x : LeafSeriesFractionField m CC} {K : ℝ} (h : isBoundedFraction O ν x K) {f g : PS m CC} (hf : f ∈ O)
    (hg : g ∈ O) (e : x * ik g = ik f) : ν f ≤ K * ν g := by
  obtain ⟨f', g', hf', hg', g0, e', b⟩ := h
  have h1 : f * g' = f' * g := toFraction_injective₂ (by rw [map_mul, map_mul, ← e, ← e']; ring)
  have h2 := congrArg ν h1
  rw [V.mul _ hf _ hg', V.mul _ hf' _ hg] at h2
  refine le_of_mul_le_mul_right ?_ (V.pos g' hg' g0)
  rw [h2, mul_right_comm]
  exact mul_le_mul_of_nonneg_right b (V.nn _)

theorem exists_uniform_boundedFraction (V : isUltrametricMulNormOn O ν) {ι : Type} [Fintype ι] (x : ι → LeafSeriesFractionField m CC) (h : ∀ i, ∃ K, isBoundedFraction O ν (x i) K) :
    ∃ K, 0 ≤ K ∧ ∀ i, isBoundedFraction O ν (x i) K := by
  choose K hK using h
  exact ⟨∑ i, K i, Finset.sum_nonneg fun i _ => nonneg_of_isBoundedFraction V (hK i), fun i => isBoundedFraction_mono V (hK i)
    (Finset.single_le_sum (fun i _ => nonneg_of_isBoundedFraction V (hK i)) (Finset.mem_univ i))⟩

theorem boundedFraction_mulVec (V : isUltrametricMulNormOn O ν) {k : ℕ} {M : Matrix (Fin k) (Fin k) (LeafSeriesFractionField m CC)} {x : Fin k → LeafSeriesFractionField m CC} {c K : ℝ}
    (hM : ∀ i j, isBoundedFraction O ν (M i j) c) (hx : ∀ i, isBoundedFraction O ν (x i) K) (i : Fin k) :
    isBoundedFraction O ν (M.mulVec x i) (c * K) :=
  isBoundedFraction_sum V Finset.univ (fun j => M i j * x j) (mul_nonneg (nonneg_of_isBoundedFraction V (hM i i)) (nonneg_of_isBoundedFraction V (hx i))) fun j _ => isBoundedFraction_mul V (hM i j) (hx j)

theorem fraction_bound_fractionEuler (V : isUltrametricMulNormOn O ν) (w : Fin (m + 1) → ℤ) {c : ℝ} (hc : 0 ≤ c)
    (hE : ∀ f ∈ O, WeightedEulerOperator w f ∈ O ∧ ν (WeightedEulerOperator w f) ≤ c * ν f) {x : LeafSeriesFractionField m CC} {K : ℝ} (h : isBoundedFraction O ν x K) :
    isBoundedFraction O ν (EulerDerivationFractionField w x) (c * K) := by
  have hK := nonneg_of_isBoundedFraction V h
  have hx := h
  obtain ⟨f, g, hf, hg, g0, e, b⟩ := h
  have g1 := toFraction_ne_zero g0
  have e1 : EulerDerivationFractionField w x = ik (WeightedEulerOperator w f) / ik g - x * (ik (WeightedEulerOperator w g) / ik g) := by
    rw [fractionEuler_eq_quotient_rule w x f g g0 e, ← e]; field_simp
  have gp := V.pos g hg g0
  rw [e1]
  refine isBoundedFraction_sub V (isBoundedFraction_mono V (isBoundedFraction_div V (hE f hf).1 hg g0) ?_)
    (isBoundedFraction_mono V (isBoundedFraction_mul V hx (isBoundedFraction_div V (hE g hg).1 hg g0)) ?_)
  · rw [div_le_iff₀ gp, mul_assoc]
    exact (hE f hf).2.trans (mul_le_mul_of_nonneg_left b hc)
  · rw [mul_comm c]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ gp).2 (hE g hg).2) hK

theorem Fr_EK' (V : isUltrametricMulNormOn O ν) (w : Fin (m + 1) → ℤ) (hE : ∀ f ∈ O, WeightedEulerOperator w f ∈ O) {x : LeafSeriesFractionField m CC} {K : ℝ}
    (h : isBoundedFraction O ν x K) : ∃ K', isBoundedFraction O ν (EulerDerivationFractionField w x) K' := by
  obtain ⟨f, g, hf, hg, g0, e, -⟩ := h
  have g1 := toFraction_ne_zero g0
  refine ⟨_, isBoundedFraction_of_mul_eq V (O.sub_mem (O.mul_mem (hE f hf) hg) (O.mul_mem hf (hE g hg))) (O.pow_mem hg 2)
    (pow_ne_zero 2 g0) ?_⟩
  rw [fractionEuler_eq_quotient_rule w x f g g0 e, map_pow, div_mul_cancel₀ _ (pow_ne_zero 2 g1), map_sub, map_mul, map_mul]

theorem Fr_den {ι : Type} [Fintype ι] (x : ι → LeafSeriesFractionField m CC) (h : ∀ i, ∃ K, isBoundedFraction O ν (x i) K) :
    ∃ g ∈ O, g ≠ 0 ∧ ∃ f : ι → PS m CC, ∀ i, f i ∈ O ∧ x i * ik g = ik (f i) := by
  classical
  choose K f g hf hg g0 e b using h
  refine ⟨∏ i, g i, O.prod_mem fun i _ => hg i, Finset.prod_ne_zero_iff.2 fun i _ => g0 i,
    fun i => f i * ∏ j ∈ Finset.univ.erase i, g j, fun i => ⟨O.mul_mem (hf i) (O.prod_mem fun j _ => hg j), ?_⟩⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), map_mul, map_mul, ← e, mul_assoc]

theorem Fr_add' (V : isUltrametricMulNormOn O ν) {x y : LeafSeriesFractionField m CC} (h : ∃ K, isBoundedFraction O ν x K) (h' : ∃ K, isBoundedFraction O ν y K) :
    ∃ K, isBoundedFraction O ν (x + y) K := by
  obtain ⟨K, h⟩ := h
  obtain ⟨L, h'⟩ := h'
  exact ⟨max K L, isBoundedFraction_add V (isBoundedFraction_mono V h (le_max_left _ _)) (isBoundedFraction_mono V h' (le_max_right _ _))⟩

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelDescent
