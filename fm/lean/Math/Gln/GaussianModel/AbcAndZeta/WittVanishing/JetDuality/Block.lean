import Gln.ForMathlib.Polynomial.BinomialModPrime
import Gln.ForMathlib.WittJet.PolynomialMap
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open MvPolynomial

noncomputable section

namespace WittJet

variable {ι : Type*} (p : ℕ) {K : Type*} [Field K] (dep : ι → ℕ)

def blockDepth (β : WittIndex dep) : ℕ := β.2 + 1

instance (β : WittIndex dep) : NeZero (blockDepth dep β) := ⟨Nat.succ_ne_zero _⟩

variable {dep}

theorem blockDepth_le (β : WittIndex dep) : blockDepth dep β ≤ dep β.1 := β.2.isLt

variable {p}

theorem weight_nonneg (I : WittIndex dep →₀ ℕ) : 0 ≤ I.weight (normalizedWeight p) :=
  coordWeight_nonneg (baseWeight_nonneg zero_le_one) I

variable [Fact p.Prime]

theorem normalizedWeight_pos (v : WittIndex dep) : 0 < normalizedWeight p v := by
  simp [coordWeight, baseWeight, NeZero.pos p]

theorem pow_mul_normalizedWeight (v : WittIndex dep) :
    p ^ (v.2.rev : ℕ) * normalizedWeight p v = 1 := by
  have depth_eq : dep v.1 - 1 = v.2.rev + v.2 := by grind
  have p_ne : (p : ℝ) ≠ 0 := NeZero.ne _
  simp [coordWeight, baseWeight, depth_eq, pow_add, field, -Fin.val_rev]

variable (p) in
abbrev lastPoint (β : WittIndex dep) : ℕ := p ^ (blockDepth dep β - 1)

variable {β : WittIndex dep} {I L : WittIndex dep →₀ ℕ}

local notation "wt" => Finsupp.weight (normalizedWeight p (dep := dep))

section

variable [DecidableEq ι] (β) (w : ι → WittVector p K) (s : K)

local notation "τ" => translate (K := K) dep w

def substitute : JetRing K dep →ₐ[K] JetRing K dep := aeval (Function.update X β (C s))

def updateCoord : ι → WittVector p K :=
  Function.update w β.1 (.mk p (Function.update (w β.1).coeff β.2 s))

variable (p) in
abbrev axisPoint : ι → WittVector p K := updateCoord β 0 s

variable {β}

omit [Fact p.Prime] in
theorem eval_updateCoord :
    eval K dep (updateCoord β w s) = (eval K dep w).comp (substitute β s) := by
  obtain ⟨l, i⟩ := β
  ext ⟨l', j⟩
  obtain rfl | ne := eq_or_ne l' l
  · by_cases eq : j = i <;> simp [updateCoord, substitute, eq, Fin.val_inj]
  · simp [updateCoord, substitute, ne]

theorem axisPoint_one [CharP K p] : axisPoint p β (1 : K) β.1 = lastPoint p β := by
  ext j
  obtain rfl | ne := eq_or_ne j β.2
  · simp [updateCoord, lastPoint, blockDepth, WittVector.coeff_p_pow]
  · simp [updateCoord, blockDepth, WittVector.coeff_p_pow_eq_zero, ne]

theorem substitute_mem_supported {T G} (hG : G ∈ supported K T) :
    substitute β s G ∈ supported K (T \ {β}) := by
  refine Algebra.adjoin_le (S := (supported K _).comap (substitute β s)) ?_ hG
  rintro _ ⟨v, hv, rfl⟩
  by_cases eq : v = β <;> simp [substitute, eq, hv, mem_supported]

open WittVector (init tail select) in
theorem substitute_translate_X {v} (notAbove : ¬β < v) :
    substitute β s (τ (X v)) = τ (X v) - X v + Function.update X β (C s) v := by
  obtain ⟨l, j⟩ := v
  let x := genericWittPoint p K dep l
  let lower := (w l).map C + x.init j
  have tail_coeff (i) : (x.tail j).coeff i = if j ≤ i then x.coeff i else 0 := by
    simp [tail, select]
  have carry := calc τ (X ⟨l, j⟩)
    _ = (lower + x.tail j).coeff j := by
        rw [translate_eq_eval, eval_X, add_assoc, WittVector.init_add_tail]
    _ = lower.coeff j + (x.tail j).coeff j :=
        lower.coeff_add_of_forall_lt_coeff_eq_zero fun i lt => by simp [tail_coeff, lt]
    _ = lower.coeff j + X ⟨l, j⟩ := by
        rw [tail_coeff, if_pos le_rfl]
        simp [x, genericWittPoint]
  have init_fixed : (x.init j).map (substitute β s).toRingHom = x.init j := by
    ext1 i
    obtain lt | le := lt_or_ge i j
    · have coeff_eq : (x.init j).coeff i = X ⟨l, i, lt.trans j.2⟩ := by
        simp [x, init, select, genericWittPoint, lt, lt.trans j.2]
      have ne : ⟨l, i, lt.trans j.2⟩ ≠ β := fun eq => notAbove (eq ▸ Sigma.mk_lt_mk_iff.2 lt)
      simp [coeff_eq, substitute, ne]
    · have coeff_eq : (x.init j).coeff i = 0 := by simp [init, select, le.not_gt]
      simp [coeff_eq]
  have lower_fixed : lower.map (substitute β s).toRingHom = lower := by
    rw [map_add, init_fixed, add_left_inj]
    ext1 i
    simp
  calc substitute β s (τ (X ⟨l, j⟩))
    _ = substitute β s (lower.coeff j) + substitute β s (X ⟨l, j⟩) := by rw [carry, map_add]
    _ = lower.coeff j + Function.update X β (C s) ⟨l, j⟩ :=
        congrArg₂ _ congr(($lower_fixed).coeff j) (aeval_X ..)
    _ = _ := by rw [carry, add_sub_cancel_right]

theorem substitute_translate_monomial (top : ∀ v ∈ L.support, ¬β < v) :
    substitute β s (τ (monomial L 1)) =
      (τ (X β) - X β + C s) ^ L β * τ (monomial (L.erase β) 1) := by
  have rest : substitute β s (τ (monomial (L.erase β) 1)) = τ (monomial (L.erase β) 1) := by
    simp only [monomial_eq, map_one, one_mul, map_finsuppProd, map_pow]
    refine Finsupp.prod_congr fun v hv => ?_
    obtain ⟨ne, mem⟩ : v ≠ β ∧ v ∈ L.support := by simpa using hv
    simp [substitute_translate_X w s (top v mem), ne]
  conv_lhs => rw [← L.single_add_erase β, monomial_single_add]
  simp [substitute_translate_X w s (lt_irrefl β), rest]

end

variable (p K) in
def supportedWeightLE (T : Set (WittIndex dep)) (c : ℝ) : Submodule K (JetRing K dep) :=
  (supported K T).toSubmodule ⊓ normalizedWeightLE p K dep 1 c

variable {T : Set (WittIndex dep)} {c : ℝ} {G : JetRing K dep}

omit [Fact p.Prime] in
theorem mem_supportedWeightLE :
    G ∈ supportedWeightLE p K T c ↔ ∀ I ∈ G.support, (∀ v ∈ I.support, v ∈ T) ∧ wt I ≤ c := by
  simp only [supportedWeightLE, Submodule.mem_inf, Subalgebra.mem_toSubmodule, mem_supported,
    mem_weightLE, Set.subset_def, Finset.mem_coe, mem_vars_iff_mem_support]
  grind

omit [Fact p.Prime] in
theorem monomial_mem_supportedWeightLE :
    monomial I 1 ∈ supportedWeightLE p K T c ↔ (∀ v ∈ I.support, v ∈ T) ∧ wt I ≤ c := by
  classical
  simp [mem_supportedWeightLE, support_monomial]

theorem translate_mem_supportedWeightLE (lower : IsLowerSet T) (w : ι → WittVector p K)
    (hG : G ∈ supportedWeightLE p K T c) : translate dep w G ∈ supportedWeightLE p K T c :=
  ⟨translate_mem_supported lower hG.1 w,
    translate_mem_weightLE (baseWeight_nonneg zero_le_one) w hG.2⟩

theorem _root_.Finsupp.weight_erase {σ : Type*} (w : σ → ℝ) (I : σ →₀ ℕ) (v) :
    (I.erase v).weight w = I.weight w - I v * w v := by
  rw [eq_sub_iff_add_eq', ← nsmul_eq_mul, ← Finsupp.weight_single, ← map_add, I.single_add_erase]

omit [Fact p.Prime] in
theorem mul_normalizedWeight_le (I : WittIndex dep →₀ ℕ) : I β * normalizedWeight p β ≤ wt I := by
  simpa [Finsupp.weight_erase] using weight_nonneg (p := p) (I.erase β)

variable (K) in
theorem exists_choose_ne_zero [CharP K p] {a : ℕ} (hc : c ∈ Set.Icc 0 (p ^ (a + 1) - 1 : ℝ))
    (β : WittIndex dep) : ∃ H : ℕ, (∀ i ≤ H, (H.choose i : K) ≠ 0) ∧
      H * normalizedWeight p β ∈ Set.Icc c (c + p ^ a) := by
  set u := normalizedWeight p β
  have u_pos : 0 < u := normalizedWeight_pos β
  have u_le : u ≤ 1 :=
    (le_mul_of_one_le_left u_pos.le (mod_cast NeZero.one_le)).trans_eq (pow_mul_normalizedWeight β)
  have pos : (0 : ℝ) < p ^ a := mod_cast NeZero.pos _
  let h := ⌈(c + u) / p ^ a⌉₊
  have lower : c + u ≤ h * p ^ a := (div_le_iff₀ pos).1 (Nat.le_ceil _)
  have upper : h * p ^ a ≤ c + u + p ^ a := by
    grw [(Nat.ceil_lt_add_one (by positivity [hc.1])).le, add_one_mul, div_mul_cancel₀ _ pos.ne']
  have le : h ≤ p := Nat.ceil_le.2 ((div_le_iff₀ pos).2 (by linarith [hc.2, pow_succ' (p : ℝ) a]))
  obtain ⟨H, hH⟩ : ∃ H, H + 1 = h * p ^ (a + β.2.rev) :=
    Nat.exists_add_one_eq.2 (by positivity [NeZero.pos p, hc.1])
  have weight : (H + 1) * u = h * p ^ a := by
    simpa [u, pow_add, mul_assoc, pow_mul_normalizedWeight, -Fin.val_rev] using congr($hH * u)
  refine ⟨H, fun i hi => ?_, by linarith, by linarith⟩
  exact mt (CharP.cast_eq_zero_iff K p _).1 (Nat.not_dvd_choose_of_add_one_eq le hH hi)

end WittJet
