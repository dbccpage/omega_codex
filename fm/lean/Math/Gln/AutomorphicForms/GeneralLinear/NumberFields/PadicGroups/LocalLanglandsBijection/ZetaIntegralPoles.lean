import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsBijection.TemperedParameters
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsBijection.InverseRoots
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.WhittakerModels.Spaces
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup)
open scoped Classical ComplexConjugate Topology TensorProduct

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties lastRow₄ up transposeInverse₃)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant SmN)
open GeneralLinearForms.Pairs
open GeneralLinearForms.Pairs.Equation (residueCardCpow_ne norm_residueCardCpow)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Cuspidal.UnitaryCharacterTheory (ip)

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Place v} {R : Family} {par : Map v t} {n m m' k : ℕ}

namespace ZetaIntegralPoles
variable {A : Space L n} {B : Space L m} {C : Space L k} {β β' : Multiset ℂ} {c c' s : ℂ} {a a' : ℕ} {d : Datum v n n}

theorem one_mem : (1 : ℂ → ℂ) ∈ laurent v := Submodule.subset_span ⟨0, funext fun s => zpow_zero _⟩
theorem pow_mem (j : ℕ) : (fun s => qs v s ^ j) ∈ laurent v := Submodule.subset_span ⟨j, funext fun s => zpow_natCast _ _⟩
theorem residueCardPow_zero : qs v 0 = 1 := by simp [qs]
theorem continuous_residueCardPow : Continuous (qs v) := continuous_neg.const_cpow (.inl Cell.q0)
theorem continuous_laurent {F} (h : F ∈ laurent v) : Continuous F := by
  induction h using Submodule.span_induction with
  | mem F h => obtain ⟨j, rfl⟩ := h; exact continuous_residueCardPow.zpow₀ j fun s => .inl (residueCardCpow_ne s)
  | zero => exact continuous_zero
  | add _ _ _ _ a b => exact a.add b
  | smul z _ _ a => exact a.const_smul z
theorem eul_cons (z : ℂ) (β : Multiset ℂ) (x : ℂ) : eulerFactorPolynomial (z ::ₘ β) x = (1 - z * x) * eulerFactorPolynomial β x := by simp [eulerFactorPolynomial]
theorem eul_eq_zero {x : ℂ} : eulerFactorPolynomial β x = 0 ↔ ∃ z ∈ β, z * x = 1 := by simp [eulerFactorPolynomial, sub_eq_zero, @eq_comm ℂ 1]
theorem norm_lastRow_diagPow (l : Fin (n + 1) → ℤ) : ‖lastRow₄ (diagPow L.ϖ l)‖ = q v ^ (-l (Fin.last n)) := by
  rw [← Cell.norm_pow L, ← Pi.norm_single (G := fun _ => kv v) (i := Fin.last n), lastRow_succ]
  congr; funext j; simp [diagPow, dg, diagonal_apply, Pi.single_apply, eq_comm]

theorem exists_ne {le : m ≤ n} (H : A.Equation B le β c a) (s : ℂ) : ∃ d ∈ A.pairData B, ∃ F, IsRatio L.μ L.ϖ n β (d.left le) F ∧ F s ≠ 0 := by
  by_contra! h
  have : laurent v ≤ LinearMap.ker (LinearMap.proj s) := H.2.2.left ▸ Submodule.span_le.2 fun F ⟨d, a, b⟩ => h d a F b
  simpa using this one_mem
theorem roots_le {le : k ≤ n} {le' : k ≤ m} (H : A.Equation C le β c a) (H' : B.Equation C le' β' c' a')
    (h : ∀ d' ∈ B.pairData C, ∃ d ∈ A.pairData C, zeta L.μ L.ϖ n (d.left le) = zeta L.μ L.ϖ m (d'.left le')) : β' ≤ β := by
  have Λ := s_laurent K v
  have (G) (hG : G ∈ laurent v) : ∃ F ∈ laurent v, ∀ s : ℂ, 0 < s.re → eulerFactorPolynomial β (qs v s) * G s = F s * eulerFactorPolynomial β' (qs v s) := by
    rw [← H'.2.2.left] at hG
    induction hG using Submodule.span_induction with
    | mem G hG =>
      obtain ⟨d', a, r'⟩ := hG
      obtain ⟨d, b, e⟩ := h d' a
      obtain ⟨F, -, r, -⟩ := H.2.2.equation d b
      exact ⟨F, r.1, fun s hs => by rw [r.2.2 s hs, r'.2.2 s hs, e]; ring⟩
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add _ _ _ _ a b =>
      obtain ⟨F, a, e⟩ := a
      obtain ⟨F', b, e'⟩ := b
      exact ⟨F + F', add_mem a b, fun s hs => by simp only [Pi.add_apply, mul_add, add_mul, e s hs, e' s hs]⟩
    | smul z _ _ a =>
      obtain ⟨F, a, e⟩ := a
      exact ⟨z • F, Submodule.smul_mem _ z a, fun s hs => by simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, mul_assoc, e s hs]⟩
  obtain ⟨F, a, e⟩ := this 1 one_mem
  exact Λ.dvd _ _ (fun z => (H'.2.1.small 0 z).1 rfl) F a (congrFun (Λ.same 0 _ (Λ.euler β).1 _ (Λ.mul _ a _ (Λ.euler β').1) fun s hs => by simpa using e s hs))

variable (L) in
def shell (d : Datum v n n) : Datum v n n := ⟨d.W, d.W', fun x => d.Φ x - d.Φ (L.ϖ⁻¹.val • x)⟩
theorem scaled_mem (h : d ∈ A.pairData A) : (⟨d.W, d.W', fun x => d.Φ (L.ϖ⁻¹.val • x)⟩ : Datum v n n) ∈ A.pairData A :=
  ⟨h.1, h.2.1, h.2.2.1.comp_continuous (continuous_const_smul _), h.2.2.2.comp_smul (Units.ne_zero _)⟩
theorem shell_mem (h : d ∈ A.pairData A) : shell L d ∈ A.pairData A := ⟨h.1, h.2.1, h.2.2.1.sub (scaled_mem h).2.2.1, h.2.2.2.sub (scaled_mem h).2.2.2⟩
theorem shell_zero : (shell L d).Φ 0 = 0 := by simp [shell]
theorem zeta_shell (h : d ∈ A.pairData A) (hs : 0 < s.re) : zeta L.μ L.ϖ n ((shell L d).left le_rfl) s = (1 - qs v s ^ n) * zeta L.μ L.ϖ n (d.left le_rfl) s := by
  obtain ⟨ω, a, b⟩ := A.centre
  have e := zeta_centre (L := L) d (b _ h.1) (b _ h.2.1) (z := L.ϖ⁻¹) (j := -1) (by simpa using Cell.norm_pow L (-1)) s
  have x := Space.converges_left le_rfl (shell_mem h)
  have y := Space.converges_left le_rfl (scaled_mem h)
  have := Zeta.add (Zeta.continuous_of_smooth_mod_unipotent x.1) (Zeta.continuous_of_smooth_mod_unipotent y.1) x.2 y.2 hs
  rw [show _ + _ = d.left le_rfl from funext fun g => by simp only [Pi.add_apply, left_self, shell]; ring] at this
  rw [mul_conj', a, mul_neg_one, _root_.zpow_neg, zpow_natCast] at e
  rw [ofReal_one, one_pow, one_mul, inv_mul_eq_iff_eq_mul₀ (pow_ne_zero n (residueCardCpow_ne s))] at e
  linear_combination -this - e
theorem left_shell (w : GLv v n → ℂ) (r : ℝ) : (shell L ⟨w, star w, fun x => if ‖x‖ ≤ r then 1 else 0⟩).left le_rfl =
    fun g => ((if ‖lastRow₄ g‖ ≤ r ∧ r < q v * ‖lastRow₄ g‖ then ‖w g‖ ^ 2 else 0 : ℝ) : ℂ) := funext fun g => by
  have : ‖lastRow₄ g‖ ≤ q v * ‖lastRow₄ g‖ := le_mul_of_one_le_left (norm_nonneg _) one_lt_q.le
  simp only [left_self, shell, norm_smul, Units.val_inv_eq_inv_val, norm_inv, norm_unif L.unif, inv_inv, ← not_le]
  by_cases h : q v * ‖lastRow₄ g‖ ≤ r
  · simp [h, this.trans h]
  · by_cases h' : ‖lastRow₄ g‖ ≤ r <;> simp [h, h', mul_conj']

theorem one_mem_roots {w} (hw : w ∈ A.W) (h1 : w 1 ≠ 0) {r : ℝ} (hr : 1 ≤ r) {F} (hF : F ∈ laurent v)
    (h : ∀ s : ℂ, 0 < s.re → F s = eulerFactorPolynomial β (qs v s) * zeta L.μ L.ϖ n (Datum.left ⟨w, star w, fun x => if ‖x‖ ≤ r then 1 else 0⟩ le_rfl) s) : 1 ∈ β := by
  have hd := Space.mk_mem hw hw (test_ball (one_pos.trans_le hr)).1 (test_ball (one_pos.trans_le hr)).2
  have x := Space.converges_left le_rfl (shell_mem hd)
  have y := Space.converges_left le_rfl hd
  have z := fun s => zeta_shell (s := s) hd
  rw [left_shell] at x z
  rw [left_ball] at y z h
  obtain ⟨l, hl⟩ : ∃ l, cell L.μ L.ϖ (fun g => ((if ‖lastRow₄ g‖ ≤ r ∧ r < q v * ‖lastRow₄ g‖ then ‖w g‖ ^ 2 else 0 : ℝ) : ℂ)) l ≠ 0 := by
    by_contra! e
    have := z (1 : ℝ) one_pos
    rw [zeta, tsum_congr fun l => by rw [cell_power', e, zero_mul], tsum_zero] at this
    refine mul_ne_zero (fun e => ?_) (Zeta.ne_zero (fun g => by positivity) y.1 y.2 one_pos (g := 1) ?_) this.symm
    · have := congrArg norm (sub_eq_zero.1 e)
      rw [norm_pow, norm_residueCardCpow, norm_one] at this
      exact (pow_lt_one₀ (Real.rpow_nonneg q_pos.le _) (Real.rpow_lt_one_of_one_lt_of_neg one_lt_q (by simp)) A.pos.ne').ne' this
    · have := norm_lastRow_diagPow_mul_le_one (L := L) (l := (0 : Fin n → ℤ)) (fun _ => le_rfl) (Subgroup.one_mem _)
      rw [diagPow_zero, one_mul] at this
      simpa [this.trans hr] using h1
  have c {G} (h : G ∈ laurent v) : Tendsto (fun σ : ℝ => ‖G σ‖) (𝓝[>] 0) (𝓝 ‖G 0‖) :=
    (((continuous_laurent h).comp continuous_ofReal).norm.tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  have := le_of_tendsto_of_tendsto ((c ((s_laurent K v).euler β).1).mul ((c (Submodule.subset_span ⟨∑ i, l i, rfl⟩)).const_mul ‖_‖))
    ((c (sub_mem one_mem (pow_mem n))).mul (c hF)) (eventually_nhdsWithin_of_forall fun σ hσ => by
      have := Zeta.term_le (fun g => by positivity) x.2 hσ l
      rw [z σ hσ, norm_mul] at this
      simp only [h σ hσ, norm_mul, _root_.norm_zpow, norm_residueCardCpow, ← Real.rpow_intCast, ← Real.rpow_mul q_pos.le, mul_left_comm ‖(1 - _ : ℂ → ℂ) _‖]
      exact mul_le_mul_of_nonneg_left (by simpa using this) (norm_nonneg _))
  simp only [residueCardPow_zero, Pi.sub_apply, Pi.one_apply, one_pow, sub_self, norm_zero, zero_mul, _root_.one_zpow, norm_one, mul_one] at this
  simpa using eul_eq_zero.1 (norm_le_zero_iff.1 (nonpos_of_mul_nonpos_left this (norm_pos_iff.2 hl)))

theorem equation [Footing] (H : Setting t L R) (hpar : ByLimits L R par) {π : Irr v n} {σ : Irr v m} (le : m ≤ n) (h : π.Tempered) (h' : σ.Tempered) (hA : π.Fits A) (hB : σ.Fits B) :
    ∃ β w a, Roots v (par π * star (par σ)) β ∧ A.Equation B le β w a ∧ β.count 1 = ip (par π) (par σ) := by
  obtain ⟨β, w, a, r, e⟩ := hpar.equation H le h h' hA hB
  obtain ⟨j, c⟩ := (hpar.eff h).mul (hpar.eff h').star
  exact ⟨β, w, a, r, e, ((s_roots H.place).roots j _ β c r).2.2.1.trans (Cuspidal.UnitaryCharacterTheory.innerProduct_congr₂ (by simp))⟩
end ZetaIntegralPoles

end GeneralLinearForms.LocalBijection
