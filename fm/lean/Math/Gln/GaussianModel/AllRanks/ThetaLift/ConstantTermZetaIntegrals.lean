import Gln.GaussianModel.AllRanks.ThetaLift.SingularConstantTerms
import Gln.GaussianModel.AllRanks.ThetaLift.Lift
import Gln.GaussianModel.AllRanks.ThetaLift.TwoVariableTestFunctions
import Gln.GaussianModel.Ramanujan.BaseChange.Whittaker.GlobalCoefficient
import Mathlib.Analysis.Complex.CauchyIntegral

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Grand.Edge
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology
open MeasureTheory hiding integral
open RamanujanBound.Cusp.Bounded (Grows spread)
open Module (finrank)
open scoped ENNReal Classical
variable {m n : ℕ} {E R : Type} [Field E] [NumberField E] [CommRing R] {f : GA n E → ℂ} {Φ : Mat (n + 1) n E → ℂ}

theorem cut_last (v : Fin n → R) (X) : cut (n + 1) R n * stack (.last n) v X = stack (.last n) v 0 := by simp [eq_stack, cut_mul, funext_iff, Fin.is_lt, not_le.2]

theorem cut_one (v : Fin n → R) (X) : cut (n + 1) R 1 * stack 0 v X = stack 0 0 X := by simp [eq_stack, cut_mul]

theorem unipotent_one (x : Fin (n + 1) → Fin (n + 1) → R) (v X) : (unipotent 1 x)⁻¹.1 * stack (R := R) 0 v X = stack 0 (v - (x 0 ∘ Fin.succ) ᵥ* X) X := by
  rw [unipotent_inv, val_unipotent, Matrix.add_mul, Matrix.one_mul]
  simp [eq_stack, funext_iff, Matrix.mul_apply, Fin.sum_univ_succ, vecMul, dotProduct, sub_eq_add_neg]

section
omit [NumberField E]

theorem rows_stack (o) (X : Matrix (Fin n) (Fin n) E) : rows (stack o 0 X) = rows X := eq_of_forall_ge_iff fun V => by
  simp [rows, range_vecMulLinear, Submodule.span_le, Set.range_subset_iff, Fin.forall_iff_succAbove o, Matrix.row]

theorem of_space {t : Matrix (Fin m) (Fin n) E} {k} (l : k < m) (h : space k t = ⊤) : cut m E k * t = 0 ∧ n ≤ k ∧ rows t = ⊤ ∨ n ≤ m - k ∧ rows (cut m E k * t) = ⊤ := by
  rw [space] at h; split_ifs at h with z
  · refine .inl ⟨z, (le_card_of_rows h (.Iio ⟨k, l⟩) fun i p => ?_).trans (by simp), h⟩
    exact ((cut_mul t i).trans (ite_eq_left (by simpa [Fin.le_def] using p))).symm.trans (congrFun z i)
  · exact .inr ⟨(le_card_of_rows h (.Ici ⟨k, l⟩) fun i p => (cut_mul t i).trans (ite_eq_right (by simpa [Fin.lt_def] using p))).trans (by simp), h⟩

variable (l : 2 ≤ n) (s : Matrix (Fin (n + 1)) (Fin n) E)

include l in
theorem space_last : space n s = ⊤ ↔ ∃ (γ : GL (Fin n) E) (_ : Unit), stack (R := E) (.last n) 0 1 * γ.1 = s := by
  obtain ⟨v, X, rfl⟩ := exists_stack (.last n) s
  simp only [stack_mul, zero_vecMul, one_mul, stack_inj]
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨z, -, e⟩ := (of_space n.lt_add_one h).resolve_right (by omega)
    obtain rfl := (stack_inj.1 ((cut_last ..).symm.trans (z.trans stack_zero.symm))).1
    exact (rows_eq_top.1 ((rows_stack ..).symm.trans e)).imp fun _ e => ⟨(), rfl, e⟩
  · rintro ⟨γ, -, rfl, rfl⟩; simp [space, cut_last, rows_stack, rows_eq_top]

include l in
theorem space_one : space 1 s = ⊤ ↔ ∃ (γ : GL (Fin n) E) (y : Fin n → E), stack 0 y 1 * γ.1 = s := by
  obtain ⟨v, X, rfl⟩ := exists_stack 0 s
  simp only [stack_mul, one_mul, stack_inj]
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨γ, e⟩ := rows_eq_top.1 ((rows_stack 0 X).symm.trans (cut_one v X ▸ ((of_space (by omega) h).resolve_left (by omega)).2))
    exact ⟨γ, (vecMul_surjective_iff_isUnit.2 γ.isUnit v).imp fun _ h => ⟨h, e⟩⟩
  · rintro ⟨γ, -, -, rfl⟩
    have : NeZero n := .of_gt l
    rw [space, cut_one, ite_eq_right fun z => γ.ne_zero (stack_inj.1 (z.trans stack_zero.symm)).2, rows_stack, rows_eq_top]; exact γ.isUnit

theorem injective_stack : Function.Injective fun p : GL (Fin n) E × (Fin n → E) => stack 0 p.2 1 * p.1.1 := by
  rintro ⟨γ, x⟩ ⟨δ, y⟩ e
  simp only [stack_mul, one_mul, stack_inj, Units.val_inj] at e
  obtain ⟨e, rfl⟩ := e
  exact congrArg _ (vecMul_injective_iff_isUnit.2 γ.isUnit e)

end

theorem IsRapid.tsum_row (r : IsRapid Φ) (ξ : Fin n → E) (h : GA n E) :
    ∑' y : Fin n → E, ∫ x, Φ ((unipotent 1 x)⁻¹.1 * (rationalMatrix (stack 0 y 1) * h.1)) * psi (rat ξ ⬝ᵥ (x 0 ∘ Fin.succ)) ∂box (n + 1) E =
      power (-1) h * transform (fun v => Φ (stack 0 v h.1)) (h⁻¹.1 *ᵥ rat ξ) := by
  have s : Rapid fun v => Φ (stack 0 v h.1) := rapid_comp r (fun v p => stack 0 v h.1 p.1 p.2)
    (continuous_pi fun ⟨i, j⟩ => by cases i using Fin.cases <;> simp only [stack_same, stack_succ] <;> fun_prop) (fun j => (0, j)) (by simp)
  let G (a) := Φ (stack 0 (a ᵥ* h.1) h.1) * psi (-(rat ξ ⬝ᵥ a))
  have g : Rapid fun a => G (-a) := ((s.vecMul h).rapid_mul_additive_character _).reflect
  have p : MeasurePreserving (fun x : Box (n + 1) E => x 0 ∘ Fin.succ) (box _ E) (cell E _) :=
    (Whittaker.preserving_comp _ (Fin.succ_injective n)).comp (measurePreserving_eval _ 0)
  have e (a) : h⁻¹.1 *ᵥ rat ξ ⬝ᵥ a ᵥ* h.1 = rat ξ ⬝ᵥ a := by rw [dotProduct_comm, dotProduct_mulVec, vecMul_vecMul, Units.mul_inv, vecMul_one, dotProduct_comm]
  rw [transform, ← integral_vecMul]; simp only [e]
  rw [← integral_neg_eq_self G, ← Constant.tsum_integral_cell g.integrable, ← (Equiv.neg _).tsum_eq]
  refine tsum_congr fun y => ?_
  rw [← p.map_eq, integral_map p.aemeasurable (g.1.comp' (continuous_const_add (rat y))).aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [G, rationalMatrix_stack, stack_mul, unipotent_one, dotProduct_neg, neg_neg, dotProduct_add, coe_psi_add, psi_rat]
  simp [rationalMatrix, add_vecMul, neg_vecMul, sub_eq_neg_add]

theorem IsSmall.lift_of_zeros (c : IsSmall f) (l : 2 ≤ n) {s} (u : ∀ F, IsBruhat F → IsZero f F s) (v : ∀ F, IsBruhat F → IsZero f F (s - 1)) (b : IsBalanced Φ) (g) :
    lift f Φ s g = 0 := by
  have : NeZero n := .of_gt l
  refine c.lift_eq_zero b s n.lt_add_one (fun k p q g => ?_) g
  let Ψ (X : Mat (n + 1) n E) := Φ (g⁻¹.1 * X)
  have B : IsBruhat Ψ := by simpa only [Units.val_one, Matrix.mul_one] using b.1.slide g⁻¹ 1
  let Z (z) := ∫ x, lift f Φ z (unipotent k x * g) ∂box _ E
  have P (z) : Pairs (fun h => power z h * f h) (fun h => ∫ x, theta Ψ (unipotent k x) h ∂box _ E) (Z z) := by
    simpa only [Circle.coe_one, mul_one, theta, Ψ, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc] using c.pairs_lift b z k g (continuous_const (y := 1))
  have key {Y : Type} [Countable Y] (t : Y → Matrix (Fin (n + 1)) (Fin n) E) (inj : Function.Injective fun p : GL (Fin n) E × Y => t p.2 * p.1.1)
      (reg : ∀ s, space k s = ⊤ ↔ ∃ (γ : GL (Fin n) E) (y : Y), t y * γ.1 = s) {W : ℂ → ℂ} (d : Differentiable ℂ W) (σ : ℝ)
      (e : ∀ z : ℂ, σ < z.re → W z = ∫ h, power z h * f h * ∑' y, term k Ψ (rationalMatrix (t y) * h.1) ∂.haar) : Z s = W s := by
    obtain ⟨a, big⟩ := exists_gt (max σ (rate (n + 1) n E / (finrank ℚ E * n)))
    refine congrFun (AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (z₀ := (a : ℂ)) (fun z _ => (differentiable_of_pairs P).analyticAt z) (fun z _ => d.analyticAt z) ?_) s
    filter_upwards [Complex.continuous_re.tendsto (a : ℂ) (Ioi_mem_nhds big)] with z h
    obtain ⟨h, k⟩ := max_lt_iff.1 (Set.mem_Ioi.1 (Set.mem_preimage.1 h))
    rw [← (P z).eq, e z h]
    exact (B.rapid.pairs_constant (by simp [Ψ, b.zero]) (c.1.power z) (c.below z _) ((div_le_iff₀' (mul_pos degree_pos (by positivity))).1 k.le) t inj reg).eq
  obtain rfl | a := eq_or_ne k n
  · obtain ⟨W, d, z, σ, e⟩ := u _ (B.slice (.last k) 0)
    refine (key _ (fun x y e => ?_) (space_last l) d σ fun z h => ?_).trans z
    · simpa [stack_mul, stack_inj, Prod.ext_iff, Units.val_inj] using e
    · simp [e z h, term, rationalMatrix_stack, stack_mul, unipotent_inv, unipotent_eq, Matrix.add_mul, Matrix.mul_assoc, cut_last, -coe_units_inv]; simp [rationalMatrix]
  obtain rfl | o := eq_or_ne k 1
  · obtain ⟨W, d, z, σ, e⟩ := v _ (B.integral 0)
    refine (key (stack 0 · 1) injective_stack (space_one l) (d.comp (differentiable_id.sub_const 1)) (σ + 1) fun z h => ?_).trans z
    refine (e (z - 1) (by simp; linarith)).trans (integral_congr_ae (.of_forall fun h => ?_))
    have := B.rapid.tsum_row 0 h
    simp only [map_zero, zero_dotProduct, AddChar.map_zero_eq_one, Circle.coe_one, mul_one, mulVec_zero, transform_zero] at this
    simp only [term, this]; simp only [power, sub_eq_add_neg, neg_add, add_mul, Complex.exp_add]; ring
  exact key Empty.elim (fun x => x.2.elim) (fun s => iff_of_false (fun h => by have := of_space q h; omega) (by simp)) (differentiable_const 0) 0 (by simp)

end Grand.Edge
