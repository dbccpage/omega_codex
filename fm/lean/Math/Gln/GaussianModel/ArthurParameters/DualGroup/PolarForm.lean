import Gln.GaussianModel.ArthurParameters.DualGroup.DualAction

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.DualLieAlgebra
open Matrix Module
attribute [local instance 100] LieRing.ofAssociativeRing
variable {ι m L : Type} [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m] {C : Cartan ι}
  [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L} {b : LieAlgebra.Basis ι H} (A : b.A = C.Aᵀ) (q : ℕ) (g : ι → ℂˣ)

def height : (ι → ℤ) →+ ℝ := .mk' (fun μ => Real.logb √q ‖value g μ‖) (by simp [value_add, Real.logb_mul])

theorem height_apply (μ) : height q g μ = Real.logb √q ‖value g μ‖ := rfl

def phase (i : ι) : ℂˣ := .mk0 (g i / ‖(g i : ℂ)‖) (by simp)

theorem value_phase (μ) : value (phase g) μ = value g μ / ‖value g μ‖ := by simp [value, phase, div_zpow]

variable (C) in
theorem exists_coeff : ∃ c : ι → ℂ, ∀ μ, ∑ i, c i * (C.A i ⬝ᵥ μ : ℤ) = height q g μ := by
  obtain ⟨c, h⟩ := vecMul_surjective_iff_isUnit.2 (C.finite.isUnit_map ℂ) fun i => (height q g (Pi.single i 1) : ℂ)
  refine ⟨c, fun μ => ?_⟩
  conv_rhs => rw [pi_eq_sum_univ' μ]
  simp only [map_sum, map_zsmul]
  simp only [zsmul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul, ← congrFun h, vecMul, dotProduct, Int.cast_sum, Finset.mul_sum]
  exact Finset.sum_comm.trans (by congr! 2; simp; ring)

variable (C b) in
def neutral : L := ∑ i, (exists_coeff C q g).choose i • b.h i

theorem neutral_mem : neutral C b q g ∈ H := (mem_cartan b).2 ⟨_, rfl⟩

theorem act_neutral (V : DualRep C m) : act A V (neutral C b q g) = diagonal fun a => (height q g (V.wt a) : ℂ) := by
  simp only [neutral, act_h, (exists_coeff C q g).choose_spec]

@[simp] theorem turn_neutral (g') : turn A g' (neutral C b q g) = neutral C b q g := by simp [neutral, ← (b.sl2 _).lie_e_f]

include A in
theorem neutral_lie (i) : ⁅neutral C b q g, b.e i⁆ = (height q g (Pi.single i 1) : ℂ) • b.e i ∧
    ⁅neutral C b q g, b.f i⁆ = -((height q g (Pi.single i 1) : ℂ) • b.f i) := by
  rw [← (exists_coeff C q g).choose_spec]
  simp [neutral, sum_lie, b.lie_h_e, b.lie_h_f, A, Finset.sum_smul, mul_smul, Int.cast_smul_eq_zsmul]

theorem polar {c : ℂ} {x} (h : turn A g x = c • x) :
    ⁅neutral C b q g, x⁆ = (Real.logb √q ‖c‖ : ℂ) • x ∧ turn A (phase g) x = (c / ‖c‖) • x := by
  let U (c : ℂ) : Submodule ℂ L := End.eigenspace (turn A g).toLinearMap c ⊓
    (End.eigenspace (LieAlgebra.ad ℂ L (neutral C b q g)) (Real.logb √q ‖c‖) ⊓ End.eigenspace (turn A (phase g)).toLinearMap (c / ‖c‖))
  have top (x : L) : x ∈ ⨆ c : ℂˣ, U c := by
    induction x using gen_induction b with
    | e i => exact Submodule.mem_iSup_of_mem (g i) (by simp [U, neutral_lie A, height_apply, phase])
    | f i => exact Submodule.mem_iSup_of_mem (g i)⁻¹ (by simp [U, neutral_lie A, height_apply, phase, div_eq_inv_mul, mul_comm])
    | zero => exact zero_mem _
    | add _ _ p q => exact add_mem p q
    | smul c _ p => exact Submodule.smul_mem _ c p
    | lie x y p q =>
      refine Submodule.iSup_induction _ (motive := fun x => ⁅x, y⁆ ∈ _) p (fun c x p => ?_) (by simp) fun _ _ p q => by simpa using add_mem p q
      refine Submodule.iSup_induction _ (motive := fun y => ⁅x, y⁆ ∈ _) q (fun d y q => ?_) (by simp) fun _ _ p q => by simpa using add_mem p q
      simp [U, -Complex.coe_smul] at p q
      exact Submodule.mem_iSup_of_mem (d * c) (by simp [-Complex.coe_smul, U, leibniz_lie _ x y, p, q, smul_smul, Real.logb_mul, add_smul, add_comm, div_mul_div_comm])
  have e := ((End.eigenspaces_iSupIndep (turn A g).toLinearMap).le_iff_eq_of_iSup_eq_top (f := U)
    (eq_top_iff.2 fun x _ => iSup_comp_le U Units.val (top x))).1 fun _ => inf_le_left
  have : x ∈ U c := e ▸ End.mem_eigenspace_iff.2 h
  exact ⟨End.mem_eigenspace_iff.1 this.2.1, End.mem_eigenspace_iff.1 this.2.2⟩

theorem exists_int {h e f x : L} (t : IsSl2Triple h e f) {c : ℂ} (x0 : x ≠ 0) (hx : ⁅h, x⁆ = c • x) : ∃ d : ℤ, c = d := by
  have : ∃ k, (LieModule.toEnd ℂ L L e ^ k) x = 0 := by
    by_contra! ne
    exact Module.Finite.not_linearIndependent_of_infinite _ ((LieModule.toEnd ℂ L L h).eigenvectors_linearIndependent' (fun k : ℕ => c + 2 * k)
      (fun _ _ => by simp) _ fun k => ⟨End.mem_eigenspace_iff.2 (t.lie_h_pow_toEnd_e hx k), ne k⟩)
  obtain ⟨k, ne, z⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists x0 this
  obtain ⟨j, e⟩ := IsSl2Triple.HasPrimitiveVectorWith.exists_nat (t := t) ⟨ne, t.lie_h_pow_toEnd_e hx k, by rwa [IsSl2Triple.lie_e_pow_toEnd_e]⟩
  exact ⟨j - 2 * k, by push_cast; linear_combination e⟩

variable {q g} (big : 1 < q)
include big

theorem one_lt_sqrt : 1 < √q := Real.lt_sqrt_of_sq_lt (by simpa)

theorem logb_sqrt : Real.logb √q q = 2 := by
  nth_rw 2 [← Real.sq_sqrt q.cast_nonneg]
  rw [Real.logb_pow, Real.logb_self_eq_one (one_lt_sqrt big)]
  simp

theorem norm_value (μ) : ‖value g μ‖ = √q ^ height q g μ :=
  (Real.rpow_logb (zero_lt_one.trans (one_lt_sqrt big)) (one_lt_sqrt big).ne' (by simp)).symm

theorem hasArthurForm {e y : L} (he : turn A g e = (q : ℂ) • e) (hy : ⁅e, y⁆ = neutral C b q g) : HasArthurForm b q g := by
  have q0 : (q : ℂ) ≠ 0 := by norm_cast; omega
  obtain ⟨f, hf, ef⟩ := exists_eigen A g (LieAlgebra.ad ℂ L e) ((q : ℂ)⁻¹ • (turn A g).toLinearMap) (by simp [he, q0]) (q : ℂ)⁻¹ (x := y)
    (by simp [hy])
  replace ef : ⁅e, f⁆ = _ := ef.trans hy
  obtain ⟨e1, e2⟩ := polar A q g he
  obtain ⟨f1, f2⟩ := polar A q g hf
  replace e1 : ⁅neutral C b q g, e⁆ = 2 • e := by simpa [logb_sqrt big, two_smul] using e1
  replace f1 : ⁅neutral C b q g, f⁆ = -(2 • f) := by simpa [logb_sqrt big, two_smul] using f1
  have (i : ι) : ∃ d : ℤ, (height q g (Pi.single i 1) : ℂ) = d := by
    by_cases z : neutral C b q g = 0
    · exact ⟨0, by simpa [z, (b.sl2 i).e_ne_zero] using (neutral_lie A q g i).1.symm⟩
    · exact exists_int ⟨z, ef, e1, f1⟩ (b.sl2 i).e_ne_zero (neutral_lie A q g i).1
  choose d hd using this
  refine ⟨⟨turn A (phase g), turn A (phase g)⁻¹, turn_inv A _, fun x => by simpa using turn_inv A (phase g)⁻¹ x⟩, (phase g ·), d, _, e, f,
    fun i => ⟨by simp [phase], turn_e A _ i, turn_f A _ i⟩,
    ⟨neutral_mem q g, fun i => by rw [(neutral_lie A q g i).1, hd, Int.cast_smul_eq_zsmul]⟩, ⟨e1, f1, ef⟩,
    ⟨e2.trans (by simp [q0]), f2.trans (by simp [q0])⟩, fun i => ?_⟩
  have := norm_value (g := g) big (Pi.single i 1)
  rw [show height q g _ = d i by exact_mod_cast hd i, Real.rpow_intCast, value_single] at this
  rw [← Complex.ofReal_zpow, ← this]
  simp [phase]

theorem hasArthurForm_of_trace {V : DualRep C m} (faithful : ∀ i, V.e i ≠ 0) {e : L} (he : turn A g e = (q : ℂ) • e)
    (h : ∀ X, Commute X (act A V e) → ∑ a, height q g (V.wt a) * X a a = 0) : HasArthurForm b q g := by
  obtain ⟨ψ, hψ⟩ : form A V (neutral C b q g) ∈ LinearMap.range (LieAlgebra.ad ℂ L e).dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro x (z : ⁅e, x⁆ = 0)
    simpa [form_apply, act_neutral, trace] using h (act A V x) (commute_iff_lie_eq.2 (by rw [← LieHom.map_lie, z, map_zero])).symm
  have inj : Function.Injective (form A V) := (injective_iff_map_eq_zero _).2 fun x z => eq_zero_of_form A faithful (by simp [z])
  obtain ⟨y, rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank Subspace.dual_finrank_eq.symm).1 inj ψ
  refine hasArthurForm A big he (y := -y) (inj (LinearMap.ext fun x => ?_))
  rw [lie_neg, lie_skew, form_lie, ← hψ]
  rfl

end ArthurParameters.DualLieAlgebra
