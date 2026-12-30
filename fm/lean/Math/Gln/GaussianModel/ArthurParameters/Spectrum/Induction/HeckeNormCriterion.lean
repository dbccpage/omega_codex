import Gln.GaussianModel.ArthurParameters.Spectrum.HeckeDoubleCosetSum

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Spectrum.Induce
open MeasureTheory Filter Topology
open scoped ENNReal NNReal ComplexConjugate
variable {A B Y : Type}

def IsFinite (ℓ : (A → ℂ) → ℂ) : Prop := ∃ (I : Type) (_ : Fintype I) (c : I → ℂ) (y : I → A), ∀ F, ℓ F = ∑ i, c i * F (y i)

namespace IsFinite
variable {ℓ ℓ' : (A → ℂ) → ℂ}

theorem eval (x : A) : IsFinite (· x) := ⟨Unit, inferInstance, 1, fun _ => x, by simp⟩

theorem comp (h : IsFinite ℓ) {K : (B → ℂ) → A → ℂ} (k : ∀ x, IsFinite (K · x)) : IsFinite fun F => ℓ (K F) := by
  obtain ⟨I, _, c, y, e⟩ := h
  choose L _ d z f using k
  exact ⟨Σ i, L (y i), inferInstance, fun p => c p.1 * d _ p.2, fun p => z _ p.2, by simp [e, f, Fintype.sum_sigma, Finset.mul_sum, mul_assoc]⟩

theorem sum (s : Finset A) : IsFinite (∑ i ∈ s, · i) := ⟨s, inferInstance, 1, (↑), by simp [Finset.sum_attach]⟩

theorem mul (h : IsFinite ℓ) (z : ℂ) : IsFinite (z * ℓ ·) :=
  comp (ℓ := (z * · ())) ⟨Unit, inferInstance, fun _ => z, id, by simp⟩ fun _ => h

theorem sub (h : IsFinite ℓ) (k : IsFinite ℓ') : IsFinite fun F => ℓ F - ℓ' F :=
  comp (ℓ := fun F => F 0 - F 1) (K := fun F => ![ℓ F, ℓ' F]) ⟨Fin 2, inferInstance, ![1, -1], id, by simp [sub_eq_add_neg]⟩ (Fin.forall_fin_two.2 ⟨h, k⟩)

theorem map_mul (h : IsFinite ℓ) (z : ℂ) (F : A → ℂ) : ℓ (z * F ·) = z * ℓ F := by
  obtain ⟨I, _, c, y, e⟩ := h
  simp only [e, Finset.mul_sum, mul_left_comm]

theorem map_sub (h : IsFinite ℓ) (F F' : A → ℂ) : ℓ (fun x => F x - F' x) = ℓ F - ℓ F' := by
  obtain ⟨I, _, c, y, e⟩ := h
  simp [e, mul_sub]

theorem map_sum (h : IsFinite ℓ) (s : Finset B) (F : B → A → ℂ) : ℓ (∑ i ∈ s, F i ·) = ∑ i ∈ s, ℓ (F i) := by
  obtain ⟨I, _, c, y, e⟩ := h
  simp only [e, Finset.mul_sum, Finset.sum_comm (t := s)]

theorem measurable [MeasurableSpace Y] (h : IsFinite ℓ) {F : A → Y → ℂ} (m : ∀ x, Measurable (F x)) : Measurable fun η => ℓ (F · η) := by
  obtain ⟨I, _, c, y, e⟩ := h
  simp only [e]
  fun_prop

end IsFinite

variable [Group A] (J : Subgroup A)

def RightInv (F : A → Y) : Prop := ∀ x, ∀ k ∈ J, F (x * k) = F x

structure IsHecke (ℓ : (A → ℂ) → ℂ) : Prop where
  finite : IsFinite ℓ
  inv {F} : RightInv J F → ∀ k ∈ J, ℓ (fun y => F (k * y)) = ℓ F

def conv (ℓ : (A → ℂ) → ℂ) (F : A → ℂ) (x : A) : ℂ := ℓ fun y => F (x * y)

variable {J} {ℓ ℓ' : (A → ℂ) → ℂ} {f F : A → ℂ}

theorem RightInv.left {F : A → Y} (h : RightInv J F) (a) : RightInv J fun y => F (a * y) := fun x k m => by simp only [← mul_assoc, h _ k m]

namespace IsHecke

theorem rightInv (h : IsHecke J ℓ) (r : RightInv J F) : RightInv J (conv ℓ F) := fun x k m => by
  simpa only [conv, mul_assoc] using h.inv (r.left x) k m

theorem one : IsHecke J (· 1) := ⟨.eval 1, fun r k m => by simpa using r 1 k m⟩

theorem comp (h : IsHecke J ℓ) (h' : IsHecke J ℓ') : IsHecke J fun F => ℓ (conv ℓ' F) :=
  ⟨h.1.comp fun _ => h'.1.comp fun _ => .eval _, fun r k m => Eq.trans (by unfold conv; simp only [mul_assoc]) (h.inv (h'.rightInv r) k m)⟩

theorem mul (h : IsHecke J ℓ) (z : ℂ) : IsHecke J (z * ℓ ·) := ⟨h.1.mul z, fun r k m => by rw [h.inv r k m]⟩

theorem sub (h : IsHecke J ℓ) (h' : IsHecke J ℓ') : IsHecke J fun F => ℓ F - ℓ' F := ⟨h.1.sub h'.1, fun r k m => by rw [h.inv r k m, h'.inv r k m]⟩

theorem sum {ℓ : B → _} (h : ∀ i, IsHecke J (ℓ i)) (s : Finset B) : IsHecke J (∑ i ∈ s, ℓ i ·) :=
  ⟨(IsFinite.sum s).comp fun i => (h i).1, fun r k m => by simp only [(h _).inv r k m]⟩

end IsHecke

variable (fin : ∀ x : A ⧸ J, (MulAction.orbit J x).Finite)

section
include fin

theorem cosetSum_eq (x : A) (F) : cosetSum J x F = ∑ p ∈ (fin x).toFinset, F p.out := finsum_mem_eq_finite_toFinset_sum _ _

theorem isHecke_cosetSum (x) : IsHecke J (cosetSum J x) :=
  ⟨funext (cosetSum_eq fin x) ▸ (IsFinite.sum _).comp fun _ => .eval _, fun r k m => cosetSum_mul_left J x r ⟨k, m⟩⟩

theorem exists_degree (x) : ∃ d : ℕ, d ≠ 0 ∧ ∀ F, RightInv J F → (∀ y, ∀ k ∈ J, F (k * y) = F y) → cosetSum J x F = d * F x := by
  refine ⟨(fin x).toFinset.card, Finset.card_ne_zero_of_mem ((fin x).mem_toFinset.2 (MulAction.mem_orbit_self _)), fun F r l => ?_⟩
  rw [cosetSum_eq fin, ← nsmul_eq_mul]
  refine Finset.sum_eq_card_nsmul fun p m => ?_
  obtain ⟨k, rfl⟩ := (fin x).mem_toFinset.1 m
  exact (apply_out (r (k * x))).trans (l x k k.2)

theorem IsHecke.exists_sum (h : IsHecke J ℓ) : ∃ L, IsFinite L ∧ ∀ F, RightInv J F → ℓ F = L (cosetSum J · F) := by
  classical
  let a (p : A ⧸ J) := ℓ fun y => if ↑y = p then 1 else 0
  have inv (k : J) (p) : a (k • p) = a p := (h.inv (by simp +contextual [RightInv]) k k.2).symm.trans
    (congrArg ℓ (funext fun y => if_congr (smul_left_cancel_iff k (x := (y : A ⧸ J))) rfl rfl))
  obtain ⟨I, _, c, y, e⟩ := h.1
  let S : Finset (MulAction.orbitRel.Quotient J (A ⧸ J)) := .image (fun i => ⟦(y i : A ⧸ J)⟧) .univ
  refine ⟨fun F => ∑ o ∈ S, a o.out * F o.out.out, (IsFinite.sum S).comp fun _ => .mul (.eval _) _, fun F r => ?_⟩
  trans ∑ o ∈ S, ∑ p ∈ (fin o.out).toFinset, F p.out * a p
  · simp only [a, ← h.1.map_mul, ← h.1.map_sum]
    have (p : A ⧸ J) (o : MulAction.orbitRel.Quotient J (A ⧸ J)) : p ∈ MulAction.orbit J o.out ↔ ⟦p⟧ = o := (Quotient.mk_eq_iff_out (y := o)).symm
    simp [e, this, apply_out (r _), S]
  · simp only [cosetSum_eq fin, QuotientGroup.out_eq', Finset.mul_sum]
    refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun p m => ?_
    obtain ⟨k, rfl⟩ := (fin _).mem_toFinset.1 m
    rw [inv, mul_comm]

end

variable {H X : Type} [Group H] [MulAction H X] (π : A →* H)

def act (ℓ : (A → ℂ) → ℂ) (φ : X → ℂ) (ω : X) : ℂ := ℓ fun y => φ (π y⁻¹ • ω)

theorem act_comp (φ : X → ℂ) : act π (fun F => ℓ (conv ℓ' F)) φ = act π ℓ (act π ℓ' φ) := by
  unfold act conv
  simp [mul_smul]

variable [MeasurableSpace X] (μ : Measure X) {φ ψ : X → ℂ}

variable (J) in
structure Fixed (φ : X → ℂ) : Prop where
  measurable : Measurable φ
  inv : ∀ k ∈ J, ∀ ω, φ (π k • ω) = φ ω

variable (J) in
def NormLe (ℓ : (A → ℂ) → ℂ) (c : ℝ≥0∞) : Prop := ∀ φ, Fixed J π φ → ∫⁻ ω, ‖act π ℓ φ ω‖ₑ ^ 2 ∂μ ≤ c ^ 2 * ∫⁻ ω, ‖φ ω‖ₑ ^ 2 ∂μ

def dot (φ ψ : X → ℂ) : ℂ := ∫ ω, conj (φ ω) * ψ ω ∂μ

theorem conj_dot : conj (dot μ φ ψ) = dot μ ψ φ := by simp [dot, ← integral_conj, mul_comm]

variable {π μ}

theorem dot_eq (p : MemLp φ 2 μ) (q : MemLp ψ 2 μ) : dot μ φ ψ = inner ℂ p.toLp q.toLp :=
  integral_congr_ae (by filter_upwards [p.coeFn_toLp, q.coeFn_toLp] with ω a b; simp [a, b, mul_comm])

theorem Fixed.rightInv (h : Fixed J π φ) (ω) : RightInv J fun y => φ (π y⁻¹ • ω) := fun x k m => by
  simp only [mul_inv_rev, map_mul, mul_smul, h.inv _ (inv_mem m)]

theorem lintegral_sq_le (p : Measurable φ) (q : Measurable ψ) {c} :
    ∫⁻ ω, ‖ψ ω‖ₑ ^ 2 ∂μ ≤ c ^ 2 * ∫⁻ ω, ‖φ ω‖ₑ ^ 2 ∂μ ↔ eLpNorm ψ 2 μ ≤ c * eLpNorm φ 2 μ := by
  rw [← eLpNorm_sq μ p, ← eLpNorm_sq μ q, ← mul_pow, ENNReal.pow_le_pow_left_iff two_ne_zero]

variable [MeasurableConstSMul H X]

theorem Fixed.act (p : Fixed J π φ) (h : IsHecke J ℓ) : Fixed J π (act π ℓ φ) :=
  ⟨h.1.measurable fun _ => p.1.comp (measurable_const_smul _), fun k m ω => by
    simpa [Induce.act, mul_smul] using h.inv (p.rightInv ω) _ (inv_mem m)⟩

include fin in
theorem enorm_le_of_approx (r : RightInv J f) (approx : ∀ S : Finset A, ∀ ε > 0, ∃ φ : X → ℂ, Measurable φ ∧ eLpNorm φ 2 μ = 1 ∧
      (∀ k ∈ J, ∀ ω, φ (π k • ω) = φ ω) ∧ ∀ x ∈ S, eLpNorm (fun ω => act π (cosetSum J x) φ ω - cosetSum J x f * φ ω) 2 μ < ε)
    (h : IsHecke J ℓ) {c} (le : NormLe J π μ ℓ c) : ‖ℓ f‖ₑ ≤ c := by
  classical
  obtain ⟨L, ⟨I, _, z, y, e⟩, sum⟩ := h.exists_sum fin
  refine ENNReal.le_of_forall_pos_le_add fun δ pos _ => ?_
  obtain ⟨φ, m, one, inv, near⟩ := approx (.image y .univ) (δ / ∑ i, ‖z i‖ₑ) (by simp [pos.ne'])
  have : ℓ f • φ = act π ℓ φ - ∑ i, z i • fun ω => act π (cosetSum J (y i)) φ ω - cosetSum J (y i) f * φ ω := by
    ext ω
    simp [-map_inv, act, sum _ r, sum _ (Fixed.rightInv ⟨m, inv⟩ ω), e, mul_sub, Finset.sum_mul, mul_assoc]
  have bound := (lintegral_sq_le m (Fixed.act ⟨m, inv⟩ h).1).1 (le φ ⟨m, inv⟩)
  rw [← mul_one ‖ℓ f‖ₑ, ← one, ← eLpNorm_const_smul, this]
  refine (eLpNorm_sub_le one_le_two).trans (add_le_add (by simpa [one] using bound) ((eLpNorm_sum_le one_le_two).trans ?_))
  refine le_trans ?_ (ENNReal.mul_div_le (a := ∑ i, ‖z i‖ₑ))
  simp only [Finset.sum_mul, eLpNorm_const_smul]
  gcongr with i
  exact (near _ (by simp)).le

variable [SMulInvariantMeasure H X μ]

variable (π μ) in
theorem IsFinite.bounded (h : IsFinite ℓ) : ∃ M : ℝ≥0, ∀ φ, MemLp φ 2 μ → eLpNorm (act π ℓ φ) 2 μ ≤ M * eLpNorm φ 2 μ := by
  obtain ⟨I, _, z, y, e⟩ := h
  refine ⟨∑ i, ‖z i‖₊, fun φ m => ?_⟩
  rw [show act π ℓ φ = ∑ i, z i • φ ∘ (π (y i)⁻¹ • ·) by ext; simp [act, e]]
  refine (eLpNorm_sum_le one_le_two).trans_eq ?_
  simp [eLpNorm_const_smul, eLpNorm_comp_measurePreserving m.aestronglyMeasurable (measurePreserving_smul _ μ), Finset.sum_mul, enorm_eq_nnnorm]

theorem IsFinite.memLp (h : IsFinite ℓ) (m : MemLp φ 2 μ) : MemLp (act π ℓ φ) 2 μ := by
  obtain ⟨I, _, z, y, e⟩ := h
  unfold act
  simp only [e]
  exact memLp_finsetSum _ fun i _ => (m.comp_measurePreserving (measurePreserving_smul _ μ)).const_mul _

theorem IsFinite.dot_act (h : IsFinite ℓ) (p : MemLp φ 2 μ) (q : MemLp ψ 2 μ) :
    dot μ φ (act π ℓ ψ) = ℓ fun y => dot μ φ fun ω => ψ (π y⁻¹ • ω) := by
  obtain ⟨I, _, z, y, e⟩ := h
  simp only [act, dot, e, Finset.mul_sum, mul_left_comm _ (z _), ← integral_const_mul]
  exact integral_finsetSum _ fun i _ => (p.star.integrable_mul (q.comp_measurePreserving (measurePreserving_smul _ μ))).const_mul _

include fin

variable (π μ) in
theorem exists_adjoint (x) (z : ℂ) : ∃ ℓ, IsHecke J ℓ ∧ ∀ φ ψ, Fixed J π φ → Fixed J π ψ → MemLp φ 2 μ → MemLp ψ 2 μ →
    dot μ φ (act π ℓ ψ) = dot μ (act π (fun F => cosetSum J x F - z * F 1) φ) ψ := by
  choose d ne sum using exists_degree fin
  have h := ((isHecke_cosetSum fin x⁻¹).mul (d x / d x⁻¹)).sub (IsHecke.one.mul (conj z))
  have move (φ ψ : X → ℂ) (y : A) : (dot μ φ fun ω => ψ (π y⁻¹ • ω)) = dot μ (fun ω => φ (π y • ω)) ψ :=
    (integral_smul_eq_self (g := π y) _).symm.trans (by simp [dot])
  have key {φ ψ : X → ℂ} (p : Fixed J π φ) (q : Fixed J π ψ) (x) := sum x (fun y => dot μ φ fun ω => ψ (π y⁻¹ • ω))
    (fun y k m => congrArg (dot μ φ) (funext (q.rightInv · y k m))) fun y k m => by simp only [move, map_mul, mul_smul, p.inv k m]
  refine ⟨_, h, fun φ ψ p q a b => ?_⟩
  rw [h.1.dot_act a b, ← conj_dot μ (ψ := act _ _ _), ((isHecke_cosetSum fin x).sub (IsHecke.one.mul z)).1.dot_act b a, key p q, key q p, move φ ψ x⁻¹]
  simp [conj_dot, ← mul_assoc, ne]

theorem exists_approx (one : f 1 = 1) (eigen : ∀ x, conv (cosetSum J x) f = (cosetSum J x f * f ·))
    (bound : ∀ ℓ (c : ℝ≥0), IsHecke J ℓ → NormLe J π μ ℓ c → ‖ℓ f‖ ≤ c) (S : Finset A) {ε : ℝ} (pos : 0 < ε) :
    ∃ φ, Fixed J π φ ∧ MemLp φ 2 μ ∧
      ∑ x ∈ S, (eLpNorm (act π (fun F => cosetSum J x F - cosetSum J x f * F 1) φ) 2 μ).toReal ^ 2 < ε * (eLpNorm φ 2 μ).toReal ^ 2 := by
  by_contra! gap
  choose T hT adj using fun x => exists_adjoint fin π μ x (cosetSum J x f)
  have hE (x) := (isHecke_cosetSum fin x).sub (IsHecke.one.mul (cosetSum J x f))
  obtain ⟨D, hD, zero, low⟩ : ∃ D, IsHecke J D ∧ D f = 0 ∧
      ∀ φ, Fixed J π φ → MemLp φ 2 μ → ε * (eLpNorm φ 2 μ).toReal ^ 2 ≤ (dot μ φ (act π D φ)).re := by
    have h (x) := (hT x).comp (hE x)
    refine ⟨_, .sum h S, Finset.sum_eq_zero fun x _ => ?_, fun φ p m => (gap φ p m).trans_eq ?_⟩
    · refine (congrArg _ (funext fun a => ?_)).trans (((hT x).1.map_mul 0 f).trans (zero_mul _))
      simpa [conv, sub_eq_zero] using congrFun (eigen x) a
    rw [(IsHecke.sum h S).1.dot_act m m, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have q := (hE x).1.memLp (π := π) m
    rw [← (h x).1.dot_act m m, act_comp, adj x _ _ p (p.act (hE x)) m q, dot_eq q q, ← Lp.norm_toLp _ q]
    exact norm_sq_eq_re_inner (𝕜 := ℂ) _
  obtain ⟨M, high⟩ := hD.1.bounded π μ
  obtain ⟨t, t0, small⟩ := exists_pos_mul_lt pos (M ^ 2)
  obtain ⟨r, big, lt⟩ := exists_between (max_lt one_pos (sub_lt_self 1 (mul_pos t0 pos)))
  rw [max_lt_iff] at big
  have h := IsHecke.one.sub (hD.mul t)
  have := bound _ ⟨√r, r.sqrt_nonneg⟩ h fun φ p => (lintegral_sq_le p.1 (p.act h).1).2 ?_
  · exact lt.not_ge (Real.one_le_sqrt.1 (le_trans (by simp [one, zero]) this))
  by_cases top : eLpNorm φ 2 μ = ⊤
  · rw [top, ENNReal.mul_top (ENNReal.coe_pos.2 (by exact Real.sqrt_pos.2 big.1)).ne']
    exact le_top
  have m : MemLp φ 2 μ := by simp [MemLp, p.1.aestronglyMeasurable, lt_top_iff_ne_top, top]
  have q := hD.1.memLp (π := π) m
  have a := low φ p m
  have b := ENNReal.toReal_mono (by finiteness) (high φ m)
  rw [dot_eq m q, ← Lp.norm_toLp _ m] at a
  rw [ENNReal.toReal_mul, ← Lp.norm_toLp _ m, ← Lp.norm_toLp _ q, ENNReal.coe_toReal] at b
  rw [show act π (fun F => F 1 - t * D F) φ = φ - (t : ℂ) • act π D φ by ext; simp [act], ← Lp.enorm_toLp m,
    ← Lp.enorm_toLp (m.sub (q.const_smul (t : ℂ))), MemLp.toLp_sub m (q.const_smul (t : ℂ)), MemLp.toLp_const_smul _ q]
  generalize m.toLp = ξ at *
  generalize q.toLp = η at *
  refine ENNReal.coe_le_coe.2 (show ‖ξ - (t : ℂ) • η‖ ≤ √r * ‖ξ‖ from le_of_sq_le_sq ?_ (by positivity))
  rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right, norm_smul, Complex.norm_of_nonneg t0.le, RCLike.re_to_complex, Complex.re_ofReal_mul,
    mul_pow (√r), Real.sq_sqrt big.1.le]
  grw [← a, b, ← big.2]
  nlinarith [mul_nonneg (mul_nonneg t0.le (sq_nonneg ‖ξ‖)) (sub_nonneg.2 small.le)]

end ArthurParameters.Spectrum.Induce
