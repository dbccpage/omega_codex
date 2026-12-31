import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.HaarMeasure
noncomputable section
open MeasureTheory Metric Set Filter Topology
open IsUltrametricDist (norm_add_le_max closedBall_openAddSubgroup)
namespace ArtinSoluble.L.Vec.MatrixStationaryPhase
variable {p : ℕ} [hp : Fact p.Prime] {I A : Type} [Fintype I] [DecidableEq I] [NormedRing A] [NormedAlgebra ℚ_[p] A]
  [IsUltrametricDist A] [FiniteDimensional ℚ_[p] A] {τ : A →ₗ[ℚ_[p]] ℚ_[p]} {ψ : AddChar ℚ_[p] ℂ} {b : Module.Basis I ℚ_[p] A} {ε : ℝ}

theorem ule {V : Type} [SeminormedAddCommGroup V] [IsUltrametricDist V] {x y : V} {r : ℝ} (h : ‖x‖ ≤ r) (k : ‖y‖ ≤ r) : ‖x + y‖ ≤ r :=
  (norm_add_le_max _ _).trans (max_le h k)
theorem usub {V : Type} [SeminormedAddCommGroup V] [IsUltrametricDist V] {x y : V} {r : ℝ} (h : ‖x‖ ≤ r) (k : ‖y‖ ≤ r) : ‖x - y‖ ≤ r := by
  rw [sub_eq_add_neg]; exact ule h (by simpa)
theorem lmul {V : Type} [NormedRing V] {x y : V} {r : ℝ} (h : ‖x‖ ≤ 1) (k : ‖y‖ ≤ r) : ‖x * y‖ ≤ r := by simpa using norm_mul_le_of_le h k
theorem rmul {V : Type} [NormedRing V] {x y : V} {r : ℝ} (h : ‖x‖ ≤ r) (k : ‖y‖ ≤ 1) : ‖x * y‖ ≤ r := by simpa using norm_mul_le_of_le h k

theorem cont_of {V : Type} [NormedAddCommGroup V] {f : V → ℂ} {r : ℝ} (r0 : 0 < r) (h : ∀ x y, ‖y‖ ≤ r → f (x + y) = f x) : Continuous f :=
  ((IsLocallyConstant.iff_eventually_eq f).2 fun x => mem_of_superset (closedBall_mem_nhds x r0) fun y k => by
    simpa using h x _ (mem_closedBall_iff_norm.1 k)).continuous

variable (τ) in
def perp (S : Set A) : AddSubgroup A where
  carrier := {y | ∀ v ∈ S, ‖τ (v * y)‖ ≤ 1}
  zero_mem' := by simp
  neg_mem' := by simp
  add_mem' h k v m := by rw [mul_add, map_add]; exact ule (h v m) (k v m)

variable (τ) in
def gram (b : I → A) : Matrix I I ℚ_[p] := .of fun i j => τ (b i * b j)

variable (τ b ε) in
structure Small : Prop where
  two : ‖(2 : ℚ_[p])‖ = 1
  one : ‖(1 : A)‖ ≤ 1
  comm : ∀ x y, τ (x * y) = τ (y * x)
  le : ∀ x, ‖τ x‖ ≤ ‖x‖
  det : (gram τ b).det ≠ 0
  sqrt : ∀ η : ℚ_[p], ‖η‖ = 1 → ∃ s : A, ‖s‖ ≤ 1 ∧ ∀ x, s * x * s = η • x
  pos : 0 < ε
  lt : ε < 1
  sub : ∀ x ∈ lat b, ‖x‖ ≤ ε
  sup : ∀ x, ‖x‖ ≤ ε * ε → x ∈ lat b

local notation "𝐁" => perp τ (closedBall 0 (ε * ε))

theorem toLin_gram (x y : A) : τ (x * y) = ∑ i, b.equivFun x i * b.equivFun ((gram τ b).toLin b b y) i := by
  conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y, Finset.sum_mul_sum]
  simp [Matrix.mulVec, dotProduct, gram, Finset.mul_sum, mul_assoc, mul_comm (b.repr y _), Matrix.repr_toLin]

theorem basis_mem (i) : b i ∈ lat b := mem_lat.2 fun j => by rw [b.equivFun_self]; split_ifs <;> simp

theorem mem_perp_lat {y : A} : y ∈ perp τ (lat b) ↔ (gram τ b).toLin b b y ∈ lat b := by
  refine ⟨fun h => mem_lat.2 fun i => ?_, fun h v k => ?_⟩
  · simpa only [toLin_gram (b := b), b.equivFun_self, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq] using h _ (basis_mem i)
  · rw [toLin_gram (b := b)]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => lmul (mem_lat.1 k i) (mem_lat.1 h i)

namespace Small
variable (h : Small τ b ε)
include h

theorem le1 {x} (k : x ∈ lat b) : ‖x‖ ≤ 1 := (h.sub x k).trans h.lt.le
theorem le1' {x} (k : x - 1 ∈ lat b) : ‖x‖ ≤ 1 := by simpa using ule (h.le1 k) h.one
theorem ball_le {x : A} (k : ‖x‖ ≤ 1) : x ∈ perp τ (lat b) := fun _ m => (h.le _).trans (lmul (h.le1 m) k)
theorem perp_le : perp τ (lat b) ≤ 𝐁 := fun _ k v m => k v (h.sup v (by simpa using m))
theorem open_perp : IsOpen (perp τ (lat b) : Set A) :=
  AddSubgroup.isOpen_of_mem_nhds _ (mem_of_superset (closedBall_mem_nhds 0 one_pos) fun _ k => h.ball_le (by simpa using k))
theorem mul_mem {x y z : A} (a : ‖x‖ ≤ 1) (k : y ∈ 𝐁) (c : ‖z‖ ≤ 1) : x * y * z ∈ 𝐁 := fun v m => by
  rw [← mul_assoc, h.comm]
  simpa only [mul_assoc] using k _ (mem_closedBall_zero_iff.2 (lmul c (rmul (mem_closedBall_zero_iff.1 m) a)))

theorem bij : Function.Bijective ((gram τ b).toLin b b) := (Matrix.toLinearEquiv b _ h.det.isUnit).bijective

theorem bdd : ∃ R, ∀ y ∈ 𝐁, ‖y‖ ≤ R := by
  obtain ⟨c, c0, c1⟩ := NormedField.exists_norm_lt ℚ_[p] h.pos
  obtain ⟨C, -, k⟩ := (LinearMap.injective_iff_antilipschitz _).1 h.bij.1
  refine ⟨C * ε / ‖c‖, fun y m => ?_⟩
  rw [le_div_iff₀' c0, ← norm_smul]
  refine (k.le_mul_norm (map_zero _) _).trans (mul_le_mul_of_nonneg_left (h.sub _ (mem_perp_lat.1 fun v l => ?_)) C.2)
  simpa using m (c • v) (by simpa [norm_smul] using mul_le_mul c1.le (h.sub v l) (norm_nonneg _) h.pos.le)

theorem inv {x : A} (k : x - 1 ∈ lat b) : ∃ u : Aˣ, u.1 = x ∧ u⁻¹.1 - 1 ∈ lat b := by
  have := FiniteDimensional.complete ℚ_[p] A
  have l := h.sub _ k
  obtain ⟨u, rfl⟩ : IsUnit x := ⟨Units.oneSub (1 - x) (by rw [norm_sub_rev]; exact l.trans_lt h.lt), by simp⟩
  have e : u⁻¹.1 - 1 = -(u.1 - 1 + (u.1 - 1) * (u⁻¹.1 - 1)) := by simp [mul_sub, sub_mul]
  have : ‖u⁻¹.1 - 1‖ ≤ ε := by
    rcases le_max_iff.1 (((congrArg norm e).trans (norm_neg _)).trans_le (norm_add_le_max _ _)) with c | c
    · exact c.trans l
    · nlinarith [c.trans (norm_mul_le_of_le l le_rfl), h.lt, h.pos]
  exact ⟨u, rfl, by rw [e]; exact neg_mem (add_mem k (h.sup _ (norm_mul_le_of_le l this)))⟩
end Small

variable [ProperSpace A] [MeasurableSpace A] [BorelSpace A] (μ : Measure A) [μ.IsAddHaarMeasure]

theorem shift (S : AddSubgroup A) {v} (m : v ∈ S) (f : A → ℂ) : ∫ x in S, f (x + v) ∂μ = ∫ x in S, f x ∂μ := by
  rw [← (measurePreserving_add_right μ v).setIntegral_preimage_emb (measurableEmbedding_addRight v) f S,
    show (· + v) ⁻¹' S = (S : Set A) from Set.ext fun _ => add_mem_cancel_right m]

variable (p) in
include hp in
theorem change_unit (u : Aˣ) (a : ‖u.1‖ ≤ 1) (c : ‖u⁻¹.1‖ ≤ 1) (f : A → ℂ) : ∫ x, f x ∂μ = ∫ x, f (u * x) ∂μ := by
  simpa using change_of μ (LinearMap.mulLeft ℚ_[p] u.1) u.isUnit.mul_right_injective (S := closedBall 0 1) (r := 1)
    (ENNReal.toReal_ne_zero.2 ⟨(measure_closedBall_pos μ _ one_pos).ne', measure_closedBall_lt_top.ne⟩)
    ((congrArg _ (Set.ext fun x => by simpa using ⟨lmul a, fun h => by simpa using lmul c h⟩)).trans (one_mul _).symm) f

variable (hψ : ∀ x, ψ x = 1 ↔ ‖x‖ ≤ 1)
include hψ

open Classical in
theorem orth (S : AddSubgroup A) (y : A) : ∫ v in S, ψ (τ (v * y)) ∂μ = if y ∈ perp τ S then (μ.real S : ℂ) else 0 := by
  split_ifs with m
  · have c : Continuous ψ := cont_of one_pos fun x y k => by rw [ψ.map_add_eq_mul, (hψ y).2 k, mul_one]
    have := τ.continuous_of_finiteDimensional
    rw [integral_congr_ae (g := fun _ => 1) ((ae_restrict_iff (isClosed_eq (by fun_prop) (by fun_prop)).measurableSet).2
      (.of_forall fun v k => (hψ _).2 (m v k)))]
    simp
  · obtain ⟨v, k, n⟩ := not_forall₂.1 m
    have := shift μ S k fun v => ψ (τ (v * y))
    simp only [add_mul, map_add, ψ.map_add_eq_mul, integral_mul_const] at this
    exact eq_zero_of_mul_eq_self_right (mt (hψ _).1 n) this

theorem stationary (S : OpenAddSubgroup A) (bd : ∀ x ∈ S, ‖x‖ ≤ 1) {f : A → ℂ} (c : Continuous f) {R} (s : ∀ x, f x ≠ 0 → ‖x‖ ≤ R) (t : ℚ_[p]) (y : A → A)
    (e : ∀ x, ∀ v ∈ S, f (x + t • v) = f x * ψ (τ (v * y x))) : ∫ x, f x ∂μ = ∫ x, (y ⁻¹' perp τ S).indicator f x ∂μ := by
  have i : Integrable f μ := c.integrable_of_hasCompactSupport (.of_support_subset_isCompact (isCompact_closedBall 0 R) fun x k => by simpa using s x k)
  have fin : Fact (μ S < ⊤) := ⟨(isBounded_iff_forall_norm_le.2 ⟨1, bd⟩).measure_lt_top⟩
  have := integral_integral_swap (μ := μ.restrict S) (ν := μ) (f := fun v x => f (x + t • v))
    ((integrable_prod_iff (Continuous.aestronglyMeasurable (by fun_prop))).2 ⟨.of_forall fun v => i.comp_add_right (t • v), by
      simp only [Function.uncurry, integral_add_right_eq_self fun x => ‖f x‖]; exact integrable_const _⟩)
  simp only [integral_add_right_eq_self, setIntegral_const] at this
  refine smul_right_injective ℂ (ENNReal.toReal_ne_zero.2 ⟨S.isOpen.measure_ne_zero μ ⟨0, zero_mem S⟩, fin.out.ne⟩) (this.trans ?_)
  refine (congrArg _ (funext fun x => ?_)).trans (integral_smul _ _)
  rw [setIntegral_congr_fun S.isOpen.measurableSet (e x), integral_const_mul, ← S.coe_toAddSubgroup, orth μ hψ]
  split_ifs with m
  · rw [indicator_of_mem (by exact m), mul_comm]; rfl
  · rw [indicator_of_notMem (by exact m)]; simp

variable {μ}

theorem Small.gauss (h : Small τ b ε) (st : IsStd b μ) : ∃ G : ℂ, ‖(gram τ b).det‖ * (G * G) = 1 ∧
    ∀ η : ℚ_[p], ‖η‖ = 1 → ∫ w, (𝐁 : Set A).indicator (fun w => ψ (η * τ (w * w))) w ∂μ = G := by
  classical
  have c : Continuous ψ := cont_of one_pos fun x y k => by rw [ψ.map_add_eq_mul, (hψ y).2 k, mul_one]
  have := τ.continuous_of_finiteDimensional
  obtain ⟨G, hG⟩ : ∃ G, ∀ η : ℚ_[p], ‖η‖ = 1 → ∫ w, (𝐁 : Set A).indicator (fun w => ψ (η * τ (w * w))) w ∂μ = G := by
    refine ⟨∫ w, (𝐁 : Set A).indicator (fun w => ψ (τ (w * w))) w ∂μ, fun η n => ?_⟩
    obtain ⟨s, s1, s2⟩ := h.sqrt η n
    have e : η⁻¹ • (s * s) = 1 := by rw [inv_smul_eq_iff₀ (by rintro rfl; simp at n), ← s2, mul_one]
    have s3 : ‖η⁻¹ • s‖ ≤ 1 := by simpa [norm_smul, n]
    have m (w) : s * w ∈ 𝐁 ↔ w ∈ 𝐁 := ⟨fun k => by simpa only [← mul_assoc, smul_mul_assoc _ s s, e, one_mul, mul_one] using h.mul_mem s3 k h.one,
      fun k => by simpa using h.mul_mem s1 k h.one⟩
    refine Eq.trans ?_ (change_unit p μ ⟨s, η⁻¹ • s, by simpa using e, by simpa using e⟩ s1 s3 _).symm
    simp [indicator, m, ← mul_assoc, s2]
  obtain ⟨R, hR⟩ := h.bdd
  have mP := h.open_perp.measurableSet
  have red (η : ℚ_[p]) (n : ‖η‖ = 1) : G = ∫ w in perp τ (lat b), ψ (η * τ (w * w)) ∂μ := by
    rw [← hG η n, stationary (τ := τ) μ hψ (lat b) (fun _ => h.le1) _ (fun x k => hR x (mem_of_indicator_ne_zero k)) 1 ((2 * η) • ·),
      show ((2 * η) • ·) ⁻¹' perp τ (lat b) = (perp τ (lat b) : Set A) by ext; simp [perp, n, h.two], indicator_indicator,
      inter_eq_left.2 h.perp_le, integral_indicator mP]
    · intro x v k
      have v1 := h.le1 k
      simp only [one_smul, indicator, SetLike.mem_coe, add_mem_cancel_right (h.perp_le (h.ball_le v1)), ite_mul, zero_mul]
      rw [show η * τ ((x + v) * (x + v)) = η * τ (x * x) + τ (v * (2 * η) • x) + η * τ (v * v) by simp [mul_add, add_mul, h.comm x v]; ring,
        ψ.map_add_eq_mul, (hψ _).2 (lmul n.le ((h.le _).trans (lmul v1 v1))), mul_one, ψ.map_add_eq_mul]
    · exact (OpenAddSubgroup.isClopen ⟨𝐁, AddSubgroup.isOpen_mono h.perp_le h.open_perp⟩).continuous_indicator (by fun_prop)
  have cp : IsCompact (perp τ (lat b) : Set A) := isCompact_of_isClosed_isBounded (AddSubgroup.isClosed_of_isOpen _ h.open_perp)
    (isBounded_iff_forall_norm_le.2 ⟨R, fun x k => hR x (h.perp_le k)⟩)
  have mL := (lat b).isOpen.measurableSet
  have v1 : μ.real (lat b) = 1 := by simpa [hp.out.ne_zero] using st.sum 1 (fun _ => 1) (by simp)
  have pp (u : A) : (2 : ℚ_[p]) • u ∈ perp τ (perp τ (lat b)) ↔ u ∈ lat b := by
    change (∀ v ∈ _, _) ↔ _
    simp only [mul_smul_comm, map_smul, norm_smul, h.two, one_mul, h.comm _ u]
    refine ⟨fun k => mem_lat.2 fun i => ?_, fun k v m => m u k⟩
    obtain ⟨v, e⟩ := h.bij.2 (b i)
    simpa only [toLin_gram (b := b), e, b.equivFun_self, mul_ite, mul_one, mul_zero, Fintype.sum_ite_eq] using k v (mem_perp_lat.2 (e ▸ basis_mem i))
  have sq : G * G = μ.real (perp τ (lat b)) := calc
    _ = ∫ w in perp τ (lat b), ∫ u in perp τ (lat b), ψ (τ (u * u)) * ψ (τ (w * (2 : ℚ_[p]) • u)) ∂μ ∂μ := by
      nth_rw 1 [red (-1) (by simp)]
      rw [← integral_mul_const]
      refine setIntegral_congr_fun mP fun w k => ?_
      simp only [red 1 (by simp)]
      rw [← shift μ _ k, ← integral_const_mul]
      simp only [← ψ.map_add_eq_mul]
      exact congrArg _ (funext fun u => congrArg ψ (by simp [mul_add, add_mul, h.comm u w]; ring))
    _ = ∫ u in perp τ (lat b), (lat b : Set A).indicator (fun _ => (μ.real (perp τ (lat b)) : ℂ)) u ∂μ := by
      rw [integral_integral_swap (by rw [Measure.prod_restrict]; exact (Continuous.continuousOn (by fun_prop)).integrableOn_compact (cp.prod cp))]
      refine congrArg _ (funext fun u => ?_)
      rw [integral_const_mul, orth μ hψ]
      by_cases k : u ∈ lat b
      · simp [pp, k, (hψ _).2 (h.ball_le (h.le1 k) u k)]
      · simp [pp, k]
    _ = _ := by rw [setIntegral_indicator mL, inter_eq_right.2 fun _ k => h.ball_le (h.le1 k)]; simp [v1]
  have := st.change ((gram τ b).toLin b b) (by simpa using h.det) ((lat b : Set A).indicator fun _ => 1)
  simp only [show ∀ x, (lat b : Set A).indicator (fun _ => (1 : ℂ)) ((gram τ b).toLin b b x) = (perp τ (lat b) : Set A).indicator (fun _ => 1) x by
    simp [indicator, mem_perp_lat]] at this
  exact ⟨G, by simpa [integral_indicator, mL, mP, v1, sq] using this.symm, hG⟩

open Classical in
theorem Small.phase (h : Small τ b ε) (st : IsStd b μ) {t : ℚ_[p]} (t0 : t ≠ 0) (ht : ∀ w ∈ 𝐁, t • w ∈ lat b) (χ : A →* ℂ)
    (hχ : ∀ w ∈ 𝐁, χ (1 + t • w) = ψ (τ w / t + -2⁻¹ * τ (w * w))) : ∀ᶠ M : ℕ in atTop, ∀ g : A, ‖g‖ ≤ 1 →
    (∑ k : I → Fin (p ^ M), χ (1 + ∑ i, (k i : ℕ) • b i) * ψ (-(τ ((1 + ∑ i, (k i : ℕ) • b i) * g) / t ^ 2))) / (p ^ M) ^ Fintype.card I =
      if g - 1 ∈ lat b then ‖t‖ ^ Fintype.card I * (ψ (-(τ 1 / t ^ 2)) / χ g * ∫ w, (𝐁 : Set A).indicator (fun w => ψ (-2⁻¹ * τ (w * w))) w ∂μ) else 0 := by
  have e0 := mul_pos h.pos h.pos
  have n0 := norm_pos_iff.2 t0
  have r0 := mul_pos n0 (lt_min e0 n0)
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Padic.norm_p_lt_one (p := p))).eventually_le_const r0] with M hM g g1
  let f (x : A) := if x - 1 ∈ lat b then χ x * ψ (-(τ (x * g) / t ^ 2)) else 0
  have mv (x : A) {w} (m : w ∈ 𝐁) : x + t • w - 1 ∈ lat b ↔ x - 1 ∈ lat b := by rw [add_sub_right_comm, add_mem_cancel_right (ht w m)]
  have key {x w : A} (k : x - 1 ∈ lat b) (m : w ∈ 𝐁) : f (x + t • (x * w)) = f x * ψ (τ (w - x * w * g) / t) * ψ (-2⁻¹ * τ (w * w)) := by
    simp only [f, if_pos k, if_pos ((mv x (by simpa using h.mul_mem (h.le1' k) m h.one : x * w ∈ 𝐁)).2 k)]
    rw [show χ (x + t • (x * w)) = χ (x * (1 + t • w)) by simp only [mul_add, mul_one, mul_smul_comm], map_mul χ, hχ w m]
    simp only [mul_assoc (χ x), ← ψ.map_add_eq_mul]
    exact congrArg _ (congrArg ψ (by simp [add_mul]; field_simp; ring))
  have lin (x v : A) (k : ‖v‖ ≤ ε * ε) : f (x + t • v) = f x * ψ (τ (v * t⁻¹ • (Ring.inverse x - g))) := by
    have v1 := h.le1 (h.sup v k)
    by_cases m : x - 1 ∈ lat b
    · obtain ⟨u, rfl, i⟩ := h.inv m
      have w1 := lmul (h.le1' i) v1
      have := key m (h.perp_le (h.ball_le w1))
      rw [(hψ (-2⁻¹ * _)).2 (lmul (by simp [h.two]) ((h.le _).trans (lmul w1 w1)))] at this
      simpa [mul_sub v, h.comm _ v, div_eq_inv_mul] using this
    · simp [f, m, mv x (h.perp_le (h.ball_le v1))]
  have lc (x y : A) (k : ‖y‖ ≤ ‖t‖ * min (ε * ε) ‖t‖) : f (x + y) = f x := by
    obtain ⟨v, rfl⟩ : ∃ v, t • v = y := ⟨_, smul_inv_smul₀ t0 y⟩
    rw [norm_smul, mul_le_mul_iff_right₀ n0, le_min_iff] at k
    rw [lin x v k.1]
    by_cases m : x - 1 ∈ lat b
    · obtain ⟨u, rfl, i⟩ := h.inv m
      rw [(hψ _).2 ((h.le _).trans _), mul_one]
      simpa [norm_smul, inv_mul_le_iff₀ n0] using rmul k.2 (usub (h.le1' i) g1)
    · simp [f, m]
  have S := st.sum M (fun x => f (1 + x)) fun x y k => by
    rw [← add_assoc]; exact lc _ _ (by rw [norm_smul, norm_pow]; exact (mul_le_of_le_one_right (by positivity) (h.le1 k)).trans hM)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x k => if_neg (by simpa using k)), integral_add_left_eq_self f,
    stationary μ hψ (closedBall_openAddSubgroup A e0) (fun x k => h.le1 (h.sup x (mem_closedBall_zero_iff.1 k))) (cont_of r0 lc)
      (fun x k => h.le1' (not_not.1 fun c => k (if_neg c))) t _ fun x v k => lin x v (mem_closedBall_zero_iff.1 k)] at S
  refine Eq.trans (congrArg (· / _) (Finset.sum_congr rfl fun k _ => (if_pos ?_).symm)) (S.symm.trans ?_)
  · rw [add_sub_cancel_left]; exact sum_mem fun i _ => nsmul_mem (basis_mem i) _
  clear S
  change ∫ x, {x | t⁻¹ • (Ring.inverse x - g) ∈ 𝐁}.indicator f x ∂μ = _
  split_ifs with m
  swap
  · refine integral_eq_zero_of_ae (.of_forall fun x => indicator_apply_eq_zero.2 fun k => if_neg fun c => m ?_)
    obtain ⟨u, rfl, i⟩ := h.inv c
    simpa [t0] using sub_mem i (ht _ k)
  obtain ⟨u, rfl, i⟩ := h.inv m
  rw [← integral_add_left_eq_self _ u⁻¹.1, st.change (t • .id) (by simp [t0]), change_unit p μ u⁻¹ (h.le1' i) g1, ← integral_const_mul (_ / _)]
  refine congrArg₂ _ (by simp [Module.finrank_eq_card_basis b]) (congrArg _ (funext fun w => ?_))
  rw [LinearMap.smul_apply, LinearMap.id_apply]
  have e (c : u⁻¹.1 + t • (u⁻¹.1 * w) - 1 ∈ lat b) : u⁻¹.1 + t • (u⁻¹.1 * w) ∈ {x : A | t⁻¹ • (Ring.inverse x - u.1) ∈ 𝐁} ↔ w ∈ 𝐁 := by
    obtain ⟨x, e, j⟩ := h.inv c
    rw [← e] at c ⊢
    rw [mem_setOf, show t⁻¹ • (Ring.inverse x.1 - u.1) = -(x⁻¹.1 * u⁻¹.1 * w * u.1) from x.mul_right_inj.1 (by
      simp [mul_sub, mul_assoc]; simp [e, add_mul, t0, mul_assoc]), neg_mem_iff]
    exact ⟨fun k => by simpa [mul_assoc] using h.mul_mem (lmul g1 (h.le1' c)) k (h.le1' i), fun k => h.mul_mem (lmul (h.le1' j) (h.le1' i)) k g1⟩
  by_cases k : w ∈ 𝐁
  · rw [indicator_of_mem ((e ((mv _ (by simpa using h.mul_mem (h.le1' i) k h.one)).2 i)).2 k), indicator_of_mem k, key i k]
    simp [f, i, h.comm _ u.1, inv_mul_eq_div]
  · rw [indicator_apply_eq_zero.2 fun a => if_neg fun c => k ((e c).1 a), indicator_of_notMem k, mul_zero]

end ArtinSoluble.L.Vec.MatrixStationaryPhase
