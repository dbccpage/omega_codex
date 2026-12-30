import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Unipotent.Logarithms.BracketOfLogarithms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.EigenvalueLogarithms

noncomputable section
namespace ProPGrothendieck.SO.A.U
open Filter Topology Multiplicative ProPGrothendieck.MarkedExtensions₂.B ProPGrothendieck.SO.F ProPGrothendieck.SO.C Submodule
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
variable {p : ℕ} [hp : Fact p.Prime]
theorem bounded_additive_eq_mul {f : Multiplicative ℤ_[p] → ℂ_[p]} (h : ∀ a b, f (a * b) = f a + f b) (b : ∃ C, ∀ a, ‖f a‖ ≤ C) (z : ℤ_[p]) : f (ofAdd z) = zC p z * f (ofAdd 1) := by
  obtain ⟨C, b⟩ := b
  let g : ℤ_[p] →+ ℂ_[p] := .mk' (fun z => f (ofAdd z) - zC p z * f (ofAdd 1)) fun a b => by rw [ofAdd_add, h, map_add]; ring
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto' (zero_mul (C + C) ▸ (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) ((PadicInt.norm_lt_one_iff_dvd (p : ℤ_[p])).2 dvd_rfl)).mul_const _) fun n => show ‖g z‖ ≤ _ from ?_))
  obtain ⟨y, e⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec n z)
  rw [eq_add_of_sub_eq e, map_add, ← nsmul_one (z.appr n), map_nsmul, show g 1 = 0 by simp [g], smul_zero, add_zero, ← Nat.cast_pow, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, norm_mul, ← map_natCast (zC p), norm_zC, Nat.cast_pow, norm_pow]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans (add_le_add (b _) ((norm_mul ..).trans_le ((mul_le_of_le_one_left (norm_nonneg _) ((norm_zC y).trans_le y.norm_le_one)).trans (b _))))) (by positivity)
theorem oneParameterSubgroup_conj_defect {H I J : Type} [Group H] (σ : H →* H) {μ : I → H → ℂ_[p]} {ρ : J → H → ℂ_[p]} {a : I → ℂ_[p]} {N : J → J} {b q : ℤ_[p]} (R : (Multiplicative ℤ_[p] →* H) → Prop) (pw : ∀ h, ∃ τ, R τ ∧ τ (ofAdd 1) = h)
    (m1 : ∀ i, (∀ g h, μ i (g * h) = μ i g + μ i h) ∧ (∃ C, ∀ g, ‖μ i g‖ ≤ C) ∧ ∀ g, μ i (σ g) = a i * μ i g) (r1 : ∀ j, (∃ C, ∀ g, ‖ρ j g‖ ≤ C) ∧ ∀ g, (∀ i, μ i g = 0) → ρ j (σ g) = ρ (N j) g + zC p b * ρ j g ∧ ∀ h, (∀ i, μ i h = 0) → ρ j (g * h) = ρ j g + ρ j h)
    {τ} (t0 : R τ) (t1 : ∀ z j k, (∀ i, μ i k = 0) → ρ j (τ z * k * (τ z)⁻¹) = ρ j k) (t2 : ∀ i, a i * μ i (τ (ofAdd 1)) = zC p q * μ i (τ (ofAdd 1))) (m : ℕ) : ∃ τ', R τ' ∧ (∀ z j k, (∀ i, μ i k = 0) → ρ j (τ' z * k * (τ' z)⁻¹) = ρ j k) ∧
      (∀ i, μ i (τ' (ofAdd 1)) = zC p (q - b) ^ m * μ i (τ (ofAdd 1)) ∧ μ i (σ (τ' (ofAdd 1)) * (τ' (ofAdd q))⁻¹) = 0) ∧ ∀ j, ρ j (σ (τ' (ofAdd 1)) * (τ' (ofAdd q))⁻¹) = ρ (N^[m] j) (σ (τ (ofAdd 1)) * (τ (ofAdd q))⁻¹) := by
  have mi : ∀ i g, μ i g⁻¹ = -μ i g := fun i g => by linear_combination -(m1 i).1 1 1 - (m1 i).1 g g⁻¹ + congrArg (μ i) (mul_inv_cancel g) + congrArg (μ i) (mul_one 1)
  have mm := fun i => (m1 i).1
  have ml : ∀ i (τ : _ →* H) z, μ i (τ (ofAdd z)) = zC p z * μ i (τ (ofAdd 1)) := fun i τ => bounded_additive_eq_mul (f := μ i ∘ τ) (by simp [mm]) ((m1 i).2.1.imp fun _ o _ => o _)
  have m0 : ∀ i, μ i 1 = 0 := fun i => by simpa using mm i 1 1
  have ri : ∀ j g, (∀ i, μ i g = 0) → ρ j g⁻¹ = -ρ j g := fun j g o => by
    linear_combination -((r1 j).2 1 m0).2 1 m0 - ((r1 j).2 g o).2 g⁻¹ (by simp [mi, o]) + congrArg (ρ j) (mul_inv_cancel g) + congrArg (ρ j) (mul_one 1)
  induction m with
  | zero => exact ⟨τ, t0, t1, fun i => ⟨by simp, by rw [mm, mi, (m1 i).2.2, t2, ← ml, add_neg_cancel]⟩, fun _ => rfl⟩
  | succ m ih =>
    obtain ⟨υ, -, u1, u2, u3⟩ := ih
    obtain ⟨ω, w0, w1⟩ := pw (σ (υ (ofAdd 1)) * (υ (ofAdd q))⁻¹ * υ (ofAdd (q - b)))
    have L : ∀ (η : _ →* H) (c : ℤ_[p]), η (ofAdd 1) * (υ (ofAdd c))⁻¹ = σ (υ (ofAdd 1)) * (υ (ofAdd q))⁻¹ → ∀ z, (∀ i, μ i (η (ofAdd z) * (υ (ofAdd (c * z)))⁻¹) = 0) ∧ ∀ j, ρ j (η (ofAdd z) * (υ (ofAdd (c * z)))⁻¹) = zC p z * ρ j (σ (υ (ofAdd 1)) * (υ (ofAdd q))⁻¹) := fun η c e => by
      have : ∀ z i, μ i (η (ofAdd z) * (υ (ofAdd (c * z)))⁻¹) = 0 := fun z i => by
        have := e ▸ (u2 i).2
        rw [mm, mi, ml i υ] at this ⊢; rw [ml, map_mul]; linear_combination zC p z * this
      refine fun z => ⟨this z, fun j => (bounded_additive_eq_mul (f := fun z => ρ j (η z * (υ (ofAdd (c * z.toAdd)))⁻¹)) (fun x y => ?_) ((r1 j).1.imp fun _ o _ => o _) z).trans (by simp [e])⟩
      replace this : ∀ z i, μ i (η z * (υ (ofAdd (c * z.toAdd)))⁻¹) = 0 := this
      rw [← u1 (ofAdd (c * x.toAdd)) j _ (this y), ← ((r1 j).2 _ (this x)).2 _ fun i => by rw [mm, mm, this, mi]; ring, toAdd_mul, mul_add, ofAdd_add, map_mul, map_mul]; congr 1; simp [mul_assoc]
    have A := L ω (q - b) (by rw [w1, mul_inv_cancel_right])
    have B := L (σ.comp υ) q rfl (q - b)
    have e := fun i => (u2 i).2
    have E : σ (ω (ofAdd 1)) * (ω (ofAdd q))⁻¹ = σ (σ (υ (ofAdd 1)) * (υ (ofAdd q))⁻¹) * (σ.comp υ (ofAdd (q - b)) * (υ (ofAdd (q * (q - b))))⁻¹ * (ω (ofAdd q) * (υ (ofAdd ((q - b) * q)))⁻¹)⁻¹) := by simp [w1, mul_comm q, mul_assoc]
    generalize σ (υ (ofAdd 1)) * (υ (ofAdd q))⁻¹ = ε at *
    refine ⟨ω, w0, fun z j k o => ?_, fun i => ⟨by rw [w1, mm, e, ml, (u2 i).1]; ring, by rw [E, mm, mm, mi, (m1 i).2.2, e, B.1, (A q).1]; ring⟩, fun j => ?_⟩
    · have y := (A z.toAdd).1
      obtain ⟨d, x⟩ : ∃ d, ω z = d * υ (ofAdd ((q - b) * z.toAdd)) := ⟨_, (inv_mul_cancel_right ..).symm⟩
      rw [ofAdd_toAdd, x, mul_inv_cancel_right] at y
      rw [x, show ∀ g, d * g * k * (d * g)⁻¹ = d * (g * k * g⁻¹ * d⁻¹) from fun g => by group, ((r1 j).2 d y).2 _ (by simp [mm, mi, o, y]), ((r1 j).2 _ (by simp [mm, mi, o])).2 _ (by simp [mi, y]), u1 _ j k o, ri j d y]; ring
    rw [E, ((r1 j).2 _ (by simp [(m1 _).2.2, e])).2 _ fun i => by rw [mm, mi, B.1, (A q).1]; ring, ((r1 j).2 _ B.1).2 _ fun i => by rw [mi, (A q).1, neg_zero], ri j _ (A q).1, ((r1 j).2 ε e).1, B.2, (A q).2, u3, map_sub, Function.iterate_succ_apply]; ring
theorem log_smul_eq_add {M : Type} [NormedRing M] [NormedAlgebra ℚ_[p] M] {a c : ℚ_[p]} {u A : M} (h : laL p a c) (k : laL p u A) : laL p (a • u) (c • 1 + A) := (((h.smul (tendsto_pow_prime_pow_one_of_isLog k)).add k).congr fun n => by simp only [smul_pow, smul_eq_mul]; module)
variable (p) in
def Lq (a : ℤ_[p]ˣ) (c : ℚ_[p]) : Prop := laL p ((a : ℤ_[p]) : ℚ_[p]) c
theorem Lq.mul {a b c d} (h : Lq p a c) (k : Lq p b d) : Lq p (a * b) (c + d) := by simpa [Lq] using log_smul_eq_add h k
theorem Lq.inv {a c} (h : Lq p a c) : Lq p a⁻¹ (-c) := by
  have e : ((a⁻¹ : ℤ_[p]ˣ) : ℤ_[p]).1 = (a : ℤ_[p]).1⁻¹ := eq_inv_of_mul_eq_one_left (congrArg Subtype.val a.inv_mul)
  obtain ⟨d, k⟩ := VirtuallySolubleAction.exists_log_of_tendsto_pow_one (p := p) (u := ((a⁻¹ : ℤ_[p]ˣ) : ℤ_[p]).1) (by simpa [e] using (tendsto_pow_prime_pow_one_of_isLog h).inv₀ one_ne_zero)
  rwa [neg_eq_of_add_eq_zero_right (tendsto_nhds_unique (h.mul k) (show Lq p (a * a⁻¹) 0 by rw [mul_inv_cancel]; exact log_one_eq_zero))]
theorem Lq.pow {a c} (h : Lq p a c) (n : ℕ) : Lq p (a ^ n) (n * c) := by simpa [Lq] using isLog_pow h n
theorem Lq.zp {a c} (h : Lq p a c) (n : ℤ) : Lq p (a ^ n) (n * c) := by obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg; exacts [by simpa using h.pow n, by simpa using (h.pow n).inv]
theorem Lq.fin {a c} (h : Lq p a c) (o : IsOfFinOrder a) : c = 0 := by
  obtain ⟨k, k0, u⟩ := isOfFinOrder_iff_pow_eq_one.1 o
  simpa [k0.ne'] using tendsto_nhds_unique (h.pow k) (show Lq p _ 0 by rw [u]; exact log_one_eq_zero)
theorem Lq.lm {a c} (h : Lq p a c) : lm p (zC p a) = algebraMap _ _ c := Tendsto.limUnder_eq ((((continuous_algebraMap ℚ_[p] ℂ_[p]).tendsto _).comp h).congr fun k => by simp; exact .inl rfl)
variable {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {U : Subgroup Y.Q} {k σ : MulAut Y.Q} {Z Z' : Submodule ℂ_[p] (Y.Q → ℂ_[p])}
theorem exists_isPadicUnitLog_of_hasMultiplier {q} (h : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k) (t : HasMultiplier₂ k q) : ∃ c, Lq p q c := VirtuallySolubleAction.exists_log_of_tendsto_pow_one (tendsto_iff_norm_sub_tendsto_zero.2 ((tendsto_iff_norm_sub_tendsto_zero.1 (P.IsLogarithmLimit.one (tendsto_prime_pow_quotient_log_unit h t))).congr fun n => by rw [← map_pow, ← map_one (zC p), ← map_sub, norm_zC]; simp [PadicInt.norm_def]))
variable (U k σ) in
def ActsByScalarOnLogEigenquotients (a : ℤ_[p]ˣ) (γ : ℂ_[p]) : Prop := ∀ Z : Submodule ℂ_[p] (Y.Q → ℂ_[p]), ∀ Z' ≤ Z, (∀ l ∈ Z, IsZeroExtendedHom U l ∧ lg k l - γ • l ∈ Z') → ∀ l ∈ Z, l ∘ σ - zC p a • l ∈ Z'
theorem ActsByScalarOnLogEigenquotients.pow {a γ} (h : ActsByScalarOnLogEigenquotients U k σ a γ) (n : ℕ) : ActsByScalarOnLogEigenquotients U k (σ ^ n) (a ^ n) γ := fun Z Z' i o => n.rec (by simp) fun n j l m => by
  convert add_mem (j _ (by simpa using add_mem (i (h Z Z' i o l m)) (Z.smul_mem (zC p a) m))) (Z'.smul_mem (zC p a ^ n) (h Z Z' i o l m)) using 1
  ext; simp [pow_succ']; ring
theorem eventually_pow_acts_by_scalar (c : IsOpenCharacteristicSubgroup U) (s : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k) {a e} (h : Lq p a e) {n : ℕ} {γ : ℂ_[p]} (t : algebraMap _ _ e = n * γ) : ∀ᶠ j in atTop, ActsByScalarOnLogEigenquotients U k (k ^ (n * p ^ j)) (a ^ p ^ j) γ := by
  obtain ⟨g, x, l, -, b⟩ := exists_surface_generators_dual_basis Y c.1
  have ke := Ke_of_Cr c s.1
  obtain ⟨A, u⟩ := fr_ex b s ke
  have v := log_smul_eq_add h.inv (isLog_pow u n)
  have ad : ∀ C D m, frA l (Subtype.val ∘ x) (C + D) m = frA l _ C m + frA l _ D m := fun C D m => eq_add_of_sub_eq (by rw [← frame_action_sub, add_sub_cancel_right])
  refine ((tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_pow_prime_pow_one_of_isLog v)).eventually (ge_mem_nhds (pow_pos (inv_prime_pos_and_le_half (p := p)).1 2))).mono fun j w Z Z' i o m r => ?_
  let S : NonUnitalSubalgebra ℚ_[p] (SenTheoryCharts.Mx (Fin g ⊕ Fin g) ℚ_[p]) :=
    { carrier := {B | ∀ m ∈ Z, frA l (Subtype.val ∘ x) B m ∈ Z'}
      add_mem' := fun a b m r => by rw [ad]; exact add_mem (a m r) (b m r)
      zero_mem' := fun m _ => by rw [← sub_self 1, frame_action_sub, sub_self]; exact zero_mem _
      mul_mem' := fun a c m r => by rw [← frame_action_frame_action b]; exact c _ (i (a m r))
      smul_mem' := fun c _ a m r => by rw [frame_action_smul]; exact smul_mem _ _ (a m r) }
  have := Z'.smul_mem (zC p (a ^ p ^ j :)) (sub_one_mem_of_log_mem S w (isLog_pow v _) (nsmul_mem (show _ ∈ S from fun m r => by
    rw [ad, frame_action_smul, frame_action_one₂ b (o m r).1, ← Nat.cast_smul_eq_nsmul ℚ_[p], frame_action_smul, ← lg_eq_frA b s.1 ke u (o m r).1, map_neg, t, map_natCast]
    convert Z'.smul_mem n (o m r).2 using 1; module) _) m r)
  rwa [frame_action_sub, frame_action_one₂ b (o m r).1, smul_pow, frame_action_smul, ← pow_mul, ← fr_pow b s.1 ke, ← comp_eq_frame_action_frame_matrix b (o m r).1 (continuous_mulAut_pow s.1 _) (Ke_of_Cr c (continuous_mulAut_pow s.1 _)), smul_sub, smul_smul,
    show zC p _ * _ = 1 from by rw [map_pow, Units.val_pow_eq_pow_val, map_pow, ← mul_pow]; exact (congrArg (· ^ _) ((map_mul (zC p) a.1 a⁻¹.1).symm.trans ((congrArg _ a.mul_inv).trans (map_one _)))).trans (one_pow _), one_smul] at this
theorem comp_inv_mem_of_comp_mem [FiniteDimensional ℂ_[p] Z] (h : ∀ l ∈ Z, l ∘ σ ∈ Z) : ∀ l ∈ Z, l ∘ ⇑σ⁻¹ ∈ Z := fun l m => by
  obtain ⟨y, e⟩ := LinearMap.injective_iff_surjective.1 (fun a b o => Subtype.ext (σ.surjective.injective_comp_right (congrArg Subtype.val o)) : Function.Injective ((pb σ).restrict h)) ⟨l, m⟩
  exact Set.mem_of_eq_of_mem (funext fun z => by simp [show l = y.1 ∘ σ from (congrArg Subtype.val e).symm]) y.2
variable (Z Z') in
def TrivialOnQuotientGroup : Subgroup (MulAut Y.Q) := .closure {k | ∀ l ∈ Z, l ∘ k - l ∈ Z'}
variable (i : Z' ≤ Z) (f : FiniteDimensional ℂ_[p] Z)
include i f
theorem mem_trivial_mod_group_iff : k ∈ TrivialOnQuotientGroup Z Z' ↔ ∀ l ∈ Z, l ∘ k - l ∈ Z' := ⟨fun m => Subgroup.closure_induction (fun _ => id) (by simp) (fun a b _ _ u v l m => (sub_add_sub_cancel _ (l ∘ a) l ▸ add_mem (v _ (by simpa using add_mem (i (u l m)) m)) (u l m) :))
  (fun a _ u l m => by convert neg_mem (u _ (comp_inv_mem_of_comp_mem (fun l m => by simpa using add_mem (i (u l m)) m) l m)) using 1; ext; simp) m, fun h => Subgroup.subset_closure h⟩
theorem mem_normalizer_trivial_mod_group (h : ∀ l ∈ Z, l ∘ σ ∈ Z) (h' : ∀ l ∈ Z', l ∘ σ ∈ Z') : σ ∈ Subgroup.normalizer (TrivialOnQuotientGroup Z Z' : Set (MulAut Y.Q)) := fun k => by
  have := finiteDimensional_of_le i
  simp only [SetLike.mem_coe, mem_trivial_mod_group_iff i f]
  exact ⟨fun u l m => by simpa [Function.comp_def, Pi.sub_def] using comp_inv_mem_of_comp_mem h' _ (u _ (h l m)), fun u l m => by simpa [Function.comp_def, Pi.sub_def] using h' _ (u _ (comp_inv_mem_of_comp_mem h l m))⟩
theorem one_parameter_mem_trivial_mod_group (h : ∀ l ∈ Z, Continuous l) {τ : Multiplicative ℤ_[p] →* MulAut Y.Q} (c : Continuous fun z : _ × Y.Q => τ z.1 z.2) (m : τ (ofAdd 1) ∈ TrivialOnQuotientGroup Z Z') (z) : τ z ∈ TrivialOnQuotientGroup Z Z' := (mem_trivial_mod_group_iff i f).2 fun l o => by
  have := finiteDimensional_of_le i
  exact PadicInt.denseRange_natCast.induction_on (p := fun z => l ∘ τ (ofAdd z) - l ∈ Z') z.toAdd (Z'.closed_of_finiteDimensional.preimage ((continuous_pi fun y => (h l o).comp (c.comp (.prodMk_left y))).sub continuous_const))
    fun n => (mem_trivial_mod_group_iff i f).1 (by rw [← nsmul_one, ofAdd_nsmul, map_pow]; exact pow_mem m n) l o
end ProPGrothendieck.SO.A.U
