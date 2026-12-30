import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.ComplexTorus.Basic
import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.Constructible.Cone
import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.Galois.Embedding
import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.ThetaFunction.Immersion
import Gln.AbelianVarieties.MumfordTate.ThetaModels.Foundations.ThetaFunction.Riemann

section

open Abc.Constructible Abc.Holomorphic
namespace Abc.ComplexTorus

open Filter Topology Asymptotics Metric MvPolynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {r : ℕ}

noncomputable def mixedMonomial (d : ℕ) (β : Option (Fin r) → Fin (d + 1)) (τ : Fin r →
    ℂ) (y : Fin 2 → ℂ)
    (b : ℂ) : ℂ :=
  (∏ i, τ i ^ (β (some i)).1) * b ^ (r * d - ∑ i, (β (some i)).1) *
    (y 1 ^ (β none).1 * y 0 ^ (d - β none))

theorem sectionMonomial_smul (d : ℕ) (β : Option (Fin r) → Fin (d + 1)) (τ : Fin r → ℂ) (y : Fin 2 →
    ℂ)
    (b c : ℂ) : mixedMonomial d β (b • τ) (c • y) b = b ^ (r * d) * c ^ d * mixedMonomial d β τ y
      1 := by
  obtain ⟨k, hk⟩ : ∃ k, r * d = ∑ i, (β (some i)).1 + k := Nat.exists_eq_add_of_le (by
    simpa using Finset.sum_le_card_nsmul Finset.univ _ d fun i _ =>
      Nat.lt_succ_iff.1 (β (some i)).2)
  obtain ⟨l, hl⟩ : ∃ l, d = β none + l := Nat.exists_eq_add_of_le (by omega)
  simp only [mixedMonomial, Pi.smul_apply, smul_eq_mul, hk, Nat.add_sub_cancel_left,
    Nat.sub_eq_of_eq_add' hl, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [show c ^ d = c ^ (β none + l) from congrArg _ hl]
  ring

omit [FiniteDimensional ℂ E] in
theorem differentiableOn_finset_prod_complex {V : Set E} {f : Fin r → E → ℂ} (s : Finset (Fin r))
    (h : ∀ i, DifferentiableOn ℂ (f i) V) : DifferentiableOn ℂ (fun z => ∏ i ∈ s, f i z) V := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simpa only [Finset.prod_insert hi] using (h i).fun_mul ih

omit [FiniteDimensional ℂ E] in
@[fun_prop]
theorem differentiableOn_sectionMonomial {V : Set E} {τ : E → Fin r → ℂ} {y : E → Fin 2 →
    ℂ} {b : E → ℂ} (d : ℕ)
    (β : Option (Fin r) → Fin (d + 1)) (hτ : DifferentiableOn ℂ τ V) (hy : DifferentiableOn ℂ y V)
    (hb : DifferentiableOn ℂ b V) :
      DifferentiableOn ℂ (fun z => mixedMonomial d β (τ z) (y z) (b z)) V :=
  ((differentiableOn_finset_prod_complex _ fun i => (differentiableOn_pi.1 hτ i).pow _).mul
    (hb.pow _)).mul (((differentiableOn_pi.1 hy 1).pow _).mul ((differentiableOn_pi.1 hy 0).pow _))

variable {A D : Set E} {Λ : Set E} {τ : E → Fin r → ℂ} {y : E → Fin 2 → ℂ}

structure IsMeromorphicData (A D Λ : Set E) (τ : E → Fin r → ℂ) (y : E → Fin 2 → ℂ) : Prop where
  opn : IsOpen A
  cpt : IsCompact D
  dτ : DifferentiableOn ℂ τ A
  dy : Differentiable ℂ y
  cov : ∀ z, ∃ l ∈ Λ, z - l ∈ D
  per : ∀ l ∈ Λ, ∃ c : E → ℂ, Continuous c ∧ ∀ z, (z + l ∈ A ↔ z ∈ A) ∧ τ (z + l) = τ z ∧
    y (z + l) = c z • y z
  loc : ∀ x, ∃ (V : Set E) (b : E → ℂ) (p : E → Fin r → ℂ), IsOpen V ∧ x ∈ V ∧
    DifferentiableOn ℂ b V ∧ DifferentiableOn ℂ p V ∧ (∀ z ∈ V, ∃ᶠ w in 𝓝 z, b w ≠ 0) ∧
    ∀ z ∈ V, b z ≠ 0 → z ∈ A ∧ p z = b z • τ z

noncomputable def auxiliaryFunction (τ : E → Fin r → ℂ) (y : E → Fin 2 →
    ℂ) (d : ℕ) (c : (Option (Fin r) → Fin (d + 1)) → ℂ) (z : E) : ℂ :=
  ∑ β, c β * mixedMonomial d β (τ z) (y z) 1

theorem IsMeromorphicData.exists_compact_norm_le (h : IsMeromorphicData A D Λ τ y) :
    ∃ K, IsCompact K ∧ K ⊆ A ∧ ∀ z ∈ A, ∃ N ∈ 𝓝 z, ∃ C : ℝ,
    ∀ d c, ∀ z ∈ N, ∃ w ∈ K,
      ‖auxiliaryFunction τ y d c z‖ ≤ C ^ d * ‖auxiliaryFunction τ y d c w‖ := by
  choose V b p V1 V2 b1 p1 b2 b3 using h.loc
  choose K N K1 N1 K2 K3 using fun x => exists_compact_maximum_off_zeros (V1 x) (V2 x) (b1 x)
    (b2 x x (V2 x))
  obtain ⟨T, -, hT⟩ := h.cpt.elim_nhds_subcover (fun x => interior (N x) ∩ V x) fun x _ =>
    inter_mem (interior_mem_nhds.2 (N1 x)) ((V1 x).mem_nhds (V2 x))
  refine ⟨⋃ x ∈ T, K x, T.isCompact_biUnion fun x _ => K1 x, Set.iUnion₂_subset fun x _ w hw =>
    (b3 x w (K2 x w hw).1 (K2 x w hw).2).1, fun z hz => ?_⟩
  obtain ⟨l, l1, l2⟩ := h.cov z
  obtain ⟨γ, γ1, γ2⟩ := h.per l l1
  obtain ⟨x, x1, x2⟩ := Set.mem_iUnion₂.1 (hT l2)
  obtain ⟨K', N', k1, n1, k2, k3⟩ :=
    exists_compact_maximum_off_zeros ((isOpen_interior.inter (V1 x)).inter h.opn)
    ⟨x2, (γ2 _).1.1 (by simpa using hz)⟩ ((b1 x).mono fun _ h => h.1.2) (b2 x _ x2.2)
  obtain ⟨M, hM⟩ := (K1 x).exists_bound_of_continuousOn
    ((b1 x).continuousOn.mono fun w hw => (K2 x w hw).1)
  obtain ⟨M', hM'⟩ := k1.exists_bound_of_continuousOn (((b1 x).continuousOn.mono
    fun w hw => (k2 w hw).1.1.2).inv₀ fun w hw => (k2 w hw).2)
  have t : Tendsto (· - l) (𝓝 z) (𝓝 (z - l)) := (continuous_sub_right l).tendsto z
  refine ⟨_, t (inter_mem n1 (γ1.norm.continuousAt.eventually (gt_mem_nhds (lt_add_one _)))),
    (‖γ (z - l)‖ + 1) * (M' * M) ^ r, fun d c z' hz' => ?_⟩
  have dτ := h.dτ
  have dp := p1 x
  have dy := h.dy
  have db := b1 x
  obtain ⟨w, w1, w2⟩ := k3 (auxiliaryFunction τ y d c) (DifferentiableOn.mono (by
    unfold auxiliaryFunction
    fun_prop) Set.inter_subset_right) _ hz'.1
  obtain ⟨w', w3, w4⟩ := K3 x (fun z => ∑ β, c β * mixedMonomial d β (p x z) (y z) (b x z)) (by
    fun_prop) w (interior_subset (k2 w w1).1.1.1)
  have e : ∀ w ∈ V x, b x w ≠ 0 → ∑ β, c β * mixedMonomial d β (p x w) (y w) (b x w) =
      b x w ^ (r * d) * auxiliaryFunction τ y d c w := fun w a a' => by
    rw [(b3 x w a a').2, auxiliaryFunction, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    have := sectionMonomial_smul d β (τ w) (y w) (b x w) 1
    rw [one_smul] at this
    rw [this]
    ring
  have e' : auxiliaryFunction τ y d c z' = γ (z' - l) ^ d * auxiliaryFunction τ y d c (z' - l) := by
    rw [auxiliaryFunction, auxiliaryFunction, Finset.mul_sum, ← sub_add_cancel z' l, (γ2 _).2.1,
      (γ2 _).2.2, add_sub_cancel_right]
    refine Finset.sum_congr rfl fun β _ => ?_
    have := sectionMonomial_smul d β (τ (z' - l)) (y (z' - l)) 1 (γ (z' - l))
    rw [one_smul] at this
    rw [this]
    ring
  refine ⟨w', Set.mem_biUnion x1 w3, ?_⟩
  rw [e w (k2 w w1).1.1.2 (k2 w w1).2, e w' (K2 x w' w3).1 (K2 x w' w3).2, norm_mul, norm_mul,
    norm_pow, norm_pow, ← le_inv_mul_iff₀ (pow_pos (norm_pos_iff.2 (k2 w w1).2) _), ← inv_pow,
    ← norm_inv] at w4
  have a1 := hM w' w3
  have a2 : ‖(b x w)⁻¹‖ ≤ M' := hM' w w1
  have a3 : ‖γ (z' - l)‖ ≤ ‖γ (z - l)‖ + 1 := le_of_lt hz'.2
  have a4 := (norm_nonneg _).trans a2
  rw [e', norm_mul, norm_pow, mul_pow, ← pow_mul, mul_pow, mul_assoc, mul_assoc]
  exact mul_le_mul (by gcongr) (w2.trans (w4.trans (by gcongr))) (norm_nonneg _) (by positivity)

theorem IsMeromorphicData.exists_finset_eq_zero_of_isBigO (h : IsMeromorphicData A D Λ τ y) :
    ∃ (S : Finset E) (L : ℕ), ↑S ⊆ A ∧ ∀ d c,
    (∀ a ∈ S, (fun w => auxiliaryFunction τ y d c (a + w)) =O[𝓝 0] fun w => ‖w‖ ^ (L * d + 1)) →
      ∀ z ∈ A, auxiliaryFunction τ y d c z = 0 := by
  have := FiniteDimensional.proper ℂ E
  obtain ⟨K, k1, k2, k3⟩ := h.exists_compact_norm_le
  obtain ⟨δ, δ0, hδ⟩ := k1.exists_cthickening_subset_open h.opn k2
  obtain ⟨S, a1, a2, a3⟩ := k1.finite_cover_balls (half_pos δ0)
  obtain ⟨L, hL⟩ : ∃ L : ℕ, ∀ d c, ∀ z ∈ cthickening δ K, ∃ w ∈ K,
      ‖auxiliaryFunction τ y d c z‖ ≤ 2 ^ (L * d) * ‖auxiliaryFunction τ y d c w‖ := by
    choose! N N1 C hC using k3
    obtain ⟨T, t1, t2⟩ := (k1.cthickening (r := δ)).elim_nhds_subcover N fun x hx => N1 x (hδ hx)
    obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (∑ x ∈ T, |C x|) (one_lt_two (α := ℝ))
    refine ⟨L, fun d c z hz => ?_⟩
    obtain ⟨x, x1, x2⟩ := Set.mem_iUnion₂.1 (t2 hz)
    refine (hC x (hδ (t1 x x1)) d c z x2).imp fun w hw => ⟨hw.1, hw.2.trans
      (mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_) (norm_nonneg _))⟩
    rw [abs_pow, pow_mul]
    exact pow_le_pow_left₀ (abs_nonneg _) ((Finset.single_le_sum (f := fun x => |C x|)
      (fun _ _ => abs_nonneg _) x1).trans hL.le) d
  refine ⟨a2.toFinset, L, by simpa using a1.trans k2, fun d c hH u hu => ?_⟩
  obtain ⟨N, n1, C, hC⟩ := k3 u hu
  obtain ⟨k, hk, e⟩ := hC d c u (mem_of_mem_nhds n1)
  have df : DifferentiableOn ℂ (auxiliaryFunction τ y d c) A := by
    have dτ := h.dτ
    have dy := h.dy
    unfold auxiliaryFunction
    fun_prop
  replace hL := hL d c
  clear hC
  generalize auxiliaryFunction τ y d c = g at *
  generalize L * d = n at *
  obtain ⟨z, z1, z2⟩ := k1.exists_isMaxOn ⟨k, hk⟩ (df.continuousOn.mono k2).norm
  obtain ⟨a, ha, hz⟩ := Set.mem_iUnion₂.1 (a3 z1)
  have sub : ball a δ ⊆ cthickening δ K :=
    ball_subset_closedBall.trans (closedBall_subset_cthickening (a1 ha) δ)
  have H' : g =O[𝓝 a] fun w => ‖w - a‖ ^ (n + 1) := by
    have := (hH a (a2.mem_toFinset.2 ha)).comp_tendsto
      (k := fun w => w - a) (l' := 𝓝 a) (tendsto_sub_nhds_zero_iff.2 tendsto_id)
    simpa [Function.comp_def] using this
  have g0 : g a = 0 := by
    obtain ⟨C, hC⟩ := H'.bound
    simpa using hC.self_of_nhds
  have S := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (f := g)
    (R₂ := 2 ^ n * ‖g z‖) (n := n) (df.mono (sub.trans hδ))
    (fun w hw => by
      obtain ⟨k, hk, e⟩ := hL w (sub hw)
      rw [g0, mem_closedBall_zero_iff]
      exact e.trans (mul_le_mul_of_nonneg_left (z2 hk) (by positivity)))
    (by
      simp only [g0, sub_zero]
      exact H'.trans_isLittleO ((isLittleO_pow_pow n.lt_succ_self).comp_tendsto
        (tendsto_norm_sub_self a)))
    (ball_subset_ball (half_le_self δ0.le) hz)
  have d' : dist z a / δ ≤ 1 / 2 := by
    rw [div_le_iff₀ δ0]
    linarith [mem_ball.1 hz]
  rw [g0, dist_zero_right] at S
  replace S := S.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) d' _)
    (by positivity))
  rw [pow_succ, mul_right_comm, ← mul_assoc, ← mul_pow] at S
  norm_num at S
  have : ‖g k‖ ≤ ‖g z‖ := z2 hk
  rw [norm_le_zero_iff.1 (by linarith : ‖g k‖ ≤ 0), norm_zero, mul_zero] at e
  exact norm_le_zero_iff.1 e

theorem IsMeromorphicData.exists_polynomial_relation (h : IsMeromorphicData A D Λ τ y)
    (h2 : Module.finrank ℂ E = r) :
    ∃ Q : MvPolynomial (Option (Fin r)) ℂ, Q ≠ 0 ∧ ∀ z ∈ A, y z 0 ≠ 0 →
      eval (fun o => o.elim (y z 1 / y z 0) (τ z)) Q = 0 := by
  classical
  obtain ⟨S, L, hS, hH⟩ := h.exists_finset_eq_zero_of_isBigO
  obtain ⟨k, hk⟩ : ∃ k, S.card * (L + 1) ^ r = k := ⟨_, rfl⟩
  choose B hB using fun a : S => exists_linear_conditions_isBigO_pow (fun β x =>
    mixedMonomial k β (τ x) (y x) 1) (a := a)
    (fun β => analyticOnNhd_of_differentiableOn_open h.opn (by
      have dτ := h.dτ
      have dy := h.dy
      fun_prop) _ (hS a.2)) (L * k + 1)
  let T : Matrix (S × (Fin (Module.finrank ℂ E) → Fin (L * k + 1))) (Option (Fin r) →
    Fin (k + 1)) ℂ :=
    fun x β => B x.1 x.2 β
  obtain ⟨c, c1, c0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (T.mulVecLin.ker_ne_bot_of_finrank_lt (by
      simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe,
        Fintype.card_fin, Fintype.card_fun, h2, Fintype.card_option]
      calc _ ≤ S.card * ((L + 1) * (k + 1)) ^ r := by
            gcongr
            nlinarith [Nat.zero_le L, Nat.zero_le k]
        _ = k * (k + 1) ^ r := by rw [mul_pow, ← mul_assoc, hk]
        _ < _ := by
            rw [pow_succ' _ r]
            exact Nat.mul_lt_mul_of_pos_right k.lt_succ_self (by positivity)))
  let e : (Option (Fin r) → Fin (k + 1)) → Option (Fin r) →₀ ℕ :=
    fun β => Finsupp.equivFunOnFinite.symm fun j => (β j).1
  have ei : Function.Injective e := fun β β' z => funext fun j =>
    Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective z) j)
  refine ⟨∑ β, monomial (e β) (c β), fun z => c0 (funext fun β => ?_), fun u hu y0 => ?_⟩
  · simpa [coeff_sum, coeff_monomial, ei.eq_iff] using congrArg (fun q : MvPolynomial _ _ =>
      q.coeff (e β)) z
  have := hH k c (fun a ha => hB ⟨a, ha⟩ c fun α => (Finset.sum_congr rfl fun β _ =>
    mul_comm _ _).trans
    (congrFun (LinearMap.mem_ker.1 c1) (⟨a, ha⟩, α))) u hu
  refine mul_left_cancel₀ (pow_ne_zero k y0) ?_
  rw [mul_zero, ← this, auxiliaryFunction, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [eval_monomial, Finsupp.prod_fintype, e, mixedMonomial, pow_zero, implies_true,
    Fintype.prod_option,
    Finsupp.equivFunOnFinite_symm_apply_apply, Option.elim, one_pow,
    div_pow, pow_sub₀ _ y0 (Nat.lt_succ_iff.1 (β none).2)]
  field_simp

end Abc.ComplexTorus

end

section

open Abc.AbelianVariety Abc.Galois Abc.ThetaFunction
namespace Abc.ComplexTorus

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : AlgNumberField} {e : AlgNumbers →+* ℂ} {B : Variety M}
    {w : B.X ⟶ B.X}
  {j : RealVector (Fin g) →+ ValuedPoint B (e.comp (algebraMap M AlgNumbers))} {σ : RingAut ℂ}

theorem mem_realLattice_iff_exists {x : RealVector (Fin g)} :
    x ∈ realLattice g ↔ ∃ l, x = latticeVector l := by
  refine ⟨fun h => ?_, fun ⟨l, h⟩ => AddSubgroup.subset_closure ⟨l, h.symm⟩⟩
  induction h using AddSubgroup.closure_induction with
  | mem x h => exact h.imp fun _ => Eq.symm
  | zero => exact ⟨0, by ext <;> simp [latticeVector]⟩
  | add x y _ _ a b =>
    obtain ⟨l, rfl⟩ := a
    obtain ⟨m, rfl⟩ := b
    exact ⟨l + m, by ext <;> simp [latticeVector]⟩
  | neg x _ a =>
    obtain ⟨l, rfl⟩ := a
    exact ⟨-l, by ext <;> simp [latticeVector]⟩

def toRealHom (g : ℕ) : RatVector (Fin g) →+ RealVector (Fin g) :=
  AddMonoidHom.mk' toRealVector fun a b => by ext <;> simp [toRealVector]

theorem nsmul_mem_realLattice_iff {n : ℕ} {a : RatVector (Fin g)} :
    n • toRealVector a ∈ realLattice g ↔ n • a ∈ integralLattice _ := by
  rw [mem_integralLattice_iff_realVector_eq, ← mem_realLattice_iff_exists]
  exact iff_of_eq (congrArg _ (map_nsmul (toRealHom g) n a).symm)

theorem ratCast_mem_realLattice_iff {a : RatVector (Fin g)} :
    toRealVector a ∈ realLattice g ↔ a ∈ integralLattice _ := by
      simpa using nsmul_mem_realLattice_iff (n := 1)

theorem exists_rational_of_nsmul_mem_realLattice {n : ℕ} (hn : n ≠ 0) {x : RealVector (Fin g)}
    (h : n • x ∈ realLattice g) : ∃ a, toRealVector a = x := by
  obtain ⟨l, hl⟩ := mem_realLattice_iff_exists.1 h
  exact exists_realVector_eq_of_rational ⟨n, l, hn, by rw [Nat.cast_smul_eq_nsmul, hl]⟩

theorem exists_rational_restriction_of_maps_realLattice {U : RealVector (Fin g) →ₗ[ℝ] RealVector
    (Fin g)} (h : ∀ l ∈ realLattice g, U l ∈ realLattice g) :
    ∃ U' : RatVector (Fin g) →ₗ[ℚ] RatVector (Fin g),
      (∀ a, toRealVector (U' a) = U (toRealVector a)) ∧ ∀ l ∈ integralLattice _,
      U' l ∈ integralLattice _ := by
  choose f hf using fun a : RatVector (Fin g) => show ∃ b, toRealHom g b = U (toRealHom g a) by
    obtain ⟨m, m0, hm⟩ := exists_nsmul_mem_integralLattice a
    exact exists_rational_of_nsmul_mem_realLattice m0 (map_nsmul U m _ ▸ h _
      (nsmul_mem_realLattice_iff.2 hm))
  refine ⟨(AddMonoidHom.mk' f fun a b => realVector_injective (show toRealHom g _ = toRealHom g _ by
    simp only [map_add, hf])).toRatLinearMap, hf, fun l hl => ratCast_mem_realLattice_iff.1 ?_⟩
  exact (congrArg (· ∈ realLattice g) (hf l)).mpr (h _ (ratCast_mem_realLattice_iff.2 hl))

theorem theta_map_eq_of_congruent_id (h : IsPeriodMatrix Ω) {n : ℕ} (hn : n ≠ 0)
    {U : RatVector (Fin g) →ₗ[ℚ] RatVector (Fin g)}
    (hU : ∀ a, (2 * n ^ 2) • a ∈ integralLattice _ → U a - a ∈ integralLattice _)
      {a : RatVector (Fin g)} (ha : n • a ∈ integralLattice _) :
    realTheta Ω (toRealVector (U a)) = realTheta Ω (toRealVector a) := by
  have n0 : ((2 * n : ℕ) : ℚ) ≠ 0 := by positivity
  obtain ⟨b, rfl⟩ : ∃ b, a = (2 * n) • b := ⟨((2 * n : ℕ) : ℚ)⁻¹ • a, by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ n0]⟩
  have hμ := hU b (by rwa [smul_smul, show n * (2 * n) = 2 * n ^ 2 by ring] at ha)
  obtain ⟨s, t, e1, e2⟩ := exists_int_symplecticForm_and_dotProduct ha hμ
  have := (riemann_relations_theta h one_ne_zero).per ((2 * n) • b) _ (nsmul_mem hμ (2 * n))
  rw [smul_sub, add_sub_cancel, ← smul_sub, ← map_nsmul] at this
  rw [this]
  generalize (2 * n) • b = a at e1
  generalize U b - b = l at e1 e2
  have : ((2 * n) • l).1 ⬝ᵥ ((2 * n) • l).2 + ratSymplectic a ((2 * n) • l) = 2 *
    (2 * n ^ 2 * t + s) := by
    rw [← e1, ← e2]
    simp only [ratSymplectic, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul]
    simp only [nsmul_eq_mul]
    push_cast
    ring
  rw [this, expPiI_congr (t := 0) (2 * n ^ 2 * t + s) (by push_cast; ring), expPiI_zero, one_mul]

end Abc.ComplexTorus

end

section

section
open Abc.AbelianVariety Abc.Galois Abc.ThetaFunction
namespace Abc.ComplexTorus

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : AlgNumberField} {e : AlgNumbers →+* ℂ} {B : Variety M}
    {w : B.X ⟶ B.X}
  {j : RealVector (Fin g) →+ ValuedPoint B (e.comp (algebraMap M AlgNumbers))} {σ : RingAut ℂ}
section
variable {τ : RingAut ℂ} {a a' a'' b b' : RealVector (Fin g)} {n : ℕ}

theorem mem_integralLattice_iff : a ∈ realLattice g ↔ ∃ l, latticeVector l = a :=
  (SetLike.ext_iff.1 (AddMonoidHom.mk' latticeVector fun _ _ =>
    latticeVector_add _ _).range.closure_eq a :)

noncomputable def realBasis (g : ℕ) := (Pi.basisFun ℝ (Fin g)).prod (Pi.basisFun ℝ (Fin g))

theorem standardBasis_mem_integralLattice (i) : realBasis g i ∈ realLattice g := by
  rcases i with i | i
  · exact mem_integralLattice_iff.2 ⟨(Pi.single i 1, 0), by
      rw [latticePoint_single_fst]; ext j <;> simp [realBasis]⟩
  · exact mem_integralLattice_iff.2 ⟨(0, Pi.single i 1), by
      rw [latticePoint_single_snd]; ext j <;> simp [realBasis]⟩

theorem integralLattice_le_of_standardBasis {G : AddSubgroup (RealVector (Fin g))} (h : ∀ i,
    realBasis g i ∈ G) : realLattice g ≤ G := fun a ha => by
  obtain ⟨l, rfl⟩ := mem_integralLattice_iff.1 ha
  rw [← (realBasis g).sum_repr (latticeVector l)]
  refine sum_mem fun i _ => ?_
  rcases i with i | i
  · simpa [realBasis, latticeVector, Int.cast_smul_eq_zsmul] using zsmul_mem (h (.inl i)) (l.1 i)
  · simpa [realBasis, latticeVector, Int.cast_smul_eq_zsmul] using zsmul_mem (h (.inr i)) (l.2 i)

theorem conjugate_iff_map_point_eq (hσ : ∀ z ∈ M, σ (e z) = e z) :
    CarriesPoint j σ a a' ↔ ValuedPoint.mapRing B _ (ringAut_comp_embedding_eq hσ) (j a) = j a' :=
  ⟨fun k => ValuedPoint.ext k, fun k => congrArg ValuedPoint.toSchemeHom k⟩

noncomputable def sixteenSymplectic (g : ℕ) : LinearMap.BilinForm ℝ (RealVector (Fin g)) :=
  LinearMap.mk₂ ℝ (fun a b => 16 * realSymplectic a b) (fun _ _ _ => by
    rw [realSymplectic_add_fst, mul_add])
    (fun _ _ _ => by rw [realSymplectic_smul_fst, mul_left_comm, smul_eq_mul])
    (fun _ _ _ => by rw [realSymplectic_add_snd, mul_add])
    fun _ _ _ => by rw [realSymplectic_smul_snd, mul_left_comm, smul_eq_mul]

variable {A A' : LinearMap.BilinForm ℝ (RealVector (Fin g))}

theorem bilinForm_ext_of_nsmul_basis {m : ℕ} (m0 : m ≠ 0)
    (k : ∀ i i', A (m • realBasis g i) (m • realBasis g i') = A' (m • realBasis g i)
      (m • realBasis g i')) : A = A' :=
  LinearMap.ext_basis (realBasis g) (realBasis g) fun i i' => by
    have := k i i'
    simp only [map_nsmul, LinearMap.smul_apply] at this
    exact nsmul_right_injective m0 (nsmul_right_injective m0 this)

end

end Abc.ComplexTorus

end

section
open Abc.AbelianVariety Abc.Galois Abc.ThetaFunction
namespace Abc.ComplexTorus

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : AlgNumberField} {e : AlgNumbers →+* ℂ} {B : Variety M}
    {w : B.X ⟶ B.X}
  {j : RealVector (Fin g) →+ ValuedPoint B (e.comp (algebraMap M AlgNumbers))} {σ : RingAut ℂ}

theorem exists_eq_of_mem_integralLattice {a : RealVector (Fin g)} (h : a ∈ realLattice g) :
    ∃ l, latticeVector l = a := by
  induction h using AddSubgroup.closure_induction with
  | mem x hx => exact hx
  | zero => exact ⟨0, latticeVector_zero⟩
  | add x y _ _ a b =>
    obtain ⟨l, rfl⟩ := a
    obtain ⟨l', rfl⟩ := b
    exact ⟨_, latticeVector_add l l'⟩
  | neg x _ a =>
    obtain ⟨l, rfl⟩ := a
    exact ⟨-l, by ext <;> simp [latticeVector]⟩

theorem isLattice_map_integralLattice (A : RealVector (Fin g) ≃L[ℝ] (Fin g → ℂ)) :
    IsFullLattice ((realLattice g).map A.toLinearEquiv.toLinearMap.toAddMonoidHom) := by
  refine ⟨discreteTopology_of_isOpen_singleton_zero ?_, by_contra fun c => ?_⟩
  · convert (Metric.isOpen_ball (x := 0) (ε := 1)).preimage
      (A.symm.continuous.comp continuous_subtype_val) using 1
    ext ⟨_, a, ha, rfl⟩
    obtain ⟨l, rfl⟩ := exists_eq_of_mem_integralLattice ha
    have k : ∀ z : ℤ, ‖(z : ℝ)‖ < 1 → (z : ℝ) = 0 := fun z hz => by
      rw [Real.norm_eq_abs, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt] at hz
      exact_mod_cast Int.abs_lt_one_iff.1 hz
    simp only [Set.mem_singleton_iff, Subtype.ext_iff, Set.mem_preimage, Function.comp,
      mem_ball_zero_iff]
    change A _ = 0 ↔ ‖A.symm (A _)‖ < 1
    rw [A.symm_apply_apply, A.map_eq_zero_iff]
    exact ⟨fun e => by simp [e], fun e => Prod.ext
      (funext fun i =>
        k _ (((norm_le_pi_norm (latticeVector l).1 i).trans (norm_fst_le _)).trans_lt e))
      (funext fun i =>
        k _ (((norm_le_pi_norm (latticeVector l).2 i).trans (norm_snd_le _)).trans_lt e))⟩
  · obtain ⟨f, f0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 c)
    have := linearMap_eq_zero_of_lattice (N := f ∘ₗ A.toLinearEquiv.toLinearMap) fun l =>
      hf (Submodule.subset_span ⟨_, AddSubgroup.subset_closure ⟨l, rfl⟩, rfl⟩)
    exact f0 (LinearMap.ext fun z => by simpa using LinearMap.congr_fun this (A.symm z))

theorem exists_theta_four_add_period (h : IsPeriodMatrix Ω) {l : RealVector (Fin g)}
    (hl : l ∈ realLattice g) : ∃ c : (Fin g → ℂ) → ℂ, Continuous c ∧
    ∀ z, holomorphicCoordinate 4 Ω (z + periodPoint Ω l) = c z • holomorphicCoordinate 4 Ω z := by
  obtain ⟨l, rfl⟩ := exists_eq_of_mem_integralLattice hl
  obtain ⟨P, hP⟩ := h.exists_continuousLinearEquiv_periodMap
  refine ⟨fun z =>
    (expPiI (((4 : ℕ) : ℂ) ^ 2 * (complexOfReal (P.symm z + latticeVector l).1 ⬝ᵥ P
      (P.symm z + latticeVector l))))⁻¹ *
    (expPiI (((4 : ℕ) : ℂ) ^ 2 * realSymplectic (P.symm z) (latticeVector l)) *
      expPiI (((4 : ℕ) : ℂ) ^ 2 * (complexOfReal (P.symm z).1 ⬝ᵥ P (P.symm z)))), ?_, fun z => ?_⟩
  · have := differentiable_expPiI.continuous
    refine Continuous.mul (Continuous.inv₀ ?_ fun _ => expPiI_ne_zero _) ?_ <;>
      simp only [realSymplectic, complexOfReal, dotProduct] <;> fun_prop
  · obtain ⟨a, rfl⟩ := P.surjective z
    have := h.thetaCoordinate_add_latticeVector (m := 4) (by decide) a l
    rw [h.thetaCoordinate_eq_smul_holomorphicCoordinate,
      h.thetaCoordinate_eq_smul_holomorphicCoordinate, ← hP, map_add] at this
    simp only [P.symm_apply_apply]
    rw [mul_smul, mul_smul, ← this, ← hP, map_add, inv_smul_smul₀ (expPiI_ne_zero _)]

theorem additionLaws_conjugate {T J : Type} [AddCommGroup T] {x : T → J →
    ℂ} (h : HasAdditionLaws 2 x) (σ : RingAut ℂ) :
    HasAdditionLaws 2 fun a i => σ (x a i) := by
  refine ⟨fun a e => h.ne a (funext fun i => by simpa using congrFun e i), fun i i' l => ?_⟩
  obtain ⟨P, h1, h2⟩ := h.law i i' l
  refine ⟨P.map σ, fun d hd => h1 fun c => hd (by rw [MvPolynomial.coeff_map, c, map_zero]),
    fun a b => ?_⟩
  rw [← map_prod, ← map_mul, ← map_mul, ← h2, ← MvPolynomial.eval₂_eq_eval_map]
  refine Eq.trans ?_ (MvPolynomial.eval₂_comp (σ : ℂ →+* ℂ) _ P).symm
  congr 1
  funext s
  cases s <;> rfl

end Abc.ComplexTorus

end

end
