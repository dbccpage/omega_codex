import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.FreeProPEvaluation
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Deformations.IdealDescentReduction

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix Filter
open ProPGrothendieck.SurfaceGroupOuterActions.B (ConvergesOnOpenPolydisc₄ norm_coeff_matrix_mul_le idS idH idM commutant_scalar_iff_exists_minor_det_ne_zero id_ne id_dom)
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {σ : Type}
def hasAnalyticCoeffBounds (f : X.Q → PS p σ) : Prop := ∀ r < (1 : ℝ), 0 < r → ∃ M, ∃ δ < 1, ∀ I : σ →₀ ℕ, HasAugmentationDecay (M * r⁻¹ ^ I.degree) δ fun q => f q I
theorem hasAnalyticCoeffBounds.gw {f : X.Q → PS p σ} (h : hasAnalyticCoeffBounds f) (q) : ConvergesOnOpenPolydisc₄ (f q) := fun r a b => let ⟨M, _, _, c⟩ := h r a b; ⟨M, fun I => by simpa [IteratedDifference₂] using (c I).2 [] q⟩
theorem hasAnalyticCoeffBounds.op {f : X.Q → PS p σ} (h : hasAnalyticCoeffBounds f) {T} (o : EvOp T) : hasAnalyticCoeffBounds fun q I => T (fun y => f y I) q := fun r a b =>
  let ⟨M, δ, c, d⟩ := h r a b; let ⟨ε, e, C, k⟩ := o.bd δ c; ⟨C * M, ε, e, fun I => mul_assoc C M _ ▸ k _ _ (d I)⟩
theorem hasSum_iteratedDifference_mul {ι : Type} {f : ι → X.F} {c : ι → ℂ_[p]} {g : X.F} (h : ∀ q, HasSum (fun i => f i q * c i) (g q)) (l) : ∀ q, HasSum (fun i => IteratedDifference₂ l (f i) q * c i) (IteratedDifference₂ l g q) := by
  induction l with
  | nil => exact h
  | cons x l i => exact fun q => by simpa only [IteratedDifference₂, sub_mul] using (i (x * q)).sub (i q)
theorem eventually_norm_iteratedDifference_tail_le [Finite σ] {f : X.Q → PS p σ} (h : hasAnalyticCoeffBounds f) {t : σ → ℂ_[p]} (ht : ∀ i, ‖t i‖ < 1) {g : X.F} (hg : ∀ q, HasSum (fun I : σ →₀ ℕ => f q I * I.prod fun i m => t i ^ m) (g q)) :
    ∃ δ < 1, ∀ ε > 0, ∀ᶠ S : Finset (σ →₀ ℕ) in atTop, ∀ l y, ‖IteratedDifference₂ l (g - ∑ I ∈ S, (I.prod fun i m => t i ^ m) • fun q => f q I) y‖ ≤ ε * δ ^ l.length := by
  classical
  have := Fintype.ofFinite σ
  obtain ⟨r, r1, r2⟩ := exists_between ((pi_norm_lt_iff zero_lt_one).2 ht)
  have r0 := (norm_nonneg t).trans_lt r1
  obtain ⟨M, δ, a, b⟩ := h r r2 r0
  refine ⟨max 0 δ, by simp [a], fun ε e => ?_⟩
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := r⁻¹ * ‖t‖) (by positivity) (by rw [inv_mul_lt_iff₀ r0]; simpa)).const_mul M
  obtain ⟨N, hN⟩ := eventually_atTop.1 (this.eventually (ge_mem_nhds (by simpa using e : M * 0 < ε)))
  refine (eventually_ge_atTop (Finsupp.finite_of_degree_le N).toFinset).mono fun S hS l y => ?_
  have k := hasSum_iteratedDifference_mul (f := fun I q => f q I) (c := fun I => if I ∈ S then 0 else I.prod fun i m => t i ^ m) (g := g - ∑ I ∈ S, (I.prod fun i m => t i ^ m) • fun q => f q I) (fun q => by
    convert (hg q).sub (hasSum_sum_of_ne_finset_zero (f := fun I => if I ∈ S then f q I * I.prod fun i m => t i ^ m else 0) (s := S) fun I hI => if_neg hI) using 1
    · funext I; split_ifs <;> simp
    · rw [Pi.sub_apply, Finset.sum_apply]
      exact congrArg _ (Finset.sum_congr rfl fun I hI => by rw [if_pos hI, mul_comm]; rfl)) l y
  refine le_of_tendsto' k.norm fun U => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun I _ => ?_
  split_ifs with hI
  · simp only [mul_zero, norm_zero]; positivity
  have d : N ≤ I.degree := le_of_not_ge fun d => hI (hS (by simpa using d))
  have e1 : ‖I.prod fun i m => t i ^ m‖ ≤ ‖t‖ ^ I.degree := by
    rw [Finsupp.prod, norm_prod, Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => by rw [norm_pow]; gcongr; exact norm_le_pi_norm t i
  have e2 := (ev_mono (b I) le_rfl (le_max_right 0 δ) (le_max_left _ _)).2 l y
  rw [norm_mul]
  refine (mul_le_mul e2 e1 (norm_nonneg _) ((norm_nonneg _).trans e2)).trans ?_
  rw [mul_right_comm, mul_assoc M, ← mul_pow]
  exact mul_le_mul_of_nonneg_right (hN _ d) (by positivity)
theorem continuous_and_hasSum_operator_key [Finite σ] {f : X.Q → PS p σ} (h : hasAnalyticCoeffBounds f) {t : σ → ℂ_[p]} (ht : ∀ i, ‖t i‖ < 1) {g : X.F} (hg : ∀ q, HasSum (fun I : σ →₀ ℕ => f q I * I.prod fun i m => t i ^ m) (g q)) :
    Continuous g ∧ ∀ T, EvOp T → ∀ q, HasSum (fun I : σ →₀ ℕ => T (fun y => f y I) q * I.prod fun i m => t i ^ m) (T g q) := by
  obtain ⟨δ, a, b⟩ := eventually_norm_iteratedDifference_tail_le h ht hg
  have m : ∀ I, (fun q => f q I) ∈ evS X := fun I => let ⟨_, ε, c, d⟩ := h 2⁻¹ (by norm_num) (by norm_num); ⟨_, ε, c, d I⟩
  have ms : ∀ S : Finset (σ →₀ ℕ), (∑ I ∈ S, (I.prod fun i m => t i ^ m) • fun q => f q I) ∈ evS X := fun S => Submodule.sum_mem _ fun I _ => Submodule.smul_mem _ _ (m I)
  have c : Continuous g := TendstoUniformly.continuous (p := atTop) (F := fun S : Finset (σ →₀ ℕ) => ∑ I ∈ S, (I.prod fun i m => t i ^ m) • fun q => f q I)
    (Metric.tendstoUniformly_iff.2 fun ε e => (b (ε / 2) (by positivity)).mono fun S hS y => by
      rw [dist_eq_norm]; exact (hS [] y).trans_lt (by simpa using e)) (.of_forall fun S => let ⟨_, _, _, d⟩ := ms S; d.1)
  refine ⟨c, fun T o q => ?_⟩
  obtain ⟨δ', -, C, d⟩ := o.bd δ a
  obtain ⟨L, hL⟩ := o.lin
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e => (b (ε / (|C| + 1)) (by positivity)).mono fun S hS => ?_
  have an : HasAugmentationDecay _ δ _ := ⟨c.sub (let ⟨_, _, _, d⟩ := ms S; d.1), hS⟩
  have mg : g ∈ evS X := by simpa using (evS X).add_mem ⟨_, δ, a, an⟩ (ms S)
  have := (d _ _ an).2 [] q
  rw [hL _ ⟨_, δ, a, an⟩, map_sub, map_sum, ← hL _ mg] at this
  simp only [map_smul, ← hL _ (m _), IteratedDifference₂, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, List.length_nil, pow_zero, mul_one] at this
  rw [mem_closedBall_iff_norm']
  simp only [mul_comm (T _ q)]
  refine this.trans ?_
  rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_left ((le_abs_self C).trans (by simp)) e.le
variable {n : Type} [Fintype n] [DecidableEq n] {ρ : X.Q →* Matrix n n (PS p σ)} {D : X.Q → Matrix n n (PS p σ)}
theorem repDerivation_apply_one (d : IsFamilyDerivation ρ D) : D 1 = 0 := by simpa using d.2 1 1
variable [Finite σ] [Nonempty n]
theorem hasAnalyticCoeffBounds_rep (rp : FamiliesFromGenerators₂) (f : IsIntegralFamily₂ ρ) (k l) : hasAnalyticCoeffBounds fun q => ρ q k l := fun r a b => let ⟨δ, c, d⟩ := (rp.2 p X σ n ρ f).1 r a b; ⟨1, δ, c, fun I => by rw [one_mul]; exact d k l I⟩
theorem hasAnalyticCoeffBounds_derivation (rp : FamiliesFromGenerators₂) (f : IsIntegralFamily₂ ρ) (d : IsFamilyDerivation ρ D) {M : ℝ} (h : ∀ i k l I, ‖D (X.z i) k l I‖ ≤ M) (k l) : hasAnalyticCoeffBounds fun q => D q k l := by
  have b : ∀ q k l I, ‖D q k l I‖ ≤ |M| := fun q => mem_closed_submonoid_of_generators₂ X.pro X.fr ⟨⟨{q | ∀ k l I, ‖D q k l I‖ ≤ |M|}, fun {x y} a b k l I => by
      rw [d.2]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by simpa using norm_coeff_matrix_mul_le a (fun k l I => ((f k l I).2 y).1) k l I) (by simpa using norm_coeff_matrix_mul_le (fun k l I => ((f k l I).2 x).1) b k l I))⟩,
      fun k l I => by rw [repDerivation_apply_one d]; exact norm_zero.trans_le (abs_nonneg M)⟩ (by
      change IsClosed {q | ∀ k l I, ‖D q k l I‖ ≤ |M|}
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun k => isClosed_iInter fun l => isClosed_iInter fun I => isClosed_le (d.1 k l I).norm continuous_const) (fun i k l I => (h i k l I).trans (le_abs_self M)) q
  obtain ⟨u, u0, u1⟩ := NormedField.exists_norm_lt ℂ_[p] (r := (|M| + 1)⁻¹) (by positivity)
  have u2 : ∀ q k l I, ‖u * D q k l I‖ < 1 := fun q k l I => by
    rw [norm_mul, ← inv_mul_cancel₀ (a := |M| + 1) (by positivity)]
    exact mul_lt_mul'' u1 ((b q k l I).trans_lt (by simp)) (norm_nonneg _) (norm_nonneg _)
  let B : X.Q →* Matrix (n ⊕ n) (n ⊕ n) (PS p σ) := ⟨⟨fun q => fromBlocks (ρ q) (u • D q) 0 (ρ q), by simp [repDerivation_apply_one d]⟩, fun x y => by simp [fromBlocks_multiply, d.2, add_comm]⟩
  have fB : IsIntegralFamily₂ B := by
    rintro (k | k) (l | l) I
    · refine ⟨(f k l I).1, fun q => ⟨((f k l I).2 q).1, ?_⟩⟩
      rw [← fromBlocks_one]; exact ((f k l I).2 q).2
    · refine ⟨(d.1 k l I).const_mul u, fun q => ⟨(u2 q k l I).le, ?_⟩⟩
      rw [← fromBlocks_one]; exact (congrArg norm (sub_zero _)).trans_lt (u2 q k l 0)
    · refine ⟨continuous_const (y := 0), fun q => ⟨norm_zero.trans_le zero_le_one, ?_⟩⟩
      rw [← fromBlocks_one]; exact (congrArg norm (sub_zero _)).trans_lt (norm_zero.trans_lt zero_lt_one)
    · refine ⟨(f k l I).1, fun q => ⟨((f k l I).2 q).1, ?_⟩⟩
      rw [← fromBlocks_one]; exact ((f k l I).2 q).2
  intro r a c
  obtain ⟨N, δ, e, g⟩ := hasAnalyticCoeffBounds_rep rp fB (.inl k) (.inr l) r a c
  refine ⟨‖u⁻¹‖ * N, δ, e, fun I => ?_⟩
  convert hasAugmentationDecay_smul u⁻¹ (g I) using 1
  · ring
  · exact funext fun q => (inv_mul_cancel_left₀ (norm_pos_iff.1 u0) _).symm
variable {t : σ → ℂ_[p]}
attribute [local instance] id_dom
omit [Nonempty n] in
theorem idS_cw_of_analytic_bounds (ht : ∀ i, ‖t i‖ < 1) {D' : X.Q → Matrix n n (PS p Empty)} (g : ∀ k l, hasAnalyticCoeffBounds fun q => D q k l) (s : ∀ q k l, idS t (D q k l) (D' q k l)) {T} (o : EvOp T) (q k l) :
    idS t (cw T D q k l) (cw T D' q k l) := ⟨((g k l).op o).gw q, (continuous_and_hasSum_operator_key (g k l) ht fun q => (s q k l).2).2 T o q⟩
variable {A : Subalgebra ℂ_[p] (PS p σ)} {φ : A →ₐ[ℂ_[p]] PS p Empty} (h : idH t A φ) (rp : FamiliesFromGenerators₂) (f : IsIntegralFamily₂ ρ) {ρ' : X.Q →* Matrix n n (PS p Empty)} (m : IsSpecialisationAt ρ t ρ')
include rp f m
theorem idS_rep_entries (q k l) : idS t (ρ q k l) (ρ' q k l) := ⟨(hasAnalyticCoeffBounds_rep rp f k l).gw q, m.2 q k l⟩
include h
theorem exists_rep_subalgebra_common_lift : ∃ U : X.Q →* Matrix n n A, ⇑ρ = (fun i => (U i).map A.val.toRingHom) ∧ ⇑ρ' = fun i => (U i).map φ.toRingHom := by
  obtain ⟨U, a, b⟩ := h.mat (idS_rep_entries rp f m)
  have i := Matrix.map_injective (m := n) (n := n) (f := A.val.toRingHom) Subtype.val_injective
  have a' := congrFun a
  exact ⟨⟨⟨U, i ((a' 1).symm.trans ((map_one ρ).trans (map_one A.val.toRingHom.mapMatrix).symm))⟩, fun x y => i (by beta_reduce; rw [Matrix.map_mul, ← a', ← a', ← a', map_mul])⟩, a, b⟩
theorem idS_idM_entries (o s j) : idS t (idM o ρ s j) (idM o ρ' s j) := by
  obtain ⟨U, a, b⟩ := exists_rep_subalgebra_common_lift h rp f m
  have e : ∀ {S : Type} [CommRing S] (g : A →+* S), idM o (fun i => (U i).map g) s j = g (idM o U s j) := fun g => by
    have : (single j.1 j.2 1 : Matrix n n _) = (single j.1 j.2 1).map g := by rw [map_single, map_one]
    cases s
    · exact congrFun (congrFun this o) o
    · simp only [idM]
      rw [this, ← Matrix.map_mul, ← Matrix.map_mul, Matrix.sub_apply, Matrix.sub_apply, map_sub]; rfl
  rw [a, b, e, e]; exact h.2 _
theorem exists_derivation_idS_specialization {D} (d : IsFamilyDerivation ρ D) (g : ∀ k l, hasAnalyticCoeffBounds fun q => D q k l) : ∃ D', IsFamilyDerivation ρ' D' ∧ ∀ q k l, idS t (D q k l) (D' q k l) := by
  obtain ⟨U, a, b⟩ := exists_rep_subalgebra_common_lift h rp f m
  let V : X.Q → Matrix n n A := fun q => of fun k l => ⟨D q k l, h.1 _ ((g k l).gw q)⟩
  refine ⟨fun q => (V q).map φ.toRingHom, ⟨fun k l I => Subsingleton.elim 0 I ▸ (continuous_and_hasSum_operator_key (g k l) m.1 fun q => (h.2 (V q k l)).2).1, fun x y => ?_⟩, fun q k l => h.2 (V q k l)⟩
  have : V (x * y) = V x * U y + U x * V y := Matrix.map_injective (f := A.val.toRingHom) Subtype.val_injective (by
    beta_reduce; rw [Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul, ← congrFun a x, ← congrFun a y]; exact d.2 x y)
  beta_reduce; rw [this, Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul, b]
theorem scalarCommutant_of_specialization (s : HasScalarCommutant₃ ρ') : HasScalarCommutant₃ ρ :=
  let ⟨u, a⟩ := (commutant_scalar_iff_exists_minor_det_ne_zero (Classical.arbitrary n) ρ').1 s; (commutant_scalar_iff_exists_minor_det_ne_zero _ ρ).2 ⟨u, id_ne (h.det fun _ _ => idS_idM_entries h rp f m _ _ _) a⟩
end ProPGrothendieck.SurfaceGroupOuterActions.K
