import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.CommonKernel.LayerHomology
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.LieAlgebra.TangentMaps

noncomputable section
namespace ProPGrothendieck.SO.F
open Filter Topology Matrix Module ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.MarkedExtensions₂.B
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup Ac)
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
open ProPGrothendieck.HyperbolicCurves (lg)
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {Z : Ac Y} {n : ℕ} {ρ : Z.E →* Matrix (Fin n) (Fin n) ℚ_[p]}
theorem finiteDimensional_padic_matrix : FiniteDimensional ℚ_[p] (SenTheoryCharts.Mx (Fin n) ℚ_[p]) := inferInstanceAs (FiniteDimensional ℚ_[p] (Matrix (Fin n) (Fin n) ℚ_[p]))
theorem exists_pow_mem_nhds_one {U : Set Z.E} (h : U ∈ 𝓝 1) (x : Z.E) : ∃ m ≠ 0, x ^ (m : ℕ) ∈ U := by
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 h)
  have := Subgroup.quotient_finite_of_isOpen _ N.isOpen
  obtain ⟨m, a, -, b⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (H := N.toSubgroup) Subgroup.index_ne_zero_of_finite x
  exact ⟨m, a.ne', interior_subset (hN b)⟩
theorem exists_matrix_projection (N : Submodule ℚ_[p] (Fin n → ℚ_[p])) : ∃ π : Matrix (Fin n) (Fin n) ℚ_[p], (∀ w, π *ᵥ w ∈ N) ∧ ∀ w ∈ N, π *ᵥ w = w := by
  obtain ⟨g, hg⟩ := N.subtype.exists_leftInverse_of_injective N.ker_subtype
  exact ⟨LinearMap.toMatrix' (N.subtype ∘ₗ g), fun w => by rw [LinearMap.toMatrix'_mulVec]; exact (g w).2,
    fun w m => by rw [LinearMap.toMatrix'_mulVec]; exact congrArg Subtype.val (LinearMap.congr_fun hg ⟨w, m⟩)⟩
theorem exists_isVirtuallyOuterModule_subquotient (r : IsVirtuallyOuterModule ρ) {N N' : Submodule ℚ_[p] (Fin n → ℚ_[p])} (l : N ≤ N') (s : ∀ e, ∀ v ∈ N, ρ e *ᵥ v ∈ N) (s' : ∀ e, ∀ v ∈ N', ρ e *ᵥ v ∈ N') :
    ∃ μ : Z.E →* Matrix (Fin n) (Fin n) ℚ_[p], IsVirtuallyOuterModule μ ∧ ∀ a b, μ a = μ b ↔ ∀ w ∈ N', ρ a *ᵥ w - ρ b *ᵥ w ∈ N := by
  obtain ⟨π, a1, a2⟩ := exists_matrix_projection N
  obtain ⟨π', b1, b2⟩ := exists_matrix_projection N'
  let P := (1 - π) * π'
  have e : ∀ w, P *ᵥ w = π' *ᵥ w - π *ᵥ π' *ᵥ w := fun w => by rw [← mulVec_mulVec, sub_mulVec, one_mulVec]
  have p1 : ∀ w, P *ᵥ w ∈ N' := fun w => e w ▸ sub_mem (b1 w) (l (a1 _))
  have p2 : ∀ w ∈ N', w - P *ᵥ w ∈ N := fun w m => by rw [e, b2 w m, sub_sub_cancel]; exact a1 _
  have p3 : ∀ w ∈ N, P *ᵥ w = 0 := fun w m => by rw [e, b2 w (l m), a2 w m, sub_self]
  have p4 : ∀ a, ∀ w ∈ N', P *ᵥ ρ a *ᵥ P *ᵥ w = P *ᵥ ρ a *ᵥ w := fun a w m => by rw [eq_comm, ← sub_eq_zero, ← mulVec_sub, ← mulVec_sub, p3 _ (s a _ (p2 w m))]
  have p5 : P * P = P := ext_iff_mulVec.2 fun w => by
    have : π *ᵥ P *ᵥ w = 0 := by rw [e, mulVec_sub, a2 _ (a1 _), sub_self]
    rw [← mulVec_mulVec, e (P *ᵥ w), b2 _ (p1 w), this, sub_zero]
  have p6 : ∀ a b, P * (ρ a * (P * (ρ b * P))) = P * (ρ a * (ρ b * P)) := fun a b => ext_iff_mulVec.2 fun w => by simp only [← mulVec_mulVec]; exact p4 a _ (s' b _ (p1 w))
  have p7 : ∀ B, P * (P * B) = P * B := fun B => by rw [← mul_assoc, p5]
  let μ : Z.E →* Matrix (Fin n) (Fin n) ℚ_[p] := ⟨⟨fun e => P * (ρ e * P) + (1 - P), by simp [p5]⟩, fun a b => by
    simp only [map_mul, mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, mul_assoc, p5, p6, p7]; abel⟩
  have o : ∀ e, ρ e = 1 → μ e = 1 := fun e h => by show P * (ρ e * P) + _ = _; simp [h, p5]
  refine ⟨μ, ⟨(continuous_const.mul (r.1.mul continuous_const)).add continuous_const, fun e m => o e (r.2.1 m), r.2.2.mono fun q => o _⟩, fun a b => add_left_inj _ |>.trans (ext_iff_mulVec.trans ⟨fun h w m => ?_, fun h w => ?_⟩)⟩
  · have := h w
    simp only [← mulVec_mulVec, p4 _ w m] at this
    simpa [mulVec_sub, this] using p2 _ (sub_mem (s' a w m) (s' b w m))
  · simp only [← mulVec_mulVec]
    rw [← sub_eq_zero, ← mulVec_sub, p3 _ (h _ (p1 w))]
theorem log_mul_rep_eq_rep_mul_log_conj₂ {e g : Z.E} {A B} (a : Tendsto (fun i : ℕ => ((p : ℚ_[p]) ^ i)⁻¹ • (ρ e ^ p ^ i - 1)) atTop (𝓝 A)) (b : Tendsto (fun i : ℕ => ((p : ℚ_[p]) ^ i)⁻¹ • (ρ (g⁻¹ * e * g⁻¹⁻¹) ^ p ^ i - 1)) atTop (𝓝 B)) :
    A * ρ g = ρ g * B := tendsto_nhds_unique (a.mul_const _) ((b.const_mul _).congr fun i => by
  rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, ← map_pow, ← map_pow, conj_pow, ← map_mul, ← map_mul]
  simp [mul_assoc])
theorem algebraMap_mulVec_eq_baseChange_mulVec (A : Matrix (Fin n) (Fin n) ℚ_[p]) (v : Fin n → ℚ_[p]) : (fun i => algebraMap _ ℂ_[p] ((A *ᵥ v) i)) = bc A *ᵥ fun i => algebraMap _ _ (v i) := funext fun i => RingHom.map_mulVec _ A v i
variable (p) in
abbrev flL (u A : Matrix (Fin n) (Fin n) ℚ_[p]) : Prop := Tendsto (fun i : ℕ => ((p : ℚ_[p]) ^ i)⁻¹ • (u ^ p ^ i - 1)) atTop (𝓝 A)
section
variable {u A : Matrix (Fin n) (Fin n) ℚ_[p]} (a : flL p u A)
theorem eventually_norm_sub_one_le_inv_sq : ∀ᶠ u in 𝓝 (1 : Matrix (Fin n) (Fin n) ℚ_[p]), ∀ i j, ‖(u - 1) i j‖ ≤ (p : ℝ)⁻¹ ^ 2 := eventually_all.2 fun i => eventually_all.2 fun j =>
  (((continuous_id.sub continuous_const).matrix_elem i j).norm.tendsto' 1 0 (by simp)).eventually (ge_mem_nhds (pow_pos (inv_prime_pos_and_le_half (p := p)).1 2))
include a
theorem tendsto_pow_prime_pow_one_of_log : Tendsto (fun k : ℕ => u ^ p ^ k) atTop (𝓝 1) := tendsto_pow_prime_pow_one_of_isLog (M := SenTheoryCharts.Mx (Fin n) ℚ_[p]) a
theorem matrix_log_pow_eq_smul (m : ℕ) : flL p (u ^ m) (m • A) := isLog_pow (M := SenTheoryCharts.Mx (Fin n) ℚ_[p]) a m
theorem log_mem_of_pow_sub_one_mem₂ (S : Submodule ℚ_[p] (Matrix (Fin n) (Fin n) ℚ_[p])) (k : ∀ m, u ^ m - 1 ∈ S) : A ∈ S := S.closed_of_finiteDimensional.mem_of_tendsto a (.of_forall fun _ => S.smul_mem _ (k _))
theorem sub_one_mem_of_log_mem₂ (S : NonUnitalSubalgebra ℚ_[p] (Matrix (Fin n) (Fin n) ℚ_[p])) (h : ∀ i j, ‖(u - 1) i j‖ ≤ (p : ℝ)⁻¹ ^ 2) (k : A ∈ S) : u - 1 ∈ S :=
  have := finiteDimensional_padic_matrix (p := p) (n := n)
  sub_one_mem_of_log_mem (M := SenTheoryCharts.Mx (Fin n) ℚ_[p]) S ((SenTheoryCharts.Mx.le_iff _ (by positivity)).2 h) a k
end
theorem exists_subalgebra_mulVec_mapsTo {N N' : Submodule ℚ_[p] (Fin n → ℚ_[p])} (l : N ≤ N') : ∃ T : NonUnitalSubalgebra ℚ_[p] (Matrix (Fin n) (Fin n) ℚ_[p]), ∀ B, B ∈ T ↔ ∀ v ∈ N', B *ᵥ v ∈ N :=
  ⟨⟨⟨⟨⟨{B | ∀ v ∈ N', B *ᵥ v ∈ N}, fun a b v m => by rw [add_mulVec]; exact add_mem (a v m) (b v m)⟩, fun v _ => by simp⟩,
    fun a b v m => by rw [← mulVec_mulVec]; exact a _ (l (b v m))⟩, fun c B a v m => by rw [smul_mulVec]; exact N.smul_mem c (a v m)⟩, fun _ => Iff.rfl⟩
theorem exists_subalgebra_flag_graded_commute (M : ℕ → Submodule ℚ_[p] (Fin n → ℚ_[p])) (i : ℕ) (g : Matrix (Fin n) (Fin n) ℚ_[p]) : ∃ S : Subalgebra ℚ_[p] (Matrix (Fin n) (Fin n) ℚ_[p]), ∀ B, B ∈ S ↔
    (∀ j, ∀ v ∈ M j, B *ᵥ v ∈ M j) ∧ ∀ v ∈ M (i + 1), g *ᵥ B *ᵥ v - B *ᵥ g *ᵥ v ∈ M i := by
  let S : Submodule ℚ_[p] (Matrix (Fin n) (Fin n) ℚ_[p]) := ⟨⟨⟨{B | (∀ j, ∀ v ∈ M j, B *ᵥ v ∈ M j) ∧ ∀ v ∈ M (i + 1), g *ᵥ B *ᵥ v - B *ᵥ g *ᵥ v ∈ M i},
    fun a b => ⟨fun j v m => by rw [add_mulVec]; exact add_mem (a.1 j v m) (b.1 j v m), fun v m => by simpa only [add_mulVec, mulVec_add, add_sub_add_comm] using add_mem (a.2 v m) (b.2 v m)⟩⟩, by simp⟩,
    fun c B a => ⟨fun j v m => by rw [smul_mulVec]; exact Submodule.smul_mem _ c (a.1 j v m), fun v m => by simpa only [smul_mulVec, mulVec_smul, smul_sub] using Submodule.smul_mem _ c (a.2 v m)⟩⟩
  exact ⟨S.toSubalgebra ⟨by simp, by simp⟩ fun B C a b => ⟨fun j v m => by rw [← mulVec_mulVec]; exact a.1 j _ (b.1 j v m), fun v m => by
    simpa only [← mulVec_mulVec, mulVec_sub, sub_add_sub_cancel] using add_mem (a.2 _ (b.1 _ v m)) (a.1 _ _ (b.2 v m))⟩, fun _ => Iff.rfl⟩
theorem exists_flag_of_logarithms {D : Set Z.E} {A : Z.E → Matrix (Fin n) (Fin n) ℚ_[p]} (hA : ∀ e ∈ D, flL p (ρ e) (A e)) (dc : ∀ g, ∀ e ∈ D, g * e * g⁻¹ ∈ D) : ∃ M : ℕ → Submodule ℚ_[p] (Fin n → ℚ_[p]),
    M 0 = ⊥ ∧ (∀ i v, v ∈ M (i + 1) ↔ ∀ e ∈ D, A e *ᵥ v ∈ M i) ∧ (∀ i, M i ≤ M (i + 1)) ∧ ∀ i g, ∀ v ∈ M i, ρ g *ᵥ v ∈ M i := by
  obtain ⟨M, z, mM⟩ : ∃ M : ℕ → Submodule ℚ_[p] (Fin n → ℚ_[p]), M 0 = ⊥ ∧ ∀ i v, v ∈ M (i + 1) ↔ ∀ e ∈ D, A e *ᵥ v ∈ M i :=
    ⟨fun i => i.rec ⊥ fun _ N => ⨅ e ∈ D, N.comap (A e).mulVecLin, rfl, fun i v => by simp⟩
  refine ⟨M, z, mM, fun i => ?_, fun i g => ?_⟩
  · induction i with
    | zero => exact z ▸ bot_le
    | succ i h => exact fun v m => (mM _ _).2 fun e k => h ((mM _ _).1 m e k)
  · induction i with
    | zero => exact fun v m => by rw [show v = 0 from z.le m, mulVec_zero]; exact zero_mem _
    | succ i h =>
      refine fun v m => (mM _ _).2 fun e k => ?_
      rw [mulVec_mulVec, log_mul_rep_eq_rep_mul_log_conj₂ (hA e k) (hA _ (dc g⁻¹ e k)), ← mulVec_mulVec]
      exact h _ ((mM _ _).1 m _ (dc _ e k))
theorem key_auxiliary_relation {𝓦 Θ} (w : IsInertiaFamily 𝓦 Θ) (rp : IsVirtuallyOuterModule ρ) {M : ℕ → Submodule ℚ_[p] (Fin n → ℚ_[p])} (le : ∀ i, M i ≤ M (i + 1)) (st : ∀ i g, ∀ v ∈ M i, ρ g *ᵥ v ∈ M i) (i : ℕ)
    (hA : ∀ J ∈ 𝓦, ∀ e ∈ J, Z.pr e = 1 → ∃ A, flL p (ρ e) A ∧ ∀ v ∈ M (i + 1), A *ᵥ v ∈ M i) {I} (hI : I ∈ 𝓦) {s} (hs : s ∈ I) {A} (a0 : flL p (ρ s⁻¹) A) {k : ℕ}
    (sk : ∀ i j, ‖(ρ s⁻¹ ^ p ^ k - 1) i j‖ ≤ (p : ℝ)⁻¹ ^ 2) (g) (pg : Z.pr g = 1) : ∀ v ∈ M (i + 1), ρ g *ᵥ (ρ s⁻¹ ^ p ^ k) *ᵥ v - (ρ s⁻¹ ^ p ^ k) *ᵥ ρ g *ᵥ v ∈ M i := by
  obtain ⟨_, _, sw, a1⟩ := w
  obtain ⟨μ, rμ, hμ⟩ := exists_isVirtuallyOuterModule_subquotient rp (le i) (st i) (st _)
  obtain ⟨T, hT⟩ := exists_subalgebra_mulVec_mapsTo (le i)
  have nr : HoldsNearIdentityInKernel 𝓦 (μ · = 1) := fun J j => by
    filter_upwards [rp.1.tendsto' 1 1 (map_one ρ) eventually_norm_sub_one_le_inv_sq] with e a b c
    obtain ⟨A, u, v⟩ := hA J j e b c
    rw [← map_one μ, hμ]
    simpa only [sub_mulVec, map_one] using (hT _).1 (sub_one_mem_of_log_mem₂ u T a ((hT _).2 v))
  obtain ⟨m, m0, h⟩ := exists_pow_mem_nhds_one (Continuous.tendsto' (f := fun x => (g * x * g⁻¹, x)) (by fun_prop) 1 1 (by simp) ((((a1 n μ rμ).1 nr) _ ((sw I hI).2.2.1 g)).2 I hI)) s⁻¹
  have q := pow_mem (inv_mem hs) m
  replace h := (hμ _ _).1 (h ⟨_, q, rfl⟩ q (by simp [pg]))
  obtain ⟨S, hS⟩ := exists_subalgebra_flag_graded_commute M i (ρ g)
  have s1 : ρ s⁻¹ ^ m ∈ S := by
    rw [← map_pow]
    exact (hS _).2 ⟨fun j => st j _, fun v u => by simpa only [mulVec_mulVec, ← map_mul, inv_mul_cancel_right] using h _ (st _ g v u)⟩
  have s2 := log_mem_of_pow_sub_one_mem₂ (matrix_log_pow_eq_smul a0 m) S.toSubmodule fun j => sub_mem (pow_mem s1 j) (one_mem S)
  rw [← Nat.cast_smul_eq_nsmul ℚ_[p], Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 m0)] at s2
  have s3 : ρ s⁻¹ ^ p ^ k - 1 ∈ S := sub_one_mem_of_log_mem₂ (matrix_log_pow_eq_smul a0 _) S.toNonUnitalSubalgebra sk (nsmul_mem s2 _)
  exact ((hS _).1 (by simpa using add_mem s3 (one_mem S))).2
theorem inertiaFlagsKept_holds : InertiaFlagsKept := by
  intro p _ Y Z 𝓦 Θ _ w ju I hI s hs O o
  obtain ⟨n, ρ, φ, rp, li, ho, ac⟩ := k_ho (Z := Z) o
  have sw := w.2.2.1
  choose! A hA using fun e (h : HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e)) => k_lm rp.1 rp.2.1 h
  let D : Set Z.E := {e | ∃ I ∈ 𝓦, e ∈ I ∧ Z.pr e = 1}
  have sm : ∀ e ∈ D, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e) := fun e ⟨I, a, b, _⟩ => ((sw I a).2.2.2.1 e b).1
  have dc : ∀ g, ∀ e ∈ D, g * e * g⁻¹ ∈ D := fun g e ⟨I, a, b, c⟩ => ⟨_, (sw I a).2.2.1 g, ⟨e, b, rfl⟩, by simp [c]⟩
  have di : ∀ e ∈ D, e⁻¹ ∈ D := fun e ⟨I, a, b, c⟩ => ⟨I, a, inv_mem b, by simp [c]⟩
  obtain ⟨M, z, mM, le, st⟩ := exists_flag_of_logarithms (fun e k => (hA e (sm e k)).1) dc
  let F (v : Fin n → ℚ_[p]) : Y.Q → ℂ_[p] := lgF φ fun j => algebraMap _ _ (v j)
  have f1 : ∀ e v, pb (Z.κ e) (F v) = F (ρ e⁻¹ *ᵥ v) := fun e v => ((ac e _).1.symm.trans (congrArg _ (algebraMap_mulVec_eq_baseChange_mulVec ..).symm) :)
  obtain ⟨r, hr⟩ := ju O o
  have top : ∀ i v, (∀ w : List (GeometricInertiaUnion 𝓦), w.length = i → w.foldr (lg ·.1) (F v) = 0) → v ∈ M i := fun i => by
    induction i with
    | zero => exact fun v h => z.ge <| show v = 0 from funext fun j => (algebraMap ℚ_[p] ℂ_[p]).injective ((congrFun (eq_zero_of_scalarCombination_eq_zero φ li (h [] rfl)) j).trans (map_zero _).symm)
    | succ i h =>
      refine fun v k => (mM _ _).2 fun e m => h _ fun w l => ?_
      obtain ⟨I, a, b, c⟩ := di e m
      have := (ac e⁻¹ fun j => algebraMap _ _ (v j)).2 (by simpa using sm e m)
      rw [inv_inv, (hA e (sm e m)).2.1, ← algebraMap_mulVec_eq_baseChange_mulVec] at this
      have q := k (w ++ [⟨_, I, a, _, b, c, rfl⟩]) (by simp [l])
      simp only [List.foldr_append, List.foldr_cons, List.foldr_nil, F] at q ⊢
      rw [this]
      exact q
  have a0 := (hA _ ((sw I hI).2.2.2.1 _ (inv_mem hs)).1).1
  obtain ⟨k, sk⟩ := ((tendsto_pow_prime_pow_one_of_log a0).eventually eventually_norm_sub_one_le_inv_sq).exists
  have key := fun i => key_auxiliary_relation w rp le st i (fun J j e b c => ⟨_, (hA e (sm e ⟨J, j, b, c⟩)).1, fun v m => (mM _ _).1 m e ⟨J, j, b, c⟩⟩) hI hs a0 sk
  let W (i : ℕ) := Submodule.span ℂ_[p] (F '' M i)
  have ind : ∀ i j (T : End ℂ_[p] (Y.Q → ℂ_[p])), (∀ v ∈ M i, ∃ w ∈ M j, F w = T (F v)) → ∀ l ∈ W i, T l ∈ W j := fun i j T h =>
    (Submodule.span_le (p := (W j).comap T)).2 (by rintro _ ⟨v, m, rfl⟩; exact Submodule.subset_span (h v m))
  have ik := fun i e => ind i i (pb (Z.κ e)) fun v m => ⟨_, st i _ v m, (f1 e v).symm⟩
  refine ⟨p ^ k, pow_ne_zero _ (Fact.out : p.Prime).ne_zero, r, W, Submodule.span_eq_bot.2 ?_, fun l => (Iff.trans ?_ (ho l).symm), fun i => ⟨Submodule.span_mono (Set.image_mono (le i)), fun l m => ⟨map_pow Z.κ s _ ▸ ik _ _ l m, ?_, ?_⟩⟩⟩
  · rintro _ ⟨v, m, rfl⟩
    rw [show v = 0 from z.le m]; simp [F, ← Pi.zero_def]
  · refine ⟨fun m => (Submodule.span_le (p := LinearMap.range (lgF φ))).2 (by rintro _ ⟨v, -, rfl⟩; exact ⟨_, rfl⟩) m, ?_⟩
    rintro ⟨x, rfl⟩
    rw [pi_eq_sum_univ' x, map_sum]
    refine sum_mem fun j _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨Pi.single j 1, top r _ fun w l => hr w l _ ((ho _).2 ⟨_, rfl⟩), congrArg (lgF (C := ℂ_[p]) φ) (funext fun a => ?_)⟩)
    simp [Pi.single_apply, apply_ite]
  · rintro _ ⟨q, rfl⟩
    exact k_j Z q ▸ ik _ _ l m
  · rintro _ ⟨g, pg, rfl⟩
    rw [← map_pow, ← map_inv, ← map_mul, ← map_mul]
    refine ind _ _ (pb _ - pb _) (fun v u => ⟨_, key i g pg _ (st _ g⁻¹ v u), ?_⟩) l m
    rw [LinearMap.sub_apply, f1, f1, ← map_sub]
    refine congrArg (lgF (C := ℂ_[p]) φ) (funext fun a => ?_)
    simp only [mulVec_mulVec, ← map_pow, ← map_mul, Pi.sub_apply, map_sub, _root_.mul_inv_rev, inv_inv, inv_pow, mul_assoc, mul_inv_cancel, mul_one]
end ProPGrothendieck.SO.F
