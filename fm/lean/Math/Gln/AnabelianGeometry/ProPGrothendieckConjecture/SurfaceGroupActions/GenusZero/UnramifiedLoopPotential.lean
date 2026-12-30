import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusZero.ExactnessDefs

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped Classical
section
variable {Q K : Type} [Group Q] [TopologicalSpace Q] [NormedField K] [CharZero K] {V : Subgroup Q}
theorem exists_hom_in_general_position {S : Type} [Finite S] (u w : S → Q) : ∃ f : Q → K, IsZeroExtendedHom V f ∧ ∀ s (l : Q → K), IsZeroExtendedHom V l → f (u s) = f (w s) → l (u s) = l (w s) := by
  let W : Submodule K (Q → K) := ⟨⟨⟨{f | IsZeroExtendedHom V f}, fun a b => ⟨a.1.add b.1, fun x m => by simp [a.2.1 x m, b.2.1 x m], fun x m y m' => by
    simp only [Pi.add_apply, a.2.2 x m y m', b.2.2 x m y m']; ring⟩⟩, continuous_const, by simp, by simp⟩,
    fun r _ a => ⟨a.1.const_smul r, fun x m => by simp [a.2.1 x m], fun x m y m' => by simp only [Pi.smul_apply, a.2.2 x m y m', smul_add]⟩⟩
  obtain ⟨f, a, b⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists W
    (fun s : {s // ∃ l ∈ W, l (u s) - l (w s) ≠ 0} => (LinearMap.proj (φ := fun _ : Q => K) (u s.1) : (Q → K) →ₗ[K] K) - (LinearMap.proj (φ := fun _ : Q => K) (w s.1) : (Q → K) →ₗ[K] K)) fun s => let ⟨l, a, b⟩ := s.2; ⟨l, a, by simpa using b⟩
  exact ⟨f, a, fun s l c d => by_contra fun e => b ⟨s, l, c, sub_ne_zero.2 e⟩ (by simp [d])⟩
theorem exists_potential_of_unramified_loop [V.FiniteIndex] {l : Q → K} (h : IsZeroExtendedHom V l) {x : Q} (u : ∀ q (j : ℕ), l (q⁻¹ * x ^ j * q) = 0) : ∃ t : Q → K, ∀ a b, a⁻¹ * x * b ∈ V → l (a⁻¹ * x * b) = t a - t b := by
  obtain ⟨L, e⟩ : ∃ L : Q → K, ∀ v ∈ V, ∀ y, L (v * y) = l v + L y := ⟨fun y => l (y * ((y⁻¹ : Q) : Q ⧸ V).out), fun v m y => by
    have := QuotientGroup.eq.1 (QuotientGroup.out_eq' ((y⁻¹ : Q) : Q ⧸ V)).symm
    rw [inv_inv] at this
    simp only [_root_.mul_inv_rev, QuotientGroup.mk_mul_of_mem _ (V.inv_mem m), mul_assoc, h.2.2 v m _ this]⟩
  have z : (V.normalCore.index : K) ≠ 0 := Nat.cast_ne_zero.2 Subgroup.FiniteIndex.index_ne_zero
  refine ⟨fun a => (∑ j ∈ Finset.range V.normalCore.index, L (a⁻¹ * x ^ j)) / V.normalCore.index, fun a b m => ?_⟩
  have s := Finset.sum_range_sub (fun j => L (a⁻¹ * x ^ j)) V.normalCore.index
  have t := e _ (V.normalCore_le (V.normalCore_normal.conj_mem' _ (V.normalCore.pow_index_mem x) a)) a⁻¹
  have r (j : ℕ) : L (a⁻¹ * x ^ (j + 1)) = l (a⁻¹ * x * b) + L (b⁻¹ * x ^ j) := by rw [← e _ m]; congr 1; group
  simp only [r, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_zero, mul_one] at s
  rw [u, mul_inv_cancel_right] at t
  field_simp
  linear_combination s + t
theorem eq_zero_of_sum_mul_pow_eq_zero {n : Type} [Fintype n] (l t : n → K) (h : ∀ j : ℕ, ∑ a, l a * t a ^ j = 0) (b : n) (e : ∀ a, t a = t b → l a = l b) : l b = 0 := by
  have k (P : Polynomial K) : ∑ a, l a * P.eval (t a) = 0 := by
    simp only [Polynomial.eval_eq_sum_range, Finset.mul_sum, mul_left_comm (l _)]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, h]
  have := k (Lagrange.basis (Finset.univ.image t) id (t b))
  rw [Finset.sum_congr rfl (g := fun a => if t a = t b then l b else 0) fun a _ => by
    split_ifs with c
    · rw [c, e a c]; exact (congrArg _ (Lagrange.eval_basis_self (Set.injOn_id _) (by simp))).trans (mul_one _)
    · rw [← id_eq (t a), Lagrange.eval_basis_of_ne (Ne.symm c) (by simp), mul_zero]] at this
  simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_eq_zero, Nat.cast_eq_zero] at this
  exact this.resolve_left (Finset.card_ne_zero.2 ⟨b, by simp⟩)
end
open scoped MvPowerSeries.WithPiTopology in
theorem continuous_coeff_mul_mul {p : ℕ} [Fact p.Prime] {Q σ n : Type} [TopologicalSpace Q] [Fintype n] {D : Q → Matrix n n (PS p σ)} (h : ∀ a b I, Continuous fun q => D q a b I) (A B : Matrix n n (PS p σ)) (a b I) :
    Continuous fun q => (A * D q * B) a b I :=
  have : Continuous D := continuous_matrix fun a b => continuous_pi (h a b)
  have : Continuous fun q => (A * D q * B) a b := ((continuous_const.matrix_mul this).matrix_mul continuous_const).matrix_elem a b
  (continuous_apply I).comp this
theorem markedInducedFamilyExists_of_lemmas (ik : IK) (fs : HomsSeparateCosets) (ul : UnramifiedHomomorphismExists) : MarkedInducedFamilyExists := by
  intro p _ X γ m α β x O y ms hy
  obtain ⟨V, l, o, i3, hl, ly, lu⟩ := ul p X γ m α β x O y ms hy
  have : V.FiniteIndex := ⟨by omega⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' i3
  let e := (Finite.equivFinOfCardEq hk).symm
  obtain ⟨g, bg⟩ : ∃ g : Fin (k + 3) → X.Q, Function.Bijective fun a => (g a : X.Q ⧸ V) := ⟨fun a => (e a).out, by simpa using e.bijective⟩
  have ne (a b) (h : (g a)⁻¹ * g b ∈ V) : a = b := bg.1 (QuotientGroup.eq.2 h)
  have cj (q) (h : q ∈ V.normalCore) (u) : u⁻¹ * q * u ∈ V := V.normalCore_le (V.normalCore_normal.conj_mem' q h u)
  choose q qn ql using fun s : Fin (k + 3) × Fin (k + 3) => show ∃ q ∈ V.normalCore, s.1 ≠ s.2 → ∃ f : X.F, IsZeroExtendedHom V f ∧ f ((g s.1)⁻¹ * q * g s.1) ≠ f ((g s.2)⁻¹ * q * g s.2) by
    by_cases c : s.1 = s.2
    · exact ⟨1, one_mem _, fun h => (h c).elim⟩
    obtain ⟨f, a, q, b, d⟩ := fs p X V _ _ (V.normalCore.isOpen_of_isClosed_of_finiteIndex (V.normalCore_isClosed (V.isClosed_of_isOpen o))) inferInstance V.normalCore_le fun h => c (ne _ _ h).symm
    exact ⟨_, V.normalCore_normal.conj_mem q b (g s.2), fun _ => ⟨f, a, by simpa [mul_assoc] using d⟩⟩
  obtain ⟨f, hf, ge⟩ := exists_hom_in_general_position (K := ℂ_[p]) (V := V) (fun s : (_ × _) × Bool => (g s.1.1)⁻¹ * cond s.2 y (q s.1) * g s.1.1) fun s => (g s.1.2)⁻¹ * cond s.2 y (q s.1) * g s.1.2
  obtain ⟨c, P, ρ, c0, fa, -, E⟩ := ik p X V f (Fin 1) _ g o hf bg
  obtain ⟨R, hR⟩ : ∃ R : X.Q → _, ∀ q, R q = P.1 * ρ q * P⁻¹.1 := ⟨_, fun _ => rfl⟩
  have hρ (q) : ρ q = P⁻¹.1 * R q * P.1 := by simp only [hR, mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one]
  have Rm (u v) : R (u * v) = R u * R v := by simp only [hR, map_mul, mul_assoc, Units.inv_mul_cancel_left]
  have Rc := continuous_coeff_mul_mul (fun a b I => (fa a b I).1) P.1 P⁻¹.1
  simp only [← hR] at E Rc
  have Z (q a b) (h : (g a)⁻¹ * q * g b ∉ V) : R q a b = 0 := funext fun I => (E q a b I).trans (if_neg h)
  let D : X.Q → Matrix _ _ (PS p (Fin 1)) := fun q => of fun a b => l ((g a)⁻¹ * q * g b) • R q a b
  refine ⟨1, k, ρ, fun q => P⁻¹.1 * D q * P.1, fa, fun W w => ?_, ⟨continuous_coeff_mul_mul (fun a b I => ?_) _ _, fun u v => ?_⟩, fun j => ?_, fun t => ly ?_⟩
  · obtain ⟨Y, hY⟩ : ∃ Y, Y = P.1 * W * P⁻¹.1 := ⟨_, rfl⟩
    have w' (u) : Y * R u = R u * Y := by simp only [hR, hY, mul_assoc, Units.inv_mul_cancel_left]; rw [← mul_assoc W, w, mul_assoc]
    have d : Y.IsDiag := fun a b h => by
      have r : (R (q (a, b))).IsDiag := fun a' b' h' => Z _ _ _ fun s => h' (ne _ _ (by simpa [mul_assoc] using V.mul_mem (V.inv_mem (cj _ (qn (a, b)) (g a'))) s))
      have := congrFun₂ (w' (q (a, b))) a b
      rw [← r.diagonal_diag, mul_diagonal, diagonal_mul, mul_comm] at this
      refine by_contra fun s => ?_
      obtain ⟨f', s1, s2⟩ := ql (a, b) h
      have := mul_right_cancel₀ s this
      have := congrFun this (.single default 1)
      exact s2 (ge ((a, b), false) f' s1 (by simpa [E, cj _ (qn _), c0] using this.symm))
    refine ⟨Y 0 0, ?_⟩
    have : Y = scalar _ (Y 0 0) := d.diagonal_diag.symm.trans (congrArg diagonal (funext fun a => by
      have := congrFun₂ (w' (g a * (g 0)⁻¹)) a 0
      rw [← d.diagonal_diag, mul_diagonal, diagonal_mul, mul_comm] at this
      exact mul_left_cancel₀ (fun s => by simpa [E] using show R _ a 0 0 = 0 from congrFun s 0) this))
    generalize Y 0 0 = s at this
    rw [← P.mul_right_inj, ← (scalar_commute s (Commute.all s) _).eq, ← this, hY, Units.inv_mul_cancel_right]
  · exact (hl.1.comp (f := fun q => (g a)⁻¹ * q * g b) (by fun_prop)).mul (Rc a b I)
  · have : D (u * v) = D u * R v + R u * D v := Matrix.ext fun a b => by
      simp only [D, Rm, of_apply, Matrix.add_apply, mul_apply, Finset.smul_sum, ← Finset.sum_add_distrib, smul_mul_assoc, mul_smul_comm, ← add_smul]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases s : (g a)⁻¹ * u * g d ∈ V
      · by_cases t : (g d)⁻¹ * v * g b ∈ V
        · rw [← hl.2.2 _ s _ t]; simp only [mul_assoc, mul_inv_cancel_left]
        · simp [Z _ _ _ t]
      · simp [Z _ _ _ s]
    simp only [this, hρ, mul_add, add_mul, mul_assoc, Units.mul_inv_cancel_left]
  · obtain ⟨t, ht⟩ := exists_potential_of_unramified_loop hl (lu j)
    have : D (x j) = diagonal (fun a => t (g a) • 1) * R (x j) - R (x j) * diagonal fun a => t (g a) • 1 := Matrix.ext fun a b => by
      by_cases s : (g a)⁻¹ * x j * g b ∈ V
      · simp [D, ht _ _ s, sub_smul]
      · simp [D, Z _ _ _ s]
    exact ⟨P⁻¹.1 * diagonal (fun a => t (g a) • 1) * P.1, by simp only [this, hρ, mul_sub, sub_mul, mul_assoc, Units.mul_inv_cancel_left]⟩
  · rw [trace_mul_cycle, Units.mul_inv, one_mul] at t
    obtain ⟨b, hb⟩ := bg.2 (1 : X.Q)
    have m : (g b)⁻¹ ∈ V := by simpa using QuotientGroup.eq.1 hb
    have m' : g b ∈ V := V.inv_mem_iff.1 m
    have := eq_zero_of_sum_mul_pow_eq_zero (fun a => l ((g a)⁻¹ * y * g a)) (fun a => c * f ((g a)⁻¹ * y * g a)) (fun j => ?_) b fun a s => ge ((a, b), true) l hl (mul_left_cancel₀ c0 s)
    · have yv : y ∈ V := by_contra fun s => ly (hl.2.1 y s)
      have r := hl.2.2 _ m' _ (V.mul_mem (V.mul_mem m yv) m')
      rw [this, mul_assoc, mul_inv_cancel_left, hl.2.2 _ yv _ m'] at r
      linear_combination r
    · have := congrArg (MvPowerSeries.coeff (.single default j)) t
      rw [trace, map_sum, map_zero, Finset.sum_congr rfl (g := fun a => l ((g a)⁻¹ * y * g a) * (c * f ((g a)⁻¹ * y * g a)) ^ j / j.factorial) fun a _ => by
        show l _ * R y a a _ = _
        rw [E]
        split_ifs with s
        · simp [mul_div_assoc]
        · simp [hl.2.1 _ s], ← Finset.sum_div] at this
      simpa [Nat.factorial_ne_zero] using this
end ProPGrothendieck.SurfaceGroupOuterActions.K
