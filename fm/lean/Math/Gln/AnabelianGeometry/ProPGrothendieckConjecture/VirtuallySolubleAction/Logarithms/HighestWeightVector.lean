import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.PolynomialLayers
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open Filter Topology LieAlgebra Metric
attribute [local instance 100] LieRing.ofAssociativeRing
section
variable {C A : Type} [NormedField C] [NormedRing A] [NormedAlgebra C A] [IsUltrametricDist A]
theorem a0_add {x y : A} {δ : ℝ} (a : ‖x‖ ≤ δ) (b : ‖y‖ ≤ δ) : ‖x + y‖ ≤ δ := (IsUltrametricDist.norm_add_le_max x y).trans (max_le a b)
theorem norm_pow_sub_one_le_of_norm_sub_one_le {u : A} {ε : ℝ} (e : ε ≤ 1) (h : ‖u - 1‖ ≤ ε) (n : ℕ) : ‖u ^ n - 1‖ ≤ ε := by
  induction n with
  | zero => simpa using (norm_nonneg _).trans h
  | succ n ih =>
    rw [show u ^ (n + 1) - 1 = (u ^ n - 1) * (u - 1) + (u ^ n - 1) + (u - 1) by rw [pow_succ]; noncomm_ring]
    exact a0_add (a0_add ((norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (h.trans e)).trans ih)) ih) h
theorem a0_key {u a : A} {ε : ℝ} (e : ε ≤ 1) (h : ‖u - 1‖ ≤ ε) (h' : ‖a - 1‖ ≤ ε) (n : ℕ) : ‖u ^ n - a ^ n - n • (u - a)‖ ≤ ε * ‖u - a‖ := by
  induction n with
  | zero => simpa using mul_nonneg ((norm_nonneg _).trans h) (norm_nonneg _)
  | succ n ih =>
    rw [show u ^ (n + 1) - a ^ (n + 1) - (n + 1) • (u - a) = (u ^ n - 1) * (u - a) + ((u ^ n - a ^ n - n • (u - a)) * (a - 1) + (u ^ n - a ^ n - n • (u - a))) + n • (u - a) * (a - 1) by
      rw [pow_succ, pow_succ, succ_nsmul]; generalize n • (u - a) = z; noncomm_ring]
    refine a0_add (a0_add ((norm_mul_le _ _).trans (by gcongr; exact norm_pow_sub_one_le_of_norm_sub_one_le e h n)) (a0_add ((norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (h'.trans e)).trans ih)) ih)) ((norm_mul_le _ _).trans ?_)
    rw [mul_comm]
    gcongr
    exacts [(norm_nonneg _).trans h, IsUltrametricDist.norm_nsmul_le _ _]
theorem a0_root (S : Subalgebra C A) (cl : IsClosed (S : Set A)) {p : ℕ} (p0 : (p : C) ≠ 0) (p1 : ‖(p : C)‖ < 1) {u L : A} (h : ‖u - 1‖ ≤ ‖(p : C)‖ ^ 2) (m : L ∈ S)
    (t : Tendsto (fun n : ℕ => ((p : C) ^ n)⁻¹ • (u ^ p ^ n - 1)) atTop (𝓝 L)) : u ∈ S := by
  have c := norm_pos_iff.2 p0
  have e : ‖(p : C)‖ ^ 2 ≤ 1 := pow_le_one₀ c.le p1.le
  have ne : (S : Set A).Nonempty := ⟨1, one_mem S⟩
  have k : ∀ u : A, ‖u - 1‖ ≤ ‖(p : C)‖ ^ 2 → ‖(p : C)‖ * infDist u S ≤ infDist (u ^ p) S := fun u h => not_lt.1 fun l => by
    have d : 0 < infDist u S := (mul_pos_iff_of_pos_left c).1 (infDist_nonneg.trans_lt l)
    obtain ⟨b, b1, b2⟩ := (infDist_lt_iff ne).1 l
    obtain ⟨a, a1, a2, a3⟩ : ∃ a ∈ S, ‖u - a‖ < infDist u S / ‖(p : C)‖ ∧ ‖u - a‖ ≤ ‖u - 1‖ := by
      obtain ⟨a, a1, a2⟩ := (infDist_lt_iff ne).1 ((lt_div_iff₀ c).2 (mul_lt_of_lt_one_right d p1))
      rw [dist_eq_norm] at a2
      exact (le_total ‖u - a‖ ‖u - 1‖).elim (fun o => ⟨a, a1, a2, o⟩) fun o => ⟨1, one_mem S, o.trans_lt a2, le_rfl⟩
    have x := a0_key e h (a := a) (by rw [show a - 1 = -(u - a) + (u - 1) by abel]; exact a0_add (by rw [norm_neg]; exact a3.trans h) h) p
    have y := infDist_le_dist_of_mem (x := u) (add_mem a1 (S.smul_mem (sub_mem b1 (pow_mem a1 p)) (p : C)⁻¹))
    refine (mul_le_mul_of_nonneg_left y c.le).not_gt ?_
    rw [dist_eq_norm] at *
    rw [← norm_smul, show (p : C) • (u - (a + (p : C)⁻¹ • (b - a ^ p))) = u ^ p - b + -(u ^ p - a ^ p - p • (u - a)) by
      rw [← sub_sub, smul_sub, smul_inv_smul₀ p0, Nat.cast_smul_eq_nsmul]; abel]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt b2 ?_)
    rw [lt_div_iff₀ c] at a2
    rw [norm_neg]
    nlinarith
  have k' : ∀ n, ‖(p : C)‖ ^ n * infDist u S ≤ infDist (u ^ p ^ n) S := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_assoc, pow_succ, pow_mul]; exact (mul_le_mul_of_nonneg_left ih c.le).trans (k _ (norm_pow_sub_one_le_of_norm_sub_one_le e h _))
  refine (cl.mem_iff_infDist_zero ne).2 (le_antisymm (ge_of_tendsto' (tendsto_iff_norm_sub_tendsto_zero.1 t) fun n => le_of_mul_le_mul_left ((k' n).trans ?_) (pow_pos c n)) infDist_nonneg)
  refine (infDist_le_dist_of_mem (add_mem (one_mem S) (S.smul_mem m ((p : C) ^ n)))).trans_eq ?_
  rw [← norm_pow, ← norm_smul, smul_sub, smul_inv_smul₀ (pow_ne_zero n p0), dist_eq_norm, sub_sub]
end
theorem eventually_mem_of_matrix_log_mem {C n : Type} [NontriviallyNormedField C] [CompleteSpace C] [IsUltrametricDist C] [Fintype n] [DecidableEq n] (S : Subalgebra C (Matrix n n C)) {p : ℕ} (p0 : (p : C) ≠ 0) (p1 : ‖(p : C)‖ < 1) :
    ∀ᶠ u in 𝓝 (1 : Matrix n n C), ∀ L ∈ S, Tendsto (fun n : ℕ => ((p : C) ^ n)⁻¹ • (u ^ p ^ n - 1)) atTop (𝓝 L) → u ∈ S := by
  let _ := Matrix.normedAddCommGroup (m := n) (n := n) (α := C)
  let _ : NormedRing (Matrix n n C) := { Matrix.normedAddCommGroup, (inferInstance : Ring (Matrix n n C)) with
    norm_mul_le := fun a b => (Matrix.norm_le_iff (by positivity)).2 fun i j => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ =>
      (norm_mul_le _ _).trans (mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm a) (Matrix.norm_entry_le_entrywise_sup_norm b) (norm_nonneg _) (norm_nonneg _)) }
  let _ : NormedAlgebra C (Matrix n n C) := ⟨(Matrix.normedSpace (R := C)).norm_smul_le⟩
  have : IsUltrametricDist (Matrix n n C) := inferInstanceAs (IsUltrametricDist (n → n → C))
  filter_upwards [closedBall_mem_nhds (1 : Matrix n n C) (pow_pos (norm_pos_iff.2 p0) 2)] with u h L m t
  exact a0_root S S.toSubmodule.closed_of_finiteDimensional p0 p1 (mem_closedBall_iff_norm.1 h) m t
section
variable {C L M : Type} [Field C] [LieRing L] [LieAlgebra C L] [LieRing M] [LieAlgebra C M] (f : L →ₗ⁅C⁆ M)
theorem derivedSeriesOfIdeal_comap_le_comap (J : LieIdeal C M) (k : ℕ) : derivedSeriesOfIdeal C L k (J.comap f) ≤ (derivedSeriesOfIdeal C M k J).comap f := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_succ]
    exact (LieSubmodule.lie_le_iff _ _ _).2 fun x a y b => by rw [LieIdeal.mem_comap, LieHom.map_lie]; exact LieSubmodule.lie_mem_lie (ih a) (ih b)
theorem a0_rad (s : Function.Surjective f) {I : LieIdeal C L} {k : ℕ} (h : derivedSeriesOfIdeal C L k I ≤ f.ker) : I ≤ (radical C M).comap f := by
  have e : ∀ k, (derivedSeriesOfIdeal C L k I).map f = derivedSeriesOfIdeal C M k (I.map f) := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_succ, LieIdeal.map_bracket_eq f s, ih]
  exact LieIdeal.map_le_iff_le_comap.1 (le_sSup (IsSolvable.mk (R := C) ((LieIdeal.derivedSeries_eq_bot_iff _ k).2 (e k ▸ LieIdeal.map_eq_bot_iff.2 h))))
variable [CharZero C] [IsAlgClosed C]
theorem a0_lie (sl : SL) [FiniteDimensional C L] {Γ : Type} [Group Γ] {r s : ℕ} {ρ : Γ →* Matrix (Fin r) (Fin r) C} {ρ' : Γ →* Matrix (Fin s) (Fin s) C} (ul : HasNoCommonFactor ρ ρ') (μ : L →ₗ⁅C⁆ Matrix (Fin r) (Fin r) C)
    (μ' : L →ₗ⁅C⁆ Matrix (Fin s) (Fin s) C) (A : Γ → L →ₗ⁅C⁆ L) (h : ∀ k x, μ (A k x) = ρ k * μ x * ρ k⁻¹) (h' : ∀ k x, μ' (A k x) = ρ' k * μ' x * ρ' k⁻¹)
    (df : ∀ (S : Submodule C _) a, (∀ k, ρ k * a * ρ k⁻¹ - a ∈ S) → ∀ y, ⁅μ y, a⁆ ∈ S) : (∃ k, derivedSeries C L k ≤ μ.ker) ∨ ∃ e f, μ' e = 0 ∧ μ' f = 0 ∧ μ e ≠ 0 ∧ IsSl2Triple ⁅e, f⁆ e f := by
  refine or_iff_not_imp_left.2 fun n => ((sl C L μ'.ker μ.ker).1 fun o => ?_).elim fun e ⟨a, f, b, c, d⟩ => ⟨e, f, a, b, c, d⟩
  set q : L →ₗ⁅C⁆ L ⧸ μ.ker := ⟨μ.ker.toSubmodule.mkQ, rfl⟩
  have qk : q.ker = μ.ker := LieSubmodule.ext _ _ fun x => Submodule.Quotient.mk_eq_zero _
  obtain ⟨k, hk⟩ := IsSolvable.solvable C (radical C (L ⧸ μ.ker))
  replace hk := (derivedSeriesOfIdeal_comap_le_comap q _ k).trans_eq ((congrArg (LieIdeal.comap q) ((LieIdeal.derivedSeries_eq_bot_iff _ k).1 hk)).trans qk)
  have r := fun I k (u : derivedSeriesOfIdeal C L k I ≤ μ.ker) => a0_rad q μ.ker.toSubmodule.mkQ_surjective (u.trans qk.ge)
  generalize (radical C (L ⧸ μ.ker)).comap q = R at *
  have m : ∀ x, μ x ∈ R.toSubmodule.map μ.toLinearMap → x ∈ R := fun x ⟨y, u, v⟩ => by
    simpa using add_mem (r μ.ker 0 le_rfl (show μ (x - y) = 0 by rw [map_sub, sub_eq_zero]; exact v.symm)) u
  have cj : ∀ k x, ρ k⁻¹ * (ρ k * x * ρ k⁻¹) * ρ k = x := fun k x => by simp [← mul_assoc, ← map_mul, mul_assoc x]
  obtain ⟨b, b1, b2⟩ := ul
  obtain ⟨_, ⟨x, rfl⟩, u, v⟩ := b2 μ.toLinearMap.range (R.toSubmodule.map μ.toLinearMap) (fun g => ⟨fun _ ⟨x, e⟩ => ⟨_, e ▸ h g x⟩, fun _ ⟨x, u, e⟩ => ⟨A g x, r (R.comap (A g⁻¹)) k ((derivedSeriesOfIdeal_comap_le_comap _ _ k).trans fun y w => by
      have : μ (A g⁻¹ y) = 0 := hk w
      exact (cj g⁻¹ _).symm.trans (by erw [← h, this]; simp)) (m _ ⟨x, u, by erw [h, h, inv_inv, cj]; rfl⟩), e ▸ h g x⟩⟩)
    (lt_of_le_of_ne (LinearMap.map_le_range) fun e => n ⟨k, (derivedSeriesOfIdeal_mono (fun x _ => m x (e.ge ⟨x, rfl⟩)) k).trans hk⟩)
    (by rintro _ ⟨x, rfl⟩; exact ⟨b.sum fun k c => c • A k x, o (by simpa [Finsupp.sum, h'] using b1 (μ' x)), by simp [Finsupp.sum, h]⟩)
  refine u ⟨x, r R.normalizer (k + 1) ?_ ((R.mem_normalizer x).2 fun y => m _ (μ.map_lie y x ▸ df _ _ v y)), rfl⟩
  rw [derivedSeriesOfIdeal_add]
  exact (derivedSeriesOfIdeal_mono ((LieSubmodule.lie_le_iff _ _ _).2 fun y _ z w => (R.mem_normalizer z).1 w y) k).trans hk
theorem a0_tri {V H : Type} [AddCommGroup V] [Module C V] [FiniteDimensional C V] [LieRingModule L V] [LieModule C L V] [IsSolvable L] [Group H] (σ : H →* Module.End C V)
    (h : ∀ g (N : LieSubmodule C L V), ∀ v ∈ N, σ g v ∈ N) : ∃ d, ∀ g ∈ _root_.derivedSeries H d, σ g = 1 := by
  let T : LieSubmodule C L V → LieSubmodule C L V → Subgroup H := fun N N' => ⟨⟨⟨{g | ∀ w ∈ N', σ g w - w ∈ N}, fun {a b} u v w m => by simpa using add_mem (h a _ _ (v w m)) (u w m)⟩, by simp⟩,
    fun {a} u w m => by simpa [← Module.End.mul_apply, ← map_mul] using neg_mem (h a⁻¹ _ _ (u w m))⟩
  have k : ∀ N N' (P : Subgroup H), (∀ a ∈ P, ∀ b ∈ P, ∀ w ∈ N', σ a (σ b w) - σ b (σ a w) ∈ N) → ⁅P, P⁆ ≤ T N N' := fun N N' P u => Subgroup.commutator_le.2 fun a x b y w m => by
    simpa [← Module.End.mul_apply, ← map_mul, commutatorElement_def, mul_assoc] using u a x b y _ (h (a⁻¹ * b⁻¹) _ _ m)
  obtain ⟨N, ⟨d, n⟩, mx⟩ := (LieSubmodule.wellFoundedGT_of_noetherian C L V).has_min {N | ∃ d, _root_.derivedSeries H d ≤ T ⊥ N} ⟨⊥, 0, fun g _ w m => by simp [show w = 0 from m]⟩
  by_cases t : N = ⊤
  · exact ⟨d, fun g m => LinearMap.ext fun w => sub_eq_zero.1 (n m w (t.ge trivial))⟩
  have : Nontrivial (V ⧸ N) := Submodule.Quotient.nontrivial_iff.2 fun e => t (LieSubmodule.toSubmodule_injective e)
  obtain ⟨χ, c⟩ := LieModule.exists_nontrivial_weightSpace_of_isSolvable C L (V ⧸ N)
  obtain ⟨⟨v, v1⟩, v0⟩ := exists_ne (0 : LieModule.weightSpace (V ⧸ N) χ)
  let q := LieSubmodule.Quotient.mk' N
  let N' := LieSubmodule.comap q ⟨C ∙ v, fun {x w} m => by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 m
    rw [lie_smul, (LieModule.mem_weightSpace _ _).1 v1]; exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))⟩
  obtain ⟨z, rfl⟩ := LieSubmodule.Quotient.surjective_mk' N v
  have qz : ∀ w, q w = 0 ↔ w ∈ N := fun w => LieSubmodule.Quotient.mk_eq_zero _
  have z1 : z ∈ N' := Submodule.mem_span_singleton_self _
  have sc : ∀ g, ∃ a : C, ∀ w ∈ N', q (σ g w) = a • q w := fun g => (Submodule.mem_span_singleton.1 (h g _ _ z1)).imp fun a e w m => by
    obtain ⟨b, u⟩ := Submodule.mem_span_singleton.1 m
    have := (qz _).2 (h g _ _ ((qz (w - b • z)).1 (by rw [map_sub, map_smul, sub_eq_zero]; exact u.symm)))
    rw [map_sub, map_sub, map_smul, map_smul, sub_eq_zero] at this
    rw [this, show q (σ g z) = _ from e.symm, show q w = _ from u.symm, smul_comm]
  refine (mx N' ⟨d + 2, k _ _ _ fun a x b y w m => ?_⟩ (lt_of_le_of_ne (fun w m => show q w ∈ C ∙ _ from (qz w).2 m ▸ zero_mem _) fun e => v0 (Subtype.ext ((qz z).2 (e.ge z1))))).elim
  have l := k N N' (_root_.derivedSeries H d) fun a _ b _ w m => by
    obtain ⟨s, u⟩ := sc a
    obtain ⟨t, v⟩ := sc b
    rw [← qz, map_sub, u _ (h _ _ _ m), v _ (h _ _ _ m), u w m, v w m, smul_comm, sub_self]
  have i := Subgroup.commutator_le_left (_root_.derivedSeries H d) (_root_.derivedSeries H d)
  convert sub_mem (n (i x) _ (l y w m)) (n (i y) _ (l x w m)) using 1
  simp only [map_sub]; abel
end
theorem a0_s2 (s2 : S2) {C : Type} [Field C] [CharZero C] {r : ℕ} {e f h : Matrix (Fin r) (Fin r) C} (a : h = e * f - f * e) (b : h * e - e * h = 2 • e) (c : h * f - f * h = -(2 • f)) (n : e ≠ 0) :
    ∃ (v : Fin r → C) (j : ℕ), v ≠ 0 ∧ j ≠ 0 ∧ e.mulVec v = 0 ∧ h.mulVec v = (j : C) • v := by
  obtain ⟨w, w1, w2, w3, -⟩ := s2 C r e f h a b c
  have k : ∀ t : ℤ, (∃ v ≠ 0, h.mulVec v = (t : C) • v) ↔ ∃ i, t = w i := fun t => by
    have := Matrix.exists_mulVec_eq_zero_iff (M := Matrix.scalar _ (t : C) - h)
    rw [← Matrix.eval_charpoly, w1] at this
    simpa [Polynomial.eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero, Matrix.sub_mulVec, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, Matrix.smul_mulVec, eq_comm (b := h.mulVec _)] using this
  obtain ⟨i, hi⟩ : ∃ i, 1 ≤ w i := by
    by_contra! o
    have u : ∀ i, -1 ≤ w i := fun i => by
      have : Nonempty {j | w j = w i} := ⟨⟨i, rfl⟩⟩
      obtain ⟨j, u⟩ := (Nat.card_pos_iff.1 (Nat.card_pos.trans_eq (w2 (w i)))).1
      have := o j
      rw [show w j = _ from u] at this; omega
    have := w3 1
    rw [pow_one, Nat.cast_one, Set.eq_empty_of_forall_notMem (s := {i | w i < _}) fun i => (u i).not_gt, Set.eq_empty_of_forall_notMem (s := {i | _ ≤ w i}) fun i => (o i).not_ge] at this
    exact n (Matrix.toLin'.injective ((LinearMap.range_eq_bot.1 (show e.mulVecLin.range = ⊥ by simpa [Matrix.rank] using this)).trans (map_zero _).symm))
  obtain ⟨m, -, mx⟩ := Finset.univ.exists_max_image w ⟨i, Finset.mem_univ _⟩
  obtain ⟨v, v0, hv⟩ := (k _).2 ⟨m, rfl⟩
  have := mx i (Finset.mem_univ _)
  refine ⟨v, (w m).toNat, v0, by omega, by_contra fun o => ?_, by rw [hv, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]⟩
  obtain ⟨j, u⟩ := (k (w m + 2)).1 ⟨_, o, by
    rw [Matrix.mulVec_mulVec, sub_eq_iff_eq_add.1 b, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, Matrix.smul_mulVec]; simp [add_smul, two_smul, add_comm]⟩
  have := mx j (Finset.mem_univ _)
  omega
end ProPGrothendieck.VirtuallySolubleAction
