import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CharacterVarieties.Part03

noncomputable section
namespace ProPGrothendieck.CharacterVariety
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries ProPGrothendieck.IR ProPGrothendieck.VirtuallySolubleAction Submodule
open AbsoluteGrothendieck.IwasawaAlgebraModules (th)
open scoped MvPowerSeries.WithPiTopology Classical
variable {p : ℕ} [hp : Fact p.Prime] {h : ℕ} {B : Submodule ℤ_[p] (Fin h → ℤ_[p])} {ev ev' : padicIntMvPowerSeries p h →+* ℂ_[p]}
theorem mem_of_smul_mem_of_saturated (s : IsPSaturated B) {c : ℤ_[p]} (n : c ≠ 0) {a} (m : c • a ∈ B) : a ∈ B := by
  rw [PadicInt.unitCoeff_spec n, mul_smul, ← Units.smul_def, B.smul_mem_iff'] at m
  generalize c.valuation = k at m
  induction k with
  | zero => simpa using m
  | succ k i => exact i (s _ (by rwa [pow_succ', mul_smul] at m))
theorem exists_primitive_prime_pow_smul_eq {a : Fin h → ℤ_[p]} (n : a ≠ 0) : ∃ (b : _) (k : ℕ), b ≠ 0 ∧ IsPSaturated (ℤ_[p] ∙ b) ∧ a = (p : ℤ_[p]) ^ k • b := by
  have e : ∃ k : ℕ, ¬ ∃ b, a = (p : ℤ_[p]) ^ k • b := ((eventually_mem_sup_primePowMultiples_iff (L := (⊥ : Submodule ℤ_[p] _)) a).exists).imp fun k w ⟨b, q⟩ => n (w.1 (AddSubgroup.mem_sup_right ⟨b, q.symm⟩))
  obtain ⟨k, w⟩ := Nat.exists_eq_succ_of_ne_zero (n := Nat.find e) fun z => (z ▸ Nat.find_spec e) ⟨a, by simp⟩
  obtain ⟨b, q⟩ := not_not.1 (Nat.find_min e (w ▸ k.lt_succ_self))
  refine ⟨b, k, fun z => n (by simp [q, z]), fun x m => ?_, q⟩
  obtain ⟨c, m⟩ := mem_span_singleton.1 m
  by_cases u : IsUnit c
  · obtain ⟨d, u⟩ := u.exists_left_inv
    exact ((w ▸ Nat.find_spec e) ⟨d • x, by rw [q, pow_succ, mul_smul, smul_comm _ d x, ← m, smul_smul d, u, one_smul]⟩).elim
  obtain ⟨d, rfl⟩ := (PadicInt.norm_lt_one_iff_dvd c).1 (PadicInt.not_isUnit_iff.1 u)
  exact mem_span_singleton.2 ⟨d, smul_right_injective _ (Nat.cast_ne_zero.2 hp.out.ne_zero) ((mul_smul _ _ _).symm.trans m)⟩
theorem exists_distinct_saturated_lines (S : Finset (Fin h → ℤ_[p])) (n : ∀ a ∈ S, a ≠ 0) : ∃ (A : Finset (Fin h → ℤ_[p])) (N : ℕ), (∀ b ∈ A, b ≠ 0 ∧ IsPSaturated (ℤ_[p] ∙ b) ∧ ∀ b' ∈ A, b' ∈ ℤ_[p] ∙ b → b' = b) ∧ ∀ a ∈ S, ∃ b ∈ A, (p : ℤ_[p]) ^ N • b ∈ ℤ_[p] ∙ a := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, 0, by simp, by simp⟩
  | insert a S _ i =>
  obtain ⟨A, N, u, v⟩ := i fun a m => n a (Finset.mem_insert_of_mem m)
  obtain ⟨b, k, b0, s, rfl⟩ := exists_primitive_prime_pow_smul_eq (n a (Finset.mem_insert_self _ _))
  have v' : ∀ a ∈ S, ∃ b ∈ A, (p : ℤ_[p]) ^ (N + k) • b ∈ ℤ_[p] ∙ a := fun a m => (v a m).imp fun b w => ⟨w.1, by rw [pow_add, mul_comm, mul_smul]; exact smul_mem _ _ w.2⟩
  have t : ∀ b' ∈ ℤ_[p] ∙ b, (p : ℤ_[p]) ^ (N + k) • b' ∈ ℤ_[p] ∙ ((p : ℤ_[p]) ^ k • b) := fun b' m => by
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 m
    rw [smul_comm, pow_add, mul_smul]; exact smul_mem _ _ (smul_mem _ _ (mem_span_singleton_self _))
  by_cases w : ∃ b' ∈ A, b' ∈ ℤ_[p] ∙ b
  · exact ⟨A, N + k, u, Finset.forall_mem_insert _ _ _ |>.2 ⟨w.imp fun b' w => ⟨w.1, t _ w.2⟩, v'⟩⟩
  refine ⟨insert b A, N + k, ?_, Finset.forall_mem_insert _ _ _ |>.2 ⟨⟨b, Finset.mem_insert_self _ _, t _ (mem_span_singleton_self _)⟩, fun a m => (v' a m).imp fun b w => ⟨Finset.mem_insert_of_mem w.1, w.2⟩⟩⟩
  simp only [Finset.forall_mem_insert]
  refine ⟨⟨b0, s, fun _ => trivial, fun b' m q => (w ⟨b', m, q⟩).elim⟩, fun b' m => ⟨(u _ m).1, (u _ m).2.1, fun q => ?_, (u _ m).2.2⟩⟩
  obtain ⟨c, q⟩ := mem_span_singleton.1 q
  exact (w ⟨b', m, mem_of_smul_mem_of_saturated s (c := c) (fun z => b0 (by rw [← q, z, zero_smul])) (q ▸ mem_span_singleton_self _)⟩).elim
theorem ev_th_smul_eq_of_ev_th_eq (c : Continuous ev) (c' : Continuous ev') {a a' : Fin h → ℤ_[p]} (e : ev' (th p a') = ev (th p a)) (r : ℤ_[p]) : ev' (th p (r • a')) = ev (th p (r • a)) :=
  PadicInt.denseRange_natCast.induction_on r (isClosed_eq (c'.comp (continuous_th.comp (by fun_prop))) (c.comp (continuous_th.comp (by fun_prop)))) fun n => by simp only [Nat.cast_smul_eq_nsmul, groupElement_nsmul, map_pow, e]
theorem fb_span_singleton_of_ev_th_eq (c : Continuous ev) (t : Tq ev') {b} (e : ev' (th p b) = ev (th p b)) : IsTorsionPointOnFlat ev (ℤ_[p] ∙ b) ev' := ⟨t, fun _ m => (mem_span_singleton.1 m).elim fun r q => q ▸ ev_th_smul_eq_of_ev_th_eq c t.choose_spec.1 e r⟩
theorem eval_groupElement_eq_one_of_mem_span (c : Continuous ev) {a b} (e : ev (th p a) = 1) (m : b ∈ ℤ_[p] ∙ a) : ev (th p b) = 1 := (mem_span_singleton.1 m).elim fun r q => q ▸ (ev_th_smul_eq_of_ev_th_eq c c (a := 0) (by simpa [groupElement_zero]) r).trans (by simp [groupElement_zero])
theorem ev_th_prime_pow_smul (N : ℕ) (b) : ev (th p ((p : ℤ_[p]) ^ N • b)) = ev (th p b) ^ p ^ N := by rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, groupElement_nsmul, map_pow]
theorem level_mono_of_le {n m : ℕ} (l : IsPointOfLevel ev n) (le : n ≤ m) : IsPointOfLevel ev m := ⟨l.1, fun a => by rw [← Nat.add_sub_cancel' le, pow_add, pow_mul, l.2, one_pow]⟩
variable {g : (Fin h → ℤ_[p]) ≃ₗ[ℤ_[p]] (Fin h → ℤ_[p])} {σ : padicIntMvPowerSeries p h ≃+* padicIntMvPowerSeries p h} {ι : ℂ_[p] →+* ℂ} {Q : ℚ}
theorem pow_succ_dvd_iterate_prime_pow_sub (d : ∀ a i, (p : ℤ_[p]) ∣ g a i - a i) (n : ℕ) : ∀ a i, (p : ℤ_[p]) ^ (n + 1) ∣ g^[p ^ n] a i - a i := by
  have d' : ∀ (j : ℕ) a i, (p : ℤ_[p]) ∣ (g ^ j) a i - a i := fun j => j.rec (by simp) fun j u a i => by simpa [pow_succ] using dvd_add (u (g a) i) (d a i)
  simp only [← LinearEquiv.coe_pow]
  induction n with
  | zero => simpa using d
  | succ n u =>
  intro a i
  choose c e using u a
  have e' : (g ^ p ^ n) a = a + (p : ℤ_[p]) ^ (n + 1) • c := funext fun i => by simp [← e]
  have k : ∀ j : ℕ, (p : ℤ_[p]) ^ (n + 1 + 1) ∣ (g ^ (p ^ n * j)) a i - a i - j * (p ^ (n + 1) * c i) := fun j => j.rec (by simp) fun j u => by
    have := dvd_add u ((pow_succ (p : ℤ_[p]) (n + 1)).dvd.trans <| mul_dvd_mul_left (p ^ (n + 1) : ℤ_[p]) (d' (p ^ n * j) c i))
    rw [Nat.mul_succ, pow_add g, LinearEquiv.mul_apply, e', map_add, map_smul]
    convert this using 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_succ]; ring
  simpa [pow_succ] using dvd_add (k p) (Dvd.intro (c i) (show _ = (p : ℤ_[p]) * (p ^ (n + 1) * c i) by ring))
theorem continuous_pow_and_pow_th (P : IsPureInducedAutomorphism ι g σ Q) (j : ℕ) : Continuous ⇑(σ ^ j) ∧ ∀ a, (σ ^ j) (th p a) = th p (g^[j] a) := j.rec ⟨continuous_id, fun _ => rfl⟩ fun j u => by
  rw [pow_succ]; exact ⟨u.1.comp P.1, fun a => (congrArg _ (P.2.1 a)).trans (u.2 _)⟩
theorem lv_comp_pow (P : IsPureInducedAutomorphism ι g σ Q) (j : ℕ) {n} (l : IsPointOfLevel ev n) : IsPointOfLevel (ev.comp (σ ^ j).toRingHom) n := ⟨l.1.comp (continuous_pow_and_pow_th P j).1, fun a => (congrArg (ev · ^ p ^ n) ((continuous_pow_and_pow_th P j).2 a)).trans (l.2 _)⟩
theorem eval_comp_pow_prime_pow_eq_self (P : IsPureInducedAutomorphism ι g σ Q) {n} (l : IsPointOfLevel ev n) : ev.comp (σ ^ p ^ n).toRingHom = ev := continuous_eval_mvPowerSeries_ext (lv_comp_pow P _ l).1 l.1 fun i => by
  have := (congrArg ev ((continuous_pow_and_pow_th P (p ^ n)).2 (Pi.single i 1))).trans (ev_th_eq_of_pow_dvd_sub l fun j => (pow_dvd_pow _ n.le_succ).trans (pow_succ_dvd_iterate_prime_pow_sub P.2.2.1 n _ j))
  simpa [groupElement_single_eq_one_add_X] using this
variable {e e' : (padicIntMvPowerSeries p h →+* ℂ_[p]) → ℂ_[p]}
theorem isOrderOne_sub_const_mul (u : IsOrderOne₂ e) (v : IsOrderOne₂ e') (k : ℂ_[p]) : IsOrderOne₂ fun ev => e ev - k * e' ev := by
  obtain ⟨c, u⟩ := u
  obtain ⟨c', v⟩ := v
  refine ⟨c + ‖k‖ * c', fun n => ?_⟩
  obtain ⟨a, u, u'⟩ := u n
  obtain ⟨a', v, v'⟩ := v n
  refine ⟨a - k • a', fun y => (norm_sub_le _ _).trans ?_, fun ev l => ?_⟩
  · rw [add_mul, mul_assoc, Finsupp.smul_apply, norm_smul]; exact add_le_add (u y) (mul_le_mul_of_nonneg_left (v y) (norm_nonneg _))
  beta_reduce
  rw [Finsupp.sum_sub_index fun _ _ _ => sub_mul _ _ _, Finsupp.sum_smul_index' (by simp), ← u' ev l, v' ev l, Finsupp.mul_sum]
  simp only [smul_eq_mul, mul_assoc]
end ProPGrothendieck.CharacterVariety
