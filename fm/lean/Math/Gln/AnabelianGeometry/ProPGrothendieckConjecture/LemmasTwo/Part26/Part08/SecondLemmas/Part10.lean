import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.FirstLemmas.Basic
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
open Filter Topology IntermediateField ProPGrothendieck.CurveTowers Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime]
theorem exists_eventually_uniform_bound_finset {I : Type} (s : Finset I) (x : I → ℕ → ℝ) (h : ∀ i ∈ s, ∃ C, ∀ᶠ k in atTop, x i k ≤ C) : ∃ C ≥ 1, ∀ᶠ k in atTop, ∀ i ∈ s, x i k ≤ C := by
  choose! C h using h
  exact ⟨max 1 (∑ i ∈ s, |C i|), le_max_left _ _, (eventually_all_finset s).2 fun i m => (h i m).mono fun k l =>
    l.trans (le_max_of_le_right ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _) m)))⟩
theorem prod_range_shift_of_periodic {F : Type} [Field F] {h : ℕ → F} {N : ℕ} (a : ∀ i, h (N + i) = h i) (b : ∀ i, h i ≠ 0) (n : ℕ) : ∏ i ∈ Finset.range N, h (i + n) = ∏ i ∈ Finset.range N, h i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have := (Finset.prod_range_succ' (fun i => h (i + n)) N).symm.trans (Finset.prod_range_succ _ N)
    rw [a, zero_add] at this
    simpa only [← ih, add_assoc, add_comm 1 n] using mul_right_cancel₀ (b n) this
theorem abs_prod_range_le_mul_pow {F : Type} [Field F] (v : AbsoluteValue F ℝ) {h : ℕ → F} {C ρ : ℝ} {k a : ℕ} (c : 1 ≤ C) (r : 0 ≤ ρ) (b : ∀ i, v (h i) ^ p ^ (k + a) ≤ C * ρ ^ p ^ (k + a)) : v (∏ i ∈ Finset.range (p ^ k), h i) ≤ C * ρ ^ p ^ k := by
  have pp : p.Prime := Fact.out
  refine le_of_pow_le_pow_left₀ (pow_ne_zero (k + a) pp.ne_zero) (by positivity) ?_
  rw [map_prod, ← Finset.prod_pow]
  refine (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => b i).trans ?_
  rw [Finset.prod_const, Finset.card_range, mul_pow, mul_pow, pow_right_comm ρ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ c (Nat.pow_le_pow_right pp.pos le_self_add)) (by positivity)
section
variable {P : Type} [Group P] [TopologicalSpace P] {O : Subgroup P} {τ : O →* Multiplicative ℤ_[p]} {t : O} {e e' : ℕ → O → ℤ_[p]}
omit [TopologicalSpace P] in
theorem character_conj_subgroup_eq (g x : O) : τ (g⁻¹ * x * g) = τ x := by rw [map_mul, map_mul, map_inv, inv_mul_cancel_comm]
omit [TopologicalSpace P] in
theorem conj_mem_level₃ {k} (g : O) {x} (m : x ∈ CurveTowers.X.E.LevelSubgroupAt τ k) : g⁻¹ * x * g ∈ CurveTowers.X.E.LevelSubgroupAt τ k := by rwa [mem_level_iff_pow_dvd₂, character_conj_subgroup_eq, ← mem_level_iff_pow_dvd₂]
omit [TopologicalSpace P] in
theorem mem_level_of_eq_one (k) {x} (m : τ x = 1) : x ∈ CurveTowers.X.E.LevelSubgroupAt τ k := by simp [mem_level_iff_pow_dvd₂, m]
variable (h : IsNormCompatibleClasses τ t e)
include h
theorem class_conj_eq_of_toAdd_eq {k x} (m : x ∈ CurveTowers.X.E.LevelSubgroupAt τ k) {g g' : O} (o : (τ g).toAdd = (τ g').toAdd) : e k (g⁻¹ * x * g) = e k (g'⁻¹ * x * g') := by
  have n : g'⁻¹ * g ∈ CurveTowers.X.E.LevelSubgroupAt τ k := mem_level_of_eq_one k (by rw [map_mul, map_inv, toAdd.injective o, inv_mul_cancel])
  have := (h.2 k).2.1 _ n _ (conj_mem_level₃ g m)
  rw [show g'⁻¹ * g * (g⁻¹ * x * g) = g'⁻¹ * x * g' * (g'⁻¹ * g) by group, (h.2 k).2.1 _ (conj_mem_level₃ g' m) _ n] at this
  linear_combination -this
theorem exists_not_dvd_class_conj_pow {k d} (o : τ d = 1) (a : ¬ (p : ℤ_[p]) ∣ e k d) (j : ℕ) : ∃ n : ℕ, ¬ (p : ℤ_[p]) ∣ e (k + j) ((t ^ n)⁻¹ * d * t ^ n) := by
  induction j with
  | zero => exact ⟨0, by simpa⟩
  | succ j ih =>
    obtain ⟨n, b⟩ := ih
    by_contra! c
    rw [(h.2 _).2.2 _ (conj_mem_level₃ _ (mem_level_of_eq_one _ o))] at b
    refine b (Finset.dvd_sum fun i _ => ?_)
    refine (c (n + i * p ^ (k + j))).trans (congrArg (e _) ?_).dvd
    rw [pow_add t]
    group
theorem nc_sub₂ (h' : IsNormCompatibleClasses τ t e') : IsNormCompatibleClasses τ t fun k x => e k x - e' k x := ⟨h.1, fun k => ⟨(h.2 k).1.sub (h'.2 k).1, fun a m b n => by
  simp only [(h.2 k).2.1 a m b n, (h'.2 k).2.1 a m b n]; ring, fun d m => by simp only [(h.2 k).2.2 d m, (h'.2 k).2.2 d m, Finset.sum_sub_distrib]⟩⟩
variable [IsTopologicalGroup P]
theorem nc_conj_pow (n : ℕ) : IsNormCompatibleClasses τ t fun k x => e k ((t ^ n)⁻¹ * x * t ^ n) := ⟨h.1, fun k => ⟨(h.2 k).1.comp (by fun_prop) fun _ => conj_mem_level₃ _, fun a m b o => by
  rw [← (h.2 k).2.1 _ (conj_mem_level₃ _ m) _ (conj_mem_level₃ _ o)]; group, fun d m => ((h.2 k).2.2 _ (conj_mem_level₃ _ m)).trans (Finset.sum_congr rfl fun i _ => by congr 1; group)⟩⟩
theorem exists_normCompatibleClasses_not_dvd {J J' : Subgroup O} {T d : O} {a k : ℕ} (m : t ∈ J') (n : T ∈ J) (o : (τ T).toAdd = p ^ a) (d1 : d ∈ J) (d2 : τ d = 1) (d3 : ¬ (p : ℤ_[p]) ∣ e k d) (u : ∀ k, ∀ x ∈ J', τ x = 1 → (p : ℤ_[p]) ∣ e k x) :
    ∃ E, IsNormCompatibleClasses τ t E ∧ (∃ k, ∃ x ∈ J, τ x = 1 ∧ ¬ (p : ℤ_[p]) ∣ E (k + a) x) ∧ ∀ k, ∀ x ∈ J', x ∈ CurveTowers.X.E.LevelSubgroupAt τ k → (p : ℤ_[p]) ∣ E k x := by
  obtain ⟨j, b⟩ := exists_not_dvd_class_conj_pow h d2 d3 a
  have cj {J : Subgroup O} {g x} (i : ℕ) (m : g ∈ J) (n : x ∈ J) : (g ^ i)⁻¹ * x * g ^ i ∈ J := mul_mem (mul_mem (inv_mem (pow_mem m i)) n) (pow_mem m i)
  obtain ⟨f, h', b, u⟩ : ∃ f, IsNormCompatibleClasses τ t f ∧ ¬ (p : ℤ_[p]) ∣ f (k + a) d ∧ ∀ k, ∀ x ∈ J', τ x = 1 → (p : ℤ_[p]) ∣ f k x := ⟨_, nc_conj_pow h j, b, fun k x q r => u k _ (cj j m q) ((character_conj_subgroup_eq ..).trans r)⟩
  refine ⟨_, nc_sub₂ (nc_conj_pow h' (p ^ a)) h', ⟨k + 1, ?_⟩, fun k x q r => ?_⟩
  · by_contra! c
    rw [add_right_comm] at c
    have l (i : ℕ) : (p : ℤ_[p]) ∣ f (k + a + 1) ((T ^ i)⁻¹ * d * T ^ i) - f (k + a + 1) d := by
      induction i with
      | zero => simp
      | succ i ih =>
        have := dvd_add (c _ (cj i n d1) ((character_conj_subgroup_eq ..).trans d2)) ih
        rw [sub_add_sub_cancel, class_conj_eq_of_toAdd_eq h' (conj_mem_level₃ _ (mem_level_of_eq_one _ d2)) (g' := T) (by simp [h.1, o])] at this
        convert this using 3
        group
    have := dvd_add (Finset.dvd_sum (s := Finset.range p) fun i _ => l (i * p ^ k)) (dvd_mul_right _ (f (k + a + 1) d))
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, sub_add_cancel] at this
    rw [(h'.2 _).2.2 d (mem_level_of_eq_one _ d2)] at b
    exact b (this.trans (Finset.sum_congr rfl fun i _ => class_conj_eq_of_toAdd_eq h' (mem_level_of_eq_one _ d2) (by simp [h.1, o, pow_add, mul_assoc])).dvd)
  · have s : τ (x⁻¹ * ((t ^ p ^ a)⁻¹ * x * t ^ p ^ a)) = 1 := by rw [map_mul, character_conj_subgroup_eq, map_inv, inv_mul_cancel]
    have := (h'.2 k).2.1 _ r _ (mem_level_of_eq_one k s)
    rw [mul_inv_cancel_left] at this
    simpa only [this, add_sub_cancel_left] using u k _ (mul_mem (inv_mem q) (cj _ m q)) s
end
theorem cj_pow_apply {Y : T.L.Su p} (T₀ : Y.Q) (n : ℕ) (g : Y.Q → ℤ_[p]) (d) : (T.L.cj T₀ ^ n) g d = g ((T₀ ^ n)⁻¹ * d * T₀ ^ n) := by
  induction n generalizing g with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, ih]
    exact congrArg g (by group)
variable {X : Fr p} {ζ : ℕ → Qb p} {O : OpenSubgroup X.P} {w : AbsoluteValue X.T.KK ℝ} {τ : O.toSubgroup →* Multiplicative ℤ_[p]} {ω : X.T.KK}
theorem action_eq_of_pow_dvd_toAdd_sub {U : OpenSubgroup X.P} {k} (u : ∀ d : O.toSubgroup, d.1 ∈ U ↔ d ∈ CurveTowers.X.E.LevelSubgroupAt τ k) {ψ} (m : ψ ∈ fx (Qb p) X.T.af U) {g g' : O.toSubgroup} (o : (p : ℤ_[p]) ^ k ∣ (τ g).toAdd - (τ g').toAdd) :
    X.T.af g ψ = X.T.af g' ψ := by
  rw [← mul_inv_cancel_left g' g, Subgroup.coe_mul, map_mul, RingAut.mul_apply, (tower_mem_fixedField_iff X.T _ _).1 m _ ((u _).2 ((mem_level_iff_pow_dvd₂ ..).2 (by rwa [map_mul, map_inv, toAdd_mul, toAdd_inv, neg_add_eq_sub])))]
section
variable {Y : T.L.Su p} {ι : Y.Q →* O.toSubgroup} {c i} {f : Y.Q →* Multiplicative ℤ_[p]} {a : ℕ} {γ : ℝ}
theorem toAdd_eq_pow_mul_toAdd_of_pow_eq (e : f ^ p ^ a = τ.comp ι) (d) : (τ (ι d)).toAdd = p ^ a * (f d).toAdd := by rw [← CurveTowers.F.toAdd_pow_prime_pow_apply, e]; rfl
theorem mem_lv_add_of_mem_ok (e : f ^ p ^ a = τ.comp ι) {k d} (m : d ∈ T.L.CyclicTowerLevel₂ f k) : ι d ∈ CurveTowers.X.E.LevelSubgroupAt τ (k + a) := by
  rw [mem_level_iff_pow_dvd₂, toAdd_eq_pow_mul_toAdd_of_pow_eq e, pow_add, mul_comm]
  exact mul_dvd_mul_left _ ((mem_level_iff_pow_dvd₂ f k d).1 m)
variable (h : Lw (pullbackTower₂ X (O.toSubgroup.subtype.comp ι) c i) w X.D ζ)
include h
theorem exists_surjective_pow_eq_comp_of_leafData (l : F.IsLeadApproximation X.T w X.D ζ τ ω (w ω)) : ∃ (a : ℕ) (f : Y.Q →* Multiplicative ℤ_[p]), Continuous f ∧ Function.Surjective f ∧ f ^ p ^ a = τ.comp ι :=
  exists_surjective_pow_eq_of_form_ne_zero h (leafData_pullbackTower (fun d => ⟨(ι d).2, rfl⟩) h isOpen_univ l)
theorem ld_div_prime_pow (cf : Continuous f) (e : f ^ p ^ a = τ.comp ι) (l : F.IsLeadApproximation X.T w X.D ζ τ ω (γ * w ω)) :
    T.L.IsLocalLeadApproximation (pullbackTower₂ X (O.toSubgroup.subtype.comp ι) c i) w X.D ζ (f.comp (⊤ : Subgroup _).subtype) (ω / p ^ a) (γ * w (ω / p ^ a)) := by
  rw [map_div₀, ← mul_div_assoc]
  exact leafData_div_prime_pow h (cf.comp continuous_subtype_val) a (leafData_pullbackTower (fun d => ⟨(ι d).2, (DFunLike.congr_fun e d.1).symm⟩) h isOpen_univ l)
end
theorem val_form_pow_le_of_leafData (sm : InertiaFieldSmooth) (f1 : F1) (z : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) {y} (g : LiesOverDiscBoundary p w y) (l : F.IsLeadApproximation X.T w X.D ζ τ ω (w ω)) :
    (∃ n, ∀ x : ℤ_[p], ∃ i ∈ Finset.range n, ∃ d : O.toSubgroup, d.1 ∈ X.DecompositionSet₂ w ∧ x = (τ d).toAdd + i) ∧ ∃ C ≥ (1 : ℝ), ∀ᶠ k in atTop, ∀ (U : OpenSubgroup X.P) (e : U.toSubgroup →* Multiplicative ℤ_[p]) φ, ∀ m ≤ 1,
      (∀ d : O.toSubgroup, d.1 ∈ U ↔ d ∈ CurveTowers.X.E.LevelSubgroupAt τ k) → (∀ (d : O.toSubgroup) o, d.1 ∈ X.TowerInertiaSet w → (p : ℤ_[p]) ^ m ∣ (e ⟨d, o⟩).toAdd) → F.IsLeadApproximation X.T w X.D ζ e (φ * ω) 1 → w (p ^ k * φ) ^ p ^ k ≤ C * (w p ^ m) ^ p ^ k := by
  obtain ⟨Y, ι, c, i, -, h⟩ := exists_local_inertia_pullbackTower O sm z g
  obtain ⟨a, f, cf, s, e⟩ := exists_surjective_pow_eq_comp_of_leafData h l
  have l' := ld_div_prime_pow (γ := 1) h cf e (by rwa [one_mul])
  rw [one_mul] at l'
  obtain ⟨C, b⟩ := exists_val_derivation_div_pow_le h f1 s l'
  have ω0 : ω ≠ 0 := fun o => by simpa [o] using (val_sub_lt_max_of_leafData h isOpen_univ l' l').1
  have vp := val_prime_pos_and_lt_one g.1
  have p0 := w.pos_iff.1 vp.1
  refine ⟨⟨p ^ a, fun x => ⟨x.appr a, Finset.mem_range.2 (x.appr_lt a), ?_⟩⟩, max 1 C ^ p ^ a, one_le_pow₀ (le_max_left _ _),
    ((eventually_ge_atTop a).and (eventually_val_prime_pow_mul_lt g.1 ω⁻¹ vp.1)).mono fun k ⟨k1, k2⟩ U ε φ m m1 u r q => ?_⟩
  · obtain ⟨x', o⟩ := CurveTowers.F.g2_as x a
    obtain ⟨d, k⟩ := s (ofAdd x')
    exact ⟨ι d, h.2.2.1 d, by rw [toAdd_eq_pow_mul_toAdd_of_pow_eq e, k, toAdd_ofAdd, ← o, sub_add_cancel]⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' k1
  obtain ⟨s, o⟩ := exists_smooth_fixedField_of_isOpen h (isOpen_level₃ cf j)
  have n := val_le_max_of_leafData_of_pow_dvd h (isOpen_level₃ cf j) o (m := m) (e := ε.comp (((O.toSubgroup.subtype.comp ι).comp (T.L.CyclicTowerLevel₂ f j).subtype).codRestrict _ fun d => (u _).2 (mem_lv_add_of_mem_ok e d.2)))
    (fun d => r (ι d) _ (h.2.2.2.1 d)) (leafData_pullbackTower (fun d => ⟨_, rfl⟩) h (isOpen_level₃ cf j) q)
  replace b : w (p ^ j * X.D s / (ω / p ^ a)) ^ p ^ j ≤ C := b j s o
  have : w (p ^ (j + a) * φ) ≤ max 1 (w (p ^ j * X.D s / (ω / p ^ a))) * w p ^ m := by
    rw [show p ^ (j + a) * φ = φ * ω * (p ^ (j + a) * ω⁻¹) by field_simp, map_mul, max_mul_of_nonneg _ _ (pow_pos vp.1 m).le]
    refine (mul_le_mul_of_nonneg_right n (w.nonneg _)).trans ((max_mul_of_nonneg _ _ (w.nonneg _)).trans_le (max_le_max ?_ (le_of_eq ?_)))
    · rw [one_mul, one_mul]
      exact k2.le.trans ((pow_one _).symm.trans_le (pow_le_pow_of_le_one vp.1.le vp.2.le m1))
    · rw [← map_pow, ← map_mul, ← map_mul]
      congr 1
      field_simp
      ring
  refine (pow_le_pow_left₀ (w.nonneg _) this _).trans ?_
  rw [mul_pow, pow_add p, pow_mul]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity)
  rcases le_total 1 (w (p ^ j * X.D s / (ω / p ^ a))) with t | t
  · rw [max_eq_right t]
    exact le_max_of_le_right b
  · rw [max_eq_left t, one_pow]
    exact le_max_left _ _
end ProPGrothendieck.MotivicMarkedExtensions.T1.H
