import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part21

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
open IntermediateField ProPGrothendieck.CurveTowers Polynomial
open AbsoluteGrothendieck.L0 (Qb)
section
variable {F : Type} [Field F] {w : AbsoluteValue F ℝ}
theorem nonarchimedean_finset_sum_le₂ (na : IsNonarchimedean w) {ι : Type} {s : Finset ι} {f : ι → F} {C : ℝ} (h0 : 0 ≤ C) (h : ∀ i ∈ s, w (f i) ≤ C) : w (∑ i ∈ s, f i) ≤ C :=
  Finset.sum_induction f (fun a => w a ≤ C) (fun a b u v => (na a b).trans (max_le u v)) (by simpa using h0) h
theorem nonarchimedean_finset_sum_lt (na : IsNonarchimedean w) {ι : Type} {s : Finset ι} {f : ι → F} {C : ℝ} (h0 : 0 < C) (h : ∀ i ∈ s, w (f i) < C) : w (∑ i ∈ s, f i) < C :=
  Finset.sum_induction f (fun a => w a < C) (fun a b u v => (na a b).trans_lt (max_lt u v)) (by simpa using h0) h
theorem val_coeff_prod_X_sub_C_le_one (na : IsNonarchimedean w) {Ω : Finset F} (h : ∀ y ∈ Ω, w y ≤ 1) (i : ℕ) : w ((∏ y ∈ Ω, (X - C y)).coeff i) ≤ 1 := by
  refine Finset.prod_induction (fun y => X - C y) (fun P : Polynomial F => ∀ i, w (P.coeff i) ≤ 1) (fun A B a b i => ?_) (fun i => ?_) (fun y m i => ?_) i
  · rw [coeff_mul]
    exact nonarchimedean_finset_sum_le₂ na zero_le_one fun q _ => by rw [map_mul]; exact mul_le_one₀ (a _) (w.nonneg _) (b _)
  · rw [coeff_one]; split_ifs <;> simp
  · rw [coeff_sub, sub_eq_add_neg]
    refine (na _ _).trans (max_le ?_ ?_)
    · rw [coeff_X]; split_ifs <;> simp
    · rw [w.map_neg, coeff_C]; split_ifs <;> simp [h y m]
theorem map_prod_X_sub_C_eq_prod_image [DecidableEq F] (σ : RingAut F) (Ω : Finset F) : (∏ y ∈ Ω, (X - C y)).map (RingEquiv.toRingHom σ) = ∏ y ∈ Ω.image σ, (X - C y) := by
  rw [Polynomial.map_prod, Finset.prod_image fun x _ y _ h => σ.injective h]
  exact Finset.prod_congr rfl fun y _ => by simp
end
theorem exists_infinite_units_one_le_norm_sub (p : ℕ) [Fact p.Prime] : ∃ S : Set (Qb p), S.Infinite ∧ (∀ s ∈ S, ‖s‖ = 1) ∧ ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → 1 ≤ ‖s - s'‖ := by
  have pp := (Fact.out : p.Prime)
  refine ⟨{z | ∃ n : ℕ, ¬ p ∣ n ∧ z ^ n = 1}, ?_, ?_, ?_⟩
  · have nz : ∀ k : ℕ, NeZero ((p + 1) ^ k) := fun k => ⟨pow_ne_zero _ (Nat.succ_ne_zero p)⟩
    choose ζ hζ using fun k : ℕ => HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) ((p + 1) ^ k)
    exact Set.infinite_of_injective_forall_mem (f := ζ) (fun a b e => Nat.pow_right_injective (by have := pp.two_le; omega) ((hζ a).unique (e ▸ hζ b)))
      fun k => ⟨_, fun d => pp.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right (dvd_refl p)).1 (pp.dvd_of_dvd_pow d))), (hζ k).pow_eq_one⟩
  · rintro s ⟨n, hn, e⟩
    have n0 : n ≠ 0 := fun h => hn (h ▸ dvd_zero p)
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg s) n0).1 (by rw [← norm_pow, e, norm_one])
  · rintro s ⟨n, hn, e⟩ s' ⟨n', hn', e'⟩ ne
    by_contra h
    have n0 : n' ≠ 0 := fun h => hn' (h ▸ dvd_zero p)
    have s1 : ‖s'‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg s') n0).1 (by rw [← norm_pow, e', norm_one])
    have s0 : s' ≠ 0 := fun h => by simp [h] at s1
    have := eq_one_of_pow_eq_one_of_val_sub_one_lt (w := NormedField.toAbsoluteValue (Qb p)) (fun a b => IsUltrametricDist.norm_add_le_max a b) (z := s / s') (n := n * n')
      (by rw [div_pow, pow_mul, e, one_pow, mul_comm, pow_mul, e', one_pow, div_one])
      (by
        show ‖s / s' - 1‖ < 1
        rw [div_sub_one s0, norm_div, s1, div_one]; exact not_le.1 h)
      (by
        show ‖((n * n' : ℕ) : Qb p)‖ = 1
        rw [← map_natCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap', Padic.norm_natCast_eq_one_iff.2 (pp.coprime_iff_not_dvd.2 fun d => (pp.dvd_mul.1 d).elim hn hn')])
    exact ne ((div_eq_one_iff_eq s0).1 this)
theorem exists_integral_combination_one_le_abs {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {w : AbsoluteValue F ℝ} (nv : NormalizedValueCondition p w) {ι : Type} [Fintype ι] [DecidableEq ι] {A : Set (ι → F)} (fin : A.Finite)
    (h2 : ∀ t ∈ A, ∃ i, 1 ≤ w (t i)) : ∃ c : ι → Qb p, (∀ i, ‖c i‖ ≤ 1) ∧ ∀ t ∈ A, 1 ≤ w (∑ i, c i • t i) := by
  induction A, fin using Set.Finite.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | @insert t0 A _ fin ih =>
    obtain ⟨c, c1, hc⟩ := ih fun t m => h2 t (Set.mem_insert_of_mem _ m)
    obtain ⟨i0, hi⟩ := h2 t0 (Set.mem_insert _ _)
    obtain ⟨S, Si, S1, S2⟩ := exists_infinite_units_one_le_norm_sub p
    have ex : ∀ (s : Qb p) (t : ι → F), ∑ i, (c + Pi.single i0 s : ι → Qb p) i • t i = ∑ i, c i • t i + s • t i0 := fun s t => by
      simp [add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul]
    have sub : ∀ t ∈ insert t0 A, {s ∈ S | w (∑ i, c i • t i + s • t i0) < 1}.Subsingleton := fun t m s hs s' hs' => by
      by_contra ne
      have d : w ((s - s') • t i0) < 1 := by
        have : (s - s') • t i0 = (∑ i, c i • t i + s • t i0) + -(∑ i, c i • t i + s' • t i0) := by rw [sub_smul]; ring
        rw [this]
        exact (nv.1 _ _).trans_lt (max_lt hs.2 (by rw [w.map_neg]; exact hs'.2))
      rw [Algebra.smul_def, map_mul, nv.2] at d
      have t1 : w (t i0) < 1 := lt_of_le_of_lt (le_mul_of_one_le_left (w.nonneg _) (S2 s hs.1 s' hs'.1 ne)) d
      rcases m with rfl | m
      · exact absurd hi (not_le.2 t1)
      · have : w (∑ i, c i • t i) < 1 := by
          have e : ∑ i, c i • t i = (∑ i, c i • t i + s • t i0) + -(s • t i0) := by ring
          rw [e]
          refine (nv.1 _ _).trans_lt (max_lt hs.2 ?_)
          rw [w.map_neg, Algebra.smul_def, map_mul, nv.2, S1 s hs.1, one_mul]; exact t1
        exact absurd (hc t m) (not_le.2 this)
    obtain ⟨s, sS, hs⟩ := (Si.sdiff ((fin.insert t0).biUnion fun t m => (sub t m).finite)).nonempty
    have sb : ∀ i, ‖(Pi.single i0 s : ι → Qb p) i‖ ≤ 1 := fun i => by
      by_cases e : i = i0
      · subst e; rw [Pi.single_eq_same]; exact (S1 s sS).le
      · rw [Pi.single_eq_of_ne e, norm_zero]; exact zero_le_one
    refine ⟨c + Pi.single i0 s, fun i => ?_, fun t m => ?_⟩
    · rw [Pi.add_apply]
      exact (IsUltrametricDist.norm_add_le_max (c i) _).trans (max_le (c1 i) (sb i))
    · rw [ex]
      by_contra h
      exact hs (Set.mem_biUnion m ⟨sS, not_le.1 h⟩)
section
variable {p : ℕ} [Fact p.Prime] (Y : Fr p)
theorem exists_finset_orbit_subgroup (V : Subgroup Y.P) (β : Y.T.KK) : ∃ Ω : Finset Y.T.KK, (∀ y, y ∈ Ω ↔ ∃ o ∈ V, Y.T.af o β = y) ∧ ∀ [DecidableEq Y.T.KK], ∀ d ∈ V, Ω.image (Y.T.af d) = Ω := by
  have fin : {y | ∃ o ∈ V, Y.T.af o β = y}.Finite := (isLocallyConstant_orbit_map₃ Y.T.lin β).range_finite.subset fun y ⟨o, _, e⟩ => ⟨o, e⟩
  refine ⟨fin.toFinset, fun y => by simp, fun d hd => ?_⟩
  ext b
  simp only [Finset.mem_image, Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, rfl⟩
    exact ⟨d * e, mul_mem hd he, by rw [map_mul]; rfl⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨Y.T.af (d⁻¹ * e) β, ⟨_, mul_mem (inv_mem hd) he, rfl⟩, by rw [← RingAut.mul_apply, ← map_mul, mul_inv_cancel_left]⟩
theorem coeff_prod_X_sub_C_mem_fx [DecidableEq Y.T.KK] (V : Subgroup Y.P) {Ω : Finset Y.T.KK} (h : ∀ d ∈ V, Ω.image (Y.T.af d) = Ω) (i : ℕ) : (∏ y ∈ Ω, (X - C y)).coeff i ∈ fx (Qb p) Y.T.af V :=
  (T.B.mem_fixedField_iff_forall_action Y.T.lin V _).2 fun d hd => by
    have := congrArg (fun P => P.coeff i) (map_prod_X_sub_C_eq_prod_image (Y.T.af d) Ω)
    rw [h d hd] at this
    simpa [Polynomial.coeff_map] using this
end
end ProPGrothendieck.MotivicMarkedExtensions.T1.H
