import Gln.AnabelianGeometry.Foundations.LFunctions.RankinSelberg.WhittakerOnTorus
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}

theorem exists_finite_representatives_mod_uniformizer_pow {V : P ka K} {π : Kˣ} (hπ : B.IsUnif V (π : K)) [Finite (Lo.κ V.1)] (a : ℤ) (n : ℕ) :
    ∃ R : Set K, R.Finite ∧ ∀ x, Lo.IsDivisibleByUniformizerPow V.1 π x a → ∃ r ∈ R, Lo.IsDivisibleByUniformizerPow V.1 π (x - r) (a + n) := by
  induction n with
  | zero => exact ⟨{0}, Set.finite_singleton _, fun x hx => ⟨0, rfl, by simpa using hx⟩⟩
  | succ n ih =>
    obtain ⟨R, hR, h⟩ := ih
    obtain ⟨s, hs⟩ := (IsLocalRing.residue_surjective (R := V.1)).hasRightInverse
    refine ⟨Set.image2 (fun r c => r + (s c : K) * (π : K) ^ (a + n)) R Set.univ, hR.image2 _ Set.finite_univ, fun x hx => ?_⟩
    obtain ⟨r, hr, e⟩ := h x hx
    set y : V.1 := ⟨_, e⟩ with hy
    refine ⟨_, ⟨r, hr, IsLocalRing.residue _ y, trivial, rfl⟩, ?_⟩
    have h1 : y - s (IsLocalRing.residue _ y) ∈ IsLocalRing.maximalIdeal V.1 := by
      rw [← IsLocalRing.residue_eq_zero_iff, map_sub, hs, sub_self]
    have h2 : Lo.IsDivisibleByUniformizerPow V.1 π ((y - s (IsLocalRing.residue _ y) : V.1) : K) 1 :=
      dv_iff_valuation_le_zpow.2 (by rw [zpow_one]; exact hπ.2 _ ((V.1.valuation_lt_one_iff _).1 h1))
    have := uniformizer_pow_divisible_mul h2 (y := (π : K) ^ (a + n)) (dv_iff_valuation_le_zpow.2 (map_zpow₀ _ _ _).le)
    convert this using 1
    · have : (π : K) ^ (a + n) ≠ 0 := zpow_ne_zero _ π.ne_zero
      have e2 : (y : K) = (x - r) / (π : K) ^ (a + n) := rfl
      push_cast
      rw [e2]; field_simp; ring
    · push_cast; ring

theorem divisible_zero_iff_mem {V : P ka K} {π : Kˣ} {x : K} : Lo.IsDivisibleByUniformizerPow V.1 π x 0 ↔ x ∈ V.1 := by
  rw [Lo.IsDivisibleByUniformizerPow, zpow_zero, div_one]

theorem finite_of_entries_bounded_of_congruence_injective {V : P ka K} {π : Kˣ} (hπ : B.IsUnif V (π : K)) [Finite (Lo.κ V.1)] (a M : ℕ) {ι : Type} (e : ι → GL (Fin k) K) (X : Set ι)
    (hb : ∀ x ∈ X, ∀ i j, Lo.IsDivisibleByUniformizerPow V.1 π ((e x).val i j) (-a) ∧ Lo.IsDivisibleByUniformizerPow V.1 π ((e x)⁻¹.val i j) (-a))
    (hi : ∀ x ∈ X, ∀ y ∈ X, Cong V M ((e x)⁻¹ * e y) → x = y) : X.Finite := by
  obtain ⟨R, hR, h⟩ := exists_finite_representatives_mod_uniformizer_pow hπ (-a) (2 * a + M)
  choose! ρ h1 h2 using h
  have key : ∀ x ∈ X, ∀ y ∈ X, (∀ i j, ρ ((e x).val i j) = ρ ((e y).val i j)) → ∀ i j, Lo.IsDivisibleByUniformizerPow V.1 π ((((e x)⁻¹ * e y).val - 1) i j) M := by
    intro x hx y hy E i j
    have : ((e x)⁻¹ * e y).val - 1 = (e x)⁻¹.val * ((e y).val - (e x).val) := by
      rw [mul_sub, Units.inv_mul]; rfl
    rw [this, Matrix.mul_apply, dv_iff_valuation_le_zpow]
    refine Valuation.map_sum_le _ fun l _ => dv_iff_valuation_le_zpow.1 ?_
    have p := h2 _ (hb y hy l j).1
    have q := uniformizer_pow_divisible_mul (h2 _ (hb x hx l j).1) (divisible_zero_iff_mem.2 (neg_mem (one_mem _)))
    rw [add_zero, E] at q
    convert uniformizer_pow_divisible_mul (hb x hx i l).2 (uniformizer_pow_divisible_add p q) using 1
    · rw [Matrix.sub_apply]; ring
    · push_cast; ring
  refine Set.Finite.of_finite_image (f := fun x i j => ρ ((e x).val i j))
    ((Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => hR).subset ?_) fun x hx y hy E => ?_
  · rintro _ ⟨x, hx, rfl⟩ i j
    exact h1 _ (hb x hx i j).1
  · have E' : ∀ i j, ρ ((e x).val i j) = ρ ((e y).val i j) := fun i j => congrFun (congrFun E i) j
    refine hi x hx y hy ⟨mem_Kx_of_sub_one_mem (fun i j => divisible_zero_iff_mem.1 (uniformizer_pow_divisible_mono hπ (key x hx y hy E' i j) (by positivity))) fun i j => ?_, fun t ht i j => ?_⟩
    · rw [mul_inv_rev, inv_inv]
      exact divisible_zero_iff_mem.1 (uniformizer_pow_divisible_mono hπ (key y hy x hx (fun i j => (E' i j).symm) i j) (by positivity))
    · rw [valuation_eq_of_isUnif₅ ht hπ]; exact dv_iff_valuation_le_zpow.1 (key x hx y hy E' i j)

theorem inv_entry_divisible_of_valuation_det {V : P ka K} {π : Kˣ} {n : ℕ} {g : GL (Fin k) K} (h : ∀ i j, g.val i j ∈ V.1)
    (hd : V.1.valuation g.val.det = V.1.valuation (π : K) ^ n) (i j : Fin k) : Lo.IsDivisibleByUniformizerPow V.1 π (g⁻¹.val i j) (-n) := by
  have a : g.val.adjugate i j ∈ V.1 := by
    rw [Matrix.adjugate_apply, Matrix.det_apply']
    refine sum_mem fun σ _ => mul_mem (intCast_mem _ _) (prod_mem fun l _ => ?_)
    rw [Matrix.updateRow_apply, Pi.single_apply]
    split_ifs
    exacts [one_mem _, zero_mem _, h _ _]
  have b : Lo.IsDivisibleByUniformizerPow V.1 π g.val.det⁻¹ (-n) := dv_iff_valuation_le_zpow.2 (by rw [map_inv₀, hd, zpow_neg, zpow_natCast])
  rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv']
  simpa using uniformizer_pow_divisible_mul b (divisible_zero_iff_mem.2 a)

theorem congruent_one_of_entries_divisible {V : P ka K} {π : Kˣ} (hπ : B.IsUnif V (π : K)) {m : ℕ} (hm : 1 ≤ m) {b : GL (Fin k) K}
    (h : ∀ i j, Lo.IsDivisibleByUniformizerPow V.1 π ((b.val - 1) i j) m) : Cong V m b := by
  have h0 : ∀ i j, (b.val - 1) i j ∈ V.1 := fun i j => divisible_zero_iff_mem.1 (uniformizer_pow_divisible_mono hπ (h i j) (by positivity))
  have o1 : ∀ i j, (1 : Matrix (Fin k) (Fin k) K) i j ∈ V.1 := fun i j => by
    rw [Matrix.one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
  refine ⟨mem_Kx_of_sub_one_mem h0 fun i j => sub_mem ?_ (o1 i j), fun t ht i j => by rw [valuation_eq_of_isUnif₅ ht hπ]; exact dv_iff_valuation_le_zpow.1 (h i j)⟩
  refine divisible_zero_iff_mem.1 (inv_entry_divisible_of_valuation_det (π := π) (n := 0) (fun i j => by simpa using add_mem (h0 i j) (o1 i j)) ?_ i j)
  set M : Matrix (Fin k) (Fin k) V.1 := Matrix.of fun i j => ⟨_, h0 i j⟩ with hM
  have e1 : V.1.subtype.mapMatrix (M + 1) = b.val := by rw [map_add, map_one, ← eq_sub_iff_add_eq]; rfl
  have e2 : (IsLocalRing.residue V.1).mapMatrix M = 0 := by
    ext i j
    refine (IsLocalRing.residue_eq_zero_iff _).2 ((V.1.valuation_lt_one_iff _).2 (lt_of_le_of_lt ?_ hπ.1))
    have := dv_iff_valuation_le_zpow.1 (uniformizer_pow_divisible_mono hπ (h i j) (l := 1) (by omega))
    rwa [zpow_one] at this
  have u : IsUnit (M + 1).det := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, RingHom.map_det, map_add, e2, map_one, zero_add, Matrix.det_one]
    exact one_ne_zero
  rw [← e1, ← RingHom.map_det, pow_zero]
  exact (V.1.valuation_eq_one_iff _).1 u

theorem heckeEigenAt_smul_add {V : P ka K} {π : Kˣ} (hπ : B.IsUnif V (π : K)) [Finite (Lo.κ V.1)] {sq : Om} {f f' : Fam ka K k → Om} {A : Multiset Om}
    (c : Om) (h : EigAt sq f V A) (h' : EigAt sq f' V A) : EigAt sq (c • f + f') V A := by
  refine ⟨h.1, fun n t ht g hg => ?_⟩
  have fi : {c : GL (Fin k) K ⧸ Kx k V | (∀ i j, (Quotient.out c).val i j ∈ V.1) ∧
      V.1.valuation (Quotient.out c).val.det = V.1.valuation t ^ n}.Finite := by
    refine finite_of_entries_bounded_of_congruence_injective hπ n 0 Quotient.out _ (fun x hx i j => ⟨uniformizer_pow_divisible_mono hπ (divisible_zero_iff_mem.2 (hx.1 i j)) (by omega),
      inv_entry_divisible_of_valuation_det hx.1 (by rw [hx.2, valuation_eq_of_isUnif₅ ht hπ]) i j⟩) fun x _ y _ E => ?_
    rw [← x.out_eq, ← y.out_eq]
    exact QuotientGroup.eq.2 E.1
  have a := (finsum_mem_eq_finite_toFinset_sum _ fi).symm.trans (h.2 n t ht g hg)
  have b := (finsum_mem_eq_finite_toFinset_sum _ fi).symm.trans (h'.2 n t ht g hg)
  refine (finsum_mem_eq_finite_toFinset_sum _ fi).trans ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, a, b]; ring

theorem cuspForm_smul_add {N N' N'' : B.HDiv ka K} {f f' : Fam ka K k → Om} (c : Om) (h : IsCuspFormWithoutCentralCharacter N f) (h' : IsCuspFormWithoutCentralCharacter N' f') (l : N ≤ N'') (l' : N' ≤ N'') :
    IsCuspFormWithoutCentralCharacter N'' (c • f + f') := by
  refine ⟨h.1.trans l, fun g hg γ => ?_, fun g x hg hx => ?_, fun j a b g hg => ?_⟩
  · simp [h.2.1 g hg, h'.2.1 g hg]
  · simp [h.2.2.1 g x hg (kn_of_le h.1 l hx), h'.2.2.1 g x hg (kn_of_le h'.1 l' hx)]
  · obtain ⟨D, e⟩ := h.2.2.2 j a b g hg
    obtain ⟨D', e'⟩ := h'.2.2.2 j a b g hg
    refine ⟨D ⊓ D', fun E hE R hR nu hn => ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, e E (hE.trans inf_le_left) R hR nu hn, e' E (hE.trans inf_le_right) R hR nu hn]; simp

theorem sum_cosets_mul_left_eq {G : Type} [Group G] (L : Subgroup G) [Fintype (G ⧸ L)] (F : G → Om) (hF : ∀ x, ∀ l ∈ L, F (x * l) = F x) (h : G) :
    ∑ c : G ⧸ L, F (h * c.out) = ∑ c : G ⧸ L, F c.out := by
  refine Fintype.sum_equiv (MulAction.toPerm h) _ _ fun c => ?_
  obtain ⟨l, e⟩ := QuotientGroup.mk_out_eq_mul L (h * c.out)
  rw [← hF _ _ l.2, ← e, MulAction.toPerm_apply, ← smul_eq_mul, MulAction.Quotient.mk_smul_out]

theorem hm_of_cong_conj_pw {V : P ka K} {π : Kˣ} (hπ : B.IsUnif V (π : K)) {m : ℕ} {h d : GL (Fin (k + 1)) K} (hd : d = Lo.pw π fun i => 2 * m * ((i : ℕ) : ℤ))
    (hh : Cong V m (d⁻¹ * h * d)) : Lo.InHoweSubgroup V.1 π m h := fun a b => by
  have := uniformizer_pow_divisible_mul (dv_iff_valuation_le_zpow.2 (hh.2 _ hπ a b)) (y := (π : K) ^ (2 * m * ((a : ℕ) : ℤ) - 2 * m * ((b : ℕ) : ℤ))) (dv_iff_valuation_le_zpow.2 (map_zpow₀ _ _ _).le)
  rw [hd, pw_inv_mul_mul_pw_sub_one_apply, mul_assoc, ← zpow_add₀ π.ne_zero, sub_add_sub_cancel, sub_self, zpow_zero, mul_one] at this
  convert this using 1
  ring

theorem howeGroup_entry_divisible {V : P ka K} {π : Kˣ} (hπ : B.IsUnif V (π : K)) {m : ℕ} {h : GL (Fin (k + 1)) K} (hh : Lo.InHoweSubgroup V.1 π m h) (a b : Fin (k + 1)) :
    Lo.IsDivisibleByUniformizerPow V.1 π (h.val a b) (-(2 * m * k : ℕ)) := by
  have o1 : (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) K) a b ∈ V.1 := by
    rw [Matrix.one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
  have h1 : -(k : ℤ) ≤ ((a : ℕ) : ℤ) - (b : ℕ) := by have := b.2; omega
  have h2 : (0 : ℤ) ≤ m := by positivity
  have := uniformizer_pow_divisible_add (uniformizer_pow_divisible_mono hπ (hh a b) (l := -(2 * m * k : ℕ)) (by push_cast; nlinarith)) (uniformizer_pow_divisible_mono hπ (divisible_zero_iff_mem.2 o1) (by omega))
  rwa [Matrix.sub_apply, sub_add_cancel] at this
end PadicSections.G.FunctionFieldLanglands.B2
