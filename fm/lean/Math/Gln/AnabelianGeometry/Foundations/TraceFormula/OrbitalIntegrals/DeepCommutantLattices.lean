import Gln.AnabelianGeometry.Foundations.TraceFormula.OrbitalIntegrals.StableLattice
noncomputable section
open Classical Matrix Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {X : Ce ka K} {x : P ka K} {t : K} {N : ℤ} {J : NonUnitalMatrixSubalgebra ka K k}

theorem mem_kb_iff_cong {g : G X k} : g ∈ Kb X x N ↔ ∀ V, liesOverPlace₄ X x V → Cong V N g := by
  refine ⟨fun h V hV => ?_, fun h => Subgroup.subset_closure h⟩
  have h1 : Cong V N (1 : G X k) := ⟨one_mem _, fun t _ i j => by simp⟩
  induction h using Subgroup.closure_induction with
  | mem g hg => exact hg V hV
  | one => exact h1
  | mul a b _ _ ha hb => simpa using cong_mul_inv ha (cong_mul_inv h1 hb)
  | inv a _ ha => simpa using cong_mul_inv h1 ha

theorem mem_level_zero_iff_forall_over {g : G X k} : g ∈ Kb X x 0 ↔ ∀ V, liesOverPlace₄ X x V → g ∈ Kx k V :=
  mem_kb_iff_cong.trans (forall₂_congr fun _ _ => ⟨fun h => h.1, cong_zero_of_mem_Kx₂⟩)

theorem mem_level_zero_of_mem_level {g : G X k} (h : g ∈ Kb X x N) : g ∈ Kb X x 0 := mem_level_zero_iff_forall_over.2 fun V hV => (mem_kb_iff_cong.1 h V hV).1

theorem mem_congruenceSubgroup_of_sub_one_mem (H : LocalExtensionProperties X x t) (hN : 1 ≤ N) {g : G X k}
    (h : ∀ V, liesOverPlace₄ X x V → g.val - 1 ∈ BoundedValuationMatrices k V (V.1.valuation (algebraMap K X.L t) ^ N)) : g ∈ Kb X x N :=
  mem_kb_iff_cong.2 fun V hV => by
    obtain ⟨u, hu, e⟩ := exists_cong_eq_one_add_of_mem_boundedValuationMatrices (H.up V hV) hN (h V hV)
    rwa [← show u = g from Units.ext (by rw [e, add_sub_cancel])]

theorem baseChange_mem_boundedValuationMatrices_iff (H : LocalExtensionProperties X x t) {V} (hV : liesOverPlace₄ X x V) {y : Matrix (Fin k) (Fin k) K} :
    MatrixBaseChangeHom X y ∈ BoundedValuationMatrices k V (V.1.valuation (algebraMap K X.L t) ^ N) ↔ y ∈ BoundedValuationMatrices k x (x.1.valuation t ^ N) := by
  rw [← map_zpow₀, ← map_zpow₀, ← map_zpow₀]
  refine ⟨fun h a b => ?_, fun h => constantExtensionSpan_le_boundedValuationMatrices hV _ (matrixBaseChangeHom_mem_constantExtensionSpan h)⟩
  have h0 := zpow_ne_zero N (ne_zero_of_isUnif₁₂ H.un)
  obtain ⟨c, hc⟩ := (V.1.valuation_le_iff _ _).1 (h a b)
  refine (x.1.valuation_le_iff _ _).2 ⟨⟨y a b / t ^ N, ?_⟩, div_mul_cancel₀ _ h0⟩
  rw [← hV, ValuationSubring.mem_comap, map_div₀, show algebraMap K X.L (y a b) = _ from hc.symm, mul_div_cancel_right₀ _ ((_root_.map_ne_zero _).2 h0)]
  exact c.2

theorem io_mem_kb_zero (H : LocalExtensionProperties X x t) {g : GL (Fin k) K} (h : g ∈ Kx k x) : io X g ∈ Kb X x 0 := by
  have : ∀ g ∈ Kx k x, ∀ V, liesOverPlace₄ X x V → (io X g).val ∈ BoundedValuationMatrices k V 1 := fun g h V hV => by
    have := (baseChange_mem_boundedValuationMatrices_iff (N := 0) H hV (y := g.val)).2 (by rw [zpow_zero]; exact mem_boundedValuationMatrices_one_of_mem_Kx h)
    rwa [zpow_zero] at this
  exact mem_level_zero_iff_forall_over.2 fun V hV => mem_kx_of_mem_boundedValuationMatrices (this g h V hV) (by rw [← map_inv]; exact this _ (inv_mem h) V hV)

theorem mem_boundedValuationMatrices_sub_of_conj (H : LocalExtensionProperties X x t) (g : G X k) : ∃ r : ℕ, ∀ (N : ℤ) y,
    (∀ V, liesOverPlace₄ X x V → (g⁻¹).val * MatrixBaseChangeHom X y * g.val ∈ BoundedValuationMatrices k V (V.1.valuation (algebraMap K X.L t) ^ N)) →
    y ∈ BoundedValuationMatrices k x (x.1.valuation t ^ (N - r)) := by
  obtain ⟨V, hV⟩ := H.ex
  obtain ⟨r, hr⟩ := exists_mem_boundedValuationMatrices H.ok.2.2.1 (H.up V hV) g.val
  obtain ⟨s, hs⟩ := exists_mem_boundedValuationMatrices H.ok.2.2.1 (H.up V hV) (g⁻¹).val
  refine ⟨r + s, fun N y h => (baseChange_mem_boundedValuationMatrices_iff H hV).1 ?_⟩
  have := mul_mem_boundedValuationMatrices hr (mul_mem_boundedValuationMatrices (h V hV) hs)
  rw [Units.mul_inv_cancel_right, Units.mul_inv_cancel_left, ← zpow_add₀ (valuation_unif_pos₃ (H.up V hV)).ne',
    ← zpow_add₀ (valuation_unif_pos₃ (H.up V hV)).ne'] at this
  convert this using 3
  push_cast; ring

theorem lattice_exists_conj_mem_maximalCompact_of_baseChange (H : LocalExtensionProperties X x t) {c : GL (Fin k) K} {g : G X k} (h : g⁻¹ * io X c * g ∈ Kb X x 0) :
    ∃ u, u⁻¹ * c * u ∈ Kx k x := by
  obtain ⟨r, hr⟩ := mem_boundedValuationMatrices_sub_of_conj H g
  refine lattice_exists_conj_mem_maximalCompact_of_bounded_zpow H.ok.2.1 c (t ^ ((0 : ℤ) - r)) fun i => ?_
  rw [map_zpow₀]
  refine hr 0 _ fun V hV => ?_
  have := mem_boundedValuationMatrices_one_of_mem_Kx (mem_level_zero_iff_forall_over.1 (zpow_mem h i) V hV)
  have e := conj_zpow (i := i) (a := g⁻¹) (b := io X c)
  rw [inv_inv] at e
  rw [e, ← map_zpow] at this
  rw [zpow_zero]; exact this

theorem mem_level_zero_of_mem_onePlusExtendedSubalgebra (H : LocalExtensionProperties X x t) (hJ : IsNilpotentLevelSubalgebra x N J) {g : G X k} (h : g ∈ OnePlusExtendedSubalgebra X J) : g ∈ Kb X x 0 :=
  mem_level_zero_iff_forall_over.2 fun _ hV => mem_Kx_of_sub_one_mem_constantExtensionSpan H hJ.2.1 (sub_one_mem_constantExtensionSpan_of_mem_JJ H hJ h) hV

theorem mem_jj_of_mem_kb (H : LocalExtensionProperties X x t) (hJ : IsNilpotentLevelSubalgebra x N J) {g : G X k} (h : g ∈ Kb X x N) : g ∈ OnePlusExtendedSubalgebra X J :=
  mem_onePlusExtendedSubalgebra_of_sub_one_mem_span (mem_constantExtensionSpan_of_valuation_le_pow H hJ.1 hJ.2.2 fun V hV => (mem_kb_iff_cong.1 h V hV).2 _ (H.up V hV))

theorem conj_val_sub_one (u h : G X k) : (u⁻¹ * h * u).val - 1 = (u⁻¹).val * (h.val - 1) * u.val := by
  rw [mul_sub, sub_mul, mul_one, Units.inv_mul]; rfl

theorem conj_mem_kb (H : LocalExtensionProperties X x t) (hN : 1 ≤ N) {u h : G X k} (hu : u ∈ Kb X x 0) (hh : h ∈ Kb X x N) : u⁻¹ * h * u ∈ Kb X x N :=
  mem_congruenceSubgroup_of_sub_one_mem H hN fun V hV => by
    have := mul_mem_boundedValuationMatrices (mul_mem_boundedValuationMatrices (mem_boundedValuationMatrices_one_of_mem_Kx (mem_level_zero_iff_forall_over.1 (inv_mem hu) V hV))
      ((cong_iff_sub_one_mem_boundedValuationMatrices (H.up V hV) N h).1 (mem_kb_iff_cong.1 hh V hV)).2) (mem_boundedValuationMatrices_one_of_mem_Kx (mem_level_zero_iff_forall_over.1 hu V hV))
    rwa [one_mul, mul_one, ← conj_val_sub_one] at this

theorem twistedNorm_succ {M : Type} [Monoid M] (s : M → M) (n : ℕ) (δ : M) : nm s (n + 1) δ = nm s n δ * s^[n] δ := by
  simp [nm, List.range_succ]

theorem twistedNorm_twistedConj₂ (g δ : G X k) (n : ℕ) : nm (tg X) n (g⁻¹ * δ * tg X g) = g⁻¹ * nm (tg X) n δ * (tg X)^[n] g := by
  induction n with
  | zero => simp [nm]
  | succ n ih =>
    rw [twistedNorm_succ, twistedNorm_succ, ih, iterate_map_mul, iterate_map_mul, iterate_map_inv, Function.iterate_succ_apply]
    group

theorem norm_twistedConj_of_localExtension (H : LocalExtensionProperties X x t) (g δ : G X k) : TwistedNorm₃ X (g⁻¹ * δ * tg X g) = g⁻¹ * TwistedNorm₃ X δ * g := by
  rw [TwistedNorm₃, twistedNorm_twistedConj₂, iterate_tg_degree_eq_self H]; rfl

theorem nm_tg_mem_jj (hX : X.IsValidConstantExtension) {δ : G X k} (h : δ ∈ OnePlusExtendedSubalgebra X J) (n : ℕ) : nm (tg X) n δ ∈ OnePlusExtendedSubalgebra X J ∧ (tg X)^[n] δ ∈ OnePlusExtendedSubalgebra X J := by
  induction n with
  | zero => exact ⟨one_mem _, h⟩
  | succ n ih => rw [twistedNorm_succ, Function.iterate_succ_apply']; exact ⟨mul_mem ih.1 ih.2, tg_mem_JJ hX ih.2⟩

theorem exists_trace_eq_one_constantField (hX : X.IsValidConstantExtension) : ∃ c : X.kb, ∑ i ∈ Finset.range X.n, c ^ Nat.card ka ^ i = 1 := by
  have := hX.1
  have : Finite ka := Finite.of_injective _ (algebraMap ka X.kb).injective
  obtain ⟨c, hc⟩ := Algebra.trace_surjective ka X.kb 1
  exact ⟨c, by rw [← hX.2.2.2.1, ← FiniteField.algebraMap_trace_eq_sum_pow, hc, map_one]⟩

theorem onePlus_coset_descent_hilbert90 (H : LocalExtensionProperties X x t) (hJ : IsNilpotentLevelSubalgebra x N J) {g : G X k} (h : g⁻¹ * tg X g ∈ OnePlusExtendedSubalgebra X J) :
    ∃ γ, ∃ j ∈ OnePlusExtendedSubalgebra X J, g = io X γ * j := by
  obtain ⟨c, hc⟩ := exists_trace_eq_one_constantField H.ok
  have h1 : ∀ n, (g⁻¹ * (tg X)^[n] g).val - 1 ∈ ConstantExtensionSpan X J := fun n => by
    have := (nm_tg_mem_jj H.ok (δ := g⁻¹ * 1 * tg X g) (by rwa [mul_one]) n).1
    rw [twistedNorm_twistedConj₂] at this
    exact sub_one_mem_constantExtensionSpan_of_mem_JJ H hJ (by simpa [nm] using this)
  have h2 := sum_mem (t := Finset.range X.n) fun i _ => Submodule.smul_mem _ (c ^ Nat.card ka ^ i) (h1 i)
  obtain ⟨j, hj⟩ := exists_unit_sub_one_eq_of_mem_constantExtensionSpan H hJ.2.1 h2
  have h3 : (g * j).val = ∑ i ∈ Finset.range X.n, c ^ Nat.card ka ^ i • ((tg X)^[i] g).val := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hc, one_smul, sub_left_inj] at hj
    rw [Units.val_mul, hj, Finset.mul_sum]
    simp only [mul_smul_comm, Units.val_mul, Units.mul_inv_cancel_left]
  obtain ⟨γ, hγ⟩ := exists_io_eq_of_tg_fixed H (g := g * j) (Units.ext (by
    show MatrixTwistHom X (g * j).val = _
    have e := (Finset.sum_range_succ (fun i => c ^ Nat.card ka ^ i • ((tg X)^[i] g).val) X.n).symm.trans (Finset.sum_range_succ' _ _)
    have := H.ok.1
    have := Fintype.ofFinite X.kb
    have e2 : c ^ Nat.card ka ^ X.n = c := by
      rw [← H.ok.2.2.2.1, ← Module.natCard_eq_pow_finrank, Nat.card_eq_fintype_card, FiniteField.pow_card]
    rw [e2, iterate_tg_degree_eq_self H, pow_zero, pow_one, Function.iterate_zero_apply, add_left_inj] at e
    rw [h3, map_sum, e]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [matrixTwistHom_smul H.ok, pow_succ, pow_mul, Function.iterate_succ_apply']; rfl))
  exact ⟨γ, j⁻¹, inv_mem (mem_onePlusExtendedSubalgebra_of_sub_one_mem_span (hj ▸ h2)), by rw [hγ, mul_inv_cancel_right]⟩

theorem conj_mem_kb_of_deep_commutant (H : LocalExtensionProperties X x t) (hN : 1 ≤ N) (hk : 1 ≤ k) {γ : GL (Fin k) K} (hγ : Irreducible γ.val.charpoly) : ∃ c : ℕ,
    ∀ κ ∈ Kb X x c, Commute (io X γ) κ → ∀ g : G X k, g⁻¹ * io X γ * g ∈ Kb X x 0 → g⁻¹ * κ * g ∈ Kb X x N := by
  obtain ⟨Q, hQ⟩ := (isUnit_cyclic_matrix_of_irreducible_charpoly _ hγ ⟨0, hk⟩).exists_right_inv
  obtain ⟨r, hr⟩ := exists_mem_boundedValuationMatrices H.ok.2.1 H.un Q
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (zero_le_one.trans hN)
  refine ⟨r + n, fun κ hκ hc g hg => mem_congruenceSubgroup_of_sub_one_mem H hN fun V hV => ?_⟩
  have h1 := mul_mem_boundedValuationMatrices ((baseChange_mem_boundedValuationMatrices_iff H hV).2 hr) ((cong_iff_sub_one_mem_boundedValuationMatrices (H.up V hV) _ κ).1 (mem_kb_iff_cong.1 hκ V hV)).2
  rw [← zpow_add₀ (valuation_unif_pos₃ (H.up V hV)).ne', Nat.cast_add, neg_add_cancel_left] at h1
  have h2 := eq_sum_smul_pow_of_commute_cyclic (io X γ).val (MatrixBaseChangeHom X Q) (κ.val - 1) ⟨0, hk⟩ (by
    rw [← map_one (MatrixBaseChangeHom X), ← hQ, map_mul]
    congr 1
    ext i j
    show (MatrixBaseChangeHom X γ.val ^ j.1) i _ = _
    rw [← map_pow]; rfl) (hc.units_val.sub_right (Commute.one_right _))
  rw [conj_val_sub_one, h2, Finset.mul_sum, Finset.sum_mul]
  refine sum_mem fun j _ a b => ?_
  have h3 := mem_boundedValuationMatrices_one_of_mem_Kx (mem_level_zero_iff_forall_over.1 (pow_mem hg j.1) V hV) a b
  have e := conj_pow (i := j.1) (a := g⁻¹) (b := io X γ)
  rw [inv_inv] at e
  rw [e, Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val] at h3
  rw [mul_smul_comm, smul_mul_assoc, Matrix.smul_apply, smul_eq_mul, map_mul]
  exact (mul_le_mul' (h1 j _) h3).trans_eq (mul_one _)
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
