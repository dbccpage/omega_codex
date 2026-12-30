import Gln.AnabelianGeometry.Foundations.TraceFormula.OrbitalIntegrals.ApproximateNorms
import Gln.AnabelianGeometry.Foundations.TraceFormula.OrbitalIntegrals.DeepCommutantLattices
noncomputable section
open Classical Matrix Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {X : Ce ka K} {t : K} {x : P ka K} {N : ℤ} {J : NonUnitalMatrixSubalgebra ka K k}

theorem exists_norm_approx_one_add_matrix (hX : X.IsValidConstantExtension) (hn : 1 ≤ X.n) (M : ℕ) (A : Matrix (Fin k) (Fin k) X.L) (hA : MatrixTwistHom X A = A) :
    ∃ q r w : Polynomial X.kb, ∀ η : G X k, η.val - 1 = A * aeval A q →
      (TwistedNorm₃ X η).val = η.val * aeval A r ∧ 1 + A - (TwistedNorm₃ X η).val = A ^ M * (A * aeval A w) := by
  have := hX.1
  have : Finite ka := Finite.of_injective _ (algebraMap ka X.kb).injective
  have := Fintype.ofFinite ka
  have := Fintype.ofFinite X.kb
  obtain ⟨c, hc⟩ := exists_trace_eq_one_constantField hX
  let s := mapRingHom (FiniteField.frobeniusAlgHom ka X.kb : X.kb →+* X.kb)
  have s1 : ∀ a, s (C a) = C (a ^ Nat.card ka) := fun a => by rw [Nat.card_eq_fintype_card]; exact map_C _
  have s2 : s Polynomial.X = Polynomial.X := map_X _
  have s3 : ∀ a i, s^[i] (C a) = C (a ^ Nat.card ka ^ i) := fun a i => by
    induction i with
    | zero => simp
    | succ i ih => rw [Function.iterate_succ_apply', ih, s1, pow_succ, pow_mul]
  have s4 : s ^ X.n = 1 := ringHom_ext (fun a => by
    rw [RingHom.coe_pow, s3, ← hX.2.2.2.1, ← Module.natCard_eq_pow_finrank, Nat.card_eq_fintype_card, FiniteField.pow_card]; rfl)
    (by rw [RingHom.coe_pow, Function.iterate_fixed s2]; rfl)
  have s5 : ∀ p, MatrixTwistHom X (aeval A p) = aeval A (s p) := fun p => by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, map_mul s, map_pow s, s1, s2]
      simp only [map_mul (aeval A), aeval_C, aeval_X_pow, ← Algebra.smul_def]
      rw [matrixTwistHom_smul hX, map_pow, hA]
  obtain ⟨p, ⟨q, hq⟩, w, hw⟩ := exists_approx_norm_one_add s X.n hn (fun a => by rw [← RingHom.coe_pow, s4]; rfl) _ (C c) s2
    (by simp only [s3]; rw [← map_sum, hc, map_one]) M
  obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem (fun i => s^[i] p) (Finset.mem_range.2 (show 0 < X.n from hn))
  refine ⟨q, r, w, fun η hη => ?_⟩
  have e : η.val = aeval A p := by
    rw [← sub_left_inj (a := 1), hη, ← map_one (aeval (R := X.kb) A), ← map_sub, hq, map_mul, aeval_X]
  have key : ∀ n, (nm (tg X) n η).val = aeval A (∏ i ∈ Finset.range n, s^[i] p) ∧ ((tg X)^[n] η).val = aeval A (s^[n] p) := fun n => by
    induction n with
    | zero => exact ⟨by simp [nm], e⟩
    | succ n ih =>
      rw [twistedNorm_succ, Finset.prod_range_succ, map_mul, Units.val_mul, ih.1, ih.2, Function.iterate_succ_apply',
        Function.iterate_succ_apply', ← s5, ← ih.2]
      exact ⟨rfl, rfl⟩
  rw [TwistedNorm₃, (key _).1]
  refine ⟨by rw [hr, map_mul, e]; rfl, ?_⟩
  have := congrArg (aeval A) hw
  rwa [map_sub, map_add, map_one, aeval_X, map_mul, aeval_X_pow, pow_succ, mul_assoc] at this

theorem aeval_mem_boundedValuationMatrices_one {V : P ka K} {A} (h : A ∈ BoundedValuationMatrices k V 1) (q : Polynomial ka) : aeval A q ∈ BoundedValuationMatrices k V 1 := by
  rw [aeval_eq_sum_range]
  exact sum_mem fun i _ => Submodule.smul_mem _ _ (by simpa using pow_mem_boundedValuationMatrices h i)

theorem conj_mul_aeval_mem {A : Matrix (Fin k) (Fin k) X.L} {g : G X k} (h : (g⁻¹).val * A * g.val ∈ ConstantExtensionSpan X J) (q : Polynomial X.kb) :
    (g⁻¹).val * (A * aeval A q) * g.val ∈ ConstantExtensionSpan X J := by
  induction q using Polynomial.induction_on with
  | C a =>
    rw [aeval_C, ← Algebra.commutes, ← Algebra.smul_def, mul_smul_comm, smul_mul_assoc]
    exact Submodule.smul_mem _ _ h
  | add p q hp hq => rw [map_add, mul_add, mul_add, add_mul]; exact add_mem hp hq
  | monomial n a ih =>
    have := mul_mem_constantExtensionSpan_subalgebra ih h
    rw [pow_succ, ← mul_assoc (C a), map_mul, aeval_X]
    simpa only [mul_assoc, Units.mul_inv_cancel_left] using this

theorem tg_io_eq (g : GL (Fin k) K) : tg X (io X g) = io X g := Units.ext (matrixTwistHom_matrixBaseChangeHom g.val)

theorem key_exists_commute_twisted_conj_mem (hE : CloseNormsCloseTwistedClasses) (H : LocalExtensionProperties X x t) (hn : 1 ≤ X.n) (hk : 1 ≤ k) (hJ : IsNilpotentLevelSubalgebra x N J) {γ : GL (Fin k) K} {δ} (hP : IsEllipticNormPair X γ δ)
    (h0 : γ ∈ Kx k x) {g₀ : G X k} (hg₀ : g₀⁻¹ * io X γ * g₀ ∈ OnePlusExtendedSubalgebra X J) :
    ∃ u, Commute (io X γ) u ∧ ∀ g : G X k, g⁻¹ * io X γ * g ∈ OnePlusExtendedSubalgebra X J → g⁻¹ * (u⁻¹ * δ * tg X u) * g ∈ OnePlusExtendedSubalgebra X J := by
  obtain ⟨c, hc⟩ := conj_mem_kb_of_deep_commutant H hJ.1 hk hP.1
  obtain ⟨c', hc'⟩ := hE ka K X ℚ k H.ok hk γ δ x c hP
  obtain ⟨m, hm⟩ := exists_pow_mem_boundedValuationMatrices_of_mem_span H hJ.2.1
  obtain ⟨b, hb⟩ := mem_boundedValuationMatrices_sub_of_conj H g₀
  obtain ⟨q, r, w, hq⟩ := exists_norm_approx_one_add_matrix H.ok hn (m * (c' + 1 + b)) _ (matrixTwistHom_matrixBaseChangeHom (γ.val - 1))
  have hS : ∀ g : G X k, g⁻¹ * io X γ * g ∈ OnePlusExtendedSubalgebra X J → (g⁻¹).val * MatrixBaseChangeHom X (γ.val - 1) * g.val ∈ ConstantExtensionSpan X J := fun g hg => by
    rw [← io_val_sub_one, ← conj_val_sub_one]; exact sub_one_mem_constantExtensionSpan_of_mem_JJ H hJ hg
  have hd := hb (c' + 1 + b : ℕ) ((γ.val - 1) ^ (m * (c' + 1 + b))) fun V hV => by
    have := pow_mem_boundedValuationMatrices (hm _ (hS g₀ hg₀) V hV).2 (c' + 1 + b)
    rwa [← pow_mul, Units.conj_pow', ← map_pow (MatrixBaseChangeHom X), ← zpow_natCast (V.1.valuation _)] at this
  rw [Nat.cast_add, add_sub_cancel_right] at hd
  obtain ⟨j, hj⟩ := exists_unit_sub_one_eq_of_mem_constantExtensionSpan H hJ.2.1 (conj_mul_aeval_mem (hS g₀ hg₀) q)
  obtain ⟨η, rfl⟩ : ∃ η, j = g₀⁻¹ * η * g₀ := ⟨g₀ * j * g₀⁻¹, by group⟩
  rw [conj_val_sub_one, Units.mul_left_inj, Units.mul_right_inj] at hj
  obtain ⟨e1, e2⟩ := hq η hj
  have hγ := io_mem_kb_zero H h0
  have hA : ∀ V, liesOverPlace₄ X x V → MatrixBaseChangeHom X (γ.val - 1) ∈ BoundedValuationMatrices k V 1 := fun V hV => by
    rw [← io_val_sub_one]; exact sub_mem (mem_boundedValuationMatrices_one_of_mem_Kx (mem_level_zero_iff_forall_over.1 hγ V hV)) (one_mem_boundedValuationMatrices V)
  have hN : (io X γ)⁻¹ * TwistedNorm₃ X η ∈ Kb X x (c' + 1 : ℕ) := mem_congruenceSubgroup_of_sub_one_mem H (by omega) fun V hV => by
    have := neg_mem (mul_mem_boundedValuationMatrices (mem_boundedValuationMatrices_one_of_mem_Kx (mem_level_zero_iff_forall_over.1 (inv_mem hγ) V hV))
      (mul_mem_boundedValuationMatrices ((baseChange_mem_boundedValuationMatrices_iff H hV).2 hd) (mul_mem_boundedValuationMatrices (hA V hV) (aeval_mem_boundedValuationMatrices_one (hA V hV) w))))
    rwa [one_mul, one_mul, mul_one, map_pow, ← e2, ← io_val_sub_one, add_sub_cancel, mul_sub, Units.inv_mul, neg_sub] at this
  have hcm : Commute (io X γ) η := by
    refine Commute.units_of_val ?_
    rw [← sub_add_cancel η.val 1, ← sub_add_cancel (io X γ).val 1, hj, io_val_sub_one]
    have := ((Commute.all Polynomial.X q).map (aeval (MatrixBaseChangeHom X (γ.val - 1))))
    rw [aeval_X] at this
    exact (((Commute.refl _).mul_right this).add_right (Commute.one_right _)).add_left (Commute.one_left _)
  obtain ⟨u, hu, hκ⟩ := hc' η hcm (mem_kb_iff_cong.2 fun V hV => by
      obtain ⟨h1, h2⟩ := mem_kb_iff_cong.1 hN V hV
      exact ⟨h1, fun s hs i j => (h2 s hs i j).trans (zpow_le_zpow_right_of_le_one₀ (valuation_unif_pos₃ hs) hs.1.le (by omega))⟩)
    (mem_level_zero_iff_forall_over.2 fun V hV => mem_kx_of_mem_boundedValuationMatrices (by
      rw [← sub_add_cancel η.val 1, hj]
      exact add_mem (by simpa only [one_mul] using mul_mem_boundedValuationMatrices (hA V hV) (aeval_mem_boundedValuationMatrices_one (hA V hV) q)) (one_mem_boundedValuationMatrices V)) (by
      have := mul_mem_boundedValuationMatrices (aeval_mem_boundedValuationMatrices_one (hA V hV) r)
        (mem_boundedValuationMatrices_one_of_mem_Kx (mem_level_zero_iff_forall_over.1 (inv_mem ((mul_mem_cancel_left (inv_mem hγ)).1 (mem_level_zero_of_mem_level hN))) V hV))
      rwa [one_mul, ← (Units.inv_mul_eq_iff_eq_mul _).2 e1, Units.mul_inv_cancel_right] at this))
  refine ⟨u, hu, fun g hg => ?_⟩
  have h1 := mem_jj_of_mem_kb H hJ (hc _ hκ (hcm.inv_right.mul_right ((hu.inv_right.mul_right hP.2.1).mul_right
    (by simpa only [tg_io_eq] using hu.map (tg X)))) g (mem_level_zero_of_mem_onePlusExtendedSubalgebra H hJ hg))
  have h2 : g⁻¹ * η * g ∈ OnePlusExtendedSubalgebra X J := mem_onePlusExtendedSubalgebra_of_sub_one_mem_span (by rw [conj_val_sub_one, hj]; exact conj_mul_aeval_mem (hS g hg) q)
  convert mul_mem h2 h1 using 1
  group

theorem key_exists_elliptic_norm_pair_conj_mem (hE : CloseNormsCloseTwistedClasses) (H : LocalExtensionProperties X x t) (hn : 1 ≤ X.n) (hk : 1 ≤ k) (hJ : IsNilpotentLevelSubalgebra x N J) {γ : GL (Fin k) K} {δ} (hP : IsEllipticNormPair X γ δ) :
    ∃ u, IsEllipticNormPair X γ (u⁻¹ * δ * tg X u) ∧ ∀ g : G X k, g⁻¹ * io X γ * g ∈ OnePlusExtendedSubalgebra X J → g⁻¹ * (u⁻¹ * δ * tg X u) * g ∈ OnePlusExtendedSubalgebra X J := by
  by_cases h : ∃ g : G X k, g⁻¹ * io X γ * g ∈ OnePlusExtendedSubalgebra X J
  swap
  · exact ⟨1, by simpa using hP, fun g hg => (h ⟨g, hg⟩).elim⟩
  obtain ⟨g₀, hg₀⟩ := h
  obtain ⟨h, hh⟩ := lattice_exists_conj_mem_maximalCompact_of_baseChange H (mem_level_zero_of_mem_onePlusExtendedSubalgebra H hJ hg₀)
  have e : ∀ g : G X k, ((io X h)⁻¹ * g)⁻¹ * io X (h⁻¹ * γ * h) * ((io X h)⁻¹ * g) = g⁻¹ * io X γ * g := fun g => by
    rw [map_mul, map_mul, map_inv]; group
  obtain ⟨u, hu, hk⟩ := key_exists_commute_twisted_conj_mem hE H hn hk hJ (γ := h⁻¹ * γ * h) (δ := (io X h)⁻¹ * δ * tg X (io X h))
    ⟨by rw [Units.val_mul, Units.val_mul, Matrix.coe_units_inv, Matrix.charpoly_units_conj']; exact hP.1,
      by simpa only [map_mul, map_inv, tg_io_eq, inv_inv] using hP.2.1.conj (io X h)⁻¹,
      by rw [norm_twistedConj_of_localExtension H, hP.2.2, map_mul, map_mul, map_inv]⟩ hh (g₀ := (io X h)⁻¹ * g₀) (by rwa [e])
  have hu' : Commute (io X γ) (io X h * u * (io X h)⁻¹) := by
    simpa only [map_mul, map_inv, mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] using hu.conj (io X h)
  refine ⟨_, ⟨hP.1, (hu'.inv_right.mul_right hP.2.1).mul_right (by simpa only [tg_io_eq] using hu'.map (tg X)), ?_⟩, fun g hg => ?_⟩
  · rw [norm_twistedConj_of_localExtension H, hP.2.2, mul_assoc, hu'.eq, inv_mul_cancel_left]
  · convert hk _ (by rwa [e g]) using 1
    simp only [map_mul, map_inv, tg_io_eq]
    group
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
