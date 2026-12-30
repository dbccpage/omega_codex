import Gln.AnabelianGeometry.Foundations.TraceFormula.LatticeCounting.ScalarPreimage
noncomputable section
open Classical Matrix Polynomial Pointwise
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics Function
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {x : P ka K} {γ : GL (Fin k) K}
  {E : Type} [Field E] [Algebra K E] {s s' : ℕ}
  {ρ : E →ₐ[K] Matrix (Fin k) (Fin k) K} {e : Eˣ} {R : Subring E} {g₀ : GL (Fin k) K} {v₀ : Fin k → K} {X : Ce ka K} {t : K}
  {w : Eˣ → (Fin s → ℤ) × (Fin s' → ℤ)} {V : P X.kb X.L} {δ : G X k} {c d : G X k ⧸ Kb X x 0}

theorem exists_pow_smul_latticeLE_of_integral (H : IsPlaceCycleAbove X x t V) (hfin : {W | liesOverPlace₄ X x W}.Finite) (hP : IsEllipticNormPair X γ δ)
    (hc : ((δ * tg X c.out : G X k) : G X k ⧸ Kb X x 0) ∈ cl X x γ c) (hd : ((δ * tg X d.out : G X k) : G X k ⧸ Kb X x 0) ∈ cl X x γ d)
    (hs : IsLatticeLE (io X γ • d) d) {N : ℕ} (h : IsIntegralMatrixAtPlace V (d.out⁻¹ * io X γ ^ N * c.out)) : ∃ N : ℕ, IsLatticeLE (io X γ ^ N • c) d := by
  obtain ⟨M, -, h1⟩ := mem_latticeClass_iff_exists_pow.1 hc
  obtain ⟨M', h2, -⟩ := mem_latticeClass_iff_exists_pow.1 hd
  rw [smul_coset_eq_mul_out, isLatticeLE_mk_iff] at h1
  have h2 : IsIntegralAbove₂ X x (d.out⁻¹ * (io X γ ^ M' * (δ * tg X d.out))) := isLatticeLE_mk_iff.1 (by rw [QuotientGroup.out_eq']; exact h2)
  have : ∀ W, liesOverPlace₄ X x W → ∃ N : ℕ, IsIntegralMatrixAtPlace W (d.out⁻¹ * io X γ ^ N * c.out) := fun W hW => by
    obtain ⟨i, hi⟩ := H.orb W hW
    induction i generalizing W with
    | zero => exact ⟨N, (show W = V from hi) ▸ h⟩
    | succ i ih =>
      obtain ⟨n, hn⟩ := ih _ (ov_pl_iterate_of_comap H.pc hW 1) hi
      have := isIntegralAtPlace_mul (isIntegralAtPlace_mul (h2 W hW) ((isIntegralAtPlace_tg_iff H).2 hn)) (h1 W hW)
      refine ⟨M' + n + M, ?_⟩
      convert this using 1
      have e : io X γ ^ n = δ * io X γ ^ n * δ⁻¹ := by rw [← (hP.2.1.pow_left n).eq, mul_inv_cancel_right]
      rw [map_mul, map_mul, map_inv, map_pow, twist_baseChange_generalLinear, pow_add, pow_add]
      conv_lhs => rw [e]
      simp only [mul_assoc, _root_.mul_inv_rev, mul_inv_cancel_left]
  choose! n hn using this
  obtain ⟨N, hN⟩ := (hfin.image n).bddAbove
  refine ⟨N, latticeLE_smul_left_iff.2 fun W hW => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (hN ⟨W, hW, rfl⟩)
  have := isIntegralAtPlace_mul (latticeLE_smul_left_iff.1 (isLatticeLE_pow_smul hs j) W hW) (hn W hW)
  rw [pow_add]
  show IsIntegralMatrixAtPlace W _
  simpa only [mul_assoc, mul_inv_cancel_left] using this

theorem exists_latticeLE_pow_mul_twist_iterate (H : IsPlaceCycleAbove X x t V) (hP : IsEllipticNormPair X γ δ) (hd : ((δ * tg X d.out : G X k) : G X k ⧸ Kb X x 0) ∈ cl X x γ d) (i : ℕ) :
    ∃ M : ℕ, IsLatticeLE (io X γ ^ M * (fun g => δ * tg X g)^[i] d.out : G X k) (d.out : G X k ⧸ Kb X x 0) := by
  obtain ⟨M', h2, -⟩ := mem_latticeClass_iff_exists_pow.1 hd
  induction i with
  | zero => exact ⟨0, by simpa using isLatticeLE_refl d⟩
  | succ i ih =>
    obtain ⟨M, h⟩ := ih
    rw [iterate_succ_apply', QuotientGroup.out_eq']
    exact ⟨_, isLatticeLE_pow_add_smul (c := ((δ * tg X _ : G X k) : G X k ⧸ Kb X x 0)) (latticeLE_twist_of_mem_twistedCentralizer H h (pow_mem (io_mem_zc hP) M)) h2⟩

theorem SemilocalExponentVectors.big (W : SemilocalExponentVectors R w e) {h : Eˣ} (hh : w h = (0, 1)) (r : Eˣ) : ∃ N : ℕ, 1 ≤ N ∧ (h ^ N * e ^ N * r⁻¹).1 ∈ R := by
  obtain ⟨N, hN⟩ := exists_forall_le_nsmul_of_one_le (w r).1
  obtain ⟨N', hN'⟩ := exists_forall_le_nsmul_of_one_le (w r).2
  refine ⟨N + N' + 1, by omega, ?_⟩
  rw [W.mem, W.mul, W.mul, W.pow, W.pow, W.inv, ← sub_eq_add_neg, sub_nonneg, hh]
  exact ⟨by simpa using hN (N + N' + 1) (by omega) _ W.e1, by simpa [W.e2] using hN' (N + N' + 1) (by omega) _ le_rfl⟩

variable [Module E (Fin k → X.L)] (hσ : ∀ (y : E) (v : Fin k → X.L), y • v = MatrixBaseChangeHom X (ρ y) *ᵥ v)
  (H : IsPlaceCycleAbove X x t V) (D : EllipticElementLatticeData x γ ρ e R g₀ v₀) (W : SemilocalExponentVectors R w e) (hP : IsEllipticNormPair X γ δ) (hZ : ∀ y, io X (UnitsToGeneralLinear ρ y) ∈ TwistedCentralizer₂ X δ)
  {a : G X k} (ha : ∀ y : E, y ∈ R ↔ ∀ v ∈ ColumnLattice V a, y • v ∈ ColumnLattice V a) {h : Eˣ} (hh : w h = (0, 1))
include hσ D

theorem pow_mulVec_eq_pow_smul (N : ℕ) (v : Fin k → X.L) : (io X γ ^ N).val *ᵥ v = e.1 ^ N • v := by
  rw [← D.ue, ← map_pow, ← map_pow, ← smul_eq_unitsToGeneralLinear_mulVec hσ, Units.val_pow_eq_pow_val]

include H W hP hZ ha hh

theorem exists_lattice_latticeLE_iff_pow_smul_mem (hB : ClosureApproximationDescent) (hk : 1 ≤ k) (hfin : {W | liesOverPlace₄ X x W}.Finite) {φ : (Fin k → X.L) ≃+ (Fin k → X.L)}
    (hφ : ∀ v, φ v = (fun w => δ.val *ᵥ (X.θ ∘ w))^[Nat.gcd X.n x.deg] v) (haφ : ∀ v ∈ ColumnLattice V a, φ v ∈ ColumnLattice V a)
    {Y} (hY : IsTwistedStableCosetClass X x δ γ Y) : ∃ c₀ ∈ Y, InLegSupport X x δ V c₀ ∧ ∀ c ∈ Y, InLegSupport X x δ V c →
      (IsLatticeLE c c₀ ↔ ∃ N : ℕ, ∀ v ∈ ColumnLattice V c.out, h.1 ^ N • v ∈ ColumnLattice V a) := by
  obtain ⟨d, rfl, hs, hd⟩ := hY
  have hs := latticeLE_smul_left_iff.2 hs
  have hR : h.1 ∈ R := (W.mem h).2 (hh ▸ ⟨le_rfl, zero_le_one⟩)
  have he : ∀ n, ∀ v ∈ ColumnLattice V d.out, e.1 ^ n • v ∈ ColumnLattice V d.out := fun n v hv =>
    pow_mulVec_eq_pow_smul hσ D n v ▸ mulVec_mem_columnLattice_of_latticeLE H.hV (isLatticeLE_pow_smul hs n) v hv
  have m1 : ∀ n, ScalarPreimageSubmodule hσ (h.1 ^ n) (ColumnLattice V a) ≤ ScalarPreimageSubmodule hσ (h.1 ^ (n + 1)) (ColumnLattice V a) := fun n v hv =>
    show h.1 ^ (n + 1) • v ∈ ColumnLattice V a by rw [pow_succ', mul_smul]; exact (ha _).1 hR _ hv
  have m2 : ∀ n, ScalarPreimageSubmodule hσ (e.1 ^ n) (ColumnLattice V d.out) ≤ ScalarPreimageSubmodule hσ (e.1 ^ (n + 1)) (ColumnLattice V d.out) := fun n v hv =>
    show e.1 ^ (n + 1) • v ∈ ColumnLattice V d.out by rw [add_comm, pow_add, mul_smul]; exact he _ _ hv
  let N := (⨆ n, ScalarPreimageSubmodule hσ (h.1 ^ n) (ColumnLattice V a)) ⊓ ⨆ n, ScalarPreimageSubmodule hσ (e.1 ^ n) (ColumnLattice V d.out)
  have hN : ∀ v, v ∈ N ↔ (∃ n, h.1 ^ n • v ∈ ColumnLattice V a) ∧ ∃ n, e.1 ^ n • v ∈ ColumnLattice V d.out := fun v =>
    and_congr (Submodule.mem_iSup_of_directed _ (monotone_nat_of_le_succ m1).directed_le)
      (Submodule.mem_iSup_of_directed _ (monotone_nat_of_le_succ m2).directed_le)
  obtain ⟨r, hr, hr'⟩ := exists_unit_smul_mem_columnLattice hσ H D d.out a
  obtain ⟨M, -, hM⟩ := W.big hh r
  have k1 : ∀ v ∈ ColumnLattice V d.out, (e ^ M).1 • v ∈ N := fun v hv => (hN _).2 ⟨⟨M, by
    have := (ha _).1 hM _ (hr' v hv)
    rw [smul_smul, ← Units.val_mul, inv_mul_cancel_right] at this
    rw [smul_smul]; simpa using this⟩, 0, by simpa using he M v hv⟩
  have hL := lattice_fg_and_span_eq_top_of_commensurable hσ H.H.ok (N := N) (a := a) r _ (fun v hv => by
    obtain ⟨⟨n, h1⟩, m, h2⟩ := (hN v).1 hv
    obtain ⟨α, β, h3⟩ := (W.cop' hR W.em (by rw [hh]) W.e2).pow (m := n) (n := m)
    have h3 : α.1 * h.1 ^ n + β.1 * e.1 ^ m = 1 := congrArg Subtype.val h3
    have := add_mem ((ha _).1 (mul_mem α.2 hr) _ h1) ((ha _).1 β.2 _ (hr' _ h2))
    rw [smul_smul, smul_smul, smul_smul, ← add_smul] at this
    convert this using 2
    linear_combination (-r.1) * h3) k1
  obtain ⟨c, hc, hc'⟩ := exists_isInTwistedSupport_eq_columnLattice H hφ hB hk ⟨N, hL.1, hL.2, fun v hv => by
    obtain ⟨⟨n, h1⟩, m, h2⟩ := (hN v).1 hv
    obtain ⟨M, hM⟩ := exists_latticeLE_pow_mul_twist_iterate H hP hd (Nat.gcd X.n x.deg)
    refine (hN _).2 ⟨⟨n, map_smul_scalar_comm hσ hφ hZ _ _ ▸ haφ _ h1⟩, M + m, ?_⟩
    rw [pow_add, mul_smul, ← map_smul_scalar_comm hσ hφ hZ (e.1 ^ m), ← pow_mulVec_eq_pow_smul hσ D, hφ]
    refine columnLattice_le_iff_isIntegralAtPlace.2 (isLatticeLE_mk_iff.1 hM V H.hV) (mulVec_mem_columnLattice_mul_iff.2 ((iterate_semilinear_mem_columnLattice_iff H _ _).2 ?_))
    have := pl_iterate_gcd_mul H 1
    rw [mul_one] at this
    rwa [this]⟩
  have hc' : N = ColumnLattice V (c : G X k ⧸ Kb X x 0).out := hc'.trans (columnLattice_out_eq H.hV).symm
  have hc := (sp_iff_isInTwistedSupport H).2 hc
  generalize (c : G X k ⧸ Kb X x 0) = c₀ at hc hc'
  have hT : ((δ * tg X c₀.out : G X k) : G X k ⧸ Kb X x 0) ∈ cl X x γ c₀ := by
    obtain ⟨h1, c₁, h2, h3, h4⟩ := isLatticeLE_and_cy_of_sp H hP hc
    obtain ⟨n, h5, h6⟩ := mem_latticeClass_iff_exists_pow.1 (h2 ▸ self_mem_latticeClass (γ := γ) c₀)
    have z := pow_mem (io_mem_zc hP) n
    exact mem_latticeClass_of_isLatticeLE_pow h1 h4 (latticeLE_twist_of_mem_twistedCentralizer H (by rw [← smul_coset_eq_mul_out, QuotientGroup.out_eq']; exact h5) z)
      (latticeLE_twist_of_mem_twistedCentralizer H (by rw [← smul_coset_eq_mul_out, QuotientGroup.out_eq']; exact h6) z)
  obtain ⟨n, hn⟩ := fg_le_of_monotone_chain hL.1 _ m2 fun v hv => ((hN v).1 hv).2
  refine ⟨c₀, (mem_latticeClass_iff_of_isLatticeLE hs).2 ⟨exists_pow_smul_latticeLE_of_integral H hfin hP hT hd hs (N := n) (mulVec_mem_columnLattice_iff_isIntegralAtPlace.1 fun v hv => ?_),
    exists_pow_smul_latticeLE_of_integral H hfin hP hd hT (isLatticeLE_and_cy_of_sp H hP hc).1 (N := M) (mulVec_mem_columnLattice_iff_isIntegralAtPlace.1 fun v hv => ?_)⟩, hc, fun c h1 h2 => ?_⟩
  · rw [pow_mulVec_eq_pow_smul hσ D]; exact hn (hc' ▸ hv)
  · rw [pow_mulVec_eq_pow_smul hσ D, ← hc']; simpa using k1 v hv
  · refine (columnLattice_le_iff_isIntegralAbove H hc.2 h2.2).symm.trans ?_
    rw [← hc']
    refine ⟨fun h3 => fg_le_of_monotone_chain columnLattice_fg _ m1 fun v hv => ((hN v).1 (h3 hv)).1, fun ⟨n, h3⟩ v hv => ?_⟩
    obtain ⟨m, h4, -⟩ := mem_latticeClass_iff_exists_pow.1 h1
    exact (hN v).2 ⟨⟨n, h3 v hv⟩, m, pow_mulVec_eq_pow_smul hσ D m v ▸ mulVec_mem_columnLattice_of_latticeLE H.hV h4 v hv⟩

theorem exists_uniformizer_fixing_latticeClass (hs : 1 ≤ s) (hc : InLegSupport X x δ V c) (i : Fin s) :
    ∃ π : Eˣ, w π = (Pi.single i 1, 0) ∧ io X (UnitsToGeneralLinear ρ π) • cl X x γ c = cl X x γ c := by
  obtain ⟨r, -, hr⟩ := exists_unit_smul_mem_columnLattice hσ H D c.out a
  obtain ⟨r', -, hr'⟩ := exists_unit_smul_mem_columnLattice hσ H D a c.out
  obtain ⟨M, hM1, hM⟩ := W.big hh (r * r')
  have hs' := (isLatticeLE_and_cy_of_sp H hP hc).1
  have he : ∀ n, ∀ v ∈ ColumnLattice V c.out, e.1 ^ n • v ∈ ColumnLattice V c.out := fun n v hv =>
    pow_mulVec_eq_pow_smul hσ D n v ▸ mulVec_mem_columnLattice_of_latticeLE H.hV (isLatticeLE_pow_smul hs' n) v hv
  have k1 : ∀ b ∈ R, ∀ v ∈ ColumnLattice V c.out, (h.1 ^ M * e.1 ^ M * b) • v ∈ ColumnLattice V c.out := fun b hb v hv => by
    have := hr' _ ((ha _).1 (mul_mem hM hb) _ (hr v hv))
    rw [smul_smul, smul_smul] at this
    convert this using 2
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
    field_simp
  obtain ⟨π, h1, b, hb, h2⟩ := W.pi hs (h := h ^ M) (by simp [W.pow, hh]) (fun j => by simpa [W.pow, hh] using hM1) (Pi.single i 1)
    (Pi.single_nonneg.2 zero_le_one)
  have h3 : (e * π⁻¹).1 ∈ R := by
    rw [W.mem, W.mul, W.inv, ← sub_eq_add_neg, sub_nonneg, h1]
    exact ⟨fun j => le_trans (by simp only [Pi.single_apply]; split_ifs <;> simp) (W.e1 j), W.e2.ge⟩
  rw [Units.val_pow_eq_pow_val] at h2
  have z := fun n => pow_mem (io_mem_zc hP) n
  have hc' := sp_smul_of_mem_zc H (hZ π) hc
  refine ⟨π, h1, (smul_latticeClass_of_commute (commute_io_of_mem_zc H hP (hZ π))).trans (latticeClass_eq_of_mem hs' (isLatticeLE_and_cy_of_sp H hP hc').1
    ((mem_latticeClass_iff_of_isLatticeLE hs').2 ⟨⟨M, ?_⟩, M + 1, ?_⟩))⟩
  · rw [smul_smul, isLatticeLE_smul_iff_mulVec_mem_columnLattice H (mul_mem (z M) (hZ π)) hc hc]
    intro v hv
    rw [Units.val_mul, ← mulVec_mulVec, pow_mulVec_eq_pow_smul hσ D, ← smul_eq_unitsToGeneralLinear_mulVec hσ, smul_smul]
    convert add_mem (he M v hv) (k1 b hb v hv) using 1
    rw [← add_smul, h2]; congr 1; ring
  · rw [isLatticeLE_smul_iff_mulVec_mem_columnLattice H (z _) hc' hc]
    intro v hv
    have := (mulVec_mem_columnLattice_smul_out_iff (g := io X (UnitsToGeneralLinear ρ π)) H.hV).2 (sub_mem (he (M + 1) v hv) (k1 _ (mul_mem hb h3) v hv))
    rw [← smul_eq_unitsToGeneralLinear_mulVec hσ, ← sub_smul, smul_smul] at this
    rw [pow_mulVec_eq_pow_smul hσ D]
    convert this using 2
    have : π.1 * π⁻¹.1 = 1 := π.mul_inv
    rw [Units.val_mul]
    linear_combination (-e.1 ^ (M + 1)) * h2 + h.1 ^ M * e.1 ^ (M + 1) * b * this
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
