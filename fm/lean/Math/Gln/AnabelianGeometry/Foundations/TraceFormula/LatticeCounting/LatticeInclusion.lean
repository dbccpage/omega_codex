import Gln.AnabelianGeometry.Foundations.TraceFormula.LatticeCounting.Part02
noncomputable section
open Classical Matrix Polynomial Pointwise
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics Function
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {X : Ce ka K} {x : P ka K} {t : K} {V W : P X.kb X.L}
  {δ a b g : G X k} {c c' d : G X k ⧸ Kb X x 0} {γ : GL (Fin k) K}

def IsLatticeLE (c' c : G X k ⧸ Kb X x 0) : Prop := IsIntegralAbove₂ X x (c.out⁻¹ * c'.out)

theorem isLatticeLE_mk_iff : IsLatticeLE (b : G X k ⧸ Kb X x 0) a ↔ IsIntegralAbove₂ X x (a⁻¹ * b) := by
  have h1 := mem_kb_zero_iff_it.1 (inv_mul_out_mem_level_zero (x := x) a)
  have h2 := mem_kb_zero_iff_it.1 (inv_mul_out_mem_level_zero (x := x) b)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simpa [mul_assoc] using isIntegralAbove_mul (isIntegralAbove_mul h1.1 h) h2.2
  · simpa [mul_assoc, IsLatticeLE] using isIntegralAbove_mul (isIntegralAbove_mul h1.2 h) h2.1

theorem smul_coset_eq_mul_out (g : G X k) (c : G X k ⧸ Kb X x 0) : g • c = (g * c.out : G X k) := (MulAction.Quotient.coe_smul_out _ g c).symm

theorem latticeLE_smul_left_iff : IsLatticeLE (g • c') c ↔ IsIntegralAbove₂ X x (c.out⁻¹ * g * c'.out) := by
  rw [mul_assoc, ← isLatticeLE_mk_iff, ← smul_coset_eq_mul_out, QuotientGroup.out_eq']

theorem latticeLE_smul_right_iff : IsLatticeLE c' (g • c) ↔ IsIntegralAbove₂ X x ((g * c.out)⁻¹ * c'.out) := by
  rw [← isLatticeLE_mk_iff, ← smul_coset_eq_mul_out, QuotientGroup.out_eq']

theorem isLatticeLE_refl (c : G X k ⧸ Kb X x 0) : IsLatticeLE c c := by
  rw [IsLatticeLE, inv_mul_cancel]; exact (mem_kb_zero_iff_it.1 (one_mem _)).1

theorem IsLatticeLE.trans (h : IsLatticeLE c c') (h' : IsLatticeLE c' d) : IsLatticeLE c d := by
  simpa [mul_assoc, IsLatticeLE] using isIntegralAbove_mul h' h

theorem isLatticeLE_smul_iff : IsLatticeLE (g • c') (g • c) ↔ IsLatticeLE c' c := by
  rw [smul_coset_eq_mul_out, smul_coset_eq_mul_out, isLatticeLE_mk_iff, IsLatticeLE]; simp [mul_assoc]

theorem isLatticeLE_pow_smul (h : IsLatticeLE (g • c) c) (N : ℕ) : IsLatticeLE (g ^ N • c) c := by
  induction N with
  | zero => simpa using isLatticeLE_refl c
  | succ N ih => rw [pow_succ, mul_smul]; exact (isLatticeLE_smul_iff.2 h).trans ih

theorem isLatticeLE_pow_add_smul {N M : ℕ} (h : IsLatticeLE (g ^ N • c) c') (h' : IsLatticeLE (g ^ M • c') d) : IsLatticeLE (g ^ (M + N) • c) d := by
  rw [pow_add, mul_smul]; exact (isLatticeLE_smul_iff.2 h).trans h'

theorem mem_latticeClass_iff_exists_pow : c' ∈ cl X x γ c ↔ ∃ N : ℕ, IsLatticeLE (io X γ ^ N • c') c ∧ IsLatticeLE (io X γ ^ N • c) c' := by
  simp only [latticeLE_smul_left_iff]; rfl

theorem mem_latticeClass_iff_of_isLatticeLE (h : IsLatticeLE (io X γ • c) c) :
    c' ∈ cl X x γ c ↔ (∃ N : ℕ, IsLatticeLE (io X γ ^ N • c') c) ∧ ∃ N : ℕ, IsLatticeLE (io X γ ^ N • c) c' := by
  rw [mem_latticeClass_iff_exists_pow]
  exact ⟨fun ⟨N, h⟩ => ⟨⟨N, h.1⟩, N, h.2⟩, fun ⟨⟨N, h1⟩, M, h2⟩ =>
    ⟨M + N, isLatticeLE_pow_add_smul h1 (isLatticeLE_pow_smul h M), isLatticeLE_pow_add_smul (isLatticeLE_pow_smul h N) h2⟩⟩

theorem mem_latticeClass_of_isLatticeLE_pow (h : IsLatticeLE (io X γ • c) c) (h1 : c' ∈ cl X x γ c) {N M : ℕ} (h2 : IsLatticeLE (io X γ ^ N • d) c')
    (h3 : IsLatticeLE (io X γ ^ M • c') d) : d ∈ cl X x γ c := by
  obtain ⟨r, h4, h5⟩ := mem_latticeClass_iff_exists_pow.1 h1
  exact (mem_latticeClass_iff_of_isLatticeLE h).2 ⟨⟨_, isLatticeLE_pow_add_smul h2 h4⟩, _, isLatticeLE_pow_add_smul h5 h3⟩

theorem exists_pow_smul_latticeLE_of_mem_class (h1 : c' ∈ cl X x γ c) (h2 : d ∈ cl X x γ c) : ∃ N : ℕ, IsLatticeLE (io X γ ^ N • c') d := by
  obtain ⟨r, h4, -⟩ := mem_latticeClass_iff_exists_pow.1 h1
  obtain ⟨r, -, h5⟩ := mem_latticeClass_iff_exists_pow.1 h2
  exact ⟨_, isLatticeLE_pow_add_smul h4 h5⟩

theorem self_mem_latticeClass (c : G X k ⧸ Kb X x 0) : c ∈ cl X x γ c := mem_latticeClass_iff_exists_pow.2 ⟨0, by simpa using isLatticeLE_refl c⟩

theorem latticeClass_eq_of_mem (h : IsLatticeLE (io X γ • c) c) (h' : IsLatticeLE (io X γ • c') c') (h1 : c' ∈ cl X x γ c) : cl X x γ c' = cl X x γ c := by
  ext d
  refine ⟨fun h2 => ?_, fun h2 => (mem_latticeClass_iff_of_isLatticeLE h').2 ⟨exists_pow_smul_latticeLE_of_mem_class h2 h1, exists_pow_smul_latticeLE_of_mem_class h1 h2⟩⟩
  obtain ⟨r, h4, h5⟩ := mem_latticeClass_iff_exists_pow.1 h2
  exact mem_latticeClass_of_isLatticeLE_pow h h1 h4 h5

theorem smul_latticeClass_of_commute (h : Commute (io X γ) g) : g • cl X x γ c = cl X x γ (g • c) := by
  ext d
  obtain ⟨d, rfl⟩ := MulAction.surjective g d
  rw [Set.smul_mem_smul_set_iff, mem_latticeClass_iff_exists_pow, mem_latticeClass_iff_exists_pow]
  simp only [← mul_smul, (h.pow_left _).eq]
  simp only [mul_smul, isLatticeLE_smul_iff]

theorem mul_eq_mul_twist_of_mem_twistedCentralizer (h : g ∈ TwistedCentralizer₂ X δ) : g * δ = δ * tg X g := by
  induction h using Subgroup.closure_induction with
  | mem g hg => exact hg
  | one => simp
  | mul a b _ _ ha hb => rw [mul_assoc, hb, ← mul_assoc, ha, map_mul, mul_assoc]
  | inv a _ ha => rw [map_inv, eq_mul_inv_iff_mul_eq, mul_assoc, ← ha, inv_mul_cancel_left]

theorem twist_baseChange_generalLinear (e : GL (Fin k) K) : tg X (io X e) = io X e := Units.ext (matrixTwistHom_matrixBaseChangeHom e.val)

theorem io_mem_zc (hP : IsEllipticNormPair X γ δ) : io X γ ∈ TwistedCentralizer₂ X δ := Subgroup.subset_closure (by
  show _ = _
  rw [twist_baseChange_generalLinear, hP.2.1.eq])

theorem columnLattice_out_eq (hV : liesOverPlace₄ X x V) : ColumnLattice V (a : G X k ⧸ Kb X x 0).out = ColumnLattice V a :=
  (columnLattice_eq_of_inv_mul_mem (mem_level_zero_iff_forall_over.1 (inv_mul_out_mem_level_zero a) V hV)).symm

theorem mulVec_mem_columnLattice_smul_out_iff (hV : liesOverPlace₄ X x V) {v} : g.val *ᵥ v ∈ ColumnLattice V (g • c).out ↔ v ∈ ColumnLattice V c.out := by
  rw [smul_coset_eq_mul_out, columnLattice_out_eq hV, mulVec_mem_columnLattice_mul_iff]

theorem mulVec_mem_columnLattice_of_latticeLE (hV : liesOverPlace₄ X x V) (h : IsLatticeLE (g • c') c) : ∀ v ∈ ColumnLattice V c'.out, g.val *ᵥ v ∈ ColumnLattice V c.out :=
  mulVec_mem_columnLattice_iff_isIntegralAtPlace.2 (latticeLE_smul_left_iff.1 h V hV)

theorem iterate_mulVec_theta_eq_nm_mulVec (i : ℕ) (v : Fin k → X.L) :
    (fun w => δ.val *ᵥ (X.θ ∘ w))^[i] v = (nm (tg X) i δ).val *ᵥ ((X.θ ^ i) ∘ v) := by
  induction i with
  | zero => simp [nm]; rfl
  | succ i ih =>
    have := (twist_iterate_eq_norm_mul (δ := δ) (c := 1) (i + 1)).symm.trans (iterate_succ_apply' _ _ _)
    rw [twist_iterate_eq_norm_mul, iterate_map_one, iterate_map_one, mul_one, mul_one] at this
    rw [iterate_succ_apply', ih, theta_comp_mulVec, this, mulVec_mulVec, pow_succ']; rfl

theorem exists_addEquiv_eq_semilinear_iterate (δ : G X k) (i : ℕ) : ∃ φ : (Fin k → X.L) ≃+ (Fin k → X.L), ∀ v, φ v = (fun w => δ.val *ᵥ (X.θ ∘ w))^[i] v :=
  ⟨(AddEquiv.piCongrRight fun _ => (X.θ ^ i).toAddEquiv).trans (Matrix.GeneralLinearGroup.toLin (nm (tg X) i δ)).toLinearEquiv.toAddEquiv,
    fun v => (iterate_mulVec_theta_eq_nm_mulVec i v).symm⟩

theorem iterate_mulVec_theta_comm_of_mem_zc (h : g ∈ TwistedCentralizer₂ X δ) (i : ℕ) (v : Fin k → X.L) :
    (fun w => δ.val *ᵥ (X.θ ∘ w))^[i] (g.val *ᵥ v) = g.val *ᵥ (fun w => δ.val *ᵥ (X.θ ∘ w))^[i] v := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih, theta_comp_mulVec, mulVec_mulVec, mulVec_mulVec, ← Units.val_mul, ← mul_eq_mul_twist_of_mem_twistedCentralizer h]; rfl

theorem semilinear_iterate_smul (i : ℕ) (s : X.L) (v : Fin k → X.L) :
    (fun w => δ.val *ᵥ (X.θ ∘ w))^[i] (s • v) = (X.θ ^ i) s • (fun w => δ.val *ᵥ (X.θ ∘ w))^[i] v := by
  rw [iterate_mulVec_theta_eq_nm_mulVec, iterate_mulVec_theta_eq_nm_mulVec, ← mulVec_smul]
  congr 1; ext; simp

variable (H : IsPlaceCycleAbove X x t V)
include H

theorem exists_iterate_eq_io_mulVec (hP : IsEllipticNormPair X γ δ) {φ : (Fin k → X.L) ≃+ (Fin k → X.L)}
    (hφ : ∀ v, φ v = (fun w => δ.val *ᵥ (X.θ ∘ w))^[Nat.gcd X.n x.deg] v) : ∃ r, ∀ v, φ^[r + 1] v = (io X γ).val *ᵥ v := by
  obtain ⟨r, hr⟩ := Nat.gcd_dvd_left X.n x.deg
  obtain _ | r := r
  · have := H.n1; omega
  refine ⟨r, fun v => ?_⟩
  rw [funext hφ, ← iterate_mul, ← hr, iterate_mulVec_theta_eq_nm_mulVec, H.H.ord, ← hP.2.2]; rfl

theorem theta_pow_gcd_mem_iff (s : X.L) : (X.θ ^ Nat.gcd X.n x.deg) s ∈ V.1 ↔ s ∈ V.1 := by
  have := pl_iterate_gcd_mul H 1
  rw [mul_one] at this
  rw [← mem_iterate_placeTwist_iff H.pc, this]

theorem commute_io_of_mem_zc (hP : IsEllipticNormPair X γ δ) (h : g ∈ TwistedCentralizer₂ X δ) : Commute (io X γ) g := by
  have := norm_twistedConj_of_localExtension H.H g δ
  rw [mul_assoc, ← mul_eq_mul_twist_of_mem_twistedCentralizer h, inv_mul_cancel_left, hP.2.2, mul_assoc, eq_inv_mul_iff_mul_eq] at this
  exact this.symm

theorem sp_smul_of_mem_zc (h : g ∈ TwistedCentralizer₂ X δ) (hc : InLegSupport X x δ V c) : InLegSupport X x δ V (g • c) := by
  have e : (g * c.out)⁻¹ * δ * tg X (g * c.out) = c.out⁻¹ * δ * tg X c.out := by
    rw [map_mul, ← mul_assoc, mul_assoc _ δ, ← mul_eq_mul_twist_of_mem_twistedCentralizer h]; group
  rw [smul_coset_eq_mul_out, sp_iff_isInTwistedSupport H, IsInTwistedSupport, IsUnitAwayFromPlace, e]; exact hc

theorem isLatticeLE_smul_iff_mulVec_mem_columnLattice (h : g ∈ TwistedCentralizer₂ X δ) (hc : InLegSupport X x δ V c) (hc' : InLegSupport X x δ V c') :
    IsLatticeLE (g • c') c ↔ ∀ v ∈ ColumnLattice V c'.out, g.val *ᵥ v ∈ ColumnLattice V c.out := by
  refine ⟨mulVec_mem_columnLattice_of_latticeLE H.hV, fun h1 => (columnLattice_le_iff_isIntegralAbove H hc.2 (sp_smul_of_mem_zc H h hc').2).1 ?_⟩
  rw [smul_coset_eq_mul_out, columnLattice_out_eq H.hV, columnLattice_le_iff_isIntegralAtPlace, ← mul_assoc]
  exact mulVec_mem_columnLattice_iff_isIntegralAtPlace.1 h1

theorem latticeLE_twist_of_mem_twistedCentralizer (h : IsLatticeLE (g * b : G X k) (a : G X k ⧸ Kb X x 0)) (hg : g ∈ TwistedCentralizer₂ X δ) :
    IsLatticeLE (g * (δ * tg X b) : G X k) ((δ * tg X a : G X k) : G X k ⧸ Kb X x 0) := by
  rw [isLatticeLE_mk_iff] at h ⊢
  rw [← mul_assoc g, mul_eq_mul_twist_of_mem_twistedCentralizer hg]
  simpa [mul_assoc] using it_tg H h

theorem isLatticeLE_and_cy_of_sp (hP : IsEllipticNormPair X γ δ) (hc : InLegSupport X x δ V c) : IsLatticeLE (io X γ • c) c ∧ IsTwistedStableCosetClass X x δ γ (cl X x γ c) := by
  have h1 : IsLatticeLE (δ * tg X c.out : G X k) (c.out : G X k ⧸ Kb X x 0) := isLatticeLE_mk_iff.2 (by rw [← mul_assoc]; exact hc.1)
  have h2 : ∀ i, IsLatticeLE ((fun g => δ * tg X g)^[i + 1] c.out : G X k) ((δ * tg X c.out : G X k) : G X k ⧸ Kb X x 0) := fun i => by
    induction i with
    | zero => exact isLatticeLE_refl _
    | succ i ih =>
      rw [iterate_succ_apply']
      simpa using latticeLE_twist_of_mem_twistedCentralizer H (by rw [one_mul]; exact ih.trans h1) (one_mem (TwistedCentralizer₂ X δ))
  have h3 := h2 (X.n - 1)
  rw [Nat.sub_add_cancel H.n1, iterate_mul_tg_eq_nm_mul H, hP.2.2, ← smul_coset_eq_mul_out] at h3
  rw [QuotientGroup.out_eq'] at h1
  have h4 := h3.trans h1
  exact ⟨h4, c, rfl, latticeLE_smul_left_iff.1 h4, (mem_latticeClass_iff_of_isLatticeLE h4).2 ⟨⟨0, by simpa using h1⟩, 1, by simpa using h3⟩⟩

theorem twistedStableClass_eq_latticeClass (hP : IsEllipticNormPair X γ δ) {Y} (hY : IsTwistedStableCosetClass X x δ γ Y) (hc : InLegSupport X x δ V c) (h : c ∈ Y) : Y = cl X x γ c := by
  obtain ⟨d, rfl, h1, -⟩ := hY
  exact (latticeClass_eq_of_mem (latticeLE_smul_left_iff.2 h1) (isLatticeLE_and_cy_of_sp H hP hc).1 h).symm
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
