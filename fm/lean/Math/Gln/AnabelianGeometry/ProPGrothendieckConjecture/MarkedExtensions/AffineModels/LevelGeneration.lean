import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.DenseActionStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.SurfaceGroupFibre.Main

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.M
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceZariskiDensity Filter
open scoped Matrix Topology Classical
variable {p g : ℕ} [Fact p.Prime]
theorem congruence_of_one_level_generated (G : Submonoid (Matrix (Ix g) (Ix g) ℤ_[p])) (hp : p ≠ 2) (hG : IsClosed (G : Set (Matrix (Ix g) (Ix g) ℤ_[p]))) (hS : ∀ A ∈ G, ∀ v w, sy (A *ᵥ v) (A *ᵥ w) = sy v w) (n : ℕ)
    (h : ∀ A : Matrix (Ix g) (Ix g) ℤ_[p], (∀ v w, sy (A *ᵥ v) (A *ᵥ w) = sy v w) → (∀ i j, (p : ℤ_[p]) ^ n ∣ (A - 1) i j) → ∃ W : Matrix (Ix g) (Ix g) ℤ_[p], A * (1 + (p : ℤ_[p]) ^ (n + 3) • W) ∈ G) :
    ContainsSymplecticCongruenceSubgroup (G : Set (Matrix (Ix g) (Ix g) ℤ_[p])) := by
  have p0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨t, ht⟩ : ∃ t : ℤ_[p], t * 2 = 1 := IsUnit.exists_left_inv (by
    rw [PadicInt.isUnit_iff, ← Nat.cast_ofNat, PadicInt.norm_natCast_eq_one_iff]
    exact (Nat.coprime_primes Fact.out Nat.prime_two).2 hp)
  have lie : ∀ Z : Matrix (Ix g) (Ix g) ℤ_[p], symplecticAdjoint₂ Z = -Z → ∀ m, ∃ W : Matrix (Ix g) (Ix g) ℤ_[p], 1 + (p : ℤ_[p]) ^ (n + 2 + m) • ((2 : ℤ_[p]) • Z + (p : ℤ_[p]) • W) ∈ G := fun Z z m => by
    induction m with
    | zero =>
      obtain ⟨V, hV⟩ : ∃ V, (1 + (-(p : ℤ_[p]) ^ (n + 2)) • Z) * V = 1 := IsUnit.exists_right_inv ((Matrix.isUnit_iff_isUnit_det _).2 (by_contra fun o => by
        have := PadicInt.ker_toZMod.ge o
        rw [RingHom.mem_ker, RingHom.map_det, map_add, map_one, show PadicInt.toZMod.mapMatrix (_ • Z) = 0 from Matrix.ext fun i j => by simp] at this
        simp at this))
      have e : V = 1 + (p : ℤ_[p]) ^ (n + 2) • (Z * V) := by
        rw [← hV, add_mul, one_mul, smul_mul_assoc, neg_smul, neg_add_cancel_right]
      have e' : (1 + (p : ℤ_[p]) ^ (n + 2) • Z) * V = 1 + (p : ℤ_[p]) ^ (n + 2) • ((2 : ℤ_[p]) • Z + (2 * (p : ℤ_[p]) ^ (n + 2)) • (Z * (Z * V))) := by
        have := congrArg (Z * ·) e
        simp only [mul_add, mul_one, mul_smul_comm] at this
        rw [add_mul, one_mul, smul_mul_assoc]
        linear_combination (norm := module) e + (2 * (p : ℤ_[p]) ^ (n + 2)) • this
      obtain ⟨W, k⟩ := h ((1 + (p : ℤ_[p]) ^ (n + 2) • Z) * V) (fun v w => by
        conv_rhs => rw [← Matrix.one_mulVec v, ← Matrix.one_mulVec w, ← hV]
        simp only [← Matrix.mulVec_mulVec]
        generalize V *ᵥ v = a, V *ᵥ w = b
        rw [symplecticForm_mulVec_eq_symplecticAdjoint, symplecticForm_mulVec_eq_symplecticAdjoint, symplecticAdjoint_one_add_smul, symplecticAdjoint_one_add_smul, z, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        congr 2
        simp only [add_mul, mul_add, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, neg_mul]
        module) fun i j => by rw [e', add_sub_cancel_left]; exact (pow_dvd_pow _ (by omega)).mul_right _
      refine ⟨(2 * (p : ℤ_[p]) ^ (n + 1)) • (Z * (Z * V)) + (1 + (p : ℤ_[p]) ^ (n + 2) • Z) * V * W, ?_⟩
      convert k using 1
      rw [mul_add, mul_one, mul_smul_comm]
      generalize (1 + (p : ℤ_[p]) ^ (n + 2) • Z) * V * W = U
      rw [e']
      match_scalars <;> ring1
    | succ m ih =>
      obtain ⟨W, k⟩ := ih
      obtain ⟨U, e⟩ := exists_one_add_smul_pow_eq_add_sq_smul ((p : ℤ_[p]) ^ (n + 2 + m)) ((2 : ℤ_[p]) • Z + (p : ℤ_[p]) • W) p
      refine ⟨W + (p : ℤ_[p]) ^ (n + m) • U, ?_⟩
      convert G.pow_mem k p using 1
      rw [e]
      match_scalars <;> ring1
  have step : ∀ (m : ℕ) (A Y : Matrix (Ix g) (Ix g) ℤ_[p]), symplecticAdjoint₂ A * A = 1 → A = 1 + (p : ℤ_[p]) ^ (n + 2 + m) • Y → ∃ B ∈ G, ∃ Y', B * A = 1 + (p : ℤ_[p]) ^ (n + 2 + (m + 1)) • Y' := by
    rintro m _ Y h rfl
    have h1 : symplecticAdjoint₂ Y = -Y - (p : ℤ_[p]) ^ (n + 2 + m) • (symplecticAdjoint₂ Y * Y) := by
      apply smul_right_injective _ (pow_ne_zero (n + 2 + m) p0)
      rw [symplecticAdjoint_one_add_smul] at h
      simp only [add_mul, mul_add, mul_one, one_mul, smul_mul_assoc, mul_smul_comm] at h
      beta_reduce
      linear_combination (norm := module) h
    obtain ⟨W, hW⟩ := lie ((t * t) • (symplecticAdjoint₂ Y - Y)) ((map_smul (symplecticAdjointLinear (R := ℤ_[p])) (t * t) _).trans (by
      rw [map_sub, ← smul_neg, neg_sub]
      exact congrArg (fun A => (t * t) • (A - symplecticAdjoint₂ Y)) (symplecticAdjoint_symplecticAdjoint Y))) m
    refine ⟨_, hW, ?_⟩
    generalize symplecticAdjoint₂ Y * Y = U at h1
    rw [show (2 : ℤ_[p]) • (t * t) • (symplecticAdjoint₂ Y - Y) = -Y - (t * (p : ℤ_[p]) ^ (n + 2 + m)) • U by
      rw [h1]
      match_scalars
      · linear_combination -(2 * t + 1) * ht
      · linear_combination -t * (p : ℤ_[p]) ^ (n + 2 + m) * ht]
    refine ⟨(W - (t * p ^ (n + 1 + m)) • U) * (1 + (p : ℤ_[p]) ^ (n + 2 + m) • Y) - (p : ℤ_[p]) ^ (n + 1 + m) • (Y * Y), ?_⟩
    simp only [add_mul, mul_add, sub_mul, neg_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm]
    match_scalars <;> ring1
  refine ⟨n + 2, fun A hA hd => ?_⟩
  choose Y hY using hd
  have e : A = 1 + (p : ℤ_[p]) ^ (n + 2) • Matrix.of Y := by
    rw [← sub_eq_iff_eq_add']
    exact Matrix.ext hY
  rw [preserves_symplecticForm_iff_adjoint_mul_eq_one] at hA
  have hA' : symplecticAdjoint₂ (symplecticAdjoint₂ A) * symplecticAdjoint₂ A = 1 := by rw [symplecticAdjoint_symplecticAdjoint]; exact mul_eq_one_comm.1 hA
  have all : ∀ m : ℕ, ∃ B ∈ G, ∃ Y', B * symplecticAdjoint₂ A = 1 + (p : ℤ_[p]) ^ (n + 2 + m) • Y' := by
    intro m
    induction m with
    | zero => exact ⟨1, G.one_mem, _, by rw [e, symplecticAdjoint_one_add_smul, one_mul]⟩
    | succ m ih =>
      obtain ⟨B, hB, Y', h⟩ := ih
      obtain ⟨B', hB', Y'', h'⟩ := step m _ _ (preserves_symplecticForm_iff_adjoint_mul_eq_one.1 fun v w => by rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hS B hB, preserves_symplecticForm_iff_adjoint_mul_eq_one.2 hA']) h
      exact ⟨B' * B, G.mul_mem hB' hB, Y'', by rw [mul_assoc, h']⟩
  choose B hB Z hZ using all
  have hb : ∀ m, B m = A + (p : ℤ_[p]) ^ m • (p : ℤ_[p]) ^ (n + 2) • (Z m * A) := fun m => by
    rw [← mul_one (B m), ← hA, ← mul_assoc, hZ, add_mul, one_mul, smul_mul_assoc, smul_smul, ← pow_add, add_comm m]
  refine hG.mem_of_tendsto (b := atTop) (f := B) (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_) (.of_forall hB)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (p : ℤ_[p])) ((PadicInt.norm_lt_one_iff_dvd _).2 dvd_rfl))
  rw [hb, Matrix.add_apply, add_sub_cancel_left, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)
theorem fr_holds : ProPGrothendieck.MarkedExtensions₂.M.DensityAtFiniteLevel := by
  intro p _ g X hp hχ ⟨m, m1, m2⟩
  let Y := den_Y X hp
  let κ := CuspidalExtension.KernelConj X.M
  have kc : ∀ e (c : X.F → X.F), (∀ x, X.M.j (c x) = e * X.M.j x * e⁻¹) → c = κ e := fun e c h => funext fun x => X.M.inj ((h x).trans (CuspidalExtension.j_kernelConj X.M e x).symm)
  have con : Continuous fun x : X.E × X.F => κ x.1 x.2 := CuspidalExtension.continuous_kernelConj_apply X.M continuous_fst continuous_snd
  obtain ⟨l, p1, p2, p3, p4⟩ := exists_dual_basis_additive_characters Y
  set x : Ix g → X.F := Sum.elim X.M.S.a X.M.S.b with hx
  have hk : ∀ e m, IsHom p ⊤ m → IsHom p ⊤ fun q => m (κ e q) := fun e m hl =>
    ⟨((continuousOn_univ.1 hl.1).comp (con.comp (Continuous.prodMk_right e))).continuousOn, fun a _ b _ => by simp only [map_mul]; exact hl.2 _ trivial _ trivial⟩
  replace p2 : ∀ i k, l k (x i) = (1 : Matrix (Ix g) (Ix g) ℤ_[p]) i k := p2
  replace p4 : ∀ m : X.F → ℤ_[p], IsHom p ⊤ m → ∀ q, m q = ∑ k : Ix g, l k q * m (x k) := p4
  have p5 : ∀ (v : Ix g → ℤ_[p]) i, ∑ k : Ix g, l k (x i) * v k = v i := fun v i => by simp [p2, Matrix.one_apply, -Fintype.sum_sum_type]
  have p6 : ∀ v w, om p X.M.S.a X.M.S.b (surfaceCharacterOfAdditive (Y := Y) _ (p3 v)).1 (surfaceCharacterOfAdditive (Y := Y) _ (p3 w)).1 = sy v w := fun v w => Finset.sum_congr rfl fun i _ => by
    rw [← p5 v (.inl i), ← p5 v (.inr i), ← p5 w (.inl i), ← p5 w (.inr i)]; rfl
  let ρ : X.E →* Matrix (Ix g) (Ix g) ℤ_[p] := ⟨⟨fun e => .of fun i k => l k (κ e⁻¹ (x i)), Matrix.ext fun i j => by simp [p2]⟩,
    fun a b => Matrix.ext fun i j => by simpa [Matrix.mul_apply, -Fintype.sum_sum_type] using p4 _ (hk b⁻¹ _ (p1 j)) (κ a⁻¹ (x i))⟩
  have sp : ∀ e, symplecticAdjoint₂ (ρ e) * ρ e = 1 := fun e => preserves_symplecticForm_iff_adjoint_mul_eq_one.1 fun v w => by
    have := den_h2 X e⁻¹ _ _ (surfaceCharacterOfAdditive (Y := Y) _ (p3 v)).2 (surfaceCharacterOfAdditive (Y := Y) _ (p3 w)).2
    rw [DFunLike.congr_fun hχ, MonoidHom.one_apply, Units.val_one, one_mul, p6] at this
    exact this
  have hc : Continuous ρ := continuous_pi fun i => continuous_pi fun j => (continuousOn_univ.1 (p1 j).1).comp (con.comp (continuous_inv.prodMk continuous_const))
  have e : ∀ u, (fun y : Ix g × Ix g => up (ρ u⁻¹) y.1 y.2) = fun y => ((m y.2 (κ u (x y.1))).toAdd : ℚ_[p]) := fun u => funext fun y => congrArg Subtype.val (by
    refine Eq.symm ((p4 _ (isHom_toAdd_character (Y := Y) ⟨(m y.2).toMonoidHom, (m y.2).continuous⟩) _).trans ?_)
    simp [ρ, m1, -Fintype.sum_sum_type])
  clear_value ρ
  obtain ⟨n, hn⟩ := containsCongruenceSubgroup_of_zariskiDense (MonoidHom.mrange ρ) hp (zero_lt_two.trans_le (fibre_isProPSurfaceGroup X).1) (isCompact_range hc).isClosed (by
    rintro _ ⟨e, rfl⟩
    exact ⟨sp e, e⁻¹, by rw [← one_mul (ρ e⁻¹), ← sp e, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]⟩) fun B hB f hf => m2 f (fun u _ c h2 => by
    rw [kc u c h2, ← e]
    exact hf _ ⟨_, rfl⟩) B hB
  let N := ((PadicInt.toZModPow (n + 3)).mapMatrix.toMonoidHom.comp ρ).ker
  have hN : ∀ u, u ∈ N ↔ ∀ i j, (ρ u - 1) i j ∈ Ideal.span {(p : ℤ_[p]) ^ (n + 3)} := fun u => by
    rw [← PadicInt.ker_toZModPow, MonoidHom.mem_ker, ← Matrix.ext_iff]
    simp [sub_eq_zero, Matrix.one_apply, apply_ite (PadicInt.toZModPow (n + 3)), -Sum.forall]
  clear_value N
  have o : IsOpen (N : Set X.E) := Subgroup.isOpen_of_mem_nhds (g := 1) _ ((eventually_all.2 fun i => eventually_all.2 fun j => ((((hc.sub continuous_const).matrix_elem i j).norm.continuousAt.eventually_lt
    continuousAt_const (by simpa using zpow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _)).mono fun u k => (PadicInt.norm_le_pow_iff_mem_span_pow _ _).1 k.le)).mono fun u => (hN u).2)
  have := N.quotient_finite_of_isOpen o
  have : (N.map X.M.π.toMonoidHom).FiniteIndex := ⟨ne_zero_of_dvd_ne_zero N.index_ne_zero_of_finite (N.index_map_dvd X.M.surj)⟩
  refine ⟨⟨_, Subgroup.isOpen_of_isClosed_of_finiteIndex (N.map X.M.π.toMonoidHom) ((N.isClosed_of_isOpen o).isCompact.image X.M.π.continuous).isClosed⟩, fun H cH hH => ⟨m, m1, fun f hf A a =>
    symplecticGroup_mem_Zc_of_Cg ((H.comap X.M.π.toMonoidHom).toSubmonoid.map ρ) (congruence_of_one_level_generated _ hp ((cH.preimage X.M.π.continuous).isCompact.image hc).isClosed ?_ n fun B b c => ?_) A a f ?_⟩⟩
  · rintro _ ⟨u, -, rfl⟩
    exact preserves_symplecticForm_iff_adjoint_mul_eq_one.2 (sp u)
  · obtain ⟨u, rfl⟩ := hn B b c
    obtain ⟨h, h1, v, v1, v2⟩ := hH (X.M.π.toMonoidHom u)
    choose W hW using fun i j => Ideal.mem_span_singleton.1 ((hN _).1 (inv_mem v1) i j)
    refine ⟨.of W, u * v⁻¹, show X.M.π.toMonoidHom _ ∈ H by simpa only [map_mul, map_inv, v2, mul_inv_rev, inv_inv, mul_inv_cancel_left] using h1, ?_⟩
    rw [map_mul, sub_eq_iff_eq_add'.1 (Matrix.ext hW : ρ v⁻¹ - 1 = (p : ℤ_[p]) ^ (n + 3) • .of W)]
  · rintro _ ⟨u, k, rfl⟩
    rw [← inv_inv u, e]
    exact hf _ (inv_mem k) _ (CuspidalExtension.j_kernelConj X.M _)
end ProPGrothendieck.MarkedExtensions₂.M
