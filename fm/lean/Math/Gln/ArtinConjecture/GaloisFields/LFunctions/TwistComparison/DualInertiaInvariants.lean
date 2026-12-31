import Gln.ArtinConjecture.GaloisFields.LFunctions.TwistComparison.UnitaryTwists
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open scoped Classical Kronecker
noncomputable section
namespace ArtinGaloisProofs.e_swap0
open LocalCorrespondence (WD)
open Matrix
variable {x : LocalCorrespondence.LF}

def degHom (x : LocalCorrespondence.LF) : x.W →* Multiplicative ℤ := (MonoidHom.snd _ _).comp x.W.subtype

theorem deg_eq (w : x.W) : LocalCorrespondence.LF.deg w = Multiplicative.toAdd (degHom x w) := rfl

theorem deg_mul (a b : x.W) : LocalCorrespondence.LF.deg (a * b) = LocalCorrespondence.LF.deg a + LocalCorrespondence.LF.deg b := by
  simp only [deg_eq, map_mul, toAdd_mul]

theorem deg_inv (a : x.W) : LocalCorrespondence.LF.deg a⁻¹ = -LocalCorrespondence.LF.deg a := by
  simp only [deg_eq, map_inv, toAdd_inv]

theorem deg_zpow (a : x.W) (k : ℤ) : LocalCorrespondence.LF.deg (a ^ k) = k * LocalCorrespondence.LF.deg a := by
  simp only [deg_eq, map_zpow, toAdd_zpow, smul_eq_mul]

theorem mem_inv_iff {n : ℕ} (V : WD x n) (u : Fin n → ℂ) :
    u ∈ V.inv ↔ ∀ w, LocalCorrespondence.LF.deg w = 0 → V.ρ w *ᵥ u = u := by
  simp only [WD.inv, Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero]

theorem inv_stable {n : ℕ} (V : WD x n) (g : x.W) (u : Fin n → ℂ) (hu : u ∈ V.inv) : V.ρ g *ᵥ u ∈ V.inv := by
  rw [mem_inv_iff] at *
  intro w hw
  have h1 : LocalCorrespondence.LF.deg (g⁻¹ * w * g) = 0 := by rw [deg_mul, deg_mul, deg_inv, hw]; ring
  have h2 : w * g = g * (g⁻¹ * w * g) := by group
  rw [mulVec_mulVec, ← map_mul, h2, map_mul, ← mulVec_mulVec, hu _ h1]

theorem N_inv_stable {n : ℕ} (V : WD x n) (u : Fin n → ℂ) (hu : u ∈ V.inv) : V.N *ᵥ u ∈ V.inv := by
  rw [mem_inv_iff] at *
  intro w hw
  have := V.rel w
  have hn : LocalCorrespondence.LF.nrm (x := x) 1 w = 1 := by simp [LocalCorrespondence.LF.nrm, hw]
  rw [hn, one_smul] at this
  rw [mulVec_mulVec, this, ← mulVec_mulVec, hu w hw]

theorem rho_N_stable {n : ℕ} (V : WD x n) (g : x.W) (u : Fin n → ℂ) (hu : V.N *ᵥ u = 0) : V.N *ᵥ (V.ρ g *ᵥ u) = 0 := by
  have h := V.rel g
  have hne : LocalCorrespondence.LF.nrm (x := x) 1 g ≠ 0 := by
    unfold LocalCorrespondence.LF.nrm; exact Complex.cpow_ne_zero_iff.mpr (Or.inl q_ne_zero)
  have : V.ρ g *ᵥ (V.N *ᵥ u) = LocalCorrespondence.LF.nrm 1 g • (V.N *ᵥ (V.ρ g *ᵥ u)) := by
    rw [mulVec_mulVec, h, Matrix.smul_mulVec, mulVec_mulVec]
  rw [hu, mulVec_zero] at this
  exact (smul_eq_zero.mp this.symm).resolve_left hne

theorem q_gt_one : (1 : ℝ) < x.q := by
  have h0 : x.q ≠ 0 := by
    unfold LocalCorrespondence.LF.q; rw [Ne, Ideal.absNorm_eq_zero_iff]; exact x.v.ne_bot
  have h1 : x.q ≠ 1 := by
    unfold LocalCorrespondence.LF.q; rw [Ne, Ideal.absNorm_eq_one_iff]; exact x.v.isPrime.ne_top
  have : 2 ≤ x.q := by omega
  exact_mod_cast (show (1 : ℕ) < x.q by omega)

theorem det_zero_of_vec {M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M] (f : Module.End ℂ M)
    (u : M) (hu : u ≠ 0) (hf : f u = 0) : LinearMap.det f = 0 := by
  by_contra h
  have : IsUnit f := (LinearMap.isUnit_iff_isUnit_det f).mpr (isUnit_iff_ne_zero.mpr h)
  rw [LinearMap.isUnit_iff_ker_eq_bot] at this
  exact hu (by rw [← LinearMap.mem_ker, this] at hf; exact (Submodule.mem_bot ℂ).mp hf)

theorem monodromy_invariants_bot_of_lFactor_one {n : ℕ} (V : WD x n) (Φ : x.W) (h : ∀ s, V.WeilDeligneLFactorInv Φ s = 1) : V.inertiaInvariantsKerMonodromy = ⊥ := by
  by_contra hne
  have hst : ∀ u ∈ V.inertiaInvariantsKerMonodromy, (V.ρ Φ).mulVecLin u ∈ V.inertiaInvariantsKerMonodromy := by
    intro u hu
    simp only [WD.inertiaInvariantsKerMonodromy, Submodule.mem_inf, LinearMap.mem_ker, mulVecLin_apply] at hu ⊢
    exact ⟨inv_stable V Φ u hu.1, rho_N_stable V Φ u hu.2⟩
  have : Nontrivial V.inertiaInvariantsKerMonodromy := Submodule.nontrivial_iff_ne_bot.mpr hne
  obtain ⟨l, hl⟩ := Module.End.exists_eigenvalue ((V.ρ Φ).mulVecLin.restrict hst)
  obtain ⟨u, hu⟩ := hl.exists_hasEigenvector
  have hAu : V.ρ Φ *ᵥ (u : Fin n → ℂ) = l • (u : Fin n → ℂ) := by
    have := congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hu.1)
    simpa using this
  have hu0 : (u : Fin n → ℂ) ≠ 0 := fun h0 => hu.2 (Subtype.ext h0)
  have hl0 : l ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hAu
    have : V.ρ Φ⁻¹ *ᵥ (V.ρ Φ *ᵥ (u : Fin n → ℂ)) = u := by rw [mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, one_mulVec]
    rw [hAu, mulVec_zero] at this
    exact hu0 this.symm
  have hq0 : Complex.log (x.q : ℂ) ≠ 0 := by
    have e : Complex.log (x.q : ℂ) = (Real.log (x.q : ℝ) : ℂ) := by
      rw [Complex.ofReal_log (Nat.cast_nonneg _)]; push_cast; rfl
    rw [e]; exact_mod_cast (Real.log_pos q_gt_one).ne'
  let s := Complex.log l / Complex.log (x.q : ℂ)
  have hs : (x.q : ℂ) ^ (-s) = l⁻¹ := by
    rw [Complex.cpow_def_of_ne_zero q_ne_zero]
    have : Complex.log (x.q : ℂ) * -s = -Complex.log l := by simp only [s]; field_simp
    rw [this, Complex.exp_neg, Complex.exp_log hl0]
  have hL := h s
  rw [invLFactor_eq_matrix_factor] at hL
  unfold gL at hL
  have hst2 : ∀ a ∈ inertiaMonodromyInvariants (fun w => V.ρ w) V.N, (1 - (x.q : ℂ) ^ (-s) • V.ρ Φ).mulVecLin a ∈ inertiaMonodromyInvariants (fun w => V.ρ w) V.N := by
    intro a ha
    simp only [mulVecLin_apply, sub_mulVec, one_mulVec, smul_mulVec]
    exact Submodule.sub_mem _ ha (Submodule.smul_mem _ _ (hst a ha))
  unfold dOn at hL
  rw [dif_pos hst2] at hL
  have : LinearMap.det ((1 - (x.q : ℂ) ^ (-s) • V.ρ Φ).mulVecLin.restrict hst2) = 0 := by
    refine det_zero_of_vec _ u hu.2 ?_
    apply Subtype.ext
    change (1 - (x.q : ℂ) ^ (-s) • V.ρ Φ) *ᵥ (u : Fin n → ℂ) = 0
    rw [sub_mulVec, one_mulVec, Matrix.smul_mulVec, hAu, hs, smul_smul, inv_mul_cancel₀ hl0, one_smul, sub_self]
  rw [this] at hL
  exact zero_ne_one hL

theorem inv_bot_of_monodromy_invariants_bot {n : ℕ} (V : WD x n) (h : V.inertiaInvariantsKerMonodromy = ⊥) : V.inv = ⊥ := by
  rw [eq_bot_iff]
  intro u hu
  rw [Submodule.mem_bot]
  by_contra hu0
  obtain ⟨k, hk⟩ := V.nil
  have hex : ∃ j, V.N ^ (j + 1) *ᵥ u = 0 := ⟨k, by rw [pow_succ, ← mulVec_mulVec, hk]; simp⟩
  classical
  let j := Nat.find hex
  have hj : V.N ^ (j + 1) *ᵥ u = 0 := Nat.find_spec hex
  have hj' : V.N ^ j *ᵥ u ≠ 0 := by
    cases hjj : j with
    | zero => simpa using hu0
    | succ i =>
      have := Nat.find_min hex (show i < j by omega)
      exact this
  have hinv : ∀ i : ℕ, V.N ^ i *ᵥ u ∈ V.inv := by
    intro i; induction i with
    | zero => simpa using hu
    | succ i ih => rw [pow_succ', ← mulVec_mulVec]; exact N_inv_stable V _ ih
  have : V.N ^ j *ᵥ u ∈ V.inertiaInvariantsKerMonodromy := by
    simp only [WD.inertiaInvariantsKerMonodromy, Submodule.mem_inf, LinearMap.mem_ker, mulVecLin_apply]
    refine ⟨hinv j, ?_⟩
    rw [mulVec_mulVec, ← pow_succ']; exact hj
  rw [h, Submodule.mem_bot] at this
  exact hj' this

theorem L_eps_of_inv_bot {n : ℕ} (V : WD x n) (h : V.inv = ⊥) (ε : LocalCorrespondence.EpsilonFactorFunction) (Φ : x.W) (ψ : AddChar x.K Circle) (s : ℂ) :
    V.WeilDeligneLFactorInv Φ s = 1 ∧ V.eps ε Φ ψ s = ε x ψ (V.tr * LocalCorrespondence.LF.nrm s) := by
  have hN : V.inertiaInvariantsKerMonodromy = ⊥ := by rw [eq_bot_iff, ← h]; exact inf_le_left
  refine ⟨?_, ?_⟩
  · rw [invLFactor_eq_matrix_factor]; unfold gL; rw [← invN_eq_inertiaMonodromyInvariants, hN, dOn_bot]
  · rw [eps_eq]; unfold gR; rw [← invN_eq_inertiaMonodromyInvariants, ← inv_eq, hN, h, dOn_bot, div_one, mul_one]

theorem inv_bot_of_tr (hWDa : ArtinGalois.EL.WDa) {n m : ℕ} (V : WD x n) (U : WD x m) (h : V.tr = U.tr) :
    V.inv = ⊥ ↔ U.inv = ⊥ := by
  obtain ⟨hmn, g, hg⟩ := (hWDa x).1 n m V U h
  subst hmn
  have hI : ∀ w, IntertwinesMatrices (linearEquivOfInverseMatrices g.val (g⁻¹ : GL (Fin m) ℂ).val (by simp) (by simp)) (U.ρ w) (V.ρ w) :=
    fun w => intertwines_eqvM _ _ _ _ (hg w).symm
  rw [inv_eq V, IntertwinesMatrices.gInv _ hI, ← inv_eq U]
  constructor
  · intro h0; rw [eq_bot_iff]; intro u hu
    have : (linearEquivOfInverseMatrices g.val (g⁻¹ : GL (Fin m) ℂ).val (by simp) (by simp)) u ∈ (U.inv).map
        (linearEquivOfInverseMatrices g.val (g⁻¹ : GL (Fin m) ℂ).val (by simp) (by simp) : (Fin m → ℂ) →ₗ[ℂ] (Fin m → ℂ)) := ⟨u, hu, rfl⟩
    rw [h0, Submodule.mem_bot] at this
    rw [Submodule.mem_bot]; exact (LinearEquiv.map_eq_zero_iff _).mp this
  · intro h0; rw [h0, Submodule.map_bot]

theorem rho_zpow_eigen {n : ℕ} (V : WD x n) (Φ : x.W) (u : Fin n → ℂ) (l : ℂ) (hl : l ≠ 0)
    (h : V.ρ Φ *ᵥ u = l • u) : ∀ k : ℤ, V.ρ (Φ ^ k) *ᵥ u = (l ^ k) • u := by
  have hpos : ∀ k : ℕ, V.ρ (Φ ^ k) *ᵥ u = (l ^ k) • u := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, map_mul, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ, mul_comm]
  have hinv : V.ρ Φ⁻¹ *ᵥ u = l⁻¹ • u := by
    have : V.ρ Φ⁻¹ *ᵥ (V.ρ Φ *ᵥ u) = u := by rw [mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, one_mulVec]
    rw [h, mulVec_smul] at this
    rw [← this, smul_smul, inv_mul_cancel₀ hl, one_smul, this]
  have hneg : ∀ k : ℕ, V.ρ (Φ⁻¹ ^ k) *ᵥ u = (l⁻¹ ^ k) • u := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, map_mul, ← mulVec_mulVec, hinv, mulVec_smul, ih, smul_smul, pow_succ, mul_comm]
  intro k
  cases k with
  | ofNat k => simpa using hpos k
  | negSucc k =>
    rw [zpow_negSucc, ← inv_pow, hneg, zpow_negSucc, inv_pow]

theorem unr_char_of_inv {n : ℕ} (V : WD x n) (Φ : x.W) (hΦ : LocalCorrespondence.LF.deg Φ = -1) (hne : V.inv ≠ ⊥) :
    ∃ (l : ℂˣ) (u : Fin n → ℂ), u ≠ 0 ∧ ∀ w, V.ρ w *ᵥ u = ((l : ℂ) ^ (-LocalCorrespondence.LF.deg w)) • u := by
  have hst : ∀ u ∈ V.inv, (V.ρ Φ).mulVecLin u ∈ V.inv := fun u hu => inv_stable V Φ u hu
  have : Nontrivial V.inv := Submodule.nontrivial_iff_ne_bot.mpr hne
  obtain ⟨l, hl⟩ := Module.End.exists_eigenvalue ((V.ρ Φ).mulVecLin.restrict hst)
  obtain ⟨u, hu⟩ := hl.exists_hasEigenvector
  have hAu : V.ρ Φ *ᵥ (u : Fin n → ℂ) = l • (u : Fin n → ℂ) := by
    have := congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hu.1)
    simpa using this
  have hu0 : (u : Fin n → ℂ) ≠ 0 := fun h0 => hu.2 (Subtype.ext h0)
  have hl0 : l ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hAu
    have : V.ρ Φ⁻¹ *ᵥ (V.ρ Φ *ᵥ (u : Fin n → ℂ)) = u := by rw [mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, one_mulVec]
    rw [hAu, mulVec_zero] at this
    exact hu0 this.symm
  refine ⟨Units.mk0 l hl0, u, hu0, fun w => ?_⟩
  have hw' : LocalCorrespondence.LF.deg (w * Φ ^ LocalCorrespondence.LF.deg w) = 0 := by rw [deg_mul, deg_zpow, hΦ]; ring
  have hinv := (mem_inv_iff V u).mp u.2 _ hw'
  have hsplit : w = (w * Φ ^ LocalCorrespondence.LF.deg w) * Φ ^ (-LocalCorrespondence.LF.deg w) := by group
  conv_lhs => rw [hsplit]
  rw [map_mul, ← mulVec_mulVec, rho_zpow_eigen V Φ u l hl0 hAu, mulVec_smul, hinv]
  rfl

theorem dual_inv_bot (hWDa : ArtinGalois.EL.WDa)
    (hWDb1 : ∀ μ : x.W →* ℂˣ, IsOpen {w | μ w = 1 ∨ LocalCorrespondence.LF.deg w ≠ 0} → ∃ c : WD x 1, c.N = 0 ∧ c.tr = fun w => (μ w : ℂ))
    {n : ℕ} (V Vd : WD x n) (hd : V.IsDual Vd) (Φ : x.W) (hΦ : LocalCorrespondence.LF.deg Φ = -1) (h : V.inv = ⊥) : Vd.inv = ⊥ := by
  by_contra hne
  obtain ⟨l, u, hu0, hu⟩ := unr_char_of_inv Vd Φ hΦ hne
  let μ : x.W →* ℂˣ :=
    { toFun := fun w => l ^ (-LocalCorrespondence.LF.deg w)
      map_one' := by
        have : LocalCorrespondence.LF.deg (1 : x.W) = 0 := by rw [deg_eq, map_one]; rfl
        simp [this]
      map_mul' := by intro a b; rw [deg_mul, neg_add, _root_.zpow_add] }
  have hμ : ∀ w, (μ w : ℂ) = (l : ℂ) ^ (-LocalCorrespondence.LF.deg w) := by intro w; simp [μ]
  have hopen : IsOpen {w | μ w = 1 ∨ LocalCorrespondence.LF.deg w ≠ 0} := by
    have : {w | μ w = 1 ∨ LocalCorrespondence.LF.deg w ≠ 0} = Set.univ := by
      ext w; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      by_cases hw : LocalCorrespondence.LF.deg w = 0
      · left; simp [μ, hw]
      · right; exact hw
    rw [this]; exact isOpen_univ
  obtain ⟨c, -, hc⟩ := hWDb1 μ hopen
  have hch : ∀ w, ch c w = (μ w : ℂ) := by intro w; rw [← trace_eq_rank_one_character, hc]
  let M : Matrix (Fin n) (Fin 1) ℂ := Matrix.of fun i _ => u i
  have hM : M ∈ ArtinGalois.EL.Hom Vd c := by
    intro w
    ext i j
    fin_cases j
    rw [rho_one_dim c w, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, hch, hμ]
    have := congrFun (hu w) i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    simp only [M, Matrix.mul_apply, Matrix.of_apply, smul_eq_mul]
    rw [← this]; rfl
  have hM0 : M ≠ 0 := by
    intro h0; apply hu0; funext i; have := congrFun (congrFun h0 i) 0; simpa [M] using this
  have hpos : ArtinGalois.EL.hom Vd c ≠ 0 := by
    unfold ArtinGalois.EL.hom; rw [Ne, Submodule.finrank_eq_zero]
    intro hb; exact hM0 (by rw [hb] at hM; exact (Submodule.mem_bot ℂ).mp hM)
  rw [((hWDa x).2.2.1 n 1 Vd c).1] at hpos
  have hne' : ArtinGalois.EL.Hom c Vd ≠ ⊥ := by
    intro hb; apply hpos; unfold ArtinGalois.EL.hom; rw [hb]; exact finrank_bot ℂ _
  obtain ⟨M', hM', hM'0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne'
  obtain ⟨B, -, hB⟩ := hd
  let R : Matrix (Fin 1) (Fin n) ℂ := M' * (B⁻¹ : GL (Fin n) ℂ).val
  let r : Fin n → ℂ := fun j => R 0 j
  have hR0 : r ≠ 0 := by
    intro h0
    apply hM'0
    have hR : R = 0 := by ext i j; fin_cases i; exact congrFun h0 j
    have : M' = R * B.val := by simp only [R, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
    rw [this, hR, Matrix.zero_mul]
  apply hR0
  have : r ∈ V.inv := by
    rw [mem_inv_iff]
    intro w hw
    have hwi : LocalCorrespondence.LF.deg w⁻¹ = 0 := by rw [deg_inv, hw, neg_zero]
    have hT : (V.ρ w)ᵀ = B.val * Vd.ρ w⁻¹ * (B⁻¹ : GL (Fin n) ℂ).val := by
      have e1 := hB w
      calc (V.ρ w)ᵀ = (V.ρ w)ᵀ * B.val * (Vd.ρ w * Vd.ρ w⁻¹) * (B⁻¹ : GL (Fin n) ℂ).val := by
            rw [← map_mul, mul_inv_cancel, map_one, Matrix.mul_one, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
        _ = B.val * Vd.ρ w⁻¹ * (B⁻¹ : GL (Fin n) ℂ).val := by
            rw [← Matrix.mul_assoc, e1]
    have hM'w : M' * Vd.ρ w⁻¹ = M' := by
      have := hM' w⁻¹
      rw [rho_one_dim c, hch, (show (μ w⁻¹ : ℂ) = 1 by rw [hμ, hwi]; simp), one_smul, Matrix.one_mul] at this
      exact this.symm
    have hRT : R * (V.ρ w)ᵀ = R := by
      simp only [R]
      rw [hT, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc M', Units.inv_mul, Matrix.mul_one, hM'w]
    funext j
    have := congrFun (congrFun hRT 0) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply] at this
    simp only [mulVec, dotProduct, r]
    rw [← this]; refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [h, Submodule.mem_bot] at this
  exact this
