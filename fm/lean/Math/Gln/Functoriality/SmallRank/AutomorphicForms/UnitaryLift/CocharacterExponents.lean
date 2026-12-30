import Gln.Functoriality.SmallRank.PadicGroups.Exponents.GeneralLinear
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.CocharacterExponentBound
open AdelicSymplecticBasics SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G4 SymplecticTransfer.G2
open Polynomial
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {𝔣 : Fam n v}
theorem card_sign (lam : Fin n → ℤ) (x : Fin n) :
    (((Finset.univ.filter fun a => lam a < lam x).card : ℤ) - (Finset.univ.filter fun a => lam x < lam a).card)
      = ∑ y, (lam x - lam y).sign := by
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rcases lt_trichotomy (lam y) (lam x) with d | d | d
  · simp [d, lt_asymm d, Int.sign_eq_one_of_pos (sub_pos.2 d)]
  · simp [d]
  · simp [d, lt_asymm d, Int.sign_eq_neg_one_of_neg (sub_neg.2 d)]
theorem two_mul_anti (μ : Fin n → ℤ) (g : Fin n → Fin n → ℤ) (h : ∀ x y, g y x = -g x y) :
    2 * ∑ x, μ x * ∑ y, g x y = ∑ x, ∑ y, (μ x - μ y) * g x y := by
  have e : ∑ x, ∑ y, μ y * g x y = -∑ x, μ x * ∑ y, g x y := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun y _ => by rw [h]; ring
  have f : ∑ x, ∑ y, μ x * g x y = ∑ x, μ x * ∑ y, g x y := by simp only [Finset.mul_sum]
  simp only [sub_mul, Finset.sum_sub_distrib, e, f]
  ring
theorem sign_sum {μ : Fin n → ℤ} (h : Antitone μ) :
    ∑ x, μ x * ∑ y, (μ x - μ y).sign = ∑ x, μ x * ∑ y, (rg n x - rg n y).sign := by
  have e1 := two_mul_anti μ (fun x y => (μ x - μ y).sign) fun x y => by
    rw [← Int.sign_neg, neg_sub]
  have e2 := two_mul_anti μ (fun x y => (rg n x - rg n y).sign) fun x y => by
    rw [← Int.sign_neg, neg_sub]
  have e3 : ∑ x, ∑ y, (μ x - μ y) * (μ x - μ y).sign = ∑ x, ∑ y, (μ x - μ y) * (rg n x - rg n y).sign := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rcases lt_trichotomy x y with d | d | d
    · have a := h d.le
      have b : rg n y < rg n x := by simp only [rg]; have : (x : ℕ) < y := d; omega
      rw [Int.sign_eq_one_of_pos (sub_pos.2 b)]
      rcases a.eq_or_lt with c | c
      · simp [c]
      · rw [Int.sign_eq_one_of_pos (sub_pos.2 c)]
    · simp [d]
    · have a := h d.le
      have b : rg n x < rg n y := by simp only [rg]; have : (y : ℕ) < x := d; omega
      rw [Int.sign_eq_neg_one_of_neg (sub_neg.2 b)]
      rcases a.eq_or_lt with c | c
      · simp [c]
      · rw [Int.sign_eq_neg_one_of_neg (sub_neg.2 c)]
  omega
theorem SM_eq_sum_of_antitone {μ : Fin n → ℤ} (h : Antitone μ) :
    ModulusRootSum μ 0 (fun _ => 1) μ = ∑ x : Fin n, 2 * ((n : ℤ) - 1 - 2 * x) * μ x := by
  have e : ∀ x : Fin n, (n : ℤ) - 1 - 2 * x = ∑ y, (rg n x - rg n y).sign := fun x => by
    rw [← card_sign, card_filter_regularWeight_lt, card_filter_rg_lt_eq]; ring
  have A : ∑ x, μ x * 2 * (((Finset.univ.filter fun a => μ a < μ x).card : ℤ) - (Finset.univ.filter fun a => μ x < μ a).card)
      = 2 * ∑ x, μ x * ∑ y, (μ x - μ y).sign := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by rw [card_sign]; ring
  have B : ∑ x : Fin n, 2 * ((n : ℤ) - 1 - 2 * x) * μ x = 2 * ∑ x, μ x * ∑ y, (rg n x - rg n y).sign := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by rw [e]; ring
  rw [SM_zero_one_eq_sum_card_sub, A, B, sign_sum h]
theorem δnh_anti {μ : Fin n → ℤ} (h : Antitone μ) :
    δnh v μ = qv v ^ (-(ModulusRootSum μ 0 (fun _ => 1) μ : ℝ) / 4) := by
  rw [δnh, prod_residueCard_rpow, SM_eq_sum_of_antitone h]
  congr 1; push_cast
  rw [← Finset.sum_neg_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem expMu (h5 : PrimitiveLocalInputs v n) (hm : StMod n v) (μ : Fin n → ℤ) (z : 𝔣.Z) (c : ℂ)
    (hc : JacEig (𝔣.InducedFamilySpace z) (unipotentRadicalGL μ _) (tμ n v μ) c) : ∃ μ' : Fin n → ℤ, ∑ a, |μ' a| = ∑ a, |μ a| ∧
      ‖c‖ ≤ qv v ^ (-(ModulusRootSum μ 0 (fun _ => 1) μ : ℝ) / 4) * qv v ^ (-∑ a, (μ' a : ℝ) * (z (𝔣.β.blk a)).re) := by
  have eU : unipotentRadicalGL μ (Fv F v) = (localUnipotentRadicalSp v μ).comap siegelLeviHom₂ := by ext u; exact siegelLevi_mem_unipotentRadical_iff_radGL.symm
  have h2 : ∀ a b, lm 𝔣 a = lm 𝔣 b ↔ 𝔣.β.blk a = 𝔣.β.blk b := fun a b => by simp [lm_eq, Fin.ext_iff]
  obtain ⟨p, hp, hp'⟩ := core h5.1 h5.2.1 hm isClosedEmbedding_mSH (lam := lm 𝔣) (μ := μ) mem_leviSp_one_iff_exists_mSH
    (by
      rintro (a | a) (b | b) h <;> have := lm_pos 𝔣 a <;> have := lm_pos 𝔣 b <;>
        simp only [wtL, Sum.elim_inl, Sum.elim_inr] at h ⊢ <;> omega)
    (t := tμ n v μ) rfl (InducingRepresentation₂ 𝔣 (z + 𝔣.β.rho)) (smooth_EG _)
    (fun x => ∃ μ' : Fin n → ℤ, ∑ a, |μ' a| = ∑ a, |μ a| ∧
      ‖x‖ ≤ qv v ^ (-(ModulusRootSum μ 0 (fun _ => 1) μ : ℝ) / 4) * qv v ^ (-∑ a, (μ' a : ℝ) * (z (𝔣.β.blk a)).re))
    (fun π μ' t hν hπ ht => by
      have ht : mS t.1 = tt v μ' := ht
      obtain ⟨p, a, b⟩ := aeval_dl_tB_mem_span_radGL_sub 𝔣 h5.2.2.1 hm μ' (lm_pos 𝔣) h2
      obtain ⟨q, a', b'⟩ := scale ((isCh_ch_of_reg (regular_baseChamber 𝔣) (z + 𝔣.β.rho)).ne (tt_par μ')) a b
      refine ⟨q, fun x hx => ⟨μ', abs_sum hπ, ?_⟩, fun y => ?_⟩
      · have q0 := residueCard_pos₃ v
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        refine (mul_le_mul_of_nonneg_left (a' x hx) (by positivity)).trans_eq ?_
        rw [blockCharacter_torusElement, Complex.norm_cpow_eq_rpow_re_of_pos q0, ← Real.rpow_add q0, ← Real.rpow_add q0,
          ← Real.rpow_add q0]
        congr 1
        have k : (ModulusRootSum (lm 𝔣) 0 (fun _ => 1) μ' : ℝ) / 4 +
            (-∑ x, (μ' x : ℂ) * (z + 𝔣.β.rho) (𝔣.β.blk x)).re =
            -∑ a, (μ' a : ℝ) * (z (𝔣.β.blk a)).re := by
          rw [SM_zero_one_eq_sum_card_sub, Complex.neg_re, Complex.re_sum]; push_cast
          rw [Finset.sum_div, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [lm_lt]
          simp [Blocks.rho]
          ring
        linarith
      · rw [EG_eq_ch_smul_dl, ht, bl_tt_eq_tB]
        refine Submodule.span_mono ?_ (b' y)
        rintro _ ⟨u, hu, y', rfl⟩
        have hu' : mS (𝔣.β.levi u) ∈ localUnipotentRadicalSp v μ' := siegelLevi_mem_unipotentRadical_iff_radGL.2 (mem_unipotentRadicalGL.2 fun a b c => by
          by_cases e : 𝔣.β.blk b = 𝔣.β.blk a
          · have := mem_unipotentRadicalGL.1 (hu (𝔣.β.blk a)) ⟨a, rfl⟩ ⟨b, e⟩ c
            rw [(Blocks.hasLeviComponent_levi u).2 _ ⟨a, rfl⟩ ⟨b, e⟩, this]; simp [one_apply]
          · rw [levi_off u a b (Ne.symm e), one_apply_ne fun h : a = b => e (h ▸ rfl)])
        refine ⟨⟨_, siegelLevi_mem_parabolicSp_of_blockParabolic (Blocks.hasLeviComponent_levi u)⟩, y', hu', ?_⟩
        rw [EG_eq_ch_smul_dl, (isCh_ch_of_reg (regular_baseChamber 𝔣) _).u (siegelLevi_mem_parabolicSp_of_blockParabolic (Blocks.hasLeviComponent_levi u)) hu', bl_mS_eq_of_inQ (Blocks.hasLeviComponent_levi u),
          one_smul])
  rw [← coe_Pi_eq_cind_EG, ← eU] at hp'
  refine hp c (jacEig_root (p := p) (𝔣.isRightInvariantSpace_inducedFamilySpace z) (fun u hu => ?_) hp' hc)
  rw [← siegelLevi_mem_unipotentRadical_iff_radGL] at hu ⊢
  rw [siegelLevi_mul, siegelLevi_mul, siegelLevi_inv]; exact u_conj (tt_par _) hu
end UnitaryLift.CocharacterExponentBound
