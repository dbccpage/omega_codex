import Gln.Functoriality.SmallRank.PadicGroups.MetaplecticCover.SignedPermutations
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.IwasawaDecomposition
import Gln.Functoriality.SmallRank.PadicGroups.MetaplecticCover.SiegelCharacter
import Gln.Functoriality.SmallRank.PadicGroups.MetaplecticCover.Topology
import Gln.Functoriality.SmallRank.PadicGroups.MetaplecticCover.ModulusCharacter
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
namespace G1
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  (M : Mp n v ψ)
open LA
theorem continuous_schwartzBruhat (Φ : SchwartzBruhatSpace n v) : Continuous Φ.1 := Φ.2.1.continuous
theorem integrable_schwartzBruhat_mul_conj (Φ Ψ : SchwartzBruhatSpace n v) : Integrable (fun x => Φ.1 x * starRingEnd ℂ (Ψ.1 x)) (integralVectorHaar n v) :=
  Continuous.integrable_of_hasCompactSupport ((continuous_schwartzBruhat Φ).mul (Complex.continuous_conj.comp (continuous_schwartzBruhat Ψ)))
    Φ.2.2.mul_right
def ipS (Φ Ψ : SchwartzBruhatSpace n v) : ℂ := ∫ x, Φ.1 x * starRingEnd ℂ (Ψ.1 x) ∂integralVectorHaar n v
theorem schwartzBruhatInner_self (Φ : SchwartzBruhatSpace n v) : ipS Φ Φ = ((∫⁻ x, ‖Φ.1 x‖ₑ ^ 2 ∂integralVectorHaar n v).toReal : ℝ) := by
  have : ∀ x, Φ.1 x * starRingEnd ℂ (Φ.1 x) = ((‖Φ.1 x‖ ^ 2 : ℝ) : ℂ) := fun x => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [ipS, funext this, integral_complex_ofReal, integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun x => by positivity) ((continuous_schwartzBruhat Φ).norm.fun_pow 2).aestronglyMeasurable]
  congr 3; ext x; rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]
theorem schwartzBruhatInner_add_smul_self (Φ Ψ : SchwartzBruhatSpace n v) (c : ℂ) : ipS (Φ + c • Ψ) (Φ + c • Ψ) =
    ipS Φ Φ + starRingEnd ℂ c * ipS Φ Ψ + c * ipS Ψ Φ + c * starRingEnd ℂ c * ipS Ψ Ψ := by
  simp only [ipS, ← integral_const_mul]
  rw [← integral_add, ← integral_add, ← integral_add]
  · congr 1; ext x; simp; ring
  · exact ((integrable_schwartzBruhat_mul_conj _ _).add ((integrable_schwartzBruhat_mul_conj _ _).const_mul _)).add ((integrable_schwartzBruhat_mul_conj _ _).const_mul _)
  · exact (integrable_schwartzBruhat_mul_conj _ _).const_mul _
  · exact (integrable_schwartzBruhat_mul_conj _ _).add ((integrable_schwartzBruhat_mul_conj _ _).const_mul _)
  · exact (integrable_schwartzBruhat_mul_conj _ _).const_mul _
  · exact integrable_schwartzBruhat_mul_conj _ _
  · exact (integrable_schwartzBruhat_mul_conj _ _).const_mul _
theorem schwartzBruhatInner_weilRepresentation (g : M.G) (Φ Ψ : SchwartzBruhatSpace n v) : ipS (M.ω g Φ) (M.ω g Ψ) = ipS Φ Ψ := by
  have s : ∀ Φ, ipS (M.ω g Φ) (M.ω g Φ) = ipS Φ Φ := fun Φ => by rw [schwartzBruhatInner_self, schwartzBruhatInner_self, M.ω_unit]
  have h1 := s (Φ + (1 : ℂ) • Ψ)
  have h2 := s (Φ + Complex.I • Ψ)
  rw [map_add, map_smul, schwartzBruhatInner_add_smul_self, schwartzBruhatInner_add_smul_self, s, s] at h1 h2
  simp only [map_one, Complex.conj_I] at h1 h2
  linear_combination (1 / 2 : ℂ) * h1 + (Complex.I / 2) * h2 +
    (1 / 2 : ℂ) * (ipS (M.ω g Φ) (M.ω g Ψ) - ipS (M.ω g Ψ) (M.ω g Φ) - ipS Φ Ψ + ipS Ψ Φ) * Complex.I_mul_I
def box (v : Pl F) (ρ : Fin n → ℤ) : Set (Fin n → Fv F v) := {x | ∀ i, ‖x i‖ ≤ qv v ^ ρ i}
theorem box_clopen (ρ : Fin n → ℤ) : IsClopen (box v ρ) := by
  have : box v ρ = ⋂ i, (fun x => x i) ⁻¹' {y | ‖y‖ ≤ qv v ^ ρ i} := by ext; simp [box]
  rw [this]
  exact isClopen_iInter_of_finite fun i =>
    (isClopen_ball v _ (zpow_pos (residueCard_pos₃ v) _).ne').preimage (continuous_apply i)
theorem box_zero (ρ : Fin n → ℤ) : 0 ∈ box v ρ := fun i => by simpa using (zpow_pos (residueCard_pos₃ v) _).le
open Classical in
def IsBox (ρ : Fin n → ℤ) (Ψ : (Fin n → Fv F v) → ℂ) : Prop := ∀ x, Ψ x = if x ∈ box v ρ then Ψ 0 else 0
theorem gam_pos {ρ} {Ψ : SchwartzBruhatSpace n v} (h : IsBox ρ Ψ.1) (h0 : Ψ ≠ 0) {y c} (hy : IsGam M y c) :
    ∃ r : ℝ, 0 < r ∧ ipS (M.ω y Ψ) Ψ = c⁻¹ * r := by
  classical
  obtain ⟨a, ha, -⟩ := (isGam_iff M).1 hy
  have t0 : Ψ.1 0 ≠ 0 := fun z => h0 (by ext x; rw [h x, z]; simp)
  let f : (Fin n → Fv F v) → ℝ := fun x => ‖Ψ.1 (x ᵥ* a.val)‖ * ‖Ψ.1 x‖
  have hf : ∀ x, Ψ.1 (x ᵥ* a.val) * starRingEnd ℂ (Ψ.1 x) = (f x : ℝ) := fun x => by
    simp only [f]; rw [h x, h (x ᵥ* a.val)]
    split_ifs <;> simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, pow_two]
  have hc : Continuous f := ((continuous_schwartzBruhat Ψ).comp (vecMulH a).continuous).norm.mul (continuous_schwartzBruhat Ψ).norm
  have hp : 0 < ∫ x, f x ∂integralVectorHaar n v := hc.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.mul_left (f := fun x => ‖Ψ.1 (x ᵥ* a.val)‖) (f' := fun x => ‖Ψ.1 x‖) Ψ.2.2.norm)
    (fun x => by positivity) (x := 0) (by simpa [f] using t0)
  refine ⟨_, mul_pos (Real.rpow_pos_of_pos (norm_det_pos₂ a) (1 / 2)) hp, ?_⟩
  simp only [ipS, gam_ω M hy ha, mul_assoc, hf]
  rw [integral_const_mul, integral_const_mul, integral_complex_ofReal]; push_cast; rfl
def TT (v : Pl F) (ρ : Fin n ⊕ Fin n → ℤ) : Set (Fin n ⊕ Fin n → Fv F v) :=
  {a | (∀ j, ‖a j‖ ≤ qv v ^ ρ j) ∧ ∀ j, a j = 0 ∨ a j.swap = 0}
theorem heis_box {c : ℤ} (hc : ∀ x, ‖x‖ ≤ qv v ^ c → ψ x = 1) {ρ : Fin n ⊕ Fin n → ℤ}
    (hρ : ∀ j, ρ j + ρ j.swap = c) {Ψ} (h : IsBox (ρ ∘ .inl) Ψ) {a} (ha : a ∈ TT v ρ) :
    Ψ = localHeisenbergAction ψ a Ψ := by
  ext x
  have z : (a ∘ Sum.inl) ⬝ᵥ (a ∘ Sum.inr) = 0 :=
    Finset.sum_eq_zero fun i _ => mul_eq_zero.2 (ha.2 (.inl i))
  rw [localHeisenbergAction, z, h x, h (x + _)]
  by_cases hx : x ∈ box v (ρ ∘ .inl)
  · rw [if_pos hx, if_pos (show x + a ∘ Sum.inl ∈ box v (ρ ∘ .inl) from
      fun i => norm_add_le_of_le_local (hx i) (ha.1 _)), hc]; · simp
    rw [zero_div, add_zero]
    refine norm_sum_le_of_le_local _ _ (zpow_pos (residueCard_pos₃ v) _).le fun i _ => ?_
    rw [norm_mul, ← hρ (.inl i), zpow_add₀ (residueCard_ne_zero₄ v)]
    exact mul_le_mul (hx i) (ha.1 _) (norm_nonneg _) (zpow_pos (residueCard_pos₃ v) _).le
  · rw [if_neg hx, if_neg, mul_zero]
    exact fun h' => hx fun i => by simpa using norm_sub_le_of_le_local (h' i) (ha.1 (.inl i))
theorem box_of_heis {c : ℤ} {y₀} (hy : ‖y₀‖ ≤ qv v ^ (c + 1)) (hy' : ψ y₀ ≠ 1) {ρ : Fin n ⊕ Fin n → ℤ}
    (hρ : ∀ j, ρ j + ρ j.swap = c) {Ψ} (h : ∀ a ∈ TT v ρ, Ψ = localHeisenbergAction ψ a Ψ) : IsBox (ρ ∘ .inl) Ψ := by
  intro x
  have q0 : ∀ k : ℤ, ‖(0 : Fv F v)‖ ≤ qv v ^ k := fun k => by simpa using (zpow_pos (residueCard_pos₃ v) _).le
  split_ifs with hx
  · have := congrFun (h (Sum.elim x 0) ⟨by rintro (j | j); exacts [hx j, q0 _],
      by rintro (j | j) <;> simp⟩) 0
    simpa [localHeisenbergAction] using this.symm
  · obtain ⟨i, hi⟩ := not_forall.1 hx
    have hi' : qv v ^ (ρ (.inl i) + 1) ≤ ‖x i‖ := not_lt.1 (mt (norm_lt_zpow_iff _ _).1 hi)
    have x0 : 0 < ‖x i‖ := (zpow_pos (residueCard_pos₃ v) _).trans_le hi'
    have := congrFun (h (Sum.elim 0 (Pi.single i (y₀ / x i))) ⟨?_, by rintro (j | j) <;> simp⟩) x
    · simp only [localHeisenbergAction, Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct_single, Pi.zero_apply, zero_mul,
        zero_div, add_zero, mul_div_cancel₀ _ (norm_pos_iff.1 x0)] at this
      by_contra z
      exact hy' (Circle.coe_eq_one.1 (mul_right_cancel₀ z (this.symm.trans (one_mul _).symm)))
    · rintro (j | j)
      · exact q0 _
      · by_cases e : j = i
        · subst e
          rw [Sum.elim_inr, Pi.single_eq_same, norm_div, div_le_iff₀ x0]
          refine hy.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hi' (zpow_pos (residueCard_pos₃ v) _).le))
          rw [← zpow_add₀ (residueCard_ne_zero₄ v), ← hρ (.inr j)]; simp [add_assoc]
        · simpa [e] using q0 _
theorem isBox_zero_oS : IsBox (Sum.elim (0 : Fin n → ℤ) (fun _ => (0 : ℤ)) ∘ (.inl : Fin n → Fin n ⊕ Fin n))
    (oS n v).1 := fun x => by
  rw [oS_apply_zero, oS, closedBallIndicator_apply]
  congr 1
  simp [box, pi_norm_le_iff_of_nonneg]
theorem gam_perm (hc : Continuous ψ) (hψ : ψ ≠ 1) (H : HeisLoc M) {w y c c'} (hw : IsSignedPermutation v (M.pr w))
    (hy : IsGam M y c) (hy' : IsGam M (w * y * w⁻¹) c') : c' = c := by
  obtain ⟨π, ε, h⟩ := SPerm.sp hw
  obtain ⟨k, k1, y₀, k2, k3⟩ := exists_conductor ψ hc hψ
  let ρ : Fin n ⊕ Fin n → ℤ := Sum.elim 0 fun _ => k
  have hρ : ∀ j, ρ j + ρ j.swap = k := by rintro (j | j) <;> simp [ρ]
  have b1 : IsBox (ρ ∘ .inl) (oS n v).1 := isBox_zero_oS
  have b2 : IsBox ((ρ ∘ π) ∘ .inl) (M.ω w (oS n v)).1 := by
    refine box_of_heis k2 k3 (fun j => by simp [h.swap, hρ]) fun a ha => ?_
    have := H w _ _ (a ᵥ* (M.pr w).val) (heis_box k1 hρ b1 ⟨fun j => ?_, fun j => ?_⟩)
    · rwa [vecMul_vecMul, show (M.pr w).val * (M.pr w)⁻¹.val = 1 from
        congrArg Subtype.val (mul_inv_cancel (M.pr w)), vecMul_one] at this
    · obtain ⟨j, rfl⟩ := π.surjective j
      rw [h.vec, norm_mul, h.norm, mul_one]; exact ha.1 j
    · obtain ⟨j, rfl⟩ := π.surjective j
      rw [← h.swap, h.vec, h.vec]
      exact (ha.2 j).imp (fun z => by simp [z]) fun z => by simp [z]
  obtain ⟨r, hr, e1⟩ := gam_pos M b1 oS_ne_zero hy
  obtain ⟨r', hr', e2⟩ := gam_pos M b2 (fun z => oS_ne_zero (n := n) (v := v) (by
    have := congrArg (M.ω w⁻¹) z
    rwa [← ω_mul, inv_mul_cancel, map_one, map_zero] at this)) hy'
  rw [← ω_mul, inv_mul_cancel_right, ω_mul, schwartzBruhatInner_weilRepresentation, e1] at e2
  have e3 := congrArg norm e2
  simp only [norm_mul, norm_inv, gam_norm M hy, gam_norm M hy', Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hr, abs_of_pos hr', inv_one, one_mul] at e3
  rw [e3] at e2
  exact (inv_injective (mul_right_cancel₀ (by exact_mod_cast hr'.ne') e2)).symm
theorem gam_conj (hc : Continuous ψ) (hψ : ψ ≠ 1) (H : HeisLoc M) (w y c a') (hw : IsSignedPermutation v (M.pr w))
    (hy : IsGam M y c) (ha : M.pr (w * y * w⁻¹) = mS a') : IsGam M (w * y * w⁻¹) c := by
  obtain ⟨c', h⟩ := exists_gam M ha
  rwa [← gam_perm M hc hψ H hw hy h]
theorem stLift (hc : Continuous ψ) (hψ : ψ ≠ 1) (H : HeisLoc M) : StLift M :=
  ⟨M.metaplectic_zz_ne_one, existsUnique_canonicalLift M, fun x y h => can_conj M y h, isCanonicalLift_unipotentLift M,
    fun lam => ⟨fun u hu u' hu' => can_mul M hu hu', can_ev M lam⟩, fun _ _ _ => gam_unique M,
    fun _ _ _ _ => gam_mul M, fun _ _ => gam_can M, gam_ev M, gam_conj M hc hψ H, can_s M⟩
end G1
end SymplecticTransfer
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
namespace G1
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  (M : Mp n v ψ)
open LA
section grp
def WW (du : Bool) : M.G := if du then w0 M else 1
def πW (n : ℕ) (du : Bool) : Equiv.Perm (Fin n ⊕ Fin n) :=
  if du then (Equiv.sumComm _ _).trans (Equiv.sumCongr Fin.revPerm Fin.revPerm) else 1
theorem exists_signedPerm_dualWeylElement (du : Bool) : ∃ ε, IsSignedPermutationOf (M.pr (WW M du)) (πW n du) ε := by
  cases du
  · exact ⟨1, fun _ => Or.inl rfl, fun a b => by simp [WW, πW, one_apply, eq_comm]⟩
  · refine ⟨Sum.elim 1 (-1), by rintro (a | a) <;> simp, ?_⟩
    have : (M.pr (WW M true)).val = fromBlocks 0 (Jn n _).val (-(Jn n _).val) 0 := by
      simp [WW, metaplectic_pr_w0_eq, siegelLevi_val, wSp_val, fromBlocks_multiply, Jn_inv_eq_self, Jn_transpose_eq_self]
    rw [this]
    rintro (a | a) (b | b) <;> simp [πW, Jn_val]
    split_ifs <;> simp
theorem W_K (du : Bool) : M.pr (WW M du) ∈ Kv n v := by
  cases du
  · simp [WW]
  · simpa [WW, metaplectic_pr_w0_eq] using mul_mem (siegelLevi_mem_Kv_iff.2 Jn_mem_integralGL) weylElement_mem_integralSp
theorem W_conj (du : Bool) (a) : M.pr (WW M du) * mS a * (M.pr (WW M du))⁻¹ = mS (tw du a) := by
  cases du
  · simp [WW, tw]
  · simp only [WW, tw, metaplectic_pr_w0_eq, if_true]; rw [w0_conj, mul_inv_cancel_right]
theorem tw_tw (du : Bool) (a : GL (Fin n) (Fv F v)) : tw du (tw du a) = a := by cases du <;> simp [tw]
theorem tw_one (du : Bool) : tw du (1 : GL (Fin n) (Fv F v)) = 1 := by cases du <;> simp [tw]
theorem IsSignedPermutationOf.of_conj_rad {w : Sp n (Fv F v)} {π ε} (h : IsSignedPermutationOf w π ε) {wt} {g : Sp n (Fv F v)}
    (hg : w * g * w⁻¹ ∈ unipotentRadicalSp (wt ∘ π) _) : g ∈ unipotentRadicalSp wt _ := mem_unipotentRadicalSp.2 fun a b hab => by
  obtain ⟨a, rfl⟩ := π.surjective a
  obtain ⟨b, rfl⟩ := π.surjective b
  have := mem_unipotentRadicalSp.1 hg a b hab
  rw [h.conj] at this
  by_cases e : a = b
  · subst e; simpa [h.sq] using this
  · simpa [one_apply_ne e, one_apply_ne (π.injective.ne e), h.ne] using this
variable (𝔣 : Fam n v)
theorem wt_W (du : Bool) (i j) :
    (wtL (𝔣.up (𝔣.l0 du)) ∘ πW n du) (.inr i) < (wtL (𝔣.up (𝔣.l0 du)) ∘ πW n du) (.inl j) := by
  have := (𝔣.β.blk i).2
  have := (𝔣.β.blk j).2
  cases du <;> simp [wtL, πW, Fam.up, Fam.l0] <;> omega
theorem up_le (du : Bool) (i j) : 𝔣.up (𝔣.l0 du) i ≤ 𝔣.up (𝔣.l0 du) j ↔ -(𝔣.β.blk i : ℤ) ≤ -(𝔣.β.blk j : ℤ) := by
  cases du <;> simp only [Fam.up, Fam.l0] <;> simp [-neg_le_neg_iff, -neg_add_rev] <;> omega
theorem dualWeylElement_conj_unipotent_mem_radical (du : Bool) (b) : (M.pr (WW M du))⁻¹ * nS b * M.pr (WW M du) ∈ localUnipotentRadicalSp v (𝔣.up (𝔣.l0 du)) := by
  obtain ⟨ε, h⟩ := exists_signedPerm_dualWeylElement M du
  refine h.of_conj_rad ?_
  simp only [← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right]
  refine mem_unipotentRadicalSp.2 ?_
  rintro (i | i) (j | j) hij
  · simp [siegelUnipotent_val, one_apply]
  · exact absurd (wt_W 𝔣 du j i) (not_lt.2 hij)
  · simp [siegelUnipotent_val]
  · simp [siegelUnipotent_val, one_apply]
theorem siegelLevi_mem_unipotentRadical_iff_blocks_one (du : Bool) {a : GL (Fin n) (Fv F v)} :
    mS a ∈ localUnipotentRadicalSp v (𝔣.up (𝔣.l0 du)) ↔ 𝔣.β.HasLeviComponent (fun _ => 1) a := by
  rw [Blocks.hasLeviComponent_one_iff]
  refine ⟨fun h => mem_unipotentRadicalGL.2 fun i j hij => ?_, fun h => mem_unipotentRadicalSp.2 ?_⟩
  · simpa [siegelLevi_val, one_apply] using mem_unipotentRadicalSp.1 h (.inl i) (.inl j) ((up_le 𝔣 du i j).2 hij)
  · rintro (i | i) (j | j) hij
    · simpa [siegelLevi_val, one_apply] using mem_unipotentRadicalGL.1 h i j ((up_le 𝔣 du i j).1 hij)
    · simp [siegelLevi_val]
    · simp [siegelLevi_val]
    · have := mem_unipotentRadicalGL.1 (inv_mem h) j i ((up_le 𝔣 du j i).1 (by simpa [wtL] using hij))
      rw [siegelLevi_val, fromBlocks_apply₂₂, transpose_apply, this]; simp [one_apply, eq_comm]
theorem u_dec (du : Bool) {u} (hu : u ∈ localUnipotentRadicalSp v (𝔣.up (𝔣.l0 du))) : ∃ a b, 𝔣.β.HasLeviComponent (fun _ => 1) a ∧
    M.pr (WW M du) * u * (M.pr (WW M du))⁻¹ = mS (tw du a) * nS b := by
  obtain ⟨ε, h⟩ := exists_signedPerm_dualWeylElement M du
  obtain ⟨a, b, e⟩ := exists_eq_siegelLevi_mul_siegelUnipotent (mem_siegelParabolic_of_mem_unipotentRadical (fun i j => (wt_W 𝔣 du i j).le) (h.conj_rad hu))
  refine ⟨tw du a, b, (siegelLevi_mem_unipotentRadical_iff_blocks_one 𝔣 du).1 ?_, by rw [tw_tw, e]⟩
  have e2 := W_conj M du (tw du a)
  rw [tw_tw] at e2
  have : mS (tw du a) = u * ((M.pr (WW M du))⁻¹ * nS b * M.pr (WW M du))⁻¹ := by
    rw [← e2] at e
    rw [eq_mul_inv_iff_mul_eq]
    refine mul_left_cancel (a := M.pr (WW M du)) (mul_right_cancel (b := (M.pr (WW M du))⁻¹) ?_)
    rw [e]; group
  rw [this]; exact mul_mem hu (inv_mem (dualWeylElement_conj_unipotent_mem_radical M 𝔣 du b))
end grp
variable {𝔣 : Fam n v} {du : Bool} {z : 𝔣.Z}
theorem inductionInStages_apply (f : M.G → 𝔣.Fn) (x) : toG M 𝔣 du f x = f (WW M du * x) 1 := by cases du <;> simp [toG, WW]
def nr (a : GL (Fin n) (Fv F v)) : ℂ := ((‖a.val.det‖ : ℝ) : ℂ) ^ (((n : ℂ) + 1) / 2)
theorem nr_ne (a : GL (Fin n) (Fv F v)) : nr a ≠ 0 := hp_ne a _
theorem nr_mul (a a' : GL (Fin n) (Fv F v)) : nr (a * a') = nr a * nr a' := cpow_det_mul _ a a'
theorem nr_K {a : GL (Fin n) (Fv F v)} (h : ‖a.val.det‖ = 1) : nr a = 1 := by simp [nr, h]
theorem gam_ne {y c} (h : IsGam M y c) : c ≠ 0 := fun z => by simpa [z] using gam_norm M h
theorem gam_cases {y c a} (h : IsGam M y c) (ha : M.pr y = mS a) :
    (y = M.mt a ∧ c = M.γψ a.val.det) ∨ (y = M.zz * M.mt a ∧ c = -M.γψ a.val.det) := by
  obtain ⟨a', h⟩ := h
  have : a' = a := siegelLevi_injective (by rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simpa [M.proj_auxMap_eq, M.metaplectic_pr_zz_eq_one] using ha)
  rwa [this] at h
theorem vectorSection_leviLift_mul {f} (hf : IsInducedSection M 𝔣 du z f) {y c a} (h : IsGam M y c) (ha : M.pr y = mS a) (x) :
    f (y * x) = (c * nr a) • rt (tw du a) (f x) := by
  have := hf.2.2.1 a 0 x
  rw [unipotentLift_zero, mul_one] at this
  rcases gam_cases M h ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact this
  · rw [mul_assoc, hf.2.1, this, neg_mul, neg_smul]; rfl
theorem vectorSection_canonicalLift_mul {f} (hf : IsInducedSection M 𝔣 du z f) {y a b} (h : Can M y) (ha : M.pr y = mS a * nS b) (x) :
    f (y * x) = rt (tw du a) (f x) := by
  have d := det_of_nil (ha ▸ can_nil M h)
  have he := e_can M h (ha ▸ siegelLevi_mul_unipotent_mem_siegelParabolic a b)
  have := hf.2.2.1 a b x
  rcases lift_P M ha with rfl | rfl
  · rw [siegelCharacter_leviLift_mul_unipotentLift] at he; simp only [d] at he this; simp at he; simpa [he] using this
  · rw [siegelCharacter_central_mul, siegelCharacter_leviLift_mul_unipotentLift] at he; simp only [d] at he this; simp [neg_eq_iff_eq_neg] at he
    rw [mul_assoc, hf.2.1, this]; simp [he]
variable (hc : Continuous ψ) (hψ : ψ ≠ 1) (H : HeisLoc M)
include hc hψ H
theorem gam_W (du : Bool) {y c a} (h : IsGam M y c) (ha : M.pr y = mS a) :
    IsGam M (WW M du * y * (WW M du)⁻¹) c ∧ M.pr (WW M du * y * (WW M du)⁻¹) = mS (tw du a) := by
  have e : M.pr (WW M du * y * (WW M du)⁻¹) = mS (tw du a) := by
    rw [map_mul, map_mul, map_inv, ha, W_conj]
  exact ⟨gam_conj M hc hψ H _ _ _ _ (exists_signedPerm_dualWeylElement M du).choose_spec.isSignedPermutation₂ h e, e⟩
theorem gluedSection_toG {f} (hf : IsInducedSection M 𝔣 du z f) : IsGenuineInducedSection M 𝔣 (𝔣.l0 du) z (toG M 𝔣 du f) := by
  refine ⟨fun x => ?_, fun b p x hp _ => ?_, fun u hu x => ?_, ?_⟩
  · rw [inductionInStages_apply, inductionInStages_apply, ← mul_assoc, ← M.central, mul_assoc, hf.2.1]; rfl
  · obtain ⟨h1, h2⟩ := gam_W M hc hψ H du (isGam_leviLift_weilIndex_det M p) (M.proj_auxMap_eq p)
    have := (Fam.mem_Pi.1 (hf.1 (WW M du * x))).2 b p 1 hp
    rw [inductionInStages_apply, inductionInStages_apply, show WW M du * (M.mt p * x) = WW M du * M.mt p * (WW M du)⁻¹ * (WW M du * x) by group,
      vectorSection_leviLift_mul M hf h1 h2, tw_tw, Pi.smul_apply, rightTranslate_apply₂, one_mul, ← mul_one p, this, smul_smul, mul_one,
      prod_norm_det_cpow_add_leviRho_eq 𝔣 hp, mul_assoc, nr]
  · obtain ⟨a, b, h1, h2⟩ := u_dec M 𝔣 du hu
    obtain ⟨c1, c2⟩ := can_spec M (u_nil hu)
    have := (Fam.mem_Pi.1 (hf.1 (WW M du * x))).2 _ a 1 h1
    rw [inductionInStages_apply, inductionInStages_apply, show WW M du * (can M u * x) = WW M du * can M u * (WW M du)⁻¹ * (WW M du * x) by group,
      vectorSection_canonicalLift_mul M hf (can_conj M _ c2) (by rw [map_mul, map_mul, map_inv, c1, h2]), tw_tw, rightTranslate_apply₂, one_mul,
      ← mul_one a, this]
    simp [PiTensorProduct.map_one]
  · refine open_of_nhds M _ ((ev_f M hf.2.2.2).mono fun k hk x => ?_)
    rw [inductionInStages_apply, inductionInStages_apply, ← mul_assoc, hk]
end G1
end SymplecticTransfer
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
namespace G1
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  (M : Mp n v ψ)
open LA
variable {𝔣 : Fam n v} {du : Bool} {z : 𝔣.Z}
theorem gluedSection_gam {l g} (hg : IsGenuineInducedSection M 𝔣 l z g) {y c b} (h : IsGam M y c) (ha : M.pr y = mS (𝔣.β.levi b)) (x) :
    g (y * x) = (c * ∏ i, (‖(b i).val.det‖ : ℂ) ^ (z i + 𝔣.rhoL l i)) •
      PiTensorProduct.map (fun i => (𝔣.δ i).π (b i)) (g x) := by
  have := hg.2.1 b _ x (Blocks.hasLeviComponent_levi b) fun i j e => by
    rw [Blocks.levi_val]; simp [Blocks.leviMatrix, e.symm]
  rcases gam_cases M h ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact this
  · rw [mul_assoc, hg.1, this, neg_mul, neg_smul]
theorem gluedSection_can {l g} (hg : IsGenuineInducedSection M 𝔣 l z g) {y} (h : Can M y) (hy : M.pr y ∈ localUnipotentRadicalSp v (𝔣.up l)) (x) :
    g (y * x) = g x := by rw [← can_eq M h]; exact hg.2.2.1 _ hy x
def fB (du : Bool) (g : M.G → 𝔣.Y) (x : M.G) (a : GL (Fin n) (Fv F v)) : 𝔣.Y :=
  (M.γψ (tw du a).val.det * nr (tw du a))⁻¹ • g ((WW M du)⁻¹ * M.mt (tw du a) * x)
theorem inductionInStages_inv_apply {g : M.G → 𝔣.Y} (hg : ∀ x, g (M.zz * x) = -g x) {y c a} (h : IsGam M y c)
    (ha : M.pr y = mS (tw du a)) (x) :
    fB M du g x a = (c * nr (tw du a))⁻¹ • g ((WW M du)⁻¹ * y * x) := by
  rcases gam_cases M h ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · rw [← mul_assoc, ← M.central, mul_assoc M.zz, mul_assoc M.zz, hg, neg_mul, inv_neg, neg_smul, smul_neg,
      neg_neg, fB]
theorem gam_one : IsGam M 1 1 := (isGam_iff M).2 ⟨1, by simp, by simp [e_one]⟩
theorem inductionInStages_right_inv {g : M.G → 𝔣.Y} (hg : ∀ x, g (M.zz * x) = -g x) : toG M 𝔣 du (fB M du g) = g := by
  ext1 x
  rw [inductionInStages_apply, inductionInStages_inv_apply M hg (gam_one M) (by rw [tw_one]; simp), tw_one]; simp [nr]
theorem fB_toG_eq_self_of_vSec {f} (hf : IsInducedSection M 𝔣 du z f) : fB M du (toG M 𝔣 du f) = f := by
  ext1 x; ext1 a
  rw [fB, inductionInStages_apply, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul,
    vectorSection_leviLift_mul M hf (isGam_leviLift_weilIndex_det M _) (M.proj_auxMap_eq _), tw_tw, Pi.smul_apply, smul_smul,
    inv_mul_cancel₀ (mul_ne_zero (γ_ne M _) (nr_ne _))]
  simp
theorem tw_cont (du : Bool) : Continuous (tw du : GL (Fin n) (Fv F v) → _) := by
  cases du
  · exact continuous_id
  · exact continuous_starGL
theorem fSmooth_fB_of_gSec {l g} (hg : IsGenuineInducedSection M 𝔣 l z g) (x) : FSmooth (fB M du g x) := by
  have h1 := ((gam_ev M).and (eventually_mem_maximalCompact M)).and (ev_conj M x⁻¹ (ev_f M hg.2.2.2))
  have h2 := M.K'_open.isOpenMap_subtype_val.image_mem_nhds h1
  have h3 : Tendsto (fun j => mS (tw du j)) (𝓝 1) (𝓝 (1 : Sp n (Fv F v))) := by
    simpa [tw_one, Function.comp_def] using (continuous_siegelLevi₂.comp (tw_cont (v := v) (n := n) du)).tendsto 1
  refine smooth_of_eventually_rightTranslate_eq ((h3.eventually h2).mono ?_)
  rintro j ⟨k, ⟨⟨k1, k2⟩, k', k3, k4⟩, e⟩
  ext1 a
  have e' : k.1 = mS (tw du j) := e
  rw [rightTranslate_apply₂, inductionInStages_inv_apply M hg.1 (gam_mul M (isGam_leviLift_weilIndex_det M (tw du a)) (k1 _ e'))
    (by rw [map_mul, M.proj_auxMap_eq, M.projSection, e', tw_mul, siegelLevi_mul]), tw_mul, nr_mul,
    nr_K (a := tw du j) (norm_det_integralGLSubgroup (siegelLevi_mem_Kv_iff.1 (e' ▸ k2))), mul_one, mul_one, fB, ← k3 (_ * M.mt _ * x)]
  congr 2
  rw [mul_assoc _ x, show x * M.s k' = M.s k * x by
    rw [eq_mul_inv_of_mul_eq k4.symm]; group]
  group
variable (hc : Continuous ψ) (hψ : ψ ≠ 1) (H : HeisLoc M)
include hc hψ H
theorem fB_mem_Pi_of_gSec {g} (hg : IsGenuineInducedSection M 𝔣 (𝔣.l0 du) z g) (x) : fB M du g x ∈ 𝔣.InducedFamilySpace z := by
  refine Fam.mem_Pi.2 ⟨fSmooth_fB_of_gSec M hg x, fun l p a hp => ?_⟩
  have hu := (siegelLevi_mem_unipotentRadical_iff_blocks_one 𝔣 du).2 (Blocks.hasLeviComponent_one_iff.2 (Blocks.hasLeviComponent_iff_mul_inv_mem.1 hp))
  obtain ⟨c1, c2⟩ := can_spec M (u_nil hu)
  obtain ⟨u1, u2⟩ := gam_W M hc hψ H du (gam_can M c2 c1) c1
  obtain ⟨l1, l2⟩ := gam_W M hc hψ H du (isGam_leviLift_weilIndex_det M (𝔣.β.levi l)) (M.proj_auxMap_eq _)
  have hd : nr (tw du p) = nr (tw du (𝔣.β.levi l)) := by
    rw [nr, nr, norm_det_twist_cpow hp, norm_det_twist_cpow (Blocks.hasLeviComponent_levi l)]
  rw [inductionInStages_inv_apply M hg.1 (gam_mul M (gam_mul M u1 l1) (isGam_leviLift_weilIndex_det M (tw du a)))
    (by rw [map_mul, map_mul, u2, l2, M.proj_auxMap_eq, ← siegelLevi_mul, ← siegelLevi_mul, ← tw_mul, ← tw_mul]; simp), fB,
    show ∀ A B C : M.G, (WW M du)⁻¹ * (WW M du * A * (WW M du)⁻¹ * (WW M du * B * (WW M du)⁻¹) * C) * x =
      A * (B * ((WW M du)⁻¹ * C * x)) by intros; group,
    gluedSection_can M hg c2 (c1.symm ▸ hu), gluedSection_gam M hg (isGam_leviLift_weilIndex_det M _) (M.proj_auxMap_eq _), map_smul, smul_smul, smul_smul,
    prod_norm_det_cpow_add_leviRho_eq 𝔣 hp, tw_mul, nr_mul]
  congr 1
  have := γ_ne M (𝔣.β.levi l)
  have := γ_ne M (tw du a)
  have := nr_ne (tw du a)
  have := nr_ne (tw du p)
  rw [← nr]; field_simp
theorem vSec_fB_of_gSec {g} (hg : IsGenuineInducedSection M 𝔣 (𝔣.l0 du) z g) : IsInducedSection M 𝔣 du z (fB M du g) := by
  refine ⟨fB_mem_Pi_of_gSec M hc hψ H hg, fun x => ?_, fun a b x => ?_, ?_⟩
  · ext1 a; rw [fB, ← mul_assoc, ← M.central, mul_assoc, hg.1]; simp [fB]
  · ext1 a'
    have h1 := gam_mul M (isGam_leviLift_weilIndex_det M (tw du a')) (isGam_leviLift_weilIndex_det M a)
    have h2 : M.pr (M.mt (tw du a') * M.mt a) = mS (tw du a' * a) := by
      rw [map_mul, M.proj_auxMap_eq, M.proj_auxMap_eq, siegelLevi_mul]
    have h3 := can_conj M (WW M du)⁻¹ (can_conj M (M.mt (tw du a') * M.mt a) (isCanonicalLift_unipotentLift M b))
    rw [Pi.smul_apply, rightTranslate_apply₂, inductionInStages_inv_apply M (a := a' * tw du a) hg.1 h1 (by rw [h2, tw_mul, tw_tw]), fB, smul_smul,
      tw_mul, tw_tw, ← gluedSection_can M hg h3 (x := (WW M du)⁻¹ * (M.mt (tw du a') * M.mt a) * x) (by
        rw [map_mul, map_mul, inv_inv, map_inv, map_mul, map_mul, map_inv, h2, M.proj_unipotentLift, siegelLevi_conj_siegelUnipotent]
        exact dualWeylElement_conj_unipotent_mem_radical M 𝔣 du _), nr_mul]
    congr 1
    · have := γ_ne M a
      have := γ_ne M (tw du a')
      have := nr_ne (tw du a')
      have := nr_ne a
      rw [← nr]; field_simp
    · congr 1; group
  · refine open_of_nhds M _ ((ev_f M hg.2.2.2).mono fun k hk x => ?_)
    ext1 a; rw [fB, fB, ← mul_assoc, hk]
theorem stStage (𝔣 : Fam n v) : StStage M 𝔣 := by
  refine ⟨cof_sep 𝔣, fun du => ⟨fun z => ⟨fun f => gluedSection_toG M hc hψ H, fun g hg =>
    ⟨_, ⟨vSec_fB_of_gSec M hc hψ H hg, inductionInStages_right_inv M hg.1⟩, fun f hf => by rw [← hf.2, fB_toG_eq_self_of_vSec M hf.1]⟩⟩,
    fun f hf => ⟨fun h => ⟨fun z => gluedSection_toG M hc hψ H (hf z), fun z z' x hx => ?_⟩,
      fun h => ⟨hf, fun x hx => ⟨fun z => (hf z).1 x, fun z z' k hk => ?_⟩⟩⟩⟩⟩
  · beta_reduce; rw [inductionInStages_apply, inductionInStages_apply]
    exact (h.2 _ (by rw [map_mul]; exact mul_mem (W_K M du) hx)).2 z z' 1 (one_mem _)
  · show f z x k = f z' x k
    rw [← fB_toG_eq_self_of_vSec M (hf z), ← fB_toG_eq_self_of_vSec M (hf z'), fB, fB]
    congr 1
    refine h.2 z z' _ ?_
    rw [map_mul, map_mul, map_inv, M.proj_auxMap_eq]
    exact mul_mem (mul_mem (inv_mem (W_K M du)) (siegelLevi_mem_Kv_iff.2 (tw_K du hk))) hx
end G1
end SymplecticTransfer
end
end
section
namespace SymplecticTransfer
theorem t5Base : SymplecticTransfer.T5Base := fun _ _ _ n v _ M _ hc hψ _ H =>
  ⟨G1.stTop M, G1.stLift M hc hψ H, G1.stMod n v, G1.stStage M hc hψ H⟩
end SymplecticTransfer
end
