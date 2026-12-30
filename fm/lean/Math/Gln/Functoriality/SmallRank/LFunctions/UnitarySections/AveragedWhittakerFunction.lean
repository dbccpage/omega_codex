import Gln.Functoriality.SmallRank.LFunctions.UnitarySections.KirillovModel
import Gln.Functoriality.SmallRank.LFunctions.UnitarySections.OpenCellSections
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.FixedUniformiser
import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.Statements02
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Sec
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
theorem cocharacter_eq_zero_of_iwasawa {μ : LocalCocharacter n v} {c c' u : LocalSiegelLevi n v} (hc : c ∈ SemilocalIntegralGL (Fin n) v) (hc' : c' ∈ SemilocalIntegralGL (Fin n) v) (hu : UniT u)
    (e : tA μ * c = u * c') : μ = 0 := funext fun w => by
  have e2 := congrArg (gw w) e
  rw [map_mul, map_mul, placeComponent_tA] at e2
  have := iwasawa_unique (u := 1) (u' := gw w u) (μ := μ w) (μ' := 0) UniT.one (unitriangular_iff_components.1 hu w)
    (mem_semilocalIntegralGL_iff.1 hc w) (mem_semilocalIntegralGL_iff.1 hc' w) (by rw [one_mul, tμ_zero, mul_one]; exact e2)
  rw [this]; rfl
theorem row_dec {m : ℕ} (hm : 0 < m) (b : LocalSiegelLevi n v) (h : ∀ i, ‖(eA n (SemilocalCompletion v) ᵥ* b.val - eA n (SemilocalCompletion v)) i‖ ≤ δm v m) :
    ∃ κ : LocalSiegelLevi n v, (∀ i j, ‖(κ.val - 1) i j‖ ≤ δm v m ∧ ‖((κ⁻¹).val - 1) i j‖ ≤ δm v m) ∧
      eA n _ ᵥ* (b * κ⁻¹).val = eA n _ := by
  classical
  let K : Matrix (Fin n) (Fin n) (SemilocalCompletion v) := Matrix.of fun i j => if (i : ℕ) + 1 = n then (eA n _ ᵥ* b.val) j else (1 : Matrix _ _ (SemilocalCompletion v)) i j
  have hK : ∀ i j, ‖(K - 1) i j‖ ≤ δm v m := fun i j => by
    simp only [K, Matrix.sub_apply, Matrix.of_apply]; split_ifs with hi
    · have : (1 : Matrix (Fin n) (Fin n) (SemilocalCompletion v)) i j = eA n _ j := by
        by_cases hij : i = j
        · subst hij; simp [eA, hi]
        · rw [one_apply_ne hij]; simp only [eA]; rw [if_neg]; intro hj; exact hij (Fin.ext (by omega))
      rw [this, ← Pi.sub_apply]; exact h j
    · simp [(δm_pos m).le]
  obtain ⟨κ, hκ, hκi⟩ := cong_unit hm hK
  refine ⟨κ, fun i j => ⟨by rw [hκ]; exact hK i j, ?_⟩, ?_⟩
  · have e : (κ⁻¹).val - 1 = -((κ⁻¹).val * (κ.val - 1)) := by
      rw [Matrix.mul_sub, Matrix.mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]; abel
    rw [e, Matrix.neg_apply, norm_neg]
    exact (norm_semilocal_matrix_mul_apply_le zero_le_one (δm_pos m).le hκi (fun i j => by rw [hκ]; exact hK i j) i j).trans_eq (one_mul _)
  · have h1 : eA n _ ᵥ* κ.val = eA n _ ᵥ* b.val := by
      rw [hκ]; funext j
      simp only [vecMul, dotProduct, K, eA, Matrix.of_apply]
      rw [Finset.sum_eq_single ⟨n - 1, by have := j.2; omega⟩]
      · simp [show n - 1 + 1 = n by have := j.2; omega]
      · intro i _ hi; rw [if_neg (fun h => hi (Fin.ext (by simp; omega))), zero_mul]
      · simp
    rw [Units.val_mul, ← vecMul_vecMul, ← h1, vecMul_vecMul, Units.mul_inv, vecMul_one]
theorem norm_levi_sub_one_le_of_mem_congruence {m : ℕ} {c : LocalSiegelLevi n v} {d} {j : LocalEvenUnitary n v} (hj : j ∈ UnipotentCongruenceSubgroup n v m) (e : mH c * nH d * 1 = 1 * j) (i k : Fin n) :
    ‖(c.val - 1) i k‖ ≤ δm v m ∧ ‖((c⁻¹).val - 1) i k‖ ≤ δm v m := by
  rw [mul_one, one_mul] at e
  have E : mat j = fromBlocks c.val (c.val * d.1) 0 (c⁻¹).valᴴ := by
    rw [← e, s_mat_mul, mat_siegelLevi_eq_fromBlocks, mat_siegelUnipotent_eq_fromBlocks]; simp [fromBlocks_multiply]
  have h11 := hj.2 (.inl i) (.inl k) trivial
  have h22 := hj.2 (.inr k) (.inr i) trivial
  rw [← fromBlocks_one, E, Matrix.sub_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₁] at h11
  rw [← fromBlocks_one, E, Matrix.sub_apply, fromBlocks_apply₂₂, fromBlocks_apply₂₂, conjTranspose_apply] at h22
  refine ⟨by rwa [Matrix.sub_apply], ?_⟩
  rw [Matrix.sub_apply]
  have : (1 : Matrix (Fin n) (Fin n) (SemilocalCompletion v)) k i = star ((1 : Matrix (Fin n) (Fin n) (SemilocalCompletion v)) i k) := by
    simp [one_apply, eq_comm]; split_ifs <;> simp
  rw [this, ← star_sub, norm_star] at h22
  exact h22

theorem psi_unip_small {ψ : Psi v} (hok : IsUnramifiedAdditiveDatum ψ) : ∃ m : ℕ, 0 < m ∧
    ∀ w : Ov v, ∀ u ∈ PrincipalCongruenceSubgroupGL w.1 (Fin n) m, UniT u → ψ w (supA u.val) = 1 := by
  have : ∀ w : Ov v, ∃ m : ℕ, ∀ x : Fv E w.1, ‖x‖ ≤ (qv w.1)⁻¹ ^ m → ψ w x = 1 := fun w => by
    obtain ⟨η, hη, h⟩ := char_triv' (ψ w) (hok.cont w)
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hη (inv_lt_one_of_one_lt₀ (one_lt_residueCard₇ w.1))
    exact ⟨m, fun x hx => h x (hx.trans hm.le)⟩
  choose m hm using this
  refine ⟨Finset.univ.sup m + 1, Nat.succ_pos _, fun w u hu hU => hm w _ ?_⟩
  have hb : ∀ i j, ‖(u.val - 1) i j‖ ≤ (qv w.1)⁻¹ ^ m w := fun i j =>
    ((mem_principalCongruenceSubgroupGL.1 hu).1 i j).trans (pow_le_pow_of_le_one (inv_nonneg.2 (residueCard_pos₃ _).le)
      (inv_le_one_of_one_le₀ (one_lt_residueCard₇ _).le) ((Finset.le_sup (Finset.mem_univ w)).trans (Nat.le_succ _)))
  unfold supA
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg (inv_nonneg.2 (residueCard_pos₃ _).le) _) fun i _ =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg (inv_nonneg.2 (residueCard_pos₃ _).le) _) fun j _ => ?_
  split_ifs with h
  · have := hb i j
    rwa [Matrix.sub_apply, one_apply_ne h.ne, sub_zero] at this
  · simp; exact pow_nonneg (residueCard_pos₃ w.1).le _
theorem comp_small {V : Set (LocalSiegelLevi n v)} (hV : V ∈ 𝓝 1) :
    ∃ m, ∀ c : LocalSiegelLevi n v, (∀ w, gw w c ∈ PrincipalCongruenceSubgroupGL w.1 (Fin n) m) → c ∈ V := by
  obtain ⟨m, hm⟩ := exists_m_nhds hV
  refine ⟨m, fun c hc => hm c fun i j => ⟨semilocalCompletion_norm_le_iff.2 fun w => ?_, semilocalCompletion_norm_le_iff.2 fun w => ?_⟩⟩
  · rw [← placeComponent_sub_one_apply, δm, ← qv_placeOver_eq_qE w]; exact (mem_principalCongruenceSubgroupGL.1 (hc w)).1 i j
  · rw [← placeComponent_sub_one_apply, δm, ← qv_placeOver_eq_qE w, map_inv]; exact (mem_principalCongruenceSubgroupGL.1 (hc w)).2 i j
end UnitaryLift.Sec
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Sec
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
open Classical in
def WhittakerCutoffCondition (ψ : Psi v) (L : ℝ) (b : LocalSiegelLevi n v) : Prop :=
  ∀ y : Fin n → SemilocalCompletion v, ‖y‖ ≤ L → semilocalAddChar₂ ψ ((eA n _ ᵥ* b.val - eA n _) ⬝ᵥ y) = 1
section
variable {ψ : Psi v} (hI : IwasawaProperties n v) {W₀ W : LocalOddUnitary n v → ℂ} {cW : ℂ} {L : ℝ}
  (hW : ∀ b : LocalSiegelLevi n v, W (mG b) = open Classical in if WhittakerCutoffCondition ψ L b then cW * W₀ (mG b) else 0)
  (hWwh : IsUnitaryWhittakerFunction ψ W) (hW₀wh : IsUnitaryWhittakerFunction ψ W₀)
  {J : ∀ w : Ov v, Subgroup (GL (Fin n) (Fv E w.1))} (hJK : ∀ w, J w ≤ IntegralGLSubgroup w.1 _)
  (hC : ∀ a : LocalSiegelLevi n v, (∀ w, gw w a ∈ J w) → rt (mG a) W₀ = W₀)
  {ξ : FnL n v} (hξwh : WhL ψ ξ) (hK : ∀ p : LocalSiegelLevi n v, eA n _ ᵥ* p.val = eA n _ →
    ((∀ w, gw w p ∈ J w) → ξ p = ξ 1) ∧ (ξ p ≠ 0 → ∃ u, UniT u ∧ ∀ w, gw w (u⁻¹ * p) ∈ J w))
  (hdec : ∀ b : LocalSiegelLevi n v, WhittakerCutoffCondition ψ L b → ∃ κ : LocalSiegelLevi n v, rt κ ξ = ξ ∧ rt (mG κ) W₀ = W₀ ∧ κ ∈ SemilocalIntegralGL (Fin n) v ∧
    eA n _ ᵥ* (b * κ⁻¹).val = eA n _)
  {JH : Subgroup (LocalEvenUnitary n v)} (hJH : JH ≤ EvenUnitaryIntegralPoints n v) (hJW : ∀ j ∈ JH, rt (emb j) W = W)
include hWwh hJW in
theorem whittaker_emb_siegelParabolic_mul (a : LocalSiegelLevi n v) (d : Skew n (SemilocalCompletion v)) {j} (hj : j ∈ JH) : W (emb (mH a * nH d * 1 * j)) = W (mG a) := by
  have e1 : W (emb (mH a * nH d * 1 * j)) = W (emb (mH a * nH d)) := by
    rw [mul_one, map_mul, show W (emb (mH a * nH d) * emb j) = rt (emb j) W (emb (mH a * nH d)) from rfl, hJW j hj]
  rw [e1, evenLevi_mul_evenUnipotent, map_mul, hWwh _ (emb_mem_oddUnitaryBorelRadical_iff.2 (evenUnipotent_mem_NH _)), whittakerArg_emb_siegelUnipotent, semilocalAddChar_zero₂, inv_one, one_mul]

include hI hW hWwh hW₀wh hJK hC hξwh hK hdec hJH hJW in
theorem integrand {e : ℂ} {G : FnL n v} (hG : IsStabilizerInvariant 1 JH G) (hGξ : ∀ a, G a = (abA a : ℂ) ^ e * ξ a)
    (μ : LocalCocharacter n v) {k : LocalEvenUnitary n v} (hk : k ∈ EvenUnitaryIntegralPoints n v)
    (h0 : W (emb (mH (tA μ) * k)) * fcl 1 JH 0 G (mH (tA μ) * k) 1 ≠ 0) :
    μ = 0 ∧ W (emb (mH (tA μ) * k)) * fcl 1 JH 0 G (mH (tA μ) * k) 1 = cW * W₀ 1 * ξ 1 := by
  have hkP : k ∈ SiegelDoubleCoset 1 JH := by
    by_contra hn
    apply h0
    have : mH (tA μ) * k ∉ SiegelDoubleCoset 1 JH := fun h => hn ((mH_mul_nH_mul_mem_PC_iff (tA μ) 0).1 (by rwa [siegelUnipotent_zero, mul_one]))
    rw [fcl_eq_zero_of_notMem_PC this]; simp
  obtain ⟨c', d, j, hj, rfl⟩ := hkP
  have hc' : c' ∈ SemilocalIntegralGL (Fin n) v := levi_mem_integral_of_siegelParabolic_mem (d := d) (by
    have : mH c' * nH d = (mH c' * nH d * 1 * j) * j⁻¹ := by group
    rw [this]; exact mul_mem hk (inv_mem (hJH hj)))
  have ex : mH (tA μ) * (mH c' * nH d * 1 * j) = mH (tA μ * c') * nH d * 1 * j := by rw [map_mul]; group
  rw [ex] at h0 ⊢
  rw [whittaker_emb_siegelParabolic_mul hWwh hJW _ _ hj, fcl_apply_mH_nH_mul_mem hI (one_mem _) hJH hG _ _ hj] at h0 ⊢
  simp only [Pi.smul_apply, rightTranslate_apply₂, one_mul, smul_eq_mul, hGξ] at h0 ⊢
  have hWa : W (mG (tA μ * c')) ≠ 0 := left_ne_zero_of_mul h0
  have hcond : WhittakerCutoffCondition ψ L (tA μ * c') := by
    by_contra hc; rw [hW, if_neg hc] at hWa; exact hWa rfl
  obtain ⟨κ, hκξ, hκW, hκK, hκM⟩ := hdec _ hcond
  have hξa : ξ (tA μ * c') = ξ (tA μ * c' * κ⁻¹) := by
    have := congrFun hκξ (tA μ * c' * κ⁻¹)
    rw [rightTranslate_apply₂, inv_mul_cancel_right] at this; exact this
  have hξ0 : ξ (tA μ * c' * κ⁻¹) ≠ 0 := by
    rw [← hξa]; intro z; apply h0; rw [z]; simp
  obtain ⟨u, hu, huJ⟩ := (hK _ hκM).2 hξ0
  have hcK : u⁻¹ * (tA μ * c' * κ⁻¹) ∈ SemilocalIntegralGL (Fin n) v := mem_semilocalIntegralGL_iff.2 fun w => hJK w (huJ w)
  have hμ : μ = 0 := cocharacter_eq_zero_of_iwasawa hc' (mul_mem hcK hκK) hu (by group)
  refine ⟨hμ, ?_⟩
  subst hμ
  set c := u⁻¹ * (tA 0 * c' * κ⁻¹)
  have hcM : eA n _ ᵥ* c.val = eA n _ := by rw [Units.val_mul, ← vecMul_vecMul, lastBasisVector_vecMul hu.inv, hκM]
  have hξc := (hK c hcM).1 huJ
  have e1 : tA 0 * c' = u * c * κ := by simp only [c]; group
  have haK : abA (tA (0 : LocalCocharacter n v) * c') = 1 := by rw [cocharacterTorusElement_zero, one_mul]; exact absDet_eq_one_of_mem_integralGL hc'
  rw [hW, if_pos hcond, haK, e1]
  have eW : W₀ (mG (u * c * κ)) = (semilocalAddChar₂ ψ (supA u.val))⁻¹ * W₀ 1 := by
    rw [oddLevi_mul, oddLevi_mul, mul_assoc, hW₀wh _ (oddLevi_mem_NG_iff.2 hu), whittakerArg_oddLevi]
    congr 1
    rw [show W₀ (mG c * mG κ) = rt (mG c) (rt (mG κ) W₀) 1 by simp [rightTranslate_apply₂], hκW, hC c huJ]
  have eξ : ξ (u * c * κ) = semilocalAddChar₂ ψ (supA u.val) * ξ 1 := by
    rw [show ξ (u * c * κ) = rt κ ξ (u * c) from rfl, hκξ, hξwh u hu, hξc]
  have hp := semilocalAddChar_ne_zero (ψ := ψ) (supA u.val)
  rw [eW, eξ]; simp only [Complex.ofReal_one, Complex.one_cpow, one_mul]
  field_simp
theorem integrand0 {JH : Subgroup (LocalEvenUnitary n v)} (hI : IwasawaProperties n v) (hJH : JH ≤ EvenUnitaryIntegralPoints n v) {ξ : FnL n v} {e e' : ℂ}
    {G G' : FnL n v} (hG : IsStabilizerInvariant 1 JH G) (hG' : IsStabilizerInvariant 1 JH G') (hGξ : ∀ a, G a = (abA a : ℂ) ^ e * ξ a)
    (hGξ' : ∀ a, G' a = (abA a : ℂ) ^ e' * ξ a) {k : LocalEvenUnitary n v} (hk : k ∈ EvenUnitaryIntegralPoints n v) :
    fcl 1 JH 0 G k 1 = fcl 1 JH 0 G' k 1 := by
  by_cases hkP : k ∈ SiegelDoubleCoset 1 JH
  · obtain ⟨c', d, j, hj, rfl⟩ := hkP
    have hc' : c' ∈ SemilocalIntegralGL (Fin n) v := levi_mem_integral_of_siegelParabolic_mem (d := d) (by
      have : mH c' * nH d = (mH c' * nH d * 1 * j) * j⁻¹ := by group
      rw [this]; exact mul_mem hk (inv_mem (hJH hj)))
    rw [fcl_apply_mH_nH_mul_mem hI (one_mem _) hJH hG _ _ hj, fcl_apply_mH_nH_mul_mem hI (one_mem _) hJH hG' _ _ hj]
    simp [rightTranslate_apply₂, hGξ, hGξ', absDet_eq_one_of_mem_integralGL hc']
  · rw [fcl_eq_zero_of_notMem_PC hkP, fcl_eq_zero_of_notMem_PC hkP]
end
end UnitaryLift.Sec
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Sec
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
theorem δHi_zero : δHi (0 : LocalCocharacter n v) = 1 := by simp [δHi]
theorem exists_quotientIntegral_eq_const (hI : IwasawaProperties n v) {φ : ℂ → LocalEvenUnitary n v → ℂ} (hlc : ∀ s, IsLocallyConstant (φ s))
    (hN : ∀ s, ∀ x ∈ EvenUnitaryBorelRadical n (SemilocalCompletion v), ∀ h, φ s (x * h) = φ s h) {c0 : ℂ} (hc0 : c0 ≠ 0)
    (hval : ∀ s μ, ∀ k ∈ EvenUnitaryIntegralPoints n v, φ s (mH (tA μ) * k) ≠ 0 → μ = 0 ∧ φ s (mH (tA μ) * k) = c0)
    (h0 : ∀ s, ∀ k ∈ EvenUnitaryIntegralPoints n v, φ s k = φ 0 k) (h1 : φ 0 1 ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ s, doubleCosetNormIntegral (EvenUnitaryBorelRadical n _) (EvenUnitaryIntegralPoints n v) (φ s) < ⊤ ∧ doubleCosetIntegral (EvenUnitaryBorelRadical n _) (EvenUnitaryIntegralPoints n v) (φ s) = c := by
  let S : Set (EvenUnitaryIntegralPoints n v) := {k | φ 0 k.1 ≠ 0}
  have hSo : IsOpen S := ((hlc 0).comp_continuous continuous_subtype_val) {y | y ≠ 0}
  have key : ∀ s μ (k : EvenUnitaryIntegralPoints n v), φ s (mH (tA μ) * k.1) = open Classical in if μ = 0 ∧ k ∈ S then c0 else 0 := by
    intro s μ k
    by_cases hz : φ s (mH (tA μ) * k.1) = 0
    · rw [hz, if_neg]
      rintro ⟨rfl, hk⟩
      apply hk
      rw [← h0 s k.1 k.2]
      simpa [cocharacterTorusElement_zero] using hz
    · obtain ⟨rfl, hv⟩ := hval s μ k.1 k.2 hz
      have hkS : k ∈ S := by
        show φ 0 k.1 ≠ 0
        have hv' : φ s k.1 = c0 := by simpa [cocharacterTorusElement_zero] using hv
        rw [← h0 s k.1 k.2, hv']; exact hc0
      rw [hv, if_pos ⟨rfl, hkS⟩]
  have hS1 : (1 : EvenUnitaryIntegralPoints n v) ∈ S := h1
  have hpos : (normalizedHaar (EvenUnitaryIntegralPoints n v) Set.univ) S ≠ 0 := hSo.measure_ne_zero _ ⟨1, hS1⟩
  have hfin : (normalizedHaar (EvenUnitaryIntegralPoints n v) Set.univ) S ≠ ⊤ := measure_ne_top _ _
  refine ⟨((normalizedHaar (EvenUnitaryIntegralPoints n v) Set.univ).real S : ℂ) * c0,
    mul_ne_zero (by exact_mod_cast (ENNReal.toReal_ne_zero.2 ⟨hpos, hfin⟩)) hc0, fun s => ?_⟩
  obtain ⟨hn, hi, -⟩ := hI.2.2.2.2 (φ s) (hlc s) (hN s)
  constructor
  · rw [hn, tsum_eq_single 0]
    · have : (fun k : EvenUnitaryIntegralPoints n v => ‖φ s (mH (tA 0) * k.1)‖ₑ) = S.indicator fun _ => ‖c0‖ₑ := funext fun k => by
        rw [key]; by_cases hk : k ∈ S <;> simp [hk]
      rw [δHi_zero, ENNReal.ofReal_one, one_mul, this, lintegral_indicator_const hSo.measurableSet]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top hfin.lt_top
    · intro μ hμ
      simp [key, hμ]
  · rw [hi, tsum_eq_single 0]
    · have : (fun k : EvenUnitaryIntegralPoints n v => φ s (mH (tA 0) * k.1)) = S.indicator fun _ => c0 := funext fun k => by
        rw [key]; by_cases hk : k ∈ S <;> simp [hk]
      rw [δHi_zero, Complex.ofReal_one, one_mul, this, integral_indicator_const _ hSo.measurableSet]
      simp [Measure.real]
    · intro μ hμ
      simp [key, hμ]
end UnitaryLift.Sec
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Sec
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
theorem int_of_cong {m : ℕ} {κ : LocalSiegelLevi n v} (h : ∀ i j, ‖(κ.val - 1) i j‖ ≤ δm v m ∧ ‖((κ⁻¹).val - 1) i j‖ ≤ δm v m) :
    κ ∈ SemilocalIntegralGL (Fin n) v := by
  have b : ∀ (M : Matrix (Fin n) (Fin n) (SemilocalCompletion v)), (∀ i j, ‖(M - 1) i j‖ ≤ δm v m) → ∀ i j, ‖M i j‖ ≤ 1 :=
    fun M hM i j => by
      have : M i j = (M - 1) i j + (1 : Matrix (Fin n) (Fin n) (SemilocalCompletion v)) i j := by simp
      rw [this]; exact localAlgebra_norm_add_le ((hM i j).trans (δm_le m)) (one_int i j)
  exact mem_KA'.2 ⟨b _ fun i j => (h i j).1, b _ fun i j => (h i j).2⟩
theorem localZetaConstantNonzero_of_cutoff (hI : IwasawaProperties n v) (hn : 1 ≤ n) {ψ : Psi v} (hok : IsUnramifiedAdditiveDatum ψ) (𝔉 : FamilyOverPlaces n v) (𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ))
    (hcut : StSecCutG) (hpc : StSecPsiCut) : LocalZetaConstantNonzero ψ 𝔉 𝒲 := by
  intro hWM Λ hAPI du z₀ P hPle hP0 hPR
  have hF := (hAPI du).1
  have hgood := hF.good z₀
  obtain ⟨W', hW', hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWM.1.2.1
  obtain ⟨g₀, hg₀⟩ := Function.ne_iff.1 hne
  have hW₀m : rt g₀ W' ∈ 𝒲 := hWM.1.1 g₀ _ hW'
  set W₀ := rt g₀ W'
  have hW₀1 : W₀ 1 ≠ 0 := by simpa [W₀, rt] using hg₀
  obtain ⟨mψ, -, hmψ⟩ := psi_unip_small (n := n) hok
  have hV0 : (mG ⁻¹' (stab W₀ : Set (LocalOddUnitary n v))) ∈ 𝓝 (1 : LocalSiegelLevi n v) :=
    (continuous_oddLevi.isOpen_preimage _ (hWM.1.2.2.1 W₀ hW₀m)).mem_nhds (by simp [oddLevi_one, rightTranslate_one₃])
  obtain ⟨mC, hmC⟩ := comp_small hV0
  let J : ∀ w : Ov v, Subgroup (GL (Fin n) (Fv E w.1)) := fun w => PrincipalCongruenceSubgroupGL w.1 (Fin n) (max mψ mC)
  have hJK : ∀ w, J w ≤ IntegralGLSubgroup w.1 _ := fun w => principalCongruenceSubgroupGL_le₄ _
  have hC : ∀ a : LocalSiegelLevi n v, (∀ w, gw w a ∈ J w) → rt (mG a) W₀ = W₀ := fun a ha =>
    hmC a fun w => principalCongruenceSubgroupGL_anti (le_max_right _ _) (ha w)
  obtain ⟨ξ, hξP, hξ1, hK⟩ := exists_kirillov_vector_over_places (J := J) hok P hP0 hPR (fun F hF' => hgood.sm F (hPle hF'))
    (fun F hF' => hgood.wh F (hPle hF')) (fun w => principalCongruenceSubgroupGL_open _) hJK
    (fun w u hu hU => hmψ w u (principalCongruenceSubgroupGL_anti (le_max_left _ _) hu) hU)
  have hξwh : WhL ψ ξ := hgood.wh ξ (hPle hξP)
  have hV1 : ((stab ξ : Set (LocalSiegelLevi n v)) ∩ mG ⁻¹' (stab W₀ : Set (LocalOddUnitary n v))) ∈ 𝓝 1 :=
    Filter.inter_mem ((hgood.sm ξ (hPle hξP)).mem_nhds (rightTranslate_one₃ _)) hV0
  obtain ⟨m2, hm2⟩ := exists_m_nhds hV1
  have hδ : δm v (m2 + 1) ≤ δm v m2 := pow_le_pow_of_le_one (inv_nonneg.2 (residueCardAbove_pos₂ v).le)
    (inv_le_one_of_one_le₀ (one_lt_placeResidueCard v).le) (Nat.le_succ m2)
  obtain ⟨T, hT, hTcut⟩ := hpc E n v ψ hok
  have hL : 0 < T / δm v (m2 + 1) := div_pos hT (δm_pos _)
  obtain ⟨W, hWm, cW, hcW, hWform⟩ := hcut E n v ψ hn hok 𝒲 hWM W₀ hW₀m _ hL
  have hW : ∀ b : LocalSiegelLevi n v, W (mG b) = open Classical in
      if WhittakerCutoffCondition ψ (T / δm v (m2 + 1)) b then cW * W₀ (mG b) else 0 := fun b => by rw [hWform]; rfl
  have hdec : ∀ b : LocalSiegelLevi n v, WhittakerCutoffCondition ψ (T / δm v (m2 + 1)) b → ∃ κ : LocalSiegelLevi n v, rt κ ξ = ξ ∧ rt (mG κ) W₀ = W₀ ∧
      κ ∈ SemilocalIntegralGL (Fin n) v ∧ eA n _ ᵥ* (b * κ⁻¹).val = eA n _ := fun b hb => by
    have hr := hTcut (T / δm v (m2 + 1)) hL _ hb
    rw [div_div_cancel₀ hT.ne'] at hr
    obtain ⟨κ, hκ, hκM⟩ := row_dec (Nat.succ_pos m2) b fun i => (norm_le_pi_norm _ i).trans hr
    have hκV := hm2 κ fun i j => ⟨(hκ i j).1.trans hδ, (hκ i j).2.trans hδ⟩
    exact ⟨κ, hκV.1, hκV.2, int_of_cong hκ, hκM⟩

  let JH : Subgroup (LocalEvenUnitary n v) := (stab W).comap emb ⊓ UnipotentCongruenceSubgroup n v m2
  have hJHo : IsOpen (JH : Set (LocalEvenUnitary n v)) := ((hWM.1.2.2.1 W hWm).preimage emb_cont).inter (isOpen_JB _)
  have hJHK : JH ≤ EvenUnitaryIntegralPoints n v := inf_le_right.trans (JB_le_KH _)
  have hJW : ∀ j ∈ JH, rt (emb j) W = W := fun j hj => (Subgroup.mem_inf.1 hj).1
  have hRestrictionMapsStabilizers : Stab 1 JH ≤ stab ξ := (Subgroup.closure_le _).2 fun c ⟨d, j, hj, e⟩ =>
    (hm2 c fun i k => norm_levi_sub_one_le_of_mem_congruence (Subgroup.mem_inf.1 hj).2 e i k).1
  obtain ⟨F, hFm, hF0⟩ := hF.surj z₀ ξ (hPle hξP)
  obtain ⟨ι, _, _, t, ht, hinv⟩ := avg_fam hF (Stab 1 JH) (stabilizer_le_integralGL (one_mem _) hJHK) (fun _ : Fin 1 => F)
    (fun _ => hFm)
  let F' : ZZ 𝔉 → FnL n v := ((Fintype.card ι : ℂ)⁻¹) • ∑ i, rtF (t i) F
  have hF'm : F' ∈ flatWhittakerFamilies 𝔉 Λ du := Submodule.smul_mem _ _
    (Submodule.sum_mem _ fun i _ => hF.compact_stable _ hFm _ (stabilizer_le_integralGL (one_mem _) hJHK (ht i)))
  have hF'inv : ∀ z, IsStabilizerInvariant 1 JH (F' z) := fun z => sInv_of_stab_invariant fun c hc => by
    have e : rtF c F' = F' := by simp only [F']; rw [rightTranslateFamily_const_smul, hinv 0 c hc]
    exact congrFun e z
  have hF'0 : F' z₀ = ξ := by
    simp only [F', Pi.smul_apply, Finset.sum_apply, rtF, hF0]
    exact (avg_self t fun i => mem_stab.1 (hRestrictionMapsStabilizers (ht i))).symm
  let f : ZZ 𝔉 → LocalEvenUnitary n v → FnL n v := fun z => fcl 1 JH 0 (F' z)
  have hf : FlatSec 𝔉 Λ du f := flatSec_fcl ψ 𝔉 Λ hI hF (one_mem _) hJHK hJHo hF'm hF'inv
  have hfP : ∀ x, f z₀ x ∈ P := fun x => by
    show fcl 1 JH 0 (F' z₀) x ∈ P
    unfold fcl; split_ifs
    · rw [hF'0]; exact P.smul_mem _ (hPR _ _ hξP)
    · exact P.zero_mem
  let zz : ℂ → ZZ 𝔉 := fun s j => z₀ j + s
  let φ : ℂ → LocalEvenUnitary n v → ℂ := fun s h => W (emb h) * f (zz s) h 1
  have hGξ : ∀ s a, F' (zz s) a = (abA a : ℂ) ^ (boolSignComplex du * s) * ξ a := fun s a => by
    rw [hF.line F' hF'm z₀ s a, hF'0]
  have hval : ∀ s μ, ∀ k ∈ EvenUnitaryIntegralPoints n v, φ s (mH (tA μ) * k) ≠ 0 →
      μ = 0 ∧ φ s (mH (tA μ) * k) = cW * W₀ 1 * ξ 1 := fun s μ k hk h =>
    integrand hI hW (hWM.2.1 W hWm) (hWM.2.1 W₀ hW₀m) hJK hC hξwh hK hdec hJHK hJW (hF'inv _) (hGξ s) μ hk h
  have h0 : ∀ s, ∀ k ∈ EvenUnitaryIntegralPoints n v, φ s k = φ 0 k := fun s k hk => by
    simp only [φ, f]; rw [integrand0 hI hJHK (hF'inv _) (hF'inv _) (hGξ s) (hGξ 0) hk]
  have h1 : φ 0 1 ≠ 0 := by
    have ef : fcl 1 JH 0 (F' (zz 0)) 1 = F' (zz 0) := by
      have := fcl_apply_mH_nH_mul_mem (s := 0) hI (one_mem _) hJHK (hF'inv (zz 0)) 1 0 (one_mem JH)
      simpa [siegelUnipotent_zero] using this
    have eW : W (emb 1) = cW * W₀ 1 := by
      have := hW 1
      have hc1 : WhittakerCutoffCondition ψ (T / δm v (m2 + 1)) (1 : LocalSiegelLevi n v) := fun y _ => by simp
      rw [if_pos hc1, oddLevi_one] at this
      rw [map_one]; exact this
    simp only [φ, f]
    rw [ef, hGξ 0 1, eW]
    simp only [absDet_one₃, Complex.ofReal_one, Complex.one_cpow, one_mul]
    exact mul_ne_zero (mul_ne_zero hcW hW₀1) hξ1
  have hlc : ∀ s, IsLocallyConstant (φ s) := fun s => by
    have : FSmooth (φ s) := smooth_iff_exists_open_subgroup.2 ⟨(stab W).comap emb ⊓ stab (f (zz s)),
      ((hWM.1.2.2.1 W hWm).preimage emb_cont).inter ((hf.1 (zz s)).2.2), fun j hj => funext fun h => by
        simp only [φ, rightTranslate_apply₂, map_mul]
        rw [show W (emb h * emb j) = rt (emb j) W (emb h) from rfl, show rt (emb j) W = W from (Subgroup.mem_inf.1 hj).1,
          show f (zz s) (h * j) = rt j (f (zz s)) h from rfl, mem_stab.1 (Subgroup.mem_inf.1 hj).2]⟩
    exact this.isLocallyConstant
  have hN : ∀ s, ∀ x ∈ EvenUnitaryBorelRadical n (SemilocalCompletion v), ∀ h, φ s (x * h) = φ s h := fun s x hx h => by
    obtain ⟨u, b, hu, rfl⟩ := mem_evenUnitaryBorelRadical_iff.1 hx
    have hmem := (f_mem hI hF hf (zz s)).1 h
    have hwh := (hF.good (zz s)).wh _ hmem u hu 1
    simp only [φ]
    rw [map_mul emb (mH u * nH b) h, (hWM.2.1 W hWm) _ (emb_mem_oddUnitaryBorelRadical_iff.2 hx) (emb h), whittakerArg_emb_siegelLevi_mul_unipotent,
      (hf.1 (zz s)).2.1 u b h]
    simp only [Pi.smul_apply, rightTranslate_apply₂, one_mul, smul_eq_mul, absDet_eq_one_of_unitriangular hu, Complex.ofReal_one, Complex.one_cpow]
    rw [show f (zz s) h u = f (zz s) h (u * 1) by rw [mul_one], hwh]
    have := semilocalAddChar_ne_zero (ψ := ψ) (supA u.val)
    field_simp
  obtain ⟨c, hc, hcs⟩ := exists_quotientIntegral_eq_const hI hlc hN (mul_ne_zero (mul_ne_zero hcW hW₀1) hξ1) hval h0 h1
  exact ⟨W, hWm, f, c, hf, hfP, hc, fun s => hcs s⟩
end UnitaryLift.Sec
end
end
