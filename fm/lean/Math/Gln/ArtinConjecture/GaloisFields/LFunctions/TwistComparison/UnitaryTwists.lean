import Gln.ArtinConjecture.GaloisFields.LFunctions.TwistComparison.DiagonalTensor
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

theorem q_ne_zero : (x.q : ℂ) ≠ 0 := by
  have : x.q ≠ 0 := by
    unfold LocalCorrespondence.LF.q
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact x.v.ne_bot
  exact_mod_cast this

theorem rank_one_character_ne_zero (c : WD x 1) (w : x.W) : ch c w ≠ 0 := by
  intro h
  have := rank_one_character_mul c w w⁻¹
  rw [mul_inv_cancel, rank_one_character_one, h, zero_mul] at this
  exact one_ne_zero this

theorem rank_one_character_inv (c : WD x 1) (w : x.W) : ch c w⁻¹ = (ch c w)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← rank_one_character_mul, inv_mul_cancel, rank_one_character_one])

def invHom (c : WD x 1) : x.W →* Matrix (Fin 1) (Fin 1) ℂ where
  toFun w := diagonal fun _ => ch c w⁻¹
  map_one' := by simp [rank_one_character_one]
  map_mul' := by
    intro a b; rw [diagonal_mul_diagonal]; congr 1; funext i
    rw [_root_.mul_inv_rev, rank_one_character_mul, mul_comm]

def invOne (c : WD x 1) : WD x 1 where
  ρ := invHom c
  N := 0
  smooth := by
    have h : weilRepresentationKernel c.ρ ≤ weilRepresentationKernel (invHom c) := by
      intro w hw
      simp only [weilRepresentationKernel, invHom, Subgroup.mem_mk, Submonoid.mem_mk, Subsemigroup.mem_mk, Set.mem_ofPred_eq,
        MonoidHom.coe_mk, OneHom.coe_mk] at *
      rw [rank_one_character_inv, (rank_one_character_eq_one_iff c w).mp hw, inv_one, diagonal_one]
    exact Subgroup.isOpen_mono h c.smooth
  nil := IsNilpotent.zero
  rel := by intro w; simp
  ss := by intro w; exact (IsSemisimpleMatrix.diagonal _).ss

theorem rank_one_character_invOne (c : WD x 1) (w : x.W) : ch (invOne c) w = (ch c w)⁻¹ := by
  show (invHom c w) 0 0 = _
  simp only [invHom, MonoidHom.coe_mk, OneHom.coe_mk, diagonal_apply_eq]
  exact rank_one_character_inv c w

theorem dual_twist {n : ℕ} {V U : WD x n} (h : V.IsDual U) (c : WD x 1) :
    (weilDeligneTwistByChar V c).IsDual (weilDeligneTwistByChar U (invOne c)) := by
  obtain ⟨B, hN, hρ⟩ := h
  refine ⟨B, hN, fun w => ?_⟩
  rw [weilDeligneTwistByChar_rho, weilDeligneTwistByChar_rho, rank_one_character_invOne, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, inv_mul_cancel₀ (rank_one_character_ne_zero c w), one_smul, hρ]

theorem twist_TwBy (a : LocalCorrespondence.ArtinMapFamily) {n : ℕ} (V : WD x n) (c : WD x 1) (χ : x.Kˣ →* ℂˣ)
    (h : ∀ w, ch c w = (χ (a x w) : ℂ)) : ArtinGalois.LocalGlobalCompatibilityInputs.TwBy a V χ (weilDeligneTwistByChar V c) :=
  ⟨rfl, fun w => by rw [weilDeligneTwistByChar_rho, h]⟩

theorem irr_twist {n : ℕ} {V : WD x n} (h : V.Irr) (c : WD x 1) : (weilDeligneTwistByChar V c).Irr := by
  refine ⟨h.1, fun S hS => h.2 S fun w a ha => ?_⟩
  have := hS w a ha
  rw [weilDeligneTwistByChar_rho, Matrix.smul_mulVec] at this
  have h2 := S.smul_mem (ch c w)⁻¹ this
  rwa [smul_smul, inv_mul_cancel₀ (rank_one_character_ne_zero c w), one_smul] at h2

theorem ess_twist {n : ℕ} {U : WD x n} {t : ℝ} (h : U.IsEssentiallyDiscreteParameter t) (c : WD x 1) (hc : ∀ w, ‖ch c w‖ = 1) :
    (weilDeligneTwistByChar U c).IsEssentiallyDiscreteParameter t := by
  obtain ⟨⟨m, k, V, hV, hn, j, hj, hρ⟩, hdet⟩ := h
  refine ⟨⟨m, k, weilDeligneTwistByChar V c, irr_twist hV c, hn, j, hj, fun w => ?_⟩, fun w => ?_⟩
  · rw [weilDeligneTwistByChar_rho, weilDeligneTwistByChar_rho, Matrix.smul_mul, hρ, Matrix.mul_smul, smul_comm]
  · rw [weilDeligneTwistByChar_rho, Matrix.det_smul, norm_mul, norm_pow, hc, one_pow, one_mul, hdet]

theorem isSum_twist {k n : ℕ} {d : Fin k → ℕ} {V : ∀ i, WD x (d i)} {z : Fin k → ℂ} {U : WD x n}
    (h : WD.IsSum V z U) (c : WD x 1) : WD.IsSum (fun i => weilDeligneTwistByChar (V i) c) z (weilDeligneTwistByChar U c) := by
  obtain ⟨hn, j, hj, hρ⟩ := h
  refine ⟨hn, j, hj, fun i => ⟨(hρ i).1, fun w => ?_⟩⟩
  rw [weilDeligneTwistByChar_rho, weilDeligneTwistByChar_rho, Matrix.smul_mul, (hρ i).2, Matrix.mul_smul, smul_comm]

theorem smallF_twist {n : ℕ} {U : WD x n} (h : ArtinGalois.Par.SmallF U) (c : WD x 1) (hc : ∀ w, ‖ch c w‖ = 1) :
    ArtinGalois.Par.SmallF (weilDeligneTwistByChar U c) := by
  obtain ⟨k, d, V, t, hV, h1, h2⟩ := h
  exact ⟨k, d, fun i => weilDeligneTwistByChar (V i) c, t, fun i => ⟨ess_twist (hV i).1 c hc, (hV i).2⟩, isSum_twist h1 c,
    isSum_twist h2 c⟩

theorem gInv_shift {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : x.W → Matrix ι ι ℂ) (f : x.W → ℂ)
    (hf : ∀ w, LocalCorrespondence.LF.deg w = 0 → f w = 1) : gInv (fun w => f w • ρ w) = gInv ρ := by
  unfold gInv
  refine iInf_congr fun w => iInf_congr fun hw => ?_
  simp only [hf w hw, one_smul]

theorem gL_shift {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : x.W → Matrix ι ι ℂ) (N : Matrix ι ι ℂ) (t : ℂ)
    (Φ : x.W) (hΦ : LocalCorrespondence.LF.deg Φ = -1) (s : ℂ) :
    gL (fun w => LocalCorrespondence.LF.nrm (x := x) t w • ρ w) N Φ s = gL ρ N Φ (s + t) ∧
    gR (fun w => LocalCorrespondence.LF.nrm (x := x) t w • ρ w) N Φ s = gR ρ N Φ (s + t) := by
  have hf : ∀ w, LocalCorrespondence.LF.deg w = 0 → LocalCorrespondence.LF.nrm (x := x) t w = 1 := by intro w hw; simp [LocalCorrespondence.LF.nrm, hw]
  have hq : (x.q : ℂ) ^ (-s) * LocalCorrespondence.LF.nrm (x := x) t Φ = (x.q : ℂ) ^ (-(s + t)) := by
    rw [LocalCorrespondence.LF.nrm, hΦ, ← Complex.cpow_add _ _ q_ne_zero]; congr 1; push_cast; ring
  have h1 : (x.q : ℂ) ^ (-s) • (LocalCorrespondence.LF.nrm (x := x) t Φ • ρ Φ) = (x.q : ℂ) ^ (-(s + t)) • ρ Φ := by rw [smul_smul, hq]
  have h2 : -(x.q : ℂ) ^ (-s) • (LocalCorrespondence.LF.nrm (x := x) t Φ • ρ Φ) = -(x.q : ℂ) ^ (-(s + t)) • ρ Φ := by
    rw [smul_smul, neg_mul, hq]
  unfold gL gR inertiaMonodromyInvariants
  rw [gInv_shift ρ _ hf]
  exact ⟨by simp only [h1], by simp only [h2]⟩

theorem nrm_add (s t : ℂ) (w : x.W) : LocalCorrespondence.LF.nrm (x := x) (s + t) w = LocalCorrespondence.LF.nrm s w * LocalCorrespondence.LF.nrm t w := by
  unfold LocalCorrespondence.LF.nrm; rw [mul_add, Complex.cpow_add _ _ q_ne_zero]

theorem nrm_zero' (w : x.W) : LocalCorrespondence.LF.nrm (x := x) 0 w = 1 := by simp [LocalCorrespondence.LF.nrm]

theorem twist_shift {n : ℕ} (V : WD x n) (c c' : WD x 1) (t : ℂ) (hc : ∀ w, ch c w = LocalCorrespondence.LF.nrm t w * ch c' w)
    (ε : LocalCorrespondence.EpsilonFactorFunction) (Φ : x.W) (hΦ : LocalCorrespondence.LF.deg Φ = -1) (ψ : AddChar x.K Circle) (s : ℂ) :
    (weilDeligneTwistByChar V c).WeilDeligneLFactorInv Φ s = (weilDeligneTwistByChar V c').WeilDeligneLFactorInv Φ (s + t) ∧
    (weilDeligneTwistByChar V c).eps ε Φ ψ s = (weilDeligneTwistByChar V c').eps ε Φ ψ (s + t) := by
  have hρ : (fun w => (weilDeligneTwistByChar V c).ρ w) = fun w => LocalCorrespondence.LF.nrm t w • (weilDeligneTwistByChar V c').ρ w := by
    funext w; rw [weilDeligneTwistByChar_rho, weilDeligneTwistByChar_rho, smul_smul, hc]
  obtain ⟨hL, hR⟩ := gL_shift (fun w => (weilDeligneTwistByChar V c').ρ w) (weilDeligneTwistByChar V c').N t Φ hΦ s
  have htr : (weilDeligneTwistByChar V c).tr * LocalCorrespondence.LF.nrm s = (weilDeligneTwistByChar V c').tr * LocalCorrespondence.LF.nrm (s + t) := by
    funext w; simp only [Pi.mul_apply, weilDeligneTwistByChar_tr, trace_eq_rank_one_character, hc, nrm_add]; ring
  refine ⟨?_, ?_⟩
  · rw [invLFactor_eq_matrix_factor, invLFactor_eq_matrix_factor, hρ, ← hL]; rfl
  · rw [eps_eq, eps_eq, htr, hρ, ← hR]; rfl

theorem tw_compare {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} (D : LocalCorrespondence.Ms x) (Φ : x.W) (hΦ : LocalCorrespondence.LF.deg Φ = -1)
    {n1 n2 : ℕ} (V1 V1d : WD x n1) (V2 V2d : WD x n2) (hd1 : V1.IsDual V1d) (hd2 : V2.IsDual V2d)
    (hs1 : ArtinGalois.Par.SmallF V1) (hs2 : ArtinGalois.Par.SmallF V2)
    (hWDd : ∀ (n m : ℕ) (U U' : WD x n) (V V' : WD x m), ArtinGalois.Par.SmallF U → ArtinGalois.Par.SmallF V → U.IsDual U' →
      V.IsDual V' → (∀ s, U.eps ε Φ D.ψ s * U.WeilDeligneLFactorInv Φ s * V'.WeilDeligneLFactorInv Φ (1 - s) =
        V.eps ε Φ D.ψ s * V.WeilDeligneLFactorInv Φ s * U'.WeilDeligneLFactorInv Φ (1 - s)) →
      ∀ s, U.WeilDeligneLFactorInv Φ s = V.WeilDeligneLFactorInv Φ s ∧ U'.WeilDeligneLFactorInv Φ s = V'.WeilDeligneLFactorInv Φ s ∧ U.eps ε Φ D.ψ s = V.eps ε Φ D.ψ s)
    (hγ : ∀ χ : x.Kˣ →* ℂˣ, Continuous χ → ∀ (U U' : WD x n1) (V V' : WD x n2), ArtinGalois.LocalGlobalCompatibilityInputs.TwBy a V1 χ U →
      U.IsDual U' → ArtinGalois.LocalGlobalCompatibilityInputs.TwBy a V2 χ V → V.IsDual V' →
      ∀ s, U.eps ε Φ D.ψ s * U.WeilDeligneLFactorInv Φ s * V'.WeilDeligneLFactorInv Φ (1 - s) = V.eps ε Φ D.ψ s * V.WeilDeligneLFactorInv Φ s * U'.WeilDeligneLFactorInv Φ (1 - s))
    (c cnt : WD x 1) (χu : x.Kˣ →* ℂˣ) (hχc : Continuous χu) (hχu : ∀ y, ‖(χu y : ℂ)‖ = 1) (t : ℝ)
    (hc : ∀ w, ch c w = (χu (a x w) : ℂ) * LocalCorrespondence.LF.nrm (t : ℂ) w) (hnt : ∀ w, ch cnt w = LocalCorrespondence.LF.nrm (-(t : ℂ)) w)
    (s : ℂ) :
    (weilDeligneTwistByChar V1 c).WeilDeligneLFactorInv Φ s = (weilDeligneTwistByChar V2 c).WeilDeligneLFactorInv Φ s ∧
    (weilDeligneTwistByChar V1 c).eps ε Φ D.ψ s = (weilDeligneTwistByChar V2 c).eps ε Φ D.ψ s ∧
    (weilDeligneTwistByChar V1d (invOne c)).WeilDeligneLFactorInv Φ s = (weilDeligneTwistByChar V2d (invOne c)).WeilDeligneLFactorInv Φ s := by
  let cu := weilDeligneTwistByChar c cnt
  have hcu : ∀ w, ch cu w = (χu (a x w) : ℂ) := by
    intro w
    show ((weilDeligneTwistByChar c cnt).ρ w) 0 0 = _
    rw [weilDeligneTwistByChar_rho, Matrix.smul_apply, smul_eq_mul]
    change ch cnt w * ch c w = _
    rw [hnt, hc, mul_comm, mul_assoc, ← nrm_add, add_neg_cancel, nrm_zero', mul_one]
  have hcc : ∀ w, ch c w = LocalCorrespondence.LF.nrm (t : ℂ) w * ch cu w := by intro w; rw [hcu, hc, mul_comm]
  have hcci : ∀ w, ch (invOne c) w = LocalCorrespondence.LF.nrm (-(t : ℂ)) w * ch (invOne cu) w := by
    intro w
    rw [rank_one_character_invOne, rank_one_character_invOne, hcc, mul_inv]
    congr 1
    exact (eq_inv_of_mul_eq_one_left (by rw [← nrm_add, neg_add_cancel, nrm_zero'])).symm
  have hsm : ∀ w, ‖ch cu w‖ = 1 := fun w => by rw [hcu]; exact hχu _
  have key := hWDd n1 n2 (weilDeligneTwistByChar V1 cu) (weilDeligneTwistByChar V1d (invOne cu)) (weilDeligneTwistByChar V2 cu) (weilDeligneTwistByChar V2d (invOne cu))
    (smallF_twist hs1 cu hsm) (smallF_twist hs2 cu hsm) (dual_twist hd1 cu) (dual_twist hd2 cu)
    (hγ χu hχc _ _ _ _ (twist_TwBy a V1 cu χu hcu) (dual_twist hd1 cu) (twist_TwBy a V2 cu χu hcu) (dual_twist hd2 cu))
  obtain ⟨a1, b1⟩ := twist_shift V1 c cu t hcc ε Φ hΦ D.ψ s
  obtain ⟨a2, b2⟩ := twist_shift V2 c cu t hcc ε Φ hΦ D.ψ s
  obtain ⟨a3, _⟩ := twist_shift V1d (invOne c) (invOne cu) (-t) hcci ε Φ hΦ D.ψ s
  obtain ⟨a4, _⟩ := twist_shift V2d (invOne c) (invOne cu) (-t) hcci ε Φ hΦ D.ψ s
  refine ⟨?_, ?_, ?_⟩
  · rw [a1, a2]; exact (key _).1
  · rw [b1, b2]; exact (key _).2.2
  · rw [a3, a4]; exact (key _).2.1
