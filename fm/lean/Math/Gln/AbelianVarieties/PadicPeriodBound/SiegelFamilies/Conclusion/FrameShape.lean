import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Assembly.FamilyStatements
import Gln.AbelianVarieties.MumfordTate.TateForms.ModuliSpaces.SiegelHodgeLocus.ThetaJetDecay
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaFrames.MeromorphicSums
import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TorsionRepresentations.Restriction

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing
open AH
namespace Z
variable {g : ℕ}

abbrev rt (M : Matrix (Fin g) (Fin (g + g)) ℂ) : Mat ℂ g := M.submatrix id (Fin.natAdd g)
abbrev lf (M : Matrix (Fin g) (Fin (g + g)) ℂ) : Mat ℂ g := M.submatrix id (Fin.castAdd g)

theorem frame_shape {Z : Mat ℂ g} {O : Mat ℂ (g + g)} (h : Frame Z O) (s : Sieg Z) :
    (rt (top O)).det ≠ 0 ∧ (rt (bot O) * (rt (top O))⁻¹).IsSymm ∧ top O = rt (top O) * NormalizedPeriodMatrix Z ∧
      bot O = rt (bot O) * (rt (top O))⁻¹ * top O + (rt (top O))⁻¹ᵀ * bot (O₀ Z) := by
  have on := h.onto s
  obtain ⟨hL, A, hA⟩ := h
  have hPj : ∀ p, NormalizedPeriodMatrix Z *ᵥ Fin.append 0 p = p := fun p => by
    rw [periodMatrix_mulVec_eq, firstHalf_append₂, secondHalf_append₂, mulVec_zero, zero_add]
  have hT : ∀ p, top O *ᵥ Fin.append 0 p = A *ᵥ p := fun p => by rw [hA, ← mulVec_mulVec, hPj]
  have e : rt (top O) = A := mulVec_injective (funext fun p => by rw [← mulVec_append_zero_left, hT])
  rw [e]
  have u : IsUnit A.det := (isUnit_iff_isUnit_det _).1 (mulVec_surjective_iff_isUnit.1 fun v => by
    obtain ⟨x, hx⟩ := on v
    exact ⟨NormalizedPeriodMatrix Z *ᵥ rc x, by rw [← hx, hA, mulVec_mulVec]⟩)
  have inv : ∀ v, A *ᵥ (A⁻¹ *ᵥ v) = v := fun v => by rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]
  refine ⟨u.ne_zero, ?_, hA, ?_⟩
  · ext i j
    have hl := top_bot_blocks_of_legendre_relation hL (Fin.append 0 (A⁻¹ *ᵥ Pi.single j 1)) (Fin.append 0 (A⁻¹ *ᵥ Pi.single i 1))
    rw [hT, hT, inv, inv, mulVec_append_zero_left, mulVec_append_zero_left, mulVec_mulVec, mulVec_mulVec] at hl
    simpa [firstHalf_append₂, sub_eq_zero] using hl
  · refine mulVec_injective (funext fun x => ?_)
    set p := NormalizedPeriodMatrix Z *ᵥ x with hp
    set k := x - Fin.append 0 p with hk
    have hTk : top O *ᵥ k = 0 := by rw [hA, ← mulVec_mulVec, hk, mulVec_sub, hPj, ← hp, sub_self, mulVec_zero]
    have hBx : bot O *ᵥ x = rt (bot O) *ᵥ p + bot O *ᵥ k := by rw [hk, mulVec_sub, mulVec_append_zero_left, add_sub_cancel]
    have hfk : fs k = fs x := by rw [hk, firstHalf_sub, firstHalf_append₂, sub_zero]
    rw [hBx, add_mulVec, hA, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ u, ← mulVec_mulVec, ← mulVec_mulVec, bot_block_standard_frame_mulVec]
    congr 1
    funext i
    have hl := top_bot_blocks_of_legendre_relation hL k (Fin.append 0 (A⁻¹ *ᵥ Pi.single i 1))
    rw [hTk, hT, inv, firstHalf_append₂, secondHalf_append₂, hfk, dotProduct_mulVec (fs x), ← mulVec_transpose] at hl
    simp only [zero_dotProduct, dotProduct_zero, dotProduct_single, mul_one] at hl
    rw [mulVec_smul, Pi.smul_apply, smul_eq_mul]
    linear_combination -hl

variable {K₀ : IntermediateField ℚ ℂ} {n : ℕ} (Φ : Raw K₀ n g)
theorem top_per (τ) : top ((2 * Real.pi * I : ℂ) • Φ.per τ) = Φ.P τ := by
  rw [Raw.per, smul_inv_smul₀ two_mul_pi_mul_I_ne_zero₂]
  ext i j
  exact congrFun (Fin.addCases_left (motive := fun _ => Fin (g + g) → ℂ) i) j
theorem bot_per (τ) : bot ((2 * Real.pi * I : ℂ) • Φ.per τ) = Φ.η τ := by
  rw [Raw.per, smul_inv_smul₀ two_mul_pi_mul_I_ne_zero₂]
  ext i j
  exact congrFun (Fin.addCases_right (motive := fun _ => Fin (g + g) → ℂ) i) j
theorem analyticOnNhd_thetaNull₃ {Z : Lin n g} {T : Set (Fin n → ℂ)} (o : IsOpen T) (h : ∀ τ ∈ T, Sieg (Z τ)) (β) : AnalyticOnNhd ℂ (fun τ => nul (Z τ) β) T := by
  have := holomorphic_thetaJet (1, ch β) [] (by simp) n T Z o h fun i j =>
    (LinearMap.toContinuousLinearMap ((entryLinearMap ℂ ℂ i j).comp Z)).differentiable.differentiableOn
  simp only [jet_nil, one_mul] at this
  exact analyticOnNhd_of_differentiableAt_isOpen o fun z hz => this.differentiableAt (o.mem_nhds hz)
theorem X0_zero (Ω : Mat ℂ g) (β) : X0 Ω β 0 = nul Ω β := by simp [X0, tr, RealAlternatingForm, ee, nul]
theorem psi_zero (i τ) : Φ.Ψ i (rc 0) τ 0 = Φ.θ i τ 0 := by
  have : rc (0 : Fin (g + g) → ℝ) = 0 := by funext i; simp [rc]
  simp [Raw.Ψ, this]
end Z
open Z

theorem preRow : PreRow := by
  intro K₀ n g Φ Z c l _ hS hF
  refine ⟨⟨hF.b_dvd.2.1, ⟨hF.dom.1, hF.dom.2.1, fun y hy => ⟨hF.dom.2.2 y hy, ?_⟩⟩, hF.chart, hF.an, hF.etale⟩, hF.zero, hF.null, hF.add⟩
  obtain ⟨Θ, -, hE, hP, hη, -⟩ := hF.klein y hy
  refine legendre_relation_of_top_bot_blocks fun u w => ?_
  have := Θ.leg u w
  rw [hE, hP, hη, hS.E_eq] at this
  rw [top_per, bot_per, dotProduct_comm, this, ← dotProduct_symplecticMatrix_mulVec₂, ← symplecticForm_map_intCast (S := ℂ)]
  simp only [IntMatrixBilinearForm, dotProduct, mulVec, Finset.mul_sum, mul_assoc, map_apply]

theorem shapeRow_of (hK : Stk) : ShapeRow := by
  intro K₀ n g Φ Z c hS hP
  obtain ⟨β, hβ⟩ := hS.th
  choose! ν hν using hβ
  have o := hP.dom.1
  have fr : ∀ τ ∈ Φ.T, Frame (Z τ) ((2 * Real.pi * I : ℂ) • Φ.per τ) := fun τ h => ⟨(hP.dom.2.2 τ h).2, by rw [top_per]; exact (hS.sieg τ h).2⟩
  have sh := fun τ h => frame_shape (fr τ h) (hS.sieg τ h).1
  simp only [top_per, bot_per] at sh
  have aP : ∀ i j, AnalyticOnNhd ℂ (fun τ => Φ.P τ i j) Φ.T := fun i j => by
    simp only [← top_per]
    exact analyticOnNhd_const.mul (hP.an.2.1 _ _)
  have aη : ∀ i j, AnalyticOnNhd ℂ (fun τ => Φ.η τ i j) Φ.T := fun i j => by
    simp only [← bot_per]
    exact analyticOnNhd_const.mul (hP.an.2.1 _ _)
  have aZ : ∀ i j, AnalyticOnNhd ℂ (fun τ => Z τ i j) Φ.T := fun i j =>
    (LinearMap.toContinuousLinearMap ((entryLinearMap ℂ ℂ i j).comp Z)).analyticOnNhd _
  have aI : ∀ i j, AnalyticOnNhd ℂ (fun τ => (rt (Φ.P τ))⁻¹ i j) Φ.T := fun i j => by
    refine AnalyticOnNhd.congr o (f := fun τ => (-(2 * Real.pi * I : ℂ))⁻¹ * (Φ.η τ j (Fin.castAdd g i) - ∑ k, Φ.η τ j (Fin.natAdd g k) * Z τ k i))
      (analyticOnNhd_const.mul ((aη _ _).sub (Finset.analyticOnNhd_fun_sum _ fun k _ => (aη _ _).mul (aZ _ _)))) fun τ h => ?_
    obtain ⟨h1, -, h3, h4⟩ := sh τ h
    have h5 : rt (Φ.η τ) * (rt (Φ.P τ))⁻¹ * Φ.P τ = rt (Φ.η τ) * NormalizedPeriodMatrix (Z τ) := by
      conv_lhs => rw [Matrix.mul_assoc]; congr; rfl; congr; rfl; rw [h3]
      rw [nonsing_inv_mul_cancel_left _ _ h1.isUnit]
    rw [h5] at h4
    have h6 := congrFun (congrFun h4 j) (Fin.castAdd g i)
    simp [mul_apply, NormalizedPeriodMatrix, bot, O₀, blk, one_apply, -Fin.natAdd_eq_addNat] at h6
    have := two_mul_pi_mul_I_ne_zero₂
    show _ * _ = _
    rw [h6]
    field_simp
    ring
  refine ⟨β, ν, fun τ => rt (Φ.P τ), fun τ => rt (Φ.η τ) * (rt (Φ.P τ))⁻¹, fun τ h => ?_, fun i j => ⟨aP _ _, ?_⟩, fun τ h => ?_⟩
  · obtain ⟨b, hb⟩ := (hK.facts g).nz _ (hS.sieg τ h).1 0
    rw [zero_add] at hb
    have a1 := analyticOnNhd_thetaNull₃ o (fun τ h => (hS.sieg τ h).1) b τ h
    have a2 : AnalyticAt ℂ (fun τ => Φ.θ (β.symm b) τ 0) τ :=
      AnalyticAt.comp (f := fun τ => (τ, (0 : Fin g → ℂ))) (hP.an.2.2 _ _ ⟨h, trivial⟩) (analyticAt_id.prod analyticAt_const)
    refine (a2.div a1 hb).congr ?_
    filter_upwards [o.mem_nhds h, a1.continuousAt.eventually_ne hb] with t h1 h2
    have := (hν t h1).2 (β.symm b) 0
    rw [psi_zero, X0_zero, β.apply_symm_apply] at this
    simp [this, h2]
  · simp only [mul_apply]
    exact Finset.analyticOnNhd_fun_sum _ fun k _ => (aη _ _).mul (aI _ _)
  · obtain ⟨h1, h2, h3, h4⟩ := sh τ h
    refine ⟨(hν τ h).1, h1, h2, h3, h4, (hν τ h).2, fun i z => ?_⟩
    obtain ⟨x, hx⟩ := (fr τ h).onto (hS.sieg τ h).1 z
    rw [top_per] at hx
    have e := (hν τ h).2 i x
    have e1 : (rt (Φ.P τ))⁻¹ *ᵥ z = NormalizedPeriodMatrix (Z τ) *ᵥ rc x := by
      rw [← hx, mulVec_mulVec]
      conv_lhs => congr; congr; rfl; rw [h3]
      rw [nonsing_inv_mul_cancel_left _ _ h1.isUnit]
    have e2 : (Φ.η τ *ᵥ rc x) ⬝ᵥ z = z ⬝ᵥ (rt (Φ.η τ) * (rt (Φ.P τ))⁻¹) *ᵥ z + (bot (O₀ (Z τ)) *ᵥ rc x) ⬝ᵥ (NormalizedPeriodMatrix (Z τ) *ᵥ rc x) := by
      conv_lhs => rw [h4]
      rw [add_mulVec, add_dotProduct, ← mulVec_mulVec, hx, dotProduct_comm, ← e1, ← mulVec_mulVec (rc x), mulVec_transpose, ← dotProduct_mulVec]
    rw [X0, ← frameTranslate_holomorphicTheta_zero (hS.sieg τ h).1, Raw.Ψ, tx, top_block_standard_frame, hx] at e
    simp only [add_zero, dotProduct_smul, smul_eq_mul] at e
    rw [e1]
    rw [e2, mul_add, neg_add, exp_add, mul_left_comm (ν τ), mul_comm (exp _) (exp _), mul_assoc] at e
    have e3 := mul_left_cancel₀ (exp_ne_zero _) e
    rw [mul_right_comm, ← e3, mul_right_comm, ← exp_add]
    simp [div_eq_inv_mul]

end MumfordTateTateForms.LG.LevelRing
