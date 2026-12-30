import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.Statements02
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.CompactSubgroupsHaarMeasures
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.OddMatrixIdentities
import Gln.Functoriality.SmallRank.LFunctions.LocalZetaIntegrals.SphericalFunctionalEquation
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.Pk
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
section quot
variable {G : Type} [Group G] [TopologicalSpace G] [ContinuousMul G] [MeasurableSpace G] {N K : Subgroup G}
  [OpensMeasurableSpace K] [IsFiniteMeasure (normalizedHaar K Set.univ)]
theorem lint_ne_top {f : G → ℂ} (h : doubleCosetNormIntegral N K f < ⊤) (d : DoubleCoset.Quotient (N : Set G) K)
    (hv : doubleCosetVolume N K d.out ≠ ⊤) : ∫⁻ k : K, ‖f (d.out * k.1)‖ₑ ∂normalizedHaar K Set.univ ≠ ⊤ := by
  have h1 := ENNReal.ne_top_of_tsum_ne_top h.ne d
  intro e; rw [e, ENNReal.mul_top (ENNReal.inv_ne_zero.2 hv)] at h1; exact h1 rfl
theorem term_int {f : G → ℂ} (hf : Continuous f) (h : doubleCosetNormIntegral N K f < ⊤) (d : DoubleCoset.Quotient (N : Set G) K)
    (hv : doubleCosetVolume N K d.out ≠ ⊤) : Integrable (fun k : K => f (d.out * k.1)) (normalizedHaar K Set.univ) :=
  ⟨(hf.comp (continuous_const.mul continuous_subtype_val)).aestronglyMeasurable,
    (lint_ne_top h d hv).lt_top⟩
theorem term_norm {f : G → ℂ} (d : DoubleCoset.Quotient (N : Set G) K) :
    ‖((doubleCosetVolume N K d.out).toReal : ℂ)⁻¹ * ∫ k : K, f (d.out * k.1) ∂normalizedHaar K Set.univ‖ ≤
      ((doubleCosetVolume N K d.out)⁻¹ * ∫⁻ k : K, ‖f (d.out * k.1)‖ₑ ∂normalizedHaar K Set.univ).toReal := by
  rw [norm_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ENNReal.toReal_nonneg]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 ENNReal.toReal_nonneg)
  refine (norm_integral_le_lintegral_norm _).trans_eq ?_
  simp
theorem summable_doubleCoset_integral {f : G → ℂ} (h : doubleCosetNormIntegral N K f < ⊤) : Summable fun d : DoubleCoset.Quotient (N : Set G) K =>
    ((doubleCosetVolume N K d.out).toReal : ℂ)⁻¹ * ∫ k : K, f (d.out * k.1) ∂normalizedHaar K Set.univ :=
  Summable.of_norm_bounded (ENNReal.summable_toReal h.ne) term_norm
theorem quotientIntegral_sum_mul_of_continuous {ι : Type} (t : Finset ι) (c : ι → ℂ) (F : ι → G → ℂ) (hc : ∀ l, Continuous (F l))
    (hn : ∀ l, doubleCosetNormIntegral N K (F l) < ⊤) : doubleCosetIntegral N K (fun g => ∑ l ∈ t, c l * F l g) = ∑ l ∈ t, c l * doubleCosetIntegral N K (F l) := by
  simp only [doubleCosetIntegral, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun l _ => (summable_doubleCoset_integral (hn l)).mul_left (c l)]
  refine tsum_congr fun d => ?_
  by_cases hv : doubleCosetVolume N K d.out = ⊤
  · simp [hv]
  rw [integral_finsetSum _ fun l _ => (term_int (hc l) (hn l) d hv).const_mul (c l)]
  simp only [integral_const_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring
end quot
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
theorem emb_cont : Continuous (emb : LocalEvenUnitary n v → LocalOddUnitary n v) :=
  continuous_unitaryGroupOfForm_of_matrix oddFormMatrix_mul_self (by simp only [mat_emb]; exact mat_cont.matrix_fromBlocks continuous_const continuous_const continuous_const)
theorem fs_cont {X : Type} [TopologicalSpace X] {H : Type} [Group H] [TopologicalSpace H] [ContinuousMul H]
    {f : H → X} (hf : FSmooth f) : Continuous f := hf.isLocallyConstant.continuous
theorem continuous_zetaIntegrand {W : LocalOddUnitary n v → ℂ} (hW : FSmooth W) {f : LocalEvenUnitary n v → FnL n v} (hf : FSmooth f) :
    Continuous fun h => W (emb h) * f h 1 :=
  ((fs_cont hW).comp emb_cont).mul ((continuous_apply 1).comp (fs_cont (X := FnL n v) hf))
theorem ZH_eq_sum_mul_ZH {W : LocalOddUnitary n v → ℂ} (hW : FSmooth W) {ι : Type} [Fintype ι] (c : ι → ℂ) (g : LocalEvenUnitary n v → FnL n v)
    (f : ι → LocalEvenUnitary n v → FnL n v) (hf : ∀ l, FSmooth (f l)) (hn : ∀ l, zetaIntegrandNorm W (f l) < ⊤)
    (hg : ∀ h, g h 1 = ∑ l, c l * f l h 1) : EvenUnitaryZetaIntegral W g = ∑ l, c l * EvenUnitaryZetaIntegral W (f l) := by
  have : (fun h => W (emb h) * g h 1) = fun h => ∑ l ∈ Finset.univ, c l * (W (emb h) * f l h 1) := by
    funext h; rw [hg, Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
  rw [EvenUnitaryZetaIntegral, this, quotientIntegral_sum_mul_of_continuous _ c _ (fun l => continuous_zetaIntegrand hW (hf l)) hn]; rfl
end UnitaryLift.Pk
end
end
section
open Filter LocalFactorsTheory Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.Pk
open SymplecticTransfer.LocalZetaIntegrals
variable {σ : Type} [Fintype σ] {q : ℝ}
theorem tube_mono {θ θ' : ℝ} (h : θ ≤ θ') : shiftedOrthantTubeDomain σ θ' ⊆ shiftedOrthantTubeDomain σ θ := fun z hz i => by
  have := hz i; linarith
theorem neg_tube_antitone {θ θ' : ℝ} (h : θ ≤ θ') : -shiftedOrthantTubeDomain σ θ' ⊆ -shiftedOrthantTubeDomain σ θ := fun z hz => tube_mono h hz
theorem functionalEquation_of_strip_relation (hq : 1 < q) {θ η : ℝ} (hθ : θ < 1 / 2) (hη : 0 < η)
    {ZA ZB a b KN KD D u iL gD eps : (σ → ℂ) → ℂ} {c : ℂ} (hc : c ≠ 0)
    (hA : RC q (shiftedOrthantTubeDomain σ θ) ZA) (hB : RC q (-shiftedOrthantTubeDomain σ θ) ZB)
    (la : Laurent q a) (lb : Laurent q b) (lN : Laurent q KN) (lKD : Laurent q KD) (lD : Laurent q D)
    (lu : Laurent q u) (liL : Laurent q iL) (lgD : Laurent q gD) (leps : Laurent q eps)
    (hb : b ≠ 0) (heps : ∀ z, eps z ≠ 0)
    (hG : ∀ z ∈ strip σ η, b z * ZA z = a z * D z * ZB z)
    (hR : ∀ z, a z * (eps z * iL z) * KD z = c * (KN z * (b z * gD z))) :
    ∃ G, Laurent q G ∧ (∀ z : σ → ℂ, (∀ i, 1 / 2 < (z i).re) → u z * KD z * ZA z * iL z = G z) ∧
      ∀ z : σ → ℂ, (∀ i, (z i).re < -1 / 2) → u z * D z * KN z * ZB z * gD z = c⁻¹ * eps z * G z := by
  set θ' := max θ (1 / 2 - η)
  have h1 : θ ≤ θ' := le_max_left _ _
  have h2 : θ' < 1 / 2 := max_lt hθ (by linarith)
  have hS : shiftedOrthantTubeDomain σ θ' ∩ -shiftedOrthantTubeDomain σ θ' ⊆ strip σ η := by
    rw [← strip_eq]; exact strip_mono (by linarith [le_max_right θ (1 / 2 - η)])
  let Fp : (σ → ℂ) → ℂ := fun z => u z * KD z * ZA z * iL z
  let Fm : (σ → ℂ) → ℂ := fun z => c * (eps z)⁻¹ * (u z * D z * KN z * ZB z * gD z)
  have rp : RC q (shiftedOrthantTubeDomain σ θ') Fp := by
    have := ((hA.mono (tube_mono h1)).mulL hq ((lu.mul lKD).mul liL))
    refine ⟨fun z hz => ?_, ?_⟩
    · have e : Fp = fun z => u z * KD z * iL z * ZA z := funext fun z => by simp only [Fp]; ring
      rw [e]; exact this.1 z hz
    · obtain ⟨P, Q, hQ, e⟩ := this.2
      exact ⟨P, Q, hQ, fun z hz => by rw [← e z hz]; simp only [Fp]; ring⟩
  have rm : RC q (-shiftedOrthantTubeDomain σ θ') Fm := by
    have i1 := RC.inv (U := -shiftedOrthantTubeDomain σ θ') hq leps (fun h => heps 0 (congrFun h 0)) fun z _ => heps z
    have := ((hB.mono (neg_tube_antitone h1)).mulL hq ((((Laurent.const c).mul lu).mul lD).mul (lN.mul lgD))).mul i1
    refine ⟨fun z hz => ?_, ?_⟩
    · have e : Fm = fun z => c * u z * D z * (KN z * gD z) * ZB z * (eps z)⁻¹ := funext fun z => by
        simp only [Fm]; ring
      rw [e]; exact this.1 z hz
    · obtain ⟨P, Q, hQ, e⟩ := this.2
      exact ⟨P, Q, hQ, fun z hz => by rw [← e z hz]; simp only [Fm]; ring⟩
  have agree : ∀ z ∈ shiftedOrthantTubeDomain σ θ' ∩ -shiftedOrthantTubeDomain σ θ', Fp z = Fm z := by
    have o : IsOpen (shiftedOrthantTubeDomain σ θ' ∩ -shiftedOrthantTubeDomain σ θ') := by rw [← strip_eq]; exact strip_open _
    refine cancel hq (lb.mul leps) (lne hq lb leps hb fun h => heps 0 (congrFun h 0)) o
      (rp.1.mono Set.inter_subset_left) (rm.1.mono Set.inter_subset_right) fun z hz => ?_
    have g := hG z (hS hz)
    have r := hR z
    have := heps z
    have e : b z * eps z * Fm z = b z * c * (u z * D z * KN z * ZB z * gD z) := by
      simp only [Fm]; field_simp
    rw [e]; simp only [Fp]
    linear_combination (u z * KD z * eps z * iL z) * g + (u z * D z * ZB z) * r
  obtain ⟨G, lG, hp, hm⟩ := LocalFactorsTheory.tubeRat σ q θ' hq h2 Fp Fm rp.1 rm.1 rp.2 rm.2 agree
  refine ⟨G, lG, fun z hz => hp z fun i => by linarith [hz i], fun z hz => ?_⟩
  have := hm z (fun i => by show -1 / 2 + θ' < (-z i).re; rw [Complex.neg_re]; linarith [hz i])
  simp only [Fm] at this
  rw [← this]; field_simp [heps z]
end UnitaryLift.Pk
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.Pk
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
section gen
variable {A : Type} [CommRing A] [StarRing A] {n : ℕ}
def tau (a : GL (Fin n) A) : GL (Fin n) A := dSign n A * stU a
theorem dualWhittaker_eq_comp_tau (W : GL (Fin n) A → ℂ) : dualWhittakerFunction₂ W = W ∘ tau := rfl
theorem outerInvolution_mul₂ (a b : GL (Fin n) A) : stU (a * b) = stU a * stU b := by
  simp [stU, starGL_mul]
theorem outerInvolution_outerInvolution₂ (a : GL (Fin n) A) : stU (stU a) = a := by
  simp only [stU, map_starGL, starGL_starGL]
  ext i j; simp
def cS (n : ℕ) (A : Type) [CommRing A] : GL (Fin n) A := dg fun _ => (-1) ^ (n + 1)
theorem cS_eq : dSign n A * stU (dSign n A) = cS n A := by
  rw [stU, dSign, starGL_diagonalGL, map_diagonalGL₂, ← diagonalGL_mul₂, cS]
  congr 1; ext i
  have e : ((i : ℕ) + 1) + (n - ((i : ℕ) + 1) + 1) = n + 1 := by omega
  simp
  rw [← pow_add, e]
theorem cS_comm (a : GL (Fin n) A) : cS n A * a = a * cS n A := Units.ext (by
  simp only [Units.val_mul, cS, diagonalGL_val, ← smul_one_eq_diagonal, smul_mul, Matrix.one_mul]
  rw [Matrix.mul_smul, Matrix.mul_one])
theorem tau_tau (a : GL (Fin n) A) : tau (tau a) = cS n A * a := by
  rw [tau, tau, outerInvolution_mul₂, outerInvolution_outerInvolution₂, ← mul_assoc, cS_eq]
theorem cS_sq : cS n A * cS n A = 1 := by
  rw [cS, ← diagonalGL_mul₂, ← diagonalGL_one₃]; congr 1; ext i; simp [← pow_add, ← two_mul, pow_mul]
end gen
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
theorem abA_cS : abA (cS n (SemilocalCompletion v)) = 1 := by
  refine Finset.prod_eq_one fun w _ => ?_
  simp [cS, diagonalGL_val, det_diagonal]
theorem absDet_tau_tau (a : LocalSiegelLevi n v) : abA (tau (tau a)) = abA a := by rw [tau_tau, absDet_mul₂, abA_cS, one_mul]
end UnitaryLift.Pk
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.Pk
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer SymplecticTransfer.LocalZetaIntegrals
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v} {𝔉 : FamilyOverPlaces n v}
  {Λ : FunctionalsOverPlaces 𝔉}
theorem Mint_one_eq_apply_tau_of_indicator {f' : ZZ 𝔉 → LocalEvenUnitary n v → FnL n v} {F : ZZ 𝔉 → FnL n v}
    (h : ∀ z (b : Skew n (SemilocalCompletion v)), f' z ((w0 n _)⁻¹ * nH b) = open Classical in
      if ∀ i j, ‖b.1 i j‖ ≤ 1 then F z else 0) (z : ZZ 𝔉) (a : LocalSiegelLevi n v) :
    SiegelIntertwiningIntegral (f' z) 1 a = F z (tau a) := by
  classical
  have e : (fun b : Skew n (SemilocalCompletion v) => f' z ((w0 n _)⁻¹ * nH b * 1) (dSign n _ * stU a)) =
      Set.indicator {b | ∀ i j, ‖b.1 i j‖ ≤ 1} (fun _ => F z (tau a)) := by
    funext b; simp only [mul_one, h, Set.indicator, Set.mem_setOf_eq]; split_ifs <;> rfl
  rw [SiegelIntertwiningIntegral, e, integral_indicator_const _ (skew_ball_open one_pos).measurableSet, measureReal_def, matrixVolume_integral_eq_one]
  simp
theorem val_all (hF : FlatWhittakerFamilyProperties ψ 𝔉 Λ false) (hS : FlatSectionProperties ψ 𝔉 Λ false) {F0 : ZZ 𝔉 → FnL n v}
    (hF0 : F0 ∈ flatWhittakerFamilies 𝔉 Λ false) {f' : ZZ 𝔉 → LocalEvenUnitary n v → FnL n v}
    (h : ∀ z (b : Skew n (SemilocalCompletion v)), f' z ((w0 n _)⁻¹ * nH b) = open Classical in
      if ∀ i j, ‖b.1 i j‖ ≤ 1 then dualWhittakerFunction₂ (F0 z) else 0) {D : ZZ 𝔉 → ℂ} {m : ℕ} {ρ : Fin m → ZZ 𝔉 → ℂ}
    {f : Fin m → ZZ 𝔉 → LocalEvenUnitary n v → FnL n v} (hM : IsIntertwiningExpansion₂ 𝔉 Λ true f' D ρ f) (z : ZZ 𝔉) (a : LocalSiegelLevi n v) :
    ∑ l, ρ l z * f l z 1 a = D z * F0 z (cS n _ * a) := by
  obtain ⟨X, hX⟩ := hM.2.2.2 1
  have q := q1 v
  let U : Set (ZZ 𝔉) := (fun z j => z j + ((X + 3 / 2 : ℝ) : ℂ)) ⁻¹' strip _ (1 / 2)
  have hU : IsOpen U := (strip_open _).preimage (by fun_prop)
  have hn : U.Nonempty := ⟨fun _ => (-(X + 3 / 2) : ℝ), fun j => by simp⟩
  refine laurent_eq_of_eqOn_open q (LC.lsum _ fun l _ => (hM.2.2.1 l).1.mul (hS.lau _ (hM.2.2.1 l).2 1 a))
    (hM.1.mul (hF.lau _ hF0 (cS n _ * a))) hU hn (fun z hz => ?_) z
  have e1 : (fun j => (fun j => z j + ((X + 3 / 2 : ℝ) : ℂ)) j + ((-(X + 3 / 2) : ℝ) : ℂ)) = z := by
    funext j; push_cast; ring
  have := (hX (fun j => z j + ((X + 3 / 2 : ℝ) : ℂ)) (fun j => (hz j).le.trans (by norm_num)) ((-(X + 3 / 2) : ℝ))
    (by simp [dualSignReal]) 1 a).2
  rw [e1, Mint_one_eq_apply_tau_of_indicator h, dualWhittaker_eq_comp_tau, Function.comp_apply, tau_tau] at this
  exact this.symm
end UnitaryLift.Pk
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.Pk
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer SymplecticTransfer.LocalZetaIntegrals SymplecticTransfer.SphericalLaurentFactors LocalFactorsTheory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v} {𝔉 : FamilyOverPlaces n v}
  {Λ : FunctionalsOverPlaces 𝔉}
section fac
variable (𝔉) (ℓ : LTv n v)
theorem liL : Laurent (residueCardAbove v) fun z : ZZ 𝔉 => iL 𝔉 ℓ fun j => z j + 1 / 2 := by
  have : (fun z : ZZ 𝔉 => iL 𝔉 ℓ fun j => z j + 1 / 2) = fun z => ∏ j, (lf 𝔉 ℓ j).P.eval ((residueCardAbove v : ℂ) ^ (-(z j + 1 / 2))) := by
    funext z; simp only [iL, qv_placeOver_eq_qE]
  rw [this]
  exact LC.laurent_finset_prod₂ _ fun j _ => lpoly (lq (q1 v) j (-1) (-(1 / 2)) fun z => by push_cast; ring) _
theorem lgD : Laurent (residueCardAbove v) (gD 𝔉 ℓ) := by
  have : gD 𝔉 ℓ = fun z => ∏ j, (lf 𝔉 ℓ j).Pd.eval ((residueCardAbove v : ℂ) ^ (-(1 / 2 - z j))) := by
    funext z; simp only [gD, iLd, qv_placeOver_eq_qE]
  rw [this]
  exact LC.laurent_finset_prod₂ _ fun j _ => lpoly (lq (q1 v) j 1 (-(1 / 2)) fun z => by push_cast; ring) _
theorem laurent_epsilon_shift : Laurent (residueCardAbove v) fun z : ZZ 𝔉 => eps 𝔉 ℓ fun j => z j + 1 / 2 := by
  have : (fun z : ZZ 𝔉 => eps 𝔉 ℓ fun j => z j + 1 / 2) = fun z => ∏ j, (lf 𝔉 ℓ j).c *
      (residueCardAbove v : ℂ) ^ (-(((lf 𝔉 ℓ j).k : ℂ) * (z j + 1 / 2))) := by
    funext z; simp only [eps, qv_placeOver_eq_qE]
  rw [this]
  exact LC.laurent_finset_prod₂ _ fun j _ => (Laurent.const _).mul (lq (q1 v) j (-(lf 𝔉 ℓ j).k)
    (-((lf 𝔉 ℓ j).k * (1 / 2))) fun z => by push_cast; ring)
end fac
theorem line_one (hI : IwasawaProperties n v) {du f} (hS : FlatSectionProperties ψ 𝔉 Λ du) (hf : FlatSec 𝔉 Λ du f) (z : ZZ 𝔉) (s : ℂ)
    (x : LocalEvenUnitary n v) : f (fun j => z j + s) x 1 = (LocalSiegelHeight x : ℂ) ^ (boolSignComplex du * s) * f z x 1 := by
  obtain ⟨a, b, k, hk, rfl⟩ := hI.2.1 x
  rw [(hS.line f hf z s).2 a b k hk 1, one_mul, hI.2.2.2.1 a b k hk]
theorem flatSection_line_apply_one {du f} (hS : FlatSectionProperties ψ 𝔉 Λ du) (hf : FlatSec 𝔉 Λ du f) (z : ZZ 𝔉) (s : ℂ) (a : LocalSiegelLevi n v) :
    f (fun j => z j + s) 1 a = (abA a : ℂ) ^ (boolSignComplex du * s) * f z 1 a := by
  have := (hS.line f hf z s).2 1 0 1 (one_mem _) a
  rwa [map_one, siegelUnipotent_semilocal_zero, one_mul, one_mul, mul_one] at this
theorem ZH_cmb_eq_sum (hI : IwasawaProperties n v) {du} (hS : FlatSectionProperties ψ 𝔉 Λ du) {W : LocalOddUnitary n v → ℂ} (hW : FSmooth W) {y : ZZ 𝔉}
    {ι : Type} [Fintype ι] {r : ι → ZZ 𝔉 → ℂ} {f : ι → ZZ 𝔉 → LocalEvenUnitary n v → FnL n v} (hf : ∀ l, FlatSec 𝔉 Λ du (f l))
    (s : ℂ) (hn : ∀ l, zetaIntegrandNorm W (f l fun j => y j + s) < ⊤) :
    EvenUnitaryZetaIntegral W (holomorphicSectionCombination 𝔉 du y r f s) = ∑ l, r l (fun j => y j + s) * EvenUnitaryZetaIntegral W (f l fun j => y j + s) :=
  ZH_eq_sum_mul_ZH hW _ _ _ (fun l => ((hf l).1 _).2.2) hn fun h => by
    simp only [holomorphicSectionCombination, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [line_one hI hS (hf l)]; ring
theorem zetaIntegral_rational_continuous_on_tube {𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)} {θ : ℝ} (hθ : 0 ≤ θ) (h22 : LocalZetaRationality ψ 𝔉 𝒲) (hW : IsUnitaryWhittakerModel ψ 𝒲)
    (hE : OddUnitaryExponentBound 𝒲 θ) (hJ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) (hA : FlatFamilyAndSectionProperties ψ 𝔉 Λ) {du} {W} (hWm : W ∈ 𝒲) {f} (hf : FlatSec 𝔉 Λ du f) :
    RC (residueCardAbove v) (shiftedOrthantTubeDomain _ θ) fun z => EvenUnitaryZetaIntegral W (f (sgn 𝔉 du z)) := by
  obtain ⟨-, hc, P, Q, lP, lQ, e⟩ := h22 θ hθ hW hE Λ hJ hA du W hWm f hf
  obtain ⟨z0, hz0⟩ := tube_line (σ := FamilyBlockIndex 𝔉) θ 0
  exact RC.div (q1 v) lQ (fun h => (e _ hz0).1 (congrFun h _)) hc (RC.of (q1 v) lP)
    fun z hz => by rw [mul_comm]; exact (e z hz).2
end UnitaryLift.Pk
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.Pk
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer SymplecticTransfer.LocalZetaIntegrals SymplecticTransfer.SphericalLaurentFactors LocalFactorsTheory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v} {𝔉 : FamilyOverPlaces n v}
  {Λ : FunctionalsOverPlaces 𝔉}
variable (ψ 𝔉 Λ) in
def FunctionalEquationHypothesis (KN KD : ZZ 𝔉 → ℂ) (𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)) (ℓ : LTv n v) (c : ℂ) : Prop :=
  IsUnitaryWhittakerModel ψ 𝒲 ∧ (∃ θ, 0 ≤ θ ∧ θ < 1 / 2 ∧ OddUnitaryExponentBound 𝒲 θ) ∧ LocalZetaRationality ψ 𝔉 𝒲 ∧ c ≠ 0 ∧ (∀ z, eps 𝔉 ℓ z ≠ 0) ∧
    ∃ a b, IsGamma 𝔉 Λ 𝒲 a b ∧ ∀ z, a z * gN 𝔉 ℓ z * KD z = c * (KN z * (b z * gD 𝔉 ℓ z))
theorem tube_of_pos {θ : ℝ} (hθ : θ < 1 / 2) {b0 : ℝ} {y : ZZ 𝔉} (hy : ∀ j, |(y j).re| ≤ b0) {s : ℂ}
    (hs : b0 + 1 < s.re) (j) : 1 / 2 < (y j + s).re ∧ -1 / 2 + θ < (y j + s).re := by
  have := (abs_le.1 (hy j)).1; simp only [Complex.add_re]; constructor <;> linarith
theorem tube_of_neg {θ : ℝ} (hθ : θ < 1 / 2) {b0 : ℝ} {y : ZZ 𝔉} (hy : ∀ j, |(y j).re| ≤ b0) {s : ℂ}
    (hs : b0 + 1 < -s.re) (j) : (y j + s).re < -1 / 2 ∧ -1 / 2 + θ < (-(y j + s)).re := by
  have := (abs_le.1 (hy j)).2; simp only [Complex.add_re, Complex.neg_re]; constructor <;> linarith
theorem exists_laurent_zetaIdentity_sectionCombination (hI : IwasawaProperties n v) (hJ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) (hA : FlatFamilyAndSectionProperties ψ 𝔉 Λ) (hRat : StRat ψ 𝔉) {b0 : ℝ} {y : ZZ 𝔉}
    (hy : ∀ j, |(y j).re| ≤ b0) {ξ : FnL n v} (hξ : ξ ∈ WhittakerModelOverPlaces 𝔉 ψ false y) :
    ∃ D : ZZ 𝔉 → ℂ, Laurent (residueCardAbove v) D ∧ NonzeroOnDiagonalLines D ∧ ∃ (m : ℕ) (ρ : Fin m → ZZ 𝔉 → ℂ) (f : Fin m → ZZ 𝔉 → LocalEvenUnitary n v → FnL n v)
      (f' : ZZ 𝔉 → LocalEvenUnitary n v → FnL n v), (∀ l, Laurent (residueCardAbove v) (ρ l) ∧ FlatSec 𝔉 Λ false (f l)) ∧ FlatSec 𝔉 Λ true f' ∧
      (∀ z x, f' z x ≠ 0 → ∃ a b β, (∀ i j, ‖(β : Skew n (SemilocalCompletion v)).1 i j‖ ≤ 1) ∧ x = mH a * nH b * wH n _ * nH β) ∧
      ∀ u KN KD : ZZ 𝔉 → ℂ, Laurent (residueCardAbove v) u → Laurent (residueCardAbove v) KN → Laurent (residueCardAbove v) KD →
        (∀ s, holomorphicSectionCombination 𝔉 false y (fun l z => u z * KD z * ρ l z) f s 1 =
          (u (fun j => y j + s) * KD (fun j => y j + s) * D (fun j => y j + s)) • ξ) ∧
        ∀ 𝒲 ℓ c, FunctionalEquationHypothesis ψ 𝔉 Λ KN KD 𝒲 ℓ c → ∀ W ∈ 𝒲, ∃ R, IsLaurentPolynomialInPower (residueCardAbove v) R ∧ ZId 𝔉 ℓ y b0 c⁻¹ 1 1
          (holomorphicSectionCombination 𝔉 false y (fun l z => u z * KD z * ρ l z) f)
          (holomorphicSectionCombination 𝔉 true y (fun _ : Fin 1 => fun z => u z * D z * KN z) fun _ => f') W R := by
  have q := q1 v
  have gp := (hA false).1.good y
  have hξ' : rt (cS n _) ξ ∈ WhittakerModelOverPlaces 𝔉 ψ false y := gp.rinv _ _ hξ
  obtain ⟨F0, hF0, hF0y⟩ := (hA false).1.surj y _ hξ'
  have hF1 : (fun z => dualWhittakerFunction₂ (F0 z)) ∈ flatWhittakerFamilies 𝔉 Λ true := (hA false).1.dual F0 hF0
  obtain ⟨f', hf', hopn, hsupp⟩ := (hA true).2.opn _ hF1
  obtain ⟨D, m, ρ, f, hM⟩ := hRat Λ hA true f' hf'
  have hf : ∀ l, FlatSec 𝔉 Λ false (f l) := fun l => (hM.2.2.1 l).2
  refine ⟨D, hM.1, hM.2.1, m, ρ, f, f', hM.2.2.1, hf', hsupp, fun u KN KD lu lN lK => ⟨fun s => ?_, ?_⟩⟩
  · rw [sectionCombination_one hI]
    funext a
    have v1 := val_all (hA false).1 (hA false).2 hF0 hopn hM (fun j => y j + s) a
    have l1 : ∀ l, f l (fun j => y j + s) 1 a = (abA a : ℂ) ^ s * f l y 1 a := fun l => by
      rw [flatSection_line_apply_one (hA false).2 (hf l)]; simp [boolSignComplex]
    have l2 : F0 (fun j => y j + s) (cS n _ * a) = (abA (cS n _ * a) : ℂ) ^ s * F0 y (cS n _ * a) := by
      have := (hA false).1.line F0 hF0 y s (cS n _ * a); simpa [boolSignComplex] using this
    rw [l2, absDet_mul₂, abA_cS, one_mul, hF0y, rightTranslate_apply₂, cS_comm, mul_assoc, cS_sq, mul_one] at v1
    simp only [l1] at v1
    have h0 : (abA a : ℂ) ^ s ≠ 0 := by
      simp [Complex.cpow_eq_zero_iff, (absDet_pos₄ a).ne']
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine mul_left_cancel₀ h0 ?_
    rw [Finset.mul_sum]
    calc ∑ l, (abA a : ℂ) ^ s * (u (fun j => y j + s) * KD (fun j => y j + s) * ρ l (fun j => y j + s) * f l y 1 a)
        = u (fun j => y j + s) * KD (fun j => y j + s) * ∑ l, ρ l (fun j => y j + s) * ((abA a : ℂ) ^ s * f l y 1 a) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
      _ = _ := by rw [v1]; ring
  · rintro 𝒲 ℓ c ⟨hW, ⟨θ, hθ0, hθ, hE⟩, h22, hc, heps, a, b, hG, hR⟩ W hWm
    have hWs : FSmooth W := hW.1.2.2.1 W hWm
    obtain ⟨la, lb, nzb, η, hη, HG⟩ := hG
    have r0 : ∀ l, RC (residueCardAbove v) (shiftedOrthantTubeDomain _ θ) fun z => EvenUnitaryZetaIntegral W (f l z) := fun l => by
      have := zetaIntegral_rational_continuous_on_tube hθ0 h22 hW hE hJ hA hWm (hf l); simpa [sgn] using this
    have rA : RC (residueCardAbove v) (shiftedOrthantTubeDomain _ θ) fun z => ∑ l, ρ l z * EvenUnitaryZetaIntegral W (f l z) :=
      RC.sum q _ fun l => RC.mulL q (hM.2.2.1 l).1 (r0 l)
    have rB : RC (residueCardAbove v) (-shiftedOrthantTubeDomain _ θ) fun z => EvenUnitaryZetaIntegral W (f' z) := by
      have := RC.neg q (zetaIntegral_rational_continuous_on_tube hθ0 h22 hW hE hJ hA hWm hf')
      simpa [sgn] using this
    have hGs : ∀ z ∈ strip (FamilyBlockIndex 𝔉) η, b z * (∑ l, ρ l z * EvenUnitaryZetaIntegral W (f l z)) = a z * D z * EvenUnitaryZetaIntegral W (f' z) :=
      fun z hz => HG W hWm f' D m ρ f hf' hM z hz
    have hR' : ∀ z, a z * ((eps 𝔉 ℓ fun j => z j + 1 / 2) * iL 𝔉 ℓ fun j => z j + 1 / 2) * KD z =
        c * (KN z * (b z * gD 𝔉 ℓ z)) := hR
    obtain ⟨G, lG, hp, hm⟩ := functionalEquation_of_strip_relation (ZA := fun z => ∑ l, ρ l z * EvenUnitaryZetaIntegral W (f l z)) (ZB := fun z => EvenUnitaryZetaIntegral W (f' z))
      (iL := fun z => iL 𝔉 ℓ fun j => z j + 1 / 2) (eps := fun z => eps 𝔉 ℓ fun j => z j + 1 / 2)
      q hθ hη hc rA rB la lb lN lK hM.1 lu (liL 𝔉 ℓ) (lgD 𝔉 ℓ) (laurent_epsilon_shift 𝔉 ℓ) (ne_zero_of_nonzeroOnDiagonalLines nzb) (fun z => heps _) hGs hR'
    refine ⟨fun s => G fun j => y j + s, LF.line q lG y, fun s hs => ?_, fun s hs => ?_⟩
    · have hn : ∀ l, zetaIntegrandNorm W (f l fun j => y j + s) < ⊤ := fun l =>
        (h22 θ hθ0 hW hE Λ hJ hA false W hWm (f l) (hf l)).1 _ fun j => (tube_of_pos hθ hy hs j).2
      have e : (fun j => s + 1 / 2 + y j) = fun j => (fun j => y j + s) j + 1 / 2 := by funext j; ring
      rw [ZH_cmb_eq_sum hI (hA false).2 hWs hf s hn, Pi.one_apply, one_mul, e]
      show _ = G _
      rw [← hp _ fun j => (tube_of_pos hθ hy hs j).1]
      simp only [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by ring
    · have hn : ∀ l : Fin 1, zetaIntegrandNorm W (f' fun j => y j + s) < ⊤ := fun _ => by
        refine (h22 θ hθ0 hW hE Λ hJ hA true W hWm f' hf').1 (fun j => y j + s) fun j => ?_
        have := (tube_of_neg hθ hy hs j).2; simpa [sgn] using this
      rw [ZH_cmb_eq_sum hI (hA true).2 hWs (fun _ => hf') s hn, Pi.one_apply, one_mul, Fin.sum_univ_one]
      have e1 : (fun j => 1 / 2 - s - y j) = fun j => 1 / 2 - (fun j => y j + s) j := by funext j; ring
      have e2 : (fun j => s + 1 / 2 + y j) = fun j => (fun j => y j + s) j + 1 / 2 := by funext j; ring
      rw [e1, e2, ← hm _ fun j => (tube_of_neg hθ hy hs j).1]
      rfl
end UnitaryLift.Pk
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.Pk
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer SymplecticTransfer.LocalZetaIntegrals LocalFactorsTheory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v} {𝔉 : FamilyOverPlaces n v}
  {Λ : FunctionalsOverPlaces 𝔉}
theorem lc_int {W : LocalOddUnitary n v → ℂ} (hW : FSmooth W) {F : LocalEvenUnitary n v → FnL n v} (hF : FSmooth F) :
    IsLocallyConstant fun h : LocalEvenUnitary n v => W (emb h) * F h 1 :=
  ((hW.isLocallyConstant.comp_continuous emb_cont)).mul (hF.isLocallyConstant.comp fun G => G 1)
theorem zetaIntegral_rightTranslate_invariant (hIw : IwasawaProperties n v) {W : LocalOddUnitary n v → ℂ} (hW : FSmooth W) (hWh : IsUnitaryWhittakerFunction ψ W)
    {P : Submodule ℂ (FnL n v)} {F : LocalEvenUnitary n v → FnL n v} {s0 : ℂ} (hF : IsSec P s0 F) (hs0 : s0 = 0)
    (hP : ∀ W' ∈ P, WhL ψ W') (x : LocalEvenUnitary n v) :
    zetaIntegrandNorm (rt (emb x) W) (rt x F) = zetaIntegrandNorm W F ∧ (zetaIntegrandNorm W F < ⊤ → EvenUnitaryZetaIntegral (rt (emb x) W) (rt x F) = EvenUnitaryZetaIntegral W F) := by
  subst hs0
  have hN : ∀ y ∈ EvenUnitaryBorelRadical n (SemilocalCompletion v), ∀ h, W (emb (y * h)) * F (y * h) 1 = W (emb h) * F h 1 := by
    intro y hy h
    obtain ⟨u, b, hu, rfl⟩ := mem_evenUnitaryBorelRadical_iff.1 hy
    rw [map_mul, hWh _ (emb_mem_oddUnitaryBorelRadical_iff.2 hy), whittakerArg_emb_siegelLevi_mul_unipotent, hF.2.1 u b h]
    have := hP _ (hF.1 h) u hu 1
    simp only [mul_one] at this
    simp only [Pi.smul_apply, smul_eq_mul, SymplecticTransfer.rt, one_mul, absDet_eq_one_of_unitriangular hu, Complex.ofReal_one, Complex.one_cpow, this]
    have := semilocalAddChar_ne_zero (ψ := ψ) (supA u.val)
    field_simp
  have key := (hIw.2.2.2.2 _ (lc_int hW hF.2.2) hN).2.2 x
  have e : (fun h => rt (emb x) W (emb h) * rt x F h 1) = rt x (fun h => W (emb h) * F h 1) := by
    funext h; simp [SymplecticTransfer.rt, map_mul]
  exact ⟨by unfold zetaIntegrandNorm; rw [e]; exact key.1, fun hn => by unfold EvenUnitaryZetaIntegral; rw [e]; exact key.2 hn⟩
theorem evenUnitaryZetaIntegral_congr {W : LocalOddUnitary n v → ℂ} {f g : LocalEvenUnitary n v → FnL n v} (h : ∀ x, f x 1 = g x 1) : EvenUnitaryZetaIntegral W f = EvenUnitaryZetaIntegral W g := by
  unfold EvenUnitaryZetaIntegral; simp only [h]
theorem zetaIntegrandNorm_congr₂ {W : LocalOddUnitary n v → ℂ} {f g : LocalEvenUnitary n v → FnL n v} (h : ∀ x, f x 1 = g x 1) : zetaIntegrandNorm W f = zetaIntegrandNorm W g := by
  unfold zetaIntegrandNorm; simp only [h]
theorem evenUnitaryZetaIntegral_smul (W : LocalOddUnitary n v → ℂ) (c : ℂ) (f : LocalEvenUnitary n v → FnL n v) : EvenUnitaryZetaIntegral W (c • f) = c * EvenUnitaryZetaIntegral W f := by
  simp only [EvenUnitaryZetaIntegral, doubleCosetIntegral, Pi.smul_apply, smul_eq_mul, ← tsum_mul_left]
  refine tsum_congr fun d => ?_
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  congr 1; funext k; ring
theorem cpow_cancel {x : ℝ} (hx : 0 < x) (w : ℂ) : (x : ℂ) ^ (-w) * (x : ℂ) ^ w = 1 := by
  rw [Complex.cpow_neg, inv_mul_cancel₀]; simp [Complex.cpow_eq_zero_iff, hx.ne']
theorem cpow_mulR {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (w : ℂ) : ((x * y : ℝ) : ℂ) ^ w = (x : ℂ) ^ w * (y : ℂ) ^ w := by
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hx hy]
theorem cmb_apply_eq_cpow_mul_sum (hI : IwasawaProperties n v) {du} (hS : FlatSectionProperties ψ 𝔉 Λ du) {y : ZZ 𝔉} {ι : Type} [Fintype ι]
    {r : ι → ZZ 𝔉 → ℂ} {f : ι → ZZ 𝔉 → LocalEvenUnitary n v → FnL n v} (hf : ∀ l, FlatSec 𝔉 Λ du (f l)) (s : ℂ) (h : LocalEvenUnitary n v)
    (a : LocalSiegelLevi n v) : holomorphicSectionCombination 𝔉 du y r f s h a =
      (abA a : ℂ) ^ (-(boolSignComplex du * s)) * ∑ l, r l (fun j => y j + s) * f l (fun j => y j + s) h a := by
  obtain ⟨a', b, k, hk, rfl⟩ := hI.2.1 h
  simp only [holomorphicSectionCombination, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, hI.2.2.2.1 a' b k hk]
  simp only [(hS.line _ (hf _) y s).2 a' b k hk a, absDet_mul₂, cpow_mulR (absDet_pos₄ a).le (absDet_pos₄ a').le, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have := cpow_cancel (absDet_pos₄ a) (boolSignComplex du * s)
  linear_combination (-(r l fun j => y j + s) * (abA a' : ℂ) ^ (boolSignComplex du * s) * f l y (mH a' * nH b * k) a) * this
theorem cmb_apply_one_eq_sum (hI : IwasawaProperties n v) {du} (hS : FlatSectionProperties ψ 𝔉 Λ du) {y : ZZ 𝔉} {ι : Type} [Fintype ι]
    {r : ι → ZZ 𝔉 → ℂ} {f : ι → ZZ 𝔉 → LocalEvenUnitary n v → FnL n v} (hf : ∀ l, FlatSec 𝔉 Λ du (f l)) (s : ℂ) (h : LocalEvenUnitary n v) :
    holomorphicSectionCombination 𝔉 du y r f s h 1 = (∑ l, r l (fun j => y j + s) • f l (fun j => y j + s)) h 1 := by
  rw [cmb_apply_eq_cpow_mul_sum hI hS hf]; simp
theorem smul_cmb {du} {y : ZZ 𝔉} {ι : Type} [Fintype ι] (κ : ℂ) (r : ι → ZZ 𝔉 → ℂ)
    (f : ι → ZZ 𝔉 → LocalEvenUnitary n v → FnL n v) (s : ℂ) :
    κ • holomorphicSectionCombination 𝔉 du y r f s = holomorphicSectionCombination 𝔉 du y (fun l z => κ * r l z) f s := by
  funext x; simp only [holomorphicSectionCombination, Pi.smul_apply, Finset.smul_sum, smul_smul]
  exact Finset.sum_congr rfl fun l _ => by congr 1; ring
theorem exists_rt_cmb_eq_cmb (hI : IwasawaProperties n v) {du} (hS : FlatSectionProperties ψ 𝔉 Λ du) {y : ZZ 𝔉} {ι : Type} [Fintype ι]
    {r : ι → ZZ 𝔉 → ℂ} (hr : ∀ l, Laurent (residueCardAbove v) (r l)) {f : ι → ZZ 𝔉 → LocalEvenUnitary n v → FnL n v}
    (hf : ∀ l, FlatSec 𝔉 Λ du (f l)) (x : LocalEvenUnitary n v) : ∃ (m : ι → ℕ) (r' : (Σ l, Fin (m l)) → ZZ 𝔉 → ℂ)
      (f' : (Σ l, Fin (m l)) → ZZ 𝔉 → LocalEvenUnitary n v → FnL n v), (∀ i, Laurent (residueCardAbove v) (r' i) ∧ FlatSec 𝔉 Λ du (f' i)) ∧
      ∀ s, rt x (holomorphicSectionCombination 𝔉 du y r f s) = holomorphicSectionCombination 𝔉 du y r' f' s := by
  choose m ρ g hg e using fun l => hS.tr (f l) (hf l) x
  refine ⟨m, fun i z => r i.1 z * ρ i.1 i.2 z, fun i => g i.1 i.2,
    fun i => ⟨(hr i.1).mul (hg i.1 i.2).1, (hg i.1 i.2).2⟩, fun s => ?_⟩
  funext h a
  rw [rightTranslate_apply₂, cmb_apply_eq_cpow_mul_sum hI hS hf, cmb_apply_eq_cpow_mul_sum hI hS (f := fun i : (Σ l, Fin (m l)) => g i.1 i.2) fun i => (hg i.1 i.2).2]
  congr 1
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun l _ => ?_
  have := congrFun (congrFun (e l (fun j => y j + s)) h) a
  simp only [rightTranslate_apply₂, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
  rw [this, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring
theorem ZH_rt_cmb_eq_ZH_cmb (hI : IwasawaProperties n v) {du} (hF : FlatWhittakerFamilyProperties ψ 𝔉 Λ du) (hS : FlatSectionProperties ψ 𝔉 Λ du) {W : LocalOddUnitary n v → ℂ}
    (hW : FSmooth W) (hWh : IsUnitaryWhittakerFunction ψ W) {y : ZZ 𝔉} {ι : Type} [Fintype ι] {r : ι → ZZ 𝔉 → ℂ}
    {f : ι → ZZ 𝔉 → LocalEvenUnitary n v → FnL n v} (hf : ∀ l, FlatSec 𝔉 Λ du (f l)) (s : ℂ)
    (hn : ∀ l, zetaIntegrandNorm W (f l fun j => y j + s) < ⊤) (x : LocalEvenUnitary n v) :
    EvenUnitaryZetaIntegral (rt (emb x) W) (rt x (holomorphicSectionCombination 𝔉 du y r f s)) = EvenUnitaryZetaIntegral W (holomorphicSectionCombination 𝔉 du y r f s) := by
  have sec : ∀ l, IsSec (WhittakerModelOverPlaces 𝔉 ψ du fun j => y j + s) 0 (f l fun j => y j + s) := fun l => hS.mem _ (hf l) _
  have wh := (hF.good fun j => y j + s).wh
  have z2 := fun l => zetaIntegral_rightTranslate_invariant hI hW hWh (sec l) rfl wh x
  rw [evenUnitaryZetaIntegral_congr (g := rt x (∑ l, r l (fun j => y j + s) • f l fun j => y j + s)) fun h => by
      simp only [rightTranslate_apply₂]; exact cmb_apply_one_eq_sum hI hS hf s _,
    evenUnitaryZetaIntegral_congr (g := ∑ l, r l (fun j => y j + s) • f l fun j => y j + s) (cmb_apply_one_eq_sum hI hS hf s)]
  rw [ZH_eq_sum_mul_ZH (hW.rt _) (fun l => r l fun j => y j + s) _ (fun l => rt x (f l fun j => y j + s)) (fun l => ((sec l).2.2).rt x)
      (fun l => by rw [(z2 l).1]; exact hn l) fun h => by simp [rightTranslate_apply₂],
    ZH_eq_sum_mul_ZH hW (fun l => r l fun j => y j + s) _ (fun l => f l fun j => y j + s) (fun l => (sec l).2.2) hn fun h => by simp]
  exact Finset.sum_congr rfl fun l _ => by rw [(z2 l).2 (hn l)]
end UnitaryLift.Pk
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.Pk
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer SymplecticTransfer.LocalZetaIntegrals LocalFactorsTheory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v} {𝔉 : FamilyOverPlaces n v}
  {Λ : FunctionalsOverPlaces 𝔉}
theorem ht_half (a : LocalSiegelLevi n v) (s : ℂ) :
    ((abA a : ℂ) ^ (-((n : ℂ) / 2))) * (abA a : ℂ) ^ (s + (n : ℂ) / 2) = (abA a : ℂ) ^ s := by
  have h0 : ((abA a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (absDet_pos₄ a).ne'
  rw [Complex.cpow_add _ _ h0, mul_comm, mul_assoc, mul_comm _ ((abA a : ℂ) ^ (-((n : ℂ) / 2))), cpow_cancel (absDet_pos₄ a),
    mul_one]
theorem laurent1_const_mul {q : ℝ} (κ : ℂ) {R : ℂ → ℂ} (h : IsLaurentPolynomialInPower q R) : IsLaurentPolynomialInPower q fun s => κ * R s := by
  obtain ⟨P, N, h⟩ := h
  exact ⟨Polynomial.C κ * P, N, fun s => by rw [Polynomial.eval_mul, Polynomial.eval_C, ← h s]; ring⟩
theorem trans (hI : IwasawaProperties n v) (hJ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) (hA : FlatFamilyAndSectionProperties ψ 𝔉 Λ) {b0 : ℝ} {y : ZZ 𝔉} (hy : ∀ j, |(y j).re| ≤ b0)
    {ιA ιB : Type} [Fintype ιA] [Fintype ιB] {rA : ιA → ZZ 𝔉 → ℂ} {fl : ιA → ZZ 𝔉 → LocalEvenUnitary n v → FnL n v}
    {rB : ιB → ZZ 𝔉 → ℂ} {fr : ιB → ZZ 𝔉 → LocalEvenUnitary n v → FnL n v}
    (hA' : ∀ l, Laurent (residueCardAbove v) (rA l) ∧ FlatSec 𝔉 Λ false (fl l))
    (hB' : ∀ l, Laurent (residueCardAbove v) (rB l) ∧ FlatSec 𝔉 Λ true (fr l)) {KN KD : ZZ 𝔉 → ℂ} {ℓA ℓB : ℂ → ℂ}
    (hFE : ∀ 𝒲 ℓ c, FunctionalEquationHypothesis ψ 𝔉 Λ KN KD 𝒲 ℓ c → ∀ W ∈ 𝒲, ∃ R, IsLaurentPolynomialInPower (residueCardAbove v) R ∧
      ZId 𝔉 ℓ y b0 c⁻¹ ℓA ℓB (holomorphicSectionCombination 𝔉 false y rA fl) (holomorphicSectionCombination 𝔉 true y rB fr) W R)
    {P : ℂ → ℂ} {ξ : FnL n v} (hv : ∀ s : ℂ, b0 + 1 < s.re → holomorphicSectionCombination 𝔉 false y rA fl s 1 = P s • ξ) (a : LocalSiegelLevi n v) :
    ∃ fA fB : ℂ → LocalEvenUnitary n v → FnL n v, HolSec (WhittakerModelOverPlaces 𝔉 ψ false y) b0 1 fA ∧ HolSec (WhittakerModelOverPlaces 𝔉 ψ true y) b0 (-1) fB ∧
      (∀ s : ℂ, b0 + 1 < s.re → fA s 1 = (P s * (abA a : ℂ) ^ s) • rt a ξ) ∧
      (∀ s x, fB s x ≠ 0 → holomorphicSectionCombination 𝔉 true y rB fr s (x * mH a) ≠ 0) ∧
      ∀ 𝒲 ℓ c, FunctionalEquationHypothesis ψ 𝔉 Λ KN KD 𝒲 ℓ c → ∀ W ∈ 𝒲, ∃ R, IsLaurentPolynomialInPower (residueCardAbove v) R ∧ ZId 𝔉 ℓ y b0 c⁻¹ ℓA ℓB fA fB W R := by
  set κ : ℂ := (abA a : ℂ) ^ (-((n : ℂ) / 2))
  set x := mH a
  obtain ⟨mA, rA', fA', hA'', eA⟩ := exists_rt_cmb_eq_cmb hI (hA false).2 (fun l => (hA' l).1) (fun l => (hA' l).2) x
  obtain ⟨mB, rB', fB', hB'', eB⟩ := exists_rt_cmb_eq_cmb hI (hA true).2 (fun l => (hB' l).1) (fun l => (hB' l).2) x
  have hlA := holomorphicSectionCombination_isHolomorphic (r := fun l z => κ * rA' l z) hI isOpen_evenIntegralSubgroup isCompact_evenIntegralSubgroup (hA false).1 (hA false).2 hy
    (fun l => (Laurent.const κ).mul (hA'' l).1) fun l => (hA'' l).2
  have hlB := holomorphicSectionCombination_isHolomorphic (r := fun l z => κ * rB' l z) hI isOpen_evenIntegralSubgroup isCompact_evenIntegralSubgroup (hA true).1 (hA true).2 hy
    (fun l => (Laurent.const κ).mul (hB'' l).1) fun l => (hB'' l).2
  have fA_eq : ∀ s, holomorphicSectionCombination 𝔉 false y (fun l z => κ * rA' l z) fA' s = κ • rt x (holomorphicSectionCombination 𝔉 false y rA fl s) := fun s => by
    rw [eA, smul_cmb]
  have fB_eq : ∀ s, holomorphicSectionCombination 𝔉 true y (fun l z => κ * rB' l z) fB' s = κ • rt x (holomorphicSectionCombination 𝔉 true y rB fr s) := fun s => by
    rw [eB, smul_cmb]
  refine ⟨_, _, hlA, hlB, fun s hs => ?_, fun s x' hx => ?_, ?_⟩
  · have hsec := (holomorphicSectionCombination_isHolomorphic (r := rA) hI isOpen_evenIntegralSubgroup isCompact_evenIntegralSubgroup (hA false).1 (hA false).2 hy (fun l => (hA' l).1)
      fun l => (hA' l).2).1 s (by simpa [boolSignInt] using hs)
    have := hsec.2.1 a 0 1
    rw [siegelUnipotent_semilocal_zero, mul_one, mul_one, hv s hs] at this
    rw [fA_eq, Pi.smul_apply, rightTranslate_apply₂, one_mul, this, smul_smul, rightTranslate_smul, smul_smul, intCast_boolSignInt]
    congr 1
    simp only [boolSignComplex, Bool.false_eq_true, if_false, one_mul]
    rw [show κ * (abA a : ℂ) ^ (s + (n : ℂ) / 2) * P s = P s * (κ * (abA a : ℂ) ^ (s + (n : ℂ) / 2)) by ring, ht_half]
  · rw [fB_eq] at hx
    intro h; apply hx; simp [rightTranslate_apply₂, h]
  · rintro 𝒲 ℓ c hF W hW
    obtain ⟨hWM, ⟨θ, hθ0, hθ, hE⟩, h22, -⟩ := id hF
    set W' := rt (emb x)⁻¹ W
    have hW' : W' ∈ 𝒲 := hWM.1.1 _ W hW
    have e' : rt (emb x) W' = W := by simp [W']
    obtain ⟨R, lR, h1, h2⟩ := hFE 𝒲 ℓ c hF W' hW'
    have sm := hWM.1.2.2.1 W' hW'
    have wh := hWM.2.1 W' hW'
    refine ⟨fun s => κ * R s, laurent1_const_mul κ lR, fun s hs => ?_, fun s hs => ?_⟩
    · have hn : ∀ l, zetaIntegrandNorm W' (fl l fun j => y j + s) < ⊤ := fun l =>
        (h22 θ hθ0 hWM hE Λ hJ hA false W' hW' (fl l) (hA' l).2).1 _ fun j => (tube_of_pos hθ hy hs j).2
      rw [fA_eq, evenUnitaryZetaIntegral_smul, ← e', ZH_rt_cmb_eq_ZH_cmb hI (hA false).1 (hA false).2 sm wh (fun l => (hA' l).2) s hn]
      show _ = κ * R s
      rw [← h1 s hs]; ring
    · have hn : ∀ l, zetaIntegrandNorm W' (fr l fun j => y j + s) < ⊤ := fun l => by
        refine (h22 θ hθ0 hWM hE Λ hJ hA true W' hW' (fr l) (hB' l).2).1 (fun j => y j + s) fun j => ?_
        have := (tube_of_neg hθ hy hs j).2; simpa [sgn] using this
      rw [fB_eq, evenUnitaryZetaIntegral_smul, ← e', ZH_rt_cmb_eq_ZH_cmb hI (hA true).1 (hA true).2 sm wh (fun l => (hB' l).2) s hn]
      have := h2 s hs
      linear_combination κ * this
end UnitaryLift.Pk
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.Pk
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer SymplecticTransfer.LocalZetaIntegrals LocalFactorsTheory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v} {𝔉 : FamilyOverPlaces n v}
  {Λ : FunctionalsOverPlaces 𝔉}
theorem rt_tensorOverPlaces₂ (g : ∀ w : Ov v, GL (Fin n) (Fv E w.1) → ℂ) (a : LocalSiegelLevi n v) :
    rt a (tensorOverPlaces g) = tensorOverPlaces fun w => rt (gw w a) (g w) := by
  funext b; simp [tensorOverPlaces, rightTranslate_apply₂, map_mul]
theorem exists_bound_skewConj_entries (a : LocalSiegelLevi n v) : ∃ R : ℝ, ∀ β : Skew n (SemilocalCompletion v), (∀ i j, ‖β.1 i j‖ ≤ 1) →
    ∀ i j, ‖(skC a.val β).1 i j‖ ≤ R := by
  set M : ℝ := 1 + ∑ i, ∑ j, ‖a.val i j‖
  have hM : ∀ i j, ‖a.val i j‖ ≤ M := fun i j => by
    have := Finset.single_le_sum (f := fun j => ‖a.val i j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
    have := Finset.single_le_sum (f := fun i => ∑ j, ‖a.val i j‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (Finset.mem_univ i)
    linarith
  have M0 : 0 ≤ M := by positivity
  refine ⟨M * 1 * M, fun β hβ i j => ?_⟩
  rw [skewCongruence_val]
  exact norm_semilocal_matrix_mul_apply_le (mul_nonneg M0 zero_le_one) M0 (norm_semilocal_matrix_mul_apply_le M0 zero_le_one hM hβ)
    (fun i j => by rw [conjTranspose_apply, norm_star]; exact hM _ _) i j
theorem exists_bigCell_bounded_of_mul_siegelLevi (a : LocalSiegelLevi n v) : ∃ R : ℝ, ∀ x : LocalEvenUnitary n v, (∃ a' b β, (∀ i j, ‖(β : Skew n (SemilocalCompletion v)).1 i j‖ ≤ 1) ∧
    x * mH a = mH a' * nH b * wH n _ * nH β) →
    ∃ a' b β, (∀ i j, ‖(β : Skew n (SemilocalCompletion v)).1 i j‖ ≤ R) ∧ x = mH a' * nH b * wH n _ * nH β := by
  obtain ⟨R, hR⟩ := exists_bound_skewConj_entries a
  refine ⟨R, fun x ⟨a', b, β, hβ, h⟩ => ⟨a' * invConjTranspose a⁻¹, skC ((invConjTranspose a⁻¹)⁻¹).val b, skC a.val β, hR β hβ, ?_⟩⟩
  calc x = (x * mH a) * (mH a)⁻¹ := by group
    _ = mH a' * nH b * wH n _ * (nH β * mH a⁻¹) := by rw [h, map_inv]; group
    _ = _ := by
      rw [evenUnipotent_mul_evenLevi, inv_inv, ← mul_assoc, mul_assoc _ (wH n _), wH_mul_evenLevi, ← mul_assoc, mul_assoc _ (nH b),
        evenUnipotent_mul_evenLevi, ← mul_assoc, ← map_mul]
end UnitaryLift.Pk
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.Pk
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer SymplecticTransfer.LocalZetaIntegrals LocalFactorsTheory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v} {𝔉 : FamilyOverPlaces n v}
  {Λ : FunctionalsOverPlaces 𝔉}
theorem pure_gens (hA : FlatFamilyAndSectionProperties ψ 𝔉 Λ) (y : ZZ 𝔉) : ∃ G : Finset (∀ w : Ov v, GL (Fin n) (Fv E w.1) → ℂ),
    (∀ g ∈ G, ∀ w, g w ∈ (𝔉 w).FamilyWhittakerModel (ψ w) (zc y w)) ∧
    WhittakerModelOverPlaces 𝔉 ψ false y ≤ Submodule.span ℂ {W | ∃ g ∈ G, ∃ a : LocalSiegelLevi n v, W = rt a (tensorOverPlaces g)} := by
  classical
  obtain ⟨S, hS⟩ := ((hA false).1.good y).fg
  set Pu := {g : ∀ w : Ov v, GL (Fin n) (Fv E w.1) → ℂ | ∀ w, g w ∈ (𝔉 w).FamilyWhittakerModel (ψ w) (zc y w)}
  have h1 : ∀ W' ∈ S, ∃ G : Finset (∀ w : Ov v, GL (Fin n) (Fv E w.1) → ℂ), ↑G ⊆ Pu ∧
      W' ∈ Submodule.span ℂ (tensorOverPlaces '' (G : Set _)) := by
    intro W' hW'
    have hP : W' ∈ WhittakerModelOverPlaces 𝔉 ψ false y := by
      rw [← hS]; exact Submodule.subset_span ⟨1, W', hW', (rightTranslate_one₃ _).symm⟩
    have : W' ∈ Submodule.span ℂ (tensorOverPlaces '' Pu) := hP
    obtain ⟨T, hT, hmem⟩ := Submodule.mem_span_finite_of_mem_span this
    obtain ⟨G, hG, rfl⟩ := Finset.subset_set_image_iff.1 hT
    exact ⟨G, hG, by simpa [Finset.coe_image] using hmem⟩
  choose G hG using h1
  refine ⟨S.attach.biUnion fun W' => G W'.1 W'.2, fun g hg => ?_, ?_⟩
  · obtain ⟨W', -, hg⟩ := Finset.mem_biUnion.1 hg
    exact hG W'.1 W'.2 |>.1 hg
  · rw [← hS, Submodule.span_le]
    rintro _ ⟨a, W', hW', rfl⟩
    suffices key : ∀ W ∈ Submodule.span ℂ (tensorOverPlaces '' (G W' hW' : Set _)), rt a W ∈
        Submodule.span ℂ {W | ∃ g ∈ S.attach.biUnion (fun W' => G W'.1 W'.2), ∃ a : LocalSiegelLevi n v, W = rt a (tensorOverPlaces g)} from
      key W' (hG W' hW').2
    intro W hW
    induction hW using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, hg, rfl⟩ := hx
      exact Submodule.subset_span ⟨g, Finset.mem_biUnion.2 ⟨⟨W', hW'⟩, Finset.mem_attach _ _, hg⟩, a, rfl⟩
    | zero => simp only [translate_eq_zero_iff.2 rfl]; exact zero_mem _
    | add x y _ _ hx hy => rw [rightTranslate_add]; exact add_mem hx hy
    | smul c x _ hx => rw [rightTranslate_smul]; exact Submodule.smul_mem _ c hx
theorem badPack (hI : IwasawaProperties n v) (hJ : IsJacquetFunctionalOverPlaces 𝔉 ψ Λ) (hA : FlatFamilyAndSectionProperties ψ 𝔉 Λ) (hRat : StRat ψ 𝔉) {b0 : ℝ} {y : ZZ 𝔉}
    (hy : ∀ j, |(y j).re| ≤ b0) {KN KD : ZZ 𝔉 → ℂ} (lN : Laurent (residueCardAbove v) KN) (lK : Laurent (residueCardAbove v) KD) (nK : NonzeroOnDiagonalLines KD) :
    ∃ p : ℂ → ℂ, IsLaurentPolynomialInPower (residueCardAbove v) p ∧ p ≠ 0 ∧ ∃ G : Finset (∀ w : Ov v, GL (Fin n) (Fv E w.1) → ℂ),
      (∀ g ∈ G, ∀ w, g w ∈ (𝔉 w).FamilyWhittakerModel (ψ w) (zc y w)) ∧
      WhittakerModelOverPlaces 𝔉 ψ false y ≤ Submodule.span ℂ {W | ∃ g ∈ G, ∃ a : LocalSiegelLevi n v, W = rt a (tensorOverPlaces g)} ∧
      ∀ g ∈ G, ∀ a : LocalSiegelLevi n v, ∃ fA fB : ℂ → LocalEvenUnitary n v → FnL n v, HolSec (WhittakerModelOverPlaces 𝔉 ψ false y) b0 1 fA ∧
        HolSec (WhittakerModelOverPlaces 𝔉 ψ true y) b0 (-1) fB ∧
        (∀ s : ℂ, b0 + 1 < s.re → fA s 1 = (p s * (abA a : ℂ) ^ s) • tensorOverPlaces fun w => rt (gw w a) (g w)) ∧
        (∃ R : ℝ, ∀ s x, fB s x ≠ 0 → ∃ a b β, (∀ i j, ‖(β : Skew n (SemilocalCompletion v)).1 i j‖ ≤ R) ∧
          x = mH a * nH b * wH n _ * nH β) ∧
        ∀ 𝒲 ℓ c, FunctionalEquationHypothesis ψ 𝔉 Λ KN KD 𝒲 ℓ c → ∀ W ∈ 𝒲, ∃ R, IsLaurentPolynomialInPower (residueCardAbove v) R ∧ ZId 𝔉 ℓ y b0 c⁻¹ 1 1 fA fB W R := by
  classical
  have q := q1 v
  obtain ⟨G, hG, hsp⟩ := pure_gens hA y
  have hb := fun g : G => exists_laurent_zetaIdentity_sectionCombination (b0 := b0) hI hJ hA hRat hy (ξ := tensorOverPlaces g.1)
    (Submodule.subset_span ⟨g.1, hG _ g.2, rfl⟩)
  choose D lD nD m ρ f f' hf hf' hsupp hcore using hb
  have lP : Laurent (residueCardAbove v) fun z => KD z * ∏ g : G, D g z := lK.mul (LC.laurent_finset_prod₂ _ fun g _ => lD g)
  obtain ⟨s0, hs0⟩ := nonzeroOnDiagonalLines_mul q lK (LC.laurent_finset_prod₂ _ fun g _ => lD g) nK
    (nonzeroOnDiagonalLines_prod q Finset.univ (fun g => lD g) fun g _ => nD g) y
  refine ⟨fun s => KD (fun j => y j + s) * ∏ g : G, D g (fun j => y j + s), LF.line q lP y,
    fun h => hs0 (congrFun h s0), G, hG, hsp, fun g hg a => ?_⟩
  set g' : G := ⟨g, hg⟩
  set u : ZZ 𝔉 → ℂ := fun z => ∏ h ∈ Finset.univ.erase g', D h z
  have lu : Laurent (residueCardAbove v) u := LC.laurent_finset_prod₂ _ fun h _ => lD h
  have eu : ∀ z, u z * KD z * D g' z = KD z * ∏ g : G, D g z := fun z => by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ g')]; ring
  obtain ⟨hval, hFE⟩ := hcore g' u KN KD lu lN lK
  obtain ⟨fA, fB, h1, h2, h3, h4, h5⟩ := trans hI hJ hA hy
    (rA := fun l z => u z * KD z * ρ g' l z) (fl := f g') (rB := fun _ : Fin 1 => fun z => u z * D g' z * KN z)
    (fr := fun _ => f' g') (fun l => ⟨(lu.mul lK).mul (hf g' l).1, (hf g' l).2⟩)
    (fun _ => ⟨(lu.mul (lD g')).mul lN, hf' g'⟩) hFE
    (P := fun s => KD (fun j => y j + s) * ∏ g : G, D g (fun j => y j + s)) (ξ := tensorOverPlaces g)
    (fun s _ => by rw [hval s]; congr 1; exact eu _) a
  obtain ⟨R, hR⟩ := exists_bigCell_bounded_of_mul_siegelLevi a
  refine ⟨fA, fB, h1, h2, fun s hs => by rw [h3 s hs, rt_tensorOverPlaces₂], ⟨R, fun s x hx => hR x ?_⟩, h5⟩
  have := h4 s x hx
  exact hsupp g' y (x * mH a) fun h => this (by simp [holomorphicSectionCombination, h])
end UnitaryLift.Pk
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryLift.Pk
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer SymplecticTransfer.LocalZetaIntegrals SymplecticTransfer.SphericalLaurentFactors LocalFactorsTheory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v} {𝔉 : FamilyOverPlaces n v}
  {Λ : FunctionalsOverPlaces 𝔉}
theorem δG_nonneg (μ : LocalCocharacter n v) : 0 ≤ δG μ :=
  Finset.prod_nonneg fun w _ => Finset.prod_nonneg fun i _ => (zpow_pos (residueCard_pos₃ _) _).le
theorem exponentBound_mono_of_le {𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)} {θ θ' : ℝ} (h : OddUnitaryExponentBound 𝒲 θ) (e : θ ≤ θ') : OddUnitaryExponentBound 𝒲 θ' :=
  fun w i lam h1 h2 hj => (h w i lam h1 h2 hj).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (one_lt_residueCard₇ _).le (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg _)))
    (δG_nonneg _))
theorem residueCard_cpow_ne_zero₃ (w : ℂ) : ((residueCardAbove v : ℝ) : ℂ) ^ w ≠ 0 := by
  simp [Complex.cpow_eq_zero_iff, (residueCardAbove_pos₂ v).ne']
theorem basicF (ℓ : LTv n v) (h : ∀ j : FamilyBlockIndex 𝔉, (lf 𝔉 ℓ j).c ≠ 0 ∧ (lf 𝔉 ℓ j).P.eval 0 = 1 ∧ (lf 𝔉 ℓ j).Pd.eval 0 = 1) :
    (∀ z, eps 𝔉 ℓ z ≠ 0) ∧ NonzeroOnDiagonalLines (gN 𝔉 ℓ) ∧ NonzeroOnDiagonalLines (gD 𝔉 ℓ) := by
  have q := q1 v
  have e : ∀ z, eps 𝔉 ℓ z ≠ 0 := fun z => Finset.prod_ne_zero_iff.2 fun j _ => mul_ne_zero (h j).1 (by
    rw [qv_placeOver_eq_qE]; exact residueCard_cpow_ne_zero₃ _)
  refine ⟨e, ?_, ?_⟩
  · have hi : NonzeroOnDiagonalLines fun z : ZZ 𝔉 => iL 𝔉 ℓ fun j => z j + 1 / 2 := by
      have : (fun z : ZZ 𝔉 => iL 𝔉 ℓ fun j => z j + 1 / 2) = fun z => ∏ j ∈ Finset.univ,
          (lf 𝔉 ℓ j).P.eval ((residueCardAbove v : ℂ) ^ (-(z j + 1 / 2))) := by funext z; simp only [iL, qv_placeOver_eq_qE]
      rw [this]
      exact nonzeroOnDiagonalLines_prod q _ (fun j => lpoly (lq q j (-1) (-(1 / 2)) fun z => by push_cast; ring) _) fun j _ =>
        nonzeroOnDiagonalLines_polynomial_eval q (h j).2.1 fun z₀ w => ⟨-w - z₀ j - 1 / 2, by ring⟩
    exact nonzeroOnDiagonalLines_mul q (laurent_epsilon_shift 𝔉 ℓ) (liL 𝔉 ℓ) (fun _ => ⟨0, e _⟩) hi
  · have : gD 𝔉 ℓ = fun z => ∏ j ∈ Finset.univ, (lf 𝔉 ℓ j).Pd.eval ((residueCardAbove v : ℂ) ^ (-(1 / 2 - z j))) := by
      funext z; simp only [gD, iLd, qv_placeOver_eq_qE]
    rw [this]
    exact nonzeroOnDiagonalLines_prod q _ (fun j => lpoly (lq q j 1 (-(1 / 2)) fun z => by push_cast; ring) _) fun j _ =>
      nonzeroOnDiagonalLines_polynomial_eval q (h j).2.2 fun z₀ w => ⟨w - z₀ j + 1 / 2, by ring⟩
theorem hol_smul {P : Submodule ℂ (FnL n v)} {b0 : ℝ} {sg : ℤ} {f : ℂ → LocalEvenUnitary n v → FnL n v} (h : HolSec P b0 sg f)
    {κ : ℂ} (hκ : κ ≠ 0) : HolSec P b0 sg fun s => κ • f s := by
  refine ⟨fun s hs => sec_smul (h.1 s hs) κ, fun x a => ?_, ?_, fun ς hς => ?_⟩
  · simpa using (h.2.1 x a).const_mul κ
  · convert h.2.2.1 using 3 with k
    refine forall_congr' fun s => imp_congr_right fun _ => ?_
    rw [rightTranslate_smul]; exact ⟨fun e => smul_right_injective _ hκ e, fun e => by rw [e]⟩
  · obtain ⟨C, c, D, hC⟩ := h.2.2.2 ς hς
    refine ⟨‖κ‖ * |C|, c, D, fun s hs k hk => ?_⟩
    have := whittakerBound_sum_smul (ι := Unit) Finset.univ (abs_nonneg C) (W := fun _ => f s k)
      (fun _ => whittakerBound_mono_of_le (hC s hs k hk) (le_abs_self C) (abs_nonneg C) le_rfl le_rfl)
      (r := fun _ => κ) (B := fun _ => ‖κ‖) fun _ => le_rfl
    simpa using this
theorem rel_good {a b gN gD X Y K N : ZZ 𝔉 → ℂ} {c : ℂ} (la : Laurent (residueCardAbove v) a) (lb : Laurent (residueCardAbove v) b)
    (lgN : Laurent (residueCardAbove v) gN) (lgD' : Laurent (residueCardAbove v) gD) (lK : Laurent (residueCardAbove v) K) (lN : Laurent (residueCardAbove v) N)
    (lY : Laurent (residueCardAbove v) Y) (hY : Y ≠ 0)
    (h31 : ∀ z, a z * gN z * Y z = c * (X z * (b z * gD z))) (hU : ∀ z, X z * K z = N z * Y z) :
    ∀ z, a z * gN z * K z = c * (N z * (b z * gD z)) := by
  refine laurent_mul_left_cancel₂ (q1 v) lY hY ((la.mul lgN).mul lK) ((Laurent.const c).mul (lN.mul (lb.mul lgD'))) fun z => ?_
  linear_combination K z * h31 z + c * b z * gD z * hU z
end UnitaryLift.Pk
end
end
