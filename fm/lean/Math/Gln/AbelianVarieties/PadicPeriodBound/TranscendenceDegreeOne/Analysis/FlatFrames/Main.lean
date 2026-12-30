import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.FlatFrames.BlocksOnSheet
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.LinearAlgebra.MonomialMoves.FramesAndShears
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.TorsionPoints.Numerators
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaQuotients.ExpansionPolynomial
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.LeibnizRule

open Filter Topology Matrix Fintype NumberField Metric
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Up Lo Rel mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
open MumfordTateTateForms (tc zc rc rq pt)
open MvPowerSeries (coeff)
local notation "𝔱" => (2 * Real.pi * Complex.I : ℂ)
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax]
  [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}
namespace Cx
variable {v : Win c.F} {m : SignedMove} {j : ℕ} {S : Type} [CommRing S] (ok : m.IsAdmissibleMove δ) (i : m.LettersInRange δ (c.J j))
abbrev E8 (c : Cx A Φ K l k δ Ax) (j : ℕ) : Mx g (c.Zn j) := (-8 : c.Zn j) • Φ.E.map (↑)
abbrev zN (c : Cx A Φ K l k δ Ax) (j : ℕ) : ℂ := MumfordTateTateForms.ee (1 / (l ^ c.ν j : ℕ))
theorem em_pow (t : ℕ) : (c.em j fun _ => c.zN j ^ t) = (c.em j fun _ => c.zN j) ^ t := by
  have a : (fun _ => c.zN j) ∈ TowerFunctionSubring (c.X j) := Subring.subset_closure (.inl (c.X j).rootOfUnity_mem₃)
  rw [em, em, dif_pos a, dif_pos (show (fun _ => c.zN j ^ t) ∈ _ from pow_mem a t), ← map_pow, ← map_pow]; rfl
theorem hat_map (f : c.cov.S j →+* S) (W a) : (moveMonomialMatrix v m W a j).map f = ∑ x, CharacterBlockMatrix (f (c.em j fun _ => c.zN j)) (c.E8 j) (fun μ => c.pm S (m.sh Φ.E μ)) x ⊗ₖ
    (Tm v m j (StandardIntegerMatrix g) (-StandardIntegerMatrix g)).map (pr fun d => f (num' (W j) (a j) j x d)) := by
  have e : ((-StandardIntegerMatrix g).map (↑) *ᵥ MvPolynomial.X : _ → MvPolynomial _ ℤ) = -((StandardIntegerMatrix g).map (↑) *ᵥ MvPolynomial.X) := by
    rw [← neg_mulVec]; congr 1; ext1; simp
  refine (map_sum f.mapMatrix _ _).trans (Finset.sum_congr rfl fun x _ => Matrix.ext fun y y' => (map_mul f _ _).trans (congrArg₂ (· * ·) ?_ ?_))
  · rw [CharacterBlockMatrix, Matrix.sum_apply, Matrix.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [smul_mulVec, dotProduct_smul, ← permutationMatrix_map f]; exact (map_mul f _ _).trans (by rw [em_pow, map_pow]; rfl)
  · rw [Tm, e, map_apply, map_apply, coeffSum_eq_sum_support, map_sum]; exact Finset.sum_congr rfl fun _ _ => map_zsmul f _ _
theorem r_inv (σ : (c.X j).G) (x : c.FlatFrameBlockIndex j) : (c.X j).r σ⁻¹ *ᵥ (c.X j).r σ *ᵥ x = x := by rw [mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, one_mulVec]
def rE (σ : (c.X j).G) : c.FlatFrameBlockIndex j ≃ c.FlatFrameBlockIndex j := ⟨((c.X j).r σ *ᵥ ·), ((c.X j).r σ⁻¹ *ᵥ ·), r_inv σ, fun x => by simpa using r_inv σ⁻¹ x⟩
theorem characterBlock_C_eq_card_smul (x) : CharacterBlockMatrix (MvPowerSeries.C (c.zN j) : PS n ℂ) (c.E8 j) (fun μ => c.pm _ (m.sh Φ.E μ)) x = (card (c.FlatFrameBlockIndex j) : PS n ℂ) • (exP m j x).map MvPowerSeries.C := by
  ext1 y y'
  rw [Matrix.smul_apply, map_apply, ← map_natCast MvPowerSeries.C, smul_eq_mul, ← map_mul, exP, Matrix.smul_apply, smul_eq_mul,
    mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 card_ne_zero)]
  simp only [CharacterBlockMatrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, map_pow, ← permutationMatrix_map (MvPowerSeries.C (σ := Fin n) (R := ℂ)), map_apply]
theorem mul_pairing_eq_of_degree_le {σ : Type} [Fintype σ] [DecidableEq σ] {P : MvPolynomial σ ℤ} {w : ℕ} (h : (P.map (Int.castRingHom ℂ)).totalDegree ≤ w) {a a' : (σ →₀ ℕ) → S} {s : S}
    (e : ∀ d : σ →₀ ℕ, d.degree ≤ w → s * a d = a' d) : s * pr a P = pr a' P := by
  rw [coeffSum_eq_sum_support, coeffSum_eq_sum_support, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d q => ?_
  rw [← MvPolynomial.support_map_of_injective (f := Int.castRingHom ℂ) _ Int.cast_injective] at q
  rw [mul_smul_comm, e d (le_trans (MvPolynomial.le_totalDegree q) h)]
include ok
theorem permMatrix_mul_characterBlock {ζ : S} (h : ζ ^ l ^ c.ν j = 1) (σ x) : c.pm S (θ j σ) * CharacterBlockMatrix (ζ ^ ((c.X j).χ (c.eG j σ)).val) (c.E8 j) (fun μ => c.pm S (m.sh Φ.E μ)) x =
    CharacterBlockMatrix ζ (c.E8 j) (fun μ => c.pm S (m.sh Φ.E μ)) (rE (c.eG j σ) x) * c.pm S (θ j σ) := by
  have u : IsUnit (θ j σ) := isUnit_iff_exists.2 ⟨tens ((c.X j).r (c.eG j σ)) ((c.X j).χ (c.eG j σ)⁻¹), by
    constructor <;> rw [θ, ← tens_mul, ← map_mul, ← map_mul, inv_mul_cancel, mul_inv_cancel, map_one, map_one, tens_one]⟩
  rw [CharacterBlockMatrix, CharacterBlockMatrix, Finset.mul_sum, Finset.sum_mul]
  refine Fintype.sum_equiv (rE (c.eG j σ)) _ _ fun μ => ?_
  have e : m.sh Φ.E μ * θ j σ = θ j σ * m.sh Φ.E (rE (c.eG j σ) μ) := by
    rw [θ, tens_sh ok (B' := Φ.E) (by rw [(c.X j).r_E, smul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul])]
    exact congrArg (m.sh Φ.E · * _) (r_inv _ μ).symm
  rw [Matrix.mul_smul, Matrix.smul_mul, permutationMatrix_conj u e, ← pow_mul, pow_eq_pow_mod _ h, ← ZMod.val_mul]
  congr 3
  change _ = ((c.X j).r _ *ᵥ x) ⬝ᵥ _ *ᵥ (c.X j).r _ *ᵥ μ
  rw [← vecMul_transpose _ x, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_smul, Matrix.smul_mul, (c.X j).r_E, smul_comm, smul_mulVec ((c.X j).χ _), dotProduct_smul, smul_eq_mul]
theorem tensorMove_intertwines_pairing {Ω Q J : _} {u : S} (h₁ : u • (Ωᵀ * (J : Mx g ℤ).map (↑) * Ω) = Φ.E.map (↑)) (h₂ : Ω * Φ.E⁻¹.map (↑) * (Q : Mx g S)ᵀ = -J.map (↑)) {F F'}
    (h : ∀ p, MumfordTateTateForms.LU.pr (MvPolynomial.aeval (Qᵀ.map MvPolynomial.C *ᵥ MvPolynomial.X) p) F = MumfordTateTateForms.LU.pr p F') :
    tq v j (tens Ω u) * (Tm v m j J (-J)).map (pr (dv F)) = (Tm v m j Φ.E Φ.E⁻¹).map (pr (dv F')) * tq v j (tens Ω u) := by
  let C : S →+* MvPolynomial (Fin (g + g)) S := MvPolynomial.C
  have z : ∀ M : Mx g ℤ, (M.map (↑) : Mx g S).map C = M.map (↑) := fun M => by ext1; simp
  have e : (tq v j (tens Ω u)).map C * (Tm v m j J (-J)).map (MvPolynomial.map (Int.castRingHom S)) = (Tm v m j Φ.E Φ.E⁻¹).map
      ((MvPolynomial.aeval (R := S) (Qᵀ.map C *ᵥ MvPolynomial.X)).toRingHom.comp (MvPolynomial.map (Int.castRingHom S))) * (tq v j (tens Ω u)).map C := by
    rw [shearPolynomialMatrix_map, shearPolynomialMatrix_map, affineActionMatrix_map, tens_map, ← affineActionMatrix_mul, ← affineActionMatrix_mul, tens_sh ok (B' := J) (by
      rw [← z J, ← z Φ.E, ← h₁, ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul]; exact Matrix.ext fun _ _ => (map_mul C _ _).symm)]
    simp only [RingHom.comp_apply, MvPolynomial.map_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X]
    rw [mulVec_mulVec, mulVec_mulVec, ← z Φ.E⁻¹, ← Matrix.map_mul, ← Matrix.map_mul, h₂]
    exact congrArg (fun M => tq v j (m.sh J (M *ᵥ _) * _)) (Matrix.ext fun _ _ => by simp [C])
  ext y x
  have := congrArg (MumfordTateTateForms.LU.pr · F) (congrFun (congrFun e y) x)
  simp only [Matrix.mul_apply, map_apply, MumfordTateTateForms.LU.seriesPairing_sum, mul_comm _ (C _), RingHom.comp_apply] at this
  simp only [Matrix.mul_apply, map_apply, pairing_dividedPowers_eq_pairing_map, ← h, mul_comm _ (tq v j _ _ _), ← MumfordTateTateForms.LU.seriesPairing_C_mul]
  exact this
omit ok
variable {z : Φ.T} {w : ℕ → Ax → PS n K} (D : JD c z w)
theorem sr_eq (σ) {f : (c.X j).S} {F : Fn n} (h : ∀ τ, ((c.eG j σ).1 f).1 τ = F τ) : sr z σ f = tc fun ξ => F (Φ.sec z ξ) := by
  rw [sr, funext h]; exact ser_res c.std.2.1 F z.2
theorem sheetHom_zeta_eq_C_pow_character (σ) : D.T j σ (c.em j fun _ => c.zN j) = MvPowerSeries.C (c.zN j) ^ ((c.X j).χ (c.eG j σ)).val :=
  (D.T_em j σ ⟨_, (c.X j).rootOfUnity_mem₃⟩).trans ((sr_eq σ (F := fun _ => c.zN j ^ _) fun τ => by rw [(c.X j).character_rootOfUnity]; rfl).trans (by rw [MumfordTateTateForms.taylorSeries_const₂, map_pow]))
theorem em_nat {N : ℕ} (N0 : N ≠ 0) {f : (c.X j).S} {F : BaseFunction Φ} (h : ∀ τ, f.1 τ = N * F τ) : c.em j f = N * c.em j F := by
  have a : f.1 ∈ TowerFunctionSubring (c.X j) := Subring.subset_closure (.inl f.2)
  have b : F ∈ TowerFunctionSubring (c.X j) := by
    rw [show F = (fun _ => (((N : K)⁻¹ : K) : ℂ)) * f.1 from funext fun τ => by rw [Pi.mul_apply, h]; simp [N0]]
    exact mul_mem (Subring.subset_closure (.inr ⟨_, rfl⟩)) a
  rw [em, em, dif_pos a, dif_pos b, show (⟨f.1, a⟩ : TowerFunctionSubring (c.X j)) = N * ⟨F, b⟩ from Subtype.ext (funext h), map_mul, map_mul, map_natCast, map_natCast]
abbrev CharacterSection (x : c.FlatFrameBlockIndex j) : (c.X j).S := ⟨_, (c.X j).fibreDerivative_mem (fun i => (x i).val) Φ.o 0⟩
theorem eps_ex (σ : (c.X j).G) (x : c.FlatFrameBlockIndex j) : ∃ ε : ℂ, ‖ε‖ = 1 ∧ ∀ τ, (σ.1 (CharacterSection ((rE σ).symm x))).1 τ = ε * BlockFunction x τ := by
  obtain ⟨e, h⟩ := (c.X j).law σ (fun i => ((rE σ).symm x i).val) (fun i => (x i).val) (by
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val]; exact ((rE σ).apply_symm_apply x).symm)
  exact ⟨c.zN j ^ e, by rw [norm_pow, (isPrimitiveRoot_exp_inv_level j).norm'_eq_one (NeZero.ne _), one_pow], fun τ => by rw [h, BlockFunction, Raw.Y, ← thetaJet_zero_eq_twistedTheta]; rfl⟩
def Hh (z : Φ.T) (W : ℕ) (a : Fin c.gens.κ → ℕ) (ε : ℂ) (x : c.FlatFrameBlockIndex j) (p : ParameterSpace n g) : ℂ :=
  card (c.FlatFrameBlockIndex j) * (ε * BlockFunction x (Φ.sec z p.1)) ^ W * ∏ s, c.gens.fn s p.2 (Φ.sec z p.1) ^ a s
theorem T_num {W N : ℕ} (N0 : N ≠ 0) {a d} {σ : c.Gx.ι j} {x : c.FlatFrameBlockIndex j} {ε : ℂ} (e : ∀ τ, ((c.eG j σ).1 (CharacterSection x)).1 τ = ε * BlockFunction (rE (c.eG j σ) x) τ) {f : (c.X j).S}
    (h : ∀ (σ : (c.X j).G) (τ : Φ.T), (σ.1 f).1 τ = N * ((σ.1 (CharacterSection x)).1 τ ^ W * (∏ i, (d i).factorial : ℕ) *
      coeff d (hat Φ (fun x τ => ∏ s, c.gens.fn s x τ ^ a s) (l ^ c.ν j) (fun i => (((c.X j).r σ *ᵥ x) i).val) τ))) :
    card (c.FlatFrameBlockIndex j) * D.T j σ (num' W a j x d) = (∏ i, (d i).factorial : ℕ) * tc fun ξ => coeff d (tc fun y =>
      Hh z W a ε (rE (c.eG j σ) x) (ξ, px (rE (c.eG j σ) x) + (𝔱 • Φ.per (Φ.sec z ξ))⁻¹ *ᵥ y)) := by
  have q := D.T_em j σ f
  rw [show c.em j f = N * num' W a j x d from em_nat N0 fun τ => (h 1 τ).trans (by rw [map_one, one_mulVec, Raw.Y, ← thetaJet_zero_eq_twistedTheta]; rfl), map_mul, map_natCast,
    sr_eq σ (F := fun τ => N * ((ε * BlockFunction (rE (c.eG j σ) x) τ) ^ W * (∏ i, (d i).factorial : ℕ) * coeff d (hat Φ (fun x τ => ∏ s, c.gens.fn s x τ ^ a s) (l ^ c.ν j)
      (fun i => (rE (c.eG j σ) x i).val) τ))) fun τ => by rw [h, e]; rfl] at q
  generalize rE (c.eG j σ) x = x' at q ⊢
  obtain ⟨t, ht⟩ := (MumfordTateTateForms.LU.norm_pt (8 • x')).2 (8 • fun i => ((x' i).val : ℤ)) (by ext; simp)
  refine MvPowerSeries.ext fun β => mul_left_cancel₀ (Nat.cast_ne_zero.2 N0 : (N : ℂ) ≠ 0) ?_
  have n : ∀ (r : ℕ) (F : PS n ℂ), coeff β ((r : PS n ℂ) * F) = r * coeff β F := fun r F => by rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
  rw [n, n, mul_left_comm, ← n, q, ← MumfordTateTateForms.coeff_taylorSeries_const_mul, ← MumfordTateTateForms.coeff_taylorSeries_const_mul, ← MumfordTateTateForms.coeff_taylorSeries_const_mul]
  refine congrArg _ (MumfordTateTateForms.taylorSeries_congr₂ ((MumfordTateTateForms.LU.sec_mem c.std.2.1 z.2).mono fun ξ m => ?_))
  simp only [Hh, hat, MumfordTateTateForms.coeff_taylorSeries_const_mul, ht, add_right_comm _ (zc t), c.gens.per _ _ _ _ m, px]
  ring
theorem analyticAt_sheet_function_of_ne_zero {W a ε} {x : c.FlatFrameBlockIndex j} (h : Φ.Ψ Φ.o (px x) z 0 ≠ 0) : AnalyticAt ℂ (Hh z W a ε x) (0, px x) :=
  (analyticAt_const.fun_mul ((analyticAt_const.fun_mul ((MumfordTateTateForms.LU.analyticAt_psi_comp_section c.std.2.1 z.2 Φ.o _).comp (f := fun p : ParameterSpace n g => (p.1, rq (l ^ c.ν j) (8 • fun i => ((x i).val : ℤ))))
    (x := (0, px x)) (analyticAt_fst.prod analyticAt_const))).fun_pow W)).fun_mul (Finset.analyticAt_fun_prod _ fun s _ => (MumfordTateTateForms.LU.analyticAt_generator_comp_section c.std.2.1 z.2 c.gens s h).fun_pow _)
include ok in
theorem row_ex (x : Fl g) (H : ParameterSpace n g → ℂ) : ∃ G : SS (g + g) n, tq v j (tens (Ωs z) (.C 𝔱⁻¹)) * (Tm v m j (StandardIntegerMatrix g) (-StandardIntegerMatrix g)).map (pr fun d => (∏ i, (d i).factorial : ℕ) *
      tc fun ξ => coeff d (tc fun y => H (ξ, x + (𝔱 • Φ.per (Φ.sec z ξ))⁻¹ *ᵥ y))) = (Tm v m j Φ.E Φ.E⁻¹).map (pr (dv G)) * tq v j (tens (Ωs z) (.C 𝔱⁻¹)) ∧
    (AnalyticAt ℂ H (0, x) → G = bi x H) := by
  have f := c.std.2.1
  obtain ⟨G, a, b⟩ := MumfordTateTateForms.LU.chg (Matrix.of fun i i' ξ => Φ.per (Φ.sec z ξ) i i') (fun i i' => (MumfordTateTateForms.LU.analyticAt_periodMatrix_and_inv f z.2 i i').1)
    fun d => tc fun ξ => coeff d (tc fun y => H (ξ, x + (𝔱 • Φ.per (Φ.sec z ξ))⁻¹ *ᵥ y))
  obtain ⟨l₁, l₂⟩ := MumfordTateTateForms.LU.leg f z.2 (StandardIntegerMatrix g) (fun _ _ => rfl) ((Matrix.of fun i i' ξ => Φ.per (Φ.sec z ξ) i i').map tc) fun _ _ => rfl
  have o : Ωs z = 𝔱 • (Matrix.of fun i i' ξ => Φ.per (Φ.sec z ξ) i i').map tc := by ext i i' d; exact MumfordTateTateForms.coeff_taylorSeries_const_mul _ _ d
  refine ⟨G, tensorMove_intertwines_pairing ok ?_ ?_ a, fun h => MvPowerSeries.ext fun d => ?_⟩
  · rw [o, transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, l₁]
    exact (algebraMap_smul (PS n ℂ) 𝔱⁻¹ _).trans (inv_smul_smul₀ Complex.two_pi_I_ne_zero _)
  · rw [o, Matrix.smul_mul, Matrix.smul_mul, l₂]
  have u : ∀ s, AnalyticAt ℂ (fun p : ParameterSpace n g => ∑ t, (𝔱 • Φ.per (Φ.sec z p.1))⁻¹ s t * p.2 t) 0 := fun s => Finset.analyticAt_fun_sum _ fun t _ =>
    ((MumfordTateTateForms.LU.analyticAt_periodMatrix_and_inv f z.2 s t).2.comp (f := Prod.fst) (x := (0 : ParameterSpace n g)) analyticAt_fst).fun_mul (analyticAt_pi_iff.1 analyticAt_snd t)
  rw [b (fun ξ y => H (ξ, x + (𝔱 • Φ.per (Φ.sec z ξ))⁻¹ *ᵥ y)) (.comp (g := H) (f := fun p : ParameterSpace n g => (p.1, x + (𝔱 • Φ.per (Φ.sec z p.1))⁻¹ *ᵥ p.2)) (by simpa using h)
    (analyticAt_fst.prod (analyticAt_const.fun_add (.pi u)))) (fun _ => rfl), bi_coeff h]
  refine MumfordTateTateForms.taylorSeries_congr₂ ((MumfordTateTateForms.LU.sec_mem f z.2).mono fun ξ m => congrArg (fun F => coeff d (tc F)) (funext fun y => congrArg (fun u => H (ξ, x + u)) ?_))
  change _ *ᵥ Φ.per _ *ᵥ y = _
  rw [eq_inv_smul_iff₀ Complex.two_pi_I_ne_zero, ← mulVec_smul, ← smul_mulVec, mulVec_mulVec, nonsing_inv_mul _ (isUnit_det_smul_periodMatrix f m), one_mulVec]
include ok in
theorem exists_sheet_series_intertwining {W : ℕ → ℕ} {a} {σ : c.Gx.ι j} {ε : c.FlatFrameBlockIndex j → ℂ} (h : ∀ x (d : _ →₀ ℕ), d.degree ≤ c.wt (Rc.pw v 1) j → card (c.FlatFrameBlockIndex j) * D.T j σ (num' (W j) (a j) j x d) =
      (∏ i, (d i).factorial : ℕ) * tc fun ξ => coeff d (tc fun y => Hh z (W j) (a j) (ε (rE (c.eG j σ) x)) (rE (c.eG j σ) x) (ξ, px (rE (c.eG j σ) x) + (𝔱 • Φ.per (Φ.sec z ξ))⁻¹ *ᵥ y))) :
    ∃ G, fl v z j σ * (moveMonomialMatrix v m W a j).map (D.T j σ) = b₁ v ok i G * fl v z j σ ∧ ∀ x, Φ.Ψ Φ.o (px x) z 0 ≠ 0 → G x = bi (px x) (Hh z (W j) (a j) (ε x) x) := by
  choose G p q using fun x : c.FlatFrameBlockIndex j => row_ex (v := v) (j := j) (z := z) ok (px x) (Hh z (W j) (a j) (ε x) x)
  obtain ⟨H, H0, lw⟩ := exists_isLowPolynomial_nil (δ := δ) (m := m) (StandardIntegerMatrix g) (-StandardIntegerMatrix g)
  refine ⟨G, ?_, fun x n => q x (analyticAt_sheet_function_of_ne_zero n)⟩
  rw [hat_map, b₁_eq, Finset.mul_sum, Finset.sum_mul, fl, sheetHom_zeta_eq_C_pow_character]
  refine Fintype.sum_equiv (rE (c.eG j σ)) _ _ fun x => ?_
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, permMatrix_mul_characterBlock ok (by rw [← map_pow, (isPrimitiveRoot_exp_inv_level j).pow_eq_one, map_one]), characterBlock_C_eq_card_smul, Matrix.smul_mul, smul_kronecker, ← kronecker_smul, ← Matrix.mul_smul]
  refine congrArg _ (.trans (congrArg _ (Matrix.ext fun y y' => ?_)) (p _))
  exact mul_pairing_eq_of_degree_le (shearPolynomialMatrix_degree_norm_le H0 (lw _) rfl y y' _ rfl).1 (h x)
theorem wt_pos (h : c.WindowInRange v) : ∀ᶠ j in c.UU, 1 ≤ c.wt (Rc.pw v 1) j ∧ c.wt (Rc.pw v 1) j + 1 ≤ c.Q j ^ (2 * k + 1) := by
  filter_upwards [h.wt, (c.sc_top (i := 2) (by omega)).eventually_gt_atTop 0, h.eventually_windowPower_bounds₂ (2 * k - 1), (c.sc_Q 0 (r := 0) (i := 2) (by omega) (by have := c.E_pos; omega)).lt] with j a b d e
  have p : 0 < Rc.pw v (2 * k - 1) j := pow_pos (v j).p.2.pos _
  rw [Nat.sub_add_cancel (by have := c.pos; omega)] at d
  exact ⟨a.1 ▸ Nat.mul_pos p b, by rw [a.1, pow_succ]; exact Nat.mul_lt_mul_of_le_of_lt d.2.2 (by simpa using e) (p.trans_le d.2.2)⟩
theorem Q_exp (a : ℕ) : ∀ᶠ j in c.UU, (c.Q j : ℝ) ^ a ≤ Real.exp (c.τ j ^ 2) := by
  filter_upwards [c.eventually_logScale_le₂, c.τ_top.eventually_ge_atTop (2 * a), c.Q_top.eventually_gt_atTop 0] with j h b q
  have b : (2 * a : ℝ) ≤ c.τ j := by exact_mod_cast b
  rw [← Real.exp_log (Nat.cast_pos.2 q), ← Real.exp_nat_mul]
  exact Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_left h a.cast_nonneg).trans (by nlinarith [a.cast_nonneg (α := ℝ)]))
theorem Xn_le : ∀ᶠ j in c.UU, card (c.FlatFrameBlockIndex j) ≤ c.Q j ^ (3 * c.lam * (g + g)) := c.ν_eq.mono fun j h => by
  rw [card_fun, ZMod.card, Fintype.card_fin, pow_mul]; exact Nat.pow_le_pow_left h.2.1 _
theorem ent_num {X w u Q a b t : ℕ} {B M : ℝ} (M0 : 0 ≤ M) (B0 : 0 ≤ B) (X0 : 0 < X) (w0 : 1 ≤ w) (h : X ≤ Q ^ a) (h' : w + 1 ≤ Q ^ b) (k : B ≤ u) (k' : u ≤ Q)
    (q : (Q : ℝ) ^ (a + 1 + b) ≤ Real.exp (t ^ 2)) : X * (B ^ w * (w + 1) ^ w * M) ≤ M * Real.exp (w * t ^ 2) := by
  rw [← mul_assoc, mul_comm M, Real.exp_nat_mul, ← mul_pow]
  refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (le_self_pow₀ (Nat.one_le_cast.2 X0) (Nat.ne_zero_of_lt w0)) (by positivity)).trans ?_) M0
  rw [← mul_pow, ← mul_assoc]
  refine pow_le_pow_left₀ (by positivity) (le_trans ?_ q) _
  rw [pow_add, pow_succ]
  exact mul_le_mul (mul_le_mul (by exact_mod_cast h) (k.trans (Nat.cast_le.2 k')) B0 (by positivity)) (by exact_mod_cast h') (by positivity) (by positivity)
theorem eventually_card_entries_mul_le_scale (u : ℕ) : ∀ᶠ j in c.UU, (card (c.LevelEntryIndex j) + 1) * u ≤ c.Q j := (((c.J_τ' 2).trans (by simpa using c.τ_Q 1)) ((card (LetterRow g δ) + 1) * u)).mono fun j b => le_trans (by
  have e : card (c.LevelEntryIndex j) = card (LetterRow g δ) * c.J j * c.J j := by rw [card_prod, card_prod (LetterRow g δ), card_prod Unit, Fintype.card_fin, card_unit, one_mul]
  rw [mul_right_comm, e]
  generalize card (LetterRow g δ) = x
  exact Nat.mul_le_mul_right _ (by nlinarith)) b
include ok in
theorem flt_ex (hv : c.WindowInRange v) (o : BoxSides c.b (Fin n)) : ∀ᶠ j in c.UU, ∃ (i : m.LettersInRange δ (c.J j)) (F : Flt v m o j), F.β = bt v ok i o := by
  obtain ⟨H, H0, lw⟩ := exists_isLowPolynomial_nil (δ := δ) (m := m) Φ.E Φ.E⁻¹
  filter_upwards [mv_in (c := c) ok, wt_pos hv, Xn_le (c := c), Q_exp (c := c) (3 * c.lam * (g + g) + 1 + (2 * k + 1)),
    eventually_card_entries_mul_le_scale (c := c) ((card (Fin (g + g)) + 1) * (1 + ⌈H⌉₊))] with j i w X Q b
  refine ⟨i, ⟨bt v ok i o, blockMatrix_const_eq_kronecker v ok i o, blockMatrix_character_eq_kronecker v ok i o, rank_block_indicator_mul_card_le v ok i o, fun G M M0 q y x => (norm_blockMatrix_entry_le v ok i o H0 (lw _) G M M0 rfl q y x).trans
    (ent_num M0 (by positivity) card_pos w.1 X w.2 ?_ b Q)⟩, rfl⟩
  generalize card (c.LevelEntryIndex j) = s, card (Fin (g + g)) = t
  push_cast; rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith [Nat.le_ceil H]) (by positivity)
include ok in
theorem readingMatrix_mul_eq_block_mul (J : c.Jets) (o : BoxSides c.b (Fin n)) (t : Mat c.cov.S (FrameProductIndex v) (FrameProductIndex v)) (G : c.Gx.ι j → c.FlatFrameBlockIndex j → SS (g + g) n)
    (p : ∀ σ, fl v z j σ * (t j).map (D.T j σ) = b₁ v ok i (G σ) * fl v z j σ) :
    rd v z o j * (onM (D.mo o) t j).map (algebraMap K ℂ) = bt v ok i o (fun b => G b.1 b.2) * rd v z o j := by
  have s : ∀ t, shM (κ := FrameProductIndex v) (ι := FrameProductIndex v) o t j = sheetBlockHom (o.e j) _ _ (t j) := fun t => Matrix.ext fun y x => (sheetBlockHom_apply _ _ y x).symm
  have q : fl v z j * (fun σ => (t j).map (D.T j σ)) = (fun σ => b₁ v ok i (G σ)) * fl v z j := funext p
  rw [J.rd_eq, Matrix.mul_assoc, J.sheet, s, s, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← map_mul, q, map_mul]; rfl
theorem flats (J : c.Jets) : c.Flats := by
  intro v hv m ok z hz o w Ψ D jt wl
  obtain ⟨T⟩ := J.ex z hz w
  haveI := Fact.mk c.std.1
  obtain ⟨C, nm⟩ := MumfordTateTateForms.LU.num_ex K₀ n g l Φ K c.std.2.1 c.std.2.2.1 inferInstance c.std.2.2.2.1 c.Z c.gens c.C₀
  filter_upwards [(J.jet T o).2 Ψ jt, flt_ex ok hv o, wl, wt_pos hv, c.τ_top.eventually_ge_atTop C, c.tendsto_pow_level_atTop.eventually_gt_atTop 1] with j e ⟨i, F, hF⟩ wl w t N
  replace wl : c.wt (Rc.pw v 1) j ≤ D j := (Nat.cast_le (α := ℝ)).1 (by rwa [pow_zero, mul_one] at wl)
  choose ε e₁ e₂ using fun b : c.Gx.ι j × c.FlatFrameBlockIndex j => eps_ex (c.eG j b.1) b.2
  obtain ⟨N₀, N0, nm⟩ := nm (c.ν j) (fun q => by rw [q] at N; exact N.false) (c.X j) (c.nice j).1 (D j) (Nat.ne_zero_of_lt (w.1.trans wl)) _ t
  refine ⟨F, ε, e₁, fun a ha => ?_⟩
  choose G p q using fun σ => exists_sheet_series_intertwining (v := v) (W := c.τ * D) (a := a) (σ := σ) (ε := fun x => ε (σ, x)) ok i T fun x d u =>
    (nm (a j) d x ha (u.trans wl)).elim fun f h => T_num T N0 (fun τ => by rw [← e₂ (σ, rE (c.eG j σ) x), Equiv.symm_apply_apply]) h.2
  refine ⟨fun b => G b.1 b.2, ?_, fun b => q b.1 b.2⟩
  rw [hF, ← readingMatrix_mul_eq_block_mul ok i T J o _ G p, onM, onM, e]
end Cx

end TranscendenceDegreeOne.E
