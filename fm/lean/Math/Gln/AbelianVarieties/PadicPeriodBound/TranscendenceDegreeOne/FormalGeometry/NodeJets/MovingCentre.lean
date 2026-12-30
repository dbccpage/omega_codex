import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.FormalGeometry.NodeJets.TruncatedSeries
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.FormalGeometry.NodeJets.LocalExtension
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.FormalGeometry.NodeJets.IntegralSeriesOnBox
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.FunctionField.FlatSections

open Filter Topology Matrix NumberField
noncomputable section
namespace TranscendenceDegreeOne.E
open PeriodBoundConeSystems Classical MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
open MvPowerSeries (coeff)
open MumfordTateTateForms (slotwiseTensorAction)
variable {K₀ : IntermediateField ℚ ℂ} {n g l p : ℕ} [Fact p.Prime] {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}

theorem gm_det (h : Φ.Fam l) (z τ : Φ.T) : (Φ.per τ).det ^ 2 = (Φ.per z).det ^ 2 := by
  let U : Matrix (Fin g) (Fin (g + g)) ℂ := (1 : Mx g ℂ).submatrix (Fin.castAdd g) (Equiv.refl _)
  let W : Matrix (Fin g) (Fin (g + g)) ℂ := (1 : Mx g ℂ).submatrix (Fin.natAdd g) (Equiv.refl _)
  have c0 := inv_ne_zero Complex.two_pi_I_ne_zero
  have k : ∀ τ : Φ.T, (Φ.per τ).det ^ 2 * (Uᵀ * W - Wᵀ * U).det = ((2 * Real.pi * Complex.I : ℂ)⁻¹ • Φ.E.map (Int.castRingHom ℂ)).det := fun τ => by
    obtain ⟨Θ, -, hE, hP, hη, -⟩ := h.klein τ τ.2
    have a : U * Φ.per τ = (2 * Real.pi * Complex.I : ℂ)⁻¹ • Φ.P τ := by
      rw [one_submatrix_mul]; ext i j
      exact congrArg (_ * · j) (Fin.addCases_left (motive := fun _ => Fin (g + g) → ℂ) (left := Φ.P τ) (right := Φ.η τ) i)
    have b : W * Φ.per τ = (2 * Real.pi * Complex.I : ℂ)⁻¹ • Φ.η τ := by
      rw [one_submatrix_mul]; ext i j
      exact congrArg (_ * · j) (Fin.addCases_right (motive := fun _ => Fin (g + g) → ℂ) (left := Φ.P τ) (right := Φ.η τ) i)
    have e : (Φ.P τ)ᵀ * Φ.η τ - (Φ.η τ)ᵀ * Φ.P τ = (2 * Real.pi * Complex.I : ℂ) • Φ.E.map (Int.castRingHom ℂ) := by
      ext i j
      have := Θ.leg (Pi.single i 1) (Pi.single j 1)
      rw [hE, hP, hη, dotProduct_comm] at this
      simpa [MumfordTateTateForms.IntMatrixBilinearForm, Pi.single_apply, dotProduct, mul_apply] using this
    have : (Φ.per τ)ᵀ * (Uᵀ * W - Wᵀ * U) * Φ.per τ = (U * Φ.per τ)ᵀ * (W * Φ.per τ) - (W * Φ.per τ)ᵀ * (U * Φ.per τ) := by
      simp only [transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [a, b, transpose_smul, transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, ← smul_sub, ← smul_sub, e,
      inv_smul_smul₀ Complex.two_pi_I_ne_zero] at this
    rw [← this, det_mul, det_mul, det_transpose]; ring
  obtain ⟨Θ, -, hE, -⟩ := h.klein z z.2
  refine mul_right_cancel₀ (fun q => ?_) ((k τ).trans (k z).symm)
  have := k z
  rw [q, mul_zero, det_smul] at this
  exact mul_ne_zero (pow_ne_zero _ c0) ((isUnit_iff_isUnit_det _).1 ((hE ▸ Θ.unit).map (Int.castRingHom ℂ).mapMatrix)).ne_zero this.symm
theorem gm_map {r m : ℕ} {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (a : Matrix (Fin m) (Fin m) S) (c : (Fin r → Fin m) → S) (t) :
    f (slotwiseTensorAction (fun _ => a) c t) = slotwiseTensorAction (fun _ => a.map f) (fun s => f (c s)) t := by simp [slotwiseTensorAction]
theorem gm_per (h : Φ.Fam l) (τ : Φ.T) (a b) : Φ.ser τ (Φ.per · a b) = ∑ s, Φ.ser τ (fun y => (Φ.per y * (Φ.per τ)⁻¹) a s) * .C (Φ.per τ s b) := by
  let F : Φ.AnalyticSubring τ := ∑ s, ⟨_, h.period_mul_inv_mem_analyticSubring τ.2 a s⟩ * ⟨fun _ => Φ.per τ s b, analyticAt_const⟩
  have : (Φ.per · a b) = F := funext fun y => by
    simp only [F, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul, Finset.sum_apply, Pi.mul_apply]
    rw [← mul_apply, nonsing_inv_mul_cancel_right _ _ (h.per_unit τ.2)]
  rw [this]
  refine (map_sum (Φ.serHom τ) _ _).trans (Finset.sum_congr rfl fun s _ => ?_)
  rw [map_mul]
  exact congrArg _ (Raw.ser_const _)

variable (H : Std Φ K l) {io : ℂ →+* ℂ_[p]} {z : Φ.T}
include H
theorem disc_of_good_of_near (G : Φ.Good io z) {x} (hx : Φ.Near io z x) : Dsc (K := K) io z x := by
  have h := H.fam
  obtain ⟨C, hC⟩ := G.2.2.2
  let A : Mx g (OkF h io z) := fun a b => ⟨fun τ => Φ.per τ a b, mem_polyGrowthFunctions_iff.2 ⟨isAnalytic_restrict h (h.an.2.1 a b), by
    rw [ser_res h (Φ.per · a b) z.2, gm_per h, map_sum, ← mem_growthSubring_iff]
    exact sum_mem fun s _ => by
      rw [map_mul, MvPowerSeries.map_C]; exact mul_mem (mem_growthSubring_iff.2 (hasSlowGrowth_iff_polynomialGrowth.1 ⟨C, fun d => hC d a s⟩)) (mem_growthSubring_iff.2 (hasPolynomialGrowthCoeff_C _))⟩⟩
  let ev : Φ.T → OkF h io z →+* ℂ := fun τ => (Pi.evalRingHom _ τ).comp (OkF h io z).subtype
  have hA : IsUnit A := (isUnit_iff_isUnit_det _).2 ((isUnit_pow_iff two_ne_zero).1 (by
    have : A.det ^ 2 = gC ((Φ.per z).det ^ 2) := Subtype.ext (funext fun τ => by
      show ev τ (A.det ^ 2) = _
      rw [map_pow, RingHom.map_det]; exact gm_det h z τ)
    exact this ▸ ((h.per_unit z.2).pow 2).map gC))
  have dr : ∀ δ (e : TensorCoordinates₂ g δ ℤ) t, (slotwiseTensorAction (fun _ => A) (fun s => gC ((2 * Real.pi * Complex.I) ^ δ * e s)) t).1 = fun τ : Φ.T => Φ.deRhamFormOfTensor e t τ := fun δ e t => funext fun τ => by
    refine (gm_map (ev τ) A (fun s => gC ((2 * Real.pi * Complex.I) ^ δ * e s)) t).trans ?_
    simp only [deRhamFormOfTensor, slotwiseTensorAction, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => mul_left_comm _ _ _
  have dt : ∀ δ (e : TensorCoordinates₂ g δ ℤ) t, taylorSeriesAt₂ Φ io z x (Φ.deRhamFormOfTensor e t) = gT hx (slotwiseTensorAction (fun _ => A) (fun s => gC ((2 * Real.pi * Complex.I) ^ δ * e s)) t) := fun δ e t => by
    unfold taylorSeriesAt₂; rw [← dr]; rfl
  refine ⟨fun δ e t => ⟨?_, hasSlowGrowth_iff_polynomialGrowth.2 (dt δ e t ▸ polynomialGrowth_growthTaylorSeries hx _)⟩, gm_cut (h := h) hx, fun u hu => ?_⟩
  · exact hasSlowGrowth_iff_polynomialGrowth.2 (mem_admissible_iff.1 (h.value_deRham_eq_tensorPower z.2 hC hx e t).1).2
  let T := (gT (h := h) hx).codRestrict (TruncationSeriesSubring n p) fun f => mem_growthSubring_iff.2 (polynomialGrowth_growthTaylorSeries hx f)
  let c := (MvPowerSeries.C (σ := Fin n) (R := ℂ_[p])).codRestrict (TruncationSeriesSubring n p) fun c => mem_growthSubring_iff.2 (hasPolynomialGrowthCoeff_C c)
  obtain ⟨B, hB⟩ := hA.map (gV hx).mapMatrix
  obtain ⟨J, hJ⟩ := (hA.map T.mapMatrix).mul (B⁻¹.isUnit.map c.mapMatrix)
  let J' := Units.map (TruncationSeriesSubring n p).subtype.mapMatrix.toMonoidHom J
  have e : J'.1 = A.map (gT hx) * B⁻¹.1.map .C := (congrArg (TruncationSeriesSubring n p).subtype.mapMatrix hJ).trans (map_mul _ _ _)
  refine ⟨J', fun a a' => ⟨hasSlowGrowth_iff_polynomialGrowth.2 (mem_growthSubring_iff.1 (J.1 a a').2), hasSlowGrowth_iff_polynomialGrowth.2 (mem_growthSubring_iff.1 (J⁻¹.1 a a').2), fun β => ?_⟩, fun δ e' => funext fun t => ?_⟩
  · let w : Mx g (OkF h io z) := fun a s => ⟨(u β a s).1, mem_polyGrowthFunctions_iff.2 ⟨regularSubring_le_analyticSubring h (u β a s).2, polynomialGrowth_of_mem_integralSeries (reg_ser H io z G (u β a s).2)⟩⟩
    have q : ∀ s, gD β (A a s) = (w * A) a s := fun s => Subtype.ext (funext fun τ => by
      refine (coordDeriv_eq_factorial_mul_coeff β _ τ).trans (Eq.trans ?_ (map_sum (ev τ) (fun s' => w a s' * A s' s) _).symm)
      rw [ser_res h (Φ.per · a s) τ.2, gm_per h, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s' _ => ?_
      rw [MvPowerSeries.coeff_mul_C, ← mul_assoc]
      exact congrArg (· * _) (hu β a s' τ).symm)
    have r : (gV hx).mapMatrix (w * A) * B⁻¹.1 = (gV hx).mapMatrix w := by rw [map_mul, ← hB, Units.mul_inv_cancel_right]
    refine Eq.trans ?_ (congrArg (· / (fac β : ℂ_[p])) (congrFun (congrFun r a) a'))
    simp only [e, mul_apply (M := A.map _), mul_apply (N := B⁻¹.1), map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_apply, map_apply, MvPowerSeries.coeff_mul_C, mul_div_right_comm]
    exact congrArg (· * _) ((coeff_growthTaylorSeries hx _ β).trans (by rw [q]; rfl))
  · have v : (fun t => (MvPowerSeries.C (Φ.val io z x (Φ.deRhamFormOfTensor e' t)) : PS n ℂ_[p])) =
        slotwiseTensorAction (fun _ => B.1.map .C) fun s => .C (io ((2 * Real.pi * Complex.I) ^ δ * e' s)) := funext fun t => by
      rw [← val_res h io z.2, ← dr, ← value_hom_eq_val hx, gm_map, gm_map, hB]
      simp only [growthValue_C]; rfl
    rw [v, ← tensorPower_mul₃, e, mul_assoc, ← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _), mul_one, dt, gm_map]
    simp only [growthTaylorHom_C]

theorem gm_back {N} (X : Tow Φ K N) (D : ∀ φ : X.S →+* ℂ_[p], (∀ f, ‖φ f‖ ≤ 1) → ∀ x : Fin n → ℂ_[p], (∀ i, ‖x i - φ (X.y i)‖ < 1) → ∃ ψ : X.S →+* ℂ_[p],
      (∀ f, ψ f = X.taylorSumAt φ x f ∧ ‖ψ f - φ f‖ < 1) ∧ (∀ i, ψ (X.y i) = x i) ∧ ∀ x', (∀ i, ‖x' i - x i‖ < 1) → X.taylorSumAt ψ x' = X.taylorSumAt φ x')
    {u} (hu : IsFlatFrameDerivatives (Φ := Φ) (K := K) u) (G : Φ.Good io z) (y : Φ.T) (nr : Φ.Near io y (io ∘ Φ.y z)) (ha : Φ.val io y (io ∘ Φ.y z) Φ.a = io (Φ.a z)) :
    Φ.Good io y ∧ ∀ f ∈ RegK Φ K, Φ.val io y (io ∘ Φ.y z) (ext Φ f) = io (f z) := by
  have h := H.fam
  have nr' : Φ.Near io z (io ∘ Φ.y y) := fun i => (norm_sub_rev _ _).trans_lt (nr i)
  let ev : Φ.T → BaseFunction Φ →+* ℂ_[p] := fun τ => io.comp (Pi.evalRingHom _ τ)
  have agree : ∀ (τ : Φ.T) (ψ : RegK Φ K →+* ℂ_[p]), (∀ c k, ψ ⟨cst Φ c, k⟩ = io c) → (∀ i k, ψ ⟨yy Φ i, k⟩ = io (Φ.y τ i)) →
      (∀ f : RegK Φ K, f.1 ∈ Pol Φ K → ψ f = ev τ f) ∧ (ψ ⟨_, a_mem⟩ = io (Φ.a τ) → ∀ f, ψ f = ev τ f) := fun τ ψ a b => by
    let A := (ψ.eqLocus ((ev τ).comp (RegK Φ K).subtype)).map (RegK Φ K).subtype
    have m : ∀ f : RegK Φ K, f.1 ∈ A ↔ ψ f = ev τ f := fun f => mem_map_sub f
    have P : Pol Φ K ≤ A := pol_ind (fun c k => (m ⟨_, pol_le (cst_pol k)⟩).2 (a c _)) fun i => (m ⟨_, pol_le (coordinate_mem_polynomialSubring i)⟩).2 (b i _)
    refine ⟨fun f k => (m f).1 (P k), fun e f => (m f).1 (reg_le P ((m ⟨_, a_mem⟩).2 e) ((m ⟨_, inv_mem_regularFunctions⟩).2 ?_) ((m ⟨_, bi_mem⟩).2 (a _ _)) f.2)⟩
    rw [eq_inv_of_mul_eq_one_right ((map_mul ψ _ _).symm.trans ((congrArg ψ (bd_unit H)).trans (map_one ψ))), (m _).1 (P (bd_mem H))]
    exact (map_inv₀ io _).symm
  obtain ⟨χ, hχ⟩ := val_reg H io z.2 G nr'
  have pl := (agree y χ (fun c _ => (hχ _).1.trans (val_cst h io z.2 _ c)) fun i _ => (hχ _).1.trans (value_extendZero_coordinate h io z.2 _ i)).1
  have hb := gm_nat G.1
  have P : Pol Φ K ≤ (AnalyticFunctionsDef1 p).comap (ev y) := fun f k => show ‖ev y f‖ ≤ 1 from pl ⟨f, pol_le k⟩ k ▸ (hχ _).2.1
  have b1 : ‖io (bd Φ y)‖ = 1 := (congrArg norm (pl ⟨_, pol_le (bd_mem H)⟩ (bd_mem H))).symm.trans
    (unit_norm χ (fun f => (hχ f).2.1) (IsUnit.of_mul_eq_one _ (bd_unit H)))
  have R : RegK Φ K ≤ (AnalyticFunctionsDef1 p).comap (ev y) := by
    refine reg_le P ?_ ?_ ?_
    · obtain ⟨k, C, B, w, m, e0, -⟩ := a_root H
      have : ‖io (Φ.b ^ k * Φ.a y)‖ ≤ 1 := int_norm (ev y) (fun r : Pol Φ K => P r.2) ⟨B, m, e0⟩
      rwa [map_mul, map_pow, map_natCast, norm_mul, norm_pow, hb, one_pow, one_mul] at this
    · change ‖io (bd Φ y)⁻¹‖ ≤ 1
      rw [map_inv₀, norm_inv, b1, inv_one]
    · change ‖io (Φ.b : ℂ)⁻¹‖ ≤ 1
      rw [map_inv₀, norm_inv, map_natCast, hb, inv_one]
  have mv : ∀ (τ : Φ.T) x f, X.taylorSumAt ((ev τ).comp X.S.subtype) x f = Φ.val io τ x (ext Φ f) := fun τ x f => tsum_congr fun β => by
    congr 1
    change io (((∏ i, (β i).factorial : ℕ) : ℂ) * _) / _ = _
    rw [map_mul, map_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 (gm_fac β))]
  obtain ⟨ψ, a1, a2, a3⟩ := D ((ev y).comp X.S.subtype) (fun f => int_norm (ev y) (fun r : RegK Φ K => R r.2) (X.int _ f.2)) _ nr
  have e1 : ∀ f, ψ f = Φ.val io y (io ∘ Φ.y z) (ext Φ f) := fun f => (a1 f).1.trans (mv y _ f)
  have e2 := (agree z (ψ.comp (Subring.inclusion X.le)) (fun c _ => (e1 _).trans (val_cst h io y.2 _ c)) fun i _ => a2 i).2
    ((e1 _).trans ((val_res h io y.2 _ Φ.a).trans ha))
  have e3 : ∀ f : RegK Φ K, Φ.val io z (io ∘ Φ.y y) (ext Φ f) = io (f.1 y) := fun f => by
    rw [← mv z _ ⟨f, X.le f.2⟩]
    refine Eq.trans (tsum_congr fun β => ?_) ((congrFun (a3 _ nr') ⟨f, X.le f.2⟩).trans ((tsum_eq_single 0 fun β k => ?_).trans ?_))
    · simp only [a2]
      exact congrArg (· / _ * _) (e2 ⟨_, coordDeriv_mem_regular H β f.2⟩).symm
    · obtain ⟨i, k⟩ := Finsupp.ne_iff.1 k
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) ((pow_eq_zero_iff k).2 (sub_self _)))
    · simp only [X.D_zero h]; simp; rfl
  refine ⟨⟨G.1, fun i => P (coordinate_mem_polynomialSubring i), ?_, ?_⟩, fun f k => (e1 ⟨f, X.le k⟩).symm.trans (e2 ⟨f, k⟩)⟩
  · rwa [bd, map_mul, map_pow, map_natCast, norm_mul, norm_pow, hb, one_pow, one_mul] at b1
  obtain ⟨J, hJ, -⟩ := (disc_of_good_of_near H G nr').fl u hu
  choose C hC using fun q : _ × _ => (hJ q.1 q.2).1
  refine ⟨Finset.univ.sup C, fun d i j => le_trans ?_ ((hC (i, j) d).trans (pow_le_pow_right₀ (one_le_degree_add_two d) (Finset.le_sup (Finset.mem_univ _))))⟩
  rw [(hJ i j).2.2, e3, hu, map_mul, map_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 (gm_fac d))]
omit H

theorem node_moves_holds : NodeMovesStatement := by
  intro K₀ n g l _ Φ K hf le fin ze
  have H : Std Φ K l := ⟨hf, le, fin⟩
  obtain ⟨X⟩ := hf.cover K le fin 0
  obtain ⟨C, hC⟩ := flatFrameAtMovingPoint_holds K₀ n g l Φ K hf le fin ze
  choose f a _ b using hC _ X
  have hu : IsFlatFrameDerivatives (Φ := Φ) (K := K) fun β i j => ⟨_, a β i j⟩ := b
  exact ⟨⟨_, hu⟩, fun p _ io z G => ⟨fun x => disc_of_good_of_near H G, gm_back H X (fun φ k => (residueDisc_holds K₀ n g l Φ K hf le fin ze _ X p φ k).2) hu G⟩⟩

end TranscendenceDegreeOne.E
