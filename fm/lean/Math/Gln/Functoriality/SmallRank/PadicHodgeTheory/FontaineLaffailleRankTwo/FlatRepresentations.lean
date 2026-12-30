import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.OrdinaryRepresentations
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.EqualTracesConjugate
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffaille.LangTheoremOverTilt
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.AinfWithCoefficients
section
open Matrix PadicHodge IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement TameTaylorWilesSystems
noncomputable section
namespace TotallyRealModularity.FontaineLaffaille
variable (p : ℕ) [Fact p.Prime]
def IsUnitKummerClass (c : PadicHodge.Γ p → ZMod p) : Prop := ∃ ζ y : Qp p, IsPrimitiveRoot ζ p ∧ ‖y‖ = 1 ∧
  ∀ g, Deg g 0 0 → g y = ζ ^ (c g).val * y
def IsUnitKummerClassOver {k : Type} [Field k] [Algebra (ZMod p) k] (C : PadicHodge.Γ p → k) : Prop :=
  ∀ t : Module.Dual (ZMod p) k, IsUnitKummerClass p fun g => t (C g)
def L2 {k : Type} [Field k] (ρ : PadicHodge.Γ p → GL (Fin 2) k) : Prop := ∀ π : Qp p, π ^ (p ^ 2 - 1) = p → ∀ g, Deg g 0 0 →
  ∃ n : ℕ, ‖(n : Qp p) - (g π / π + (g π / π) ^ p)‖ < 1 ∧ (ρ g)⁻¹.val.trace = n
def H1u : Prop := ∀ (k : Type) [Field k] [Finite k] [Algebra ℤ_[p] k] [Algebra (ZMod p) k] (χ : PadicHodge.Γ p →* kˣ) (c₁ c₂ : PadicHodge.Γ p → k)
  (U : Subgroup (PadicHodge.Γ p)), p ≠ 2 → IsOpen (U : Set (PadicHodge.Γ p)) → (∀ g ∈ U, χ g = 1 ∧ c₁ g = 0 ∧ c₂ g = 0) →
  (∀ g, Deg g 0 0 → χ g = 1) → (∀ g h, c₁ (g * h) = c₁ g + cy p k g * χ g * c₁ h) →
  (∀ g h, c₂ (g * h) = c₂ g + cy p k g * χ g * c₂ h) → (χ ≠ 1 → IsUnitKummerClassOver p c₁) ∧
  (∀ a b : k, (∀ g, Deg g 0 0 → c₂ g = a * c₁ g + (cy p k g - 1) * b) → IsUnitKummerClassOver p c₁ → IsUnitKummerClassOver p c₂) ∧
  (IsUnitKummerClassOver p c₁ → IsUnitKummerClassOver p c₂ → ∃ a₁ a₂ b : k, (a₁ ≠ 0 ∨ a₂ ≠ 0) ∧ ∀ g, a₁ * c₁ g + a₂ * c₂ g = (cy p k g * χ g - 1) * b)
def TriangularUnitClassStatement : Prop := ∀ (k : Type) [Field k] [Finite k] [Algebra ℤ_[p] k] [Algebra (ZMod p) k] (X : GL (Fin 2) k) ρ Y, 11 ≤ p →
  IsFontaineLaffaille (p := p) 1 X ![0, 1] ρ Y → X.val 0 0 ≠ 0 → ∃ c : GL (Fin 2) k, (∀ g, (c * ρ g * c⁻¹).val 1 0 = 0) ∧
    (∀ g, Deg g 0 0 → (c * ρ g * c⁻¹).val 0 0 = 1 ∧ cy p k g * (c * ρ g * c⁻¹).val 1 1 = 1) ∧
    IsUnitKummerClassOver p fun g => (c * ρ g * c⁻¹).val 0 1 / (c * ρ g * c⁻¹).val 1 1
def TriangularFlatImplication : Prop := H1u p → TriangularUnitClassStatement p
def AntidiagonalLevelTwoStatement : Prop := ∀ (k : Type) [Field k] [Finite k] [Algebra ℤ_[p] k] (X : GL (Fin 2) k) ρ Y, 11 ≤ p →
  IsFontaineLaffaille (p := p) 1 X ![0, 1] ρ Y → X.val 0 0 = 0 → L2 p ρ
def U2 : Prop := ∀ (ρ ρ' : PadicHodge.Γ p → GL (Fin 2) (kl p)) (U : Subgroup (PadicHodge.Γ p)), p ≠ 2 → BreuilKisin.Hom ⊤ ρ → BreuilKisin.Hom ⊤ ρ' →
  IsOpen (U : Set (PadicHodge.Γ p)) → (∀ g ∈ U, ρ g = 1 ∧ ρ' g = 1) → (∀ g, (ρ g).val.det = (ρ' g).val.det) →
  (∀ g, Deg g 0 0 → ∀ n : ℕ, (∀ ζ : Qp p, ζ ^ p = 1 → g ζ = ζ ^ n) → (ρ g)⁻¹.val.det = n) → L2 p ρ → L2 p ρ' →
  ∃ c : GL (Fin 2) (kl p), ∀ g, ρ' g = c * ρ g * c⁻¹
omit [Fact p.Prime] in
def FlatOf : Prop := (∀ (p : ℕ) [Fact p.Prime], H1u p ∧ NonsplitCrystallineExtension p ∧ TriangularUnitClassStatement p ∧ AntidiagonalLevelTwoStatement p ∧ U2 p) → LocalCrystallineLiftSplit ∧ CrystallineReductionFlat
end TotallyRealModularity.FontaineLaffaille
end
end
section
open Matrix PadicHodge PadicHodge.Z PadicHodge.O TameTaylorWilesSystems TameTaylorWilesSystems.AinfFrobeniusEquations TameTaylorWilesSystems.Fr
noncomputable section
namespace TotallyRealModularity.FontaineLaffaille.s
variable {p : ℕ} [Fact p.Prime]

theorem associated_c0_qt_pb_pow : Associated (c0 (qt p)) (pb p ^ p) := by
  have := ((associated_qTilde_xi (p := p)).map φA).map c0
  rw [φΨ, c0_φ, c0_xi] at this
  exact this.trans (Associated.pow_pow (Associated.refl _).neg_left)

theorem sq_eq : p ^ 2 - 1 + 1 = p * p := by
  have := Nat.pow_pos (n := 2) (Fact.out : p.Prime).pos
  rw [Nat.sub_add_cancel this, sq]

theorem ex_z {π : Qp p} (hπ : π ^ (p ^ 2 - 1) = p) (g : PadicHodge.Γ p) : ∃ (z u v e : PadicHodge.Fl p) (n : ℕ), IsUnit u ∧
    (z ^ p) ^ p * u = c0 (qt p) * z ∧ z ^ p * v = c0 (mu p) ∧ σF g z = z * e ∧ pi0 p e + pi0 p e ^ p = n ∧
    ‖(n : Qp p) - (g π / π + (g π / π) ^ p)‖ < 1 := by
  have hp := (Fact.out : p.Prime)
  have h2 := hp.two_le
  have hs := sq_eq (p := p)
  have hm : p ^ 2 - 1 ≠ 0 := by nlinarith
  have hc : (π : ℂ_[p]) ^ (p ^ 2 - 1) = p := by
    have := congrArg (algebraMap (Qp p) ℂ_[p]) hπ
    rwa [map_pow, map_natCast] at this
  have π0 : (π : ℂ_[p]) ≠ 0 := fun h => p_ne_zero (p := p) (by rw [← hc, h, zero_pow hm])
  have π0' : π ≠ 0 := fun h => π0 (by rw [h]; exact map_zero (algebraMap (Qp p) ℂ_[p]))
  have hn : ‖(π : ℂ_[p])‖ ≤ 1 := by
    rw [← pow_le_one_iff_of_nonneg (norm_nonneg _) hm, ← norm_pow, hc]; exact norm_p_lt.le
  obtain ⟨w, hw⟩ := untilt_surj (p := p) ⟨π, (mem_padicComplexInt_iff_norm_le_one₃ _).2 hn⟩
  have hw' : (w.untilt : ℂ_[p]) = π := by rw [hw]
  have a1 : Associated (w ^ (p ^ 2 - 1)) (pb p) := by
    have : nF (w ^ (p ^ 2 - 1)) = nF (pb p) := by rw [tiltNorm_pow₃, tiltNorm_pFlat₄, nF, hw', ← norm_pow, hc]
    exact associated_of_dvd_dvd ((tilt_dvd_iff_nF_le _ _).2 this.ge) ((tilt_dvd_iff_nF_le _ _).2 this.le)
  have a2 : Associated ((w ^ p) ^ (p ^ 2 - 1)) (c0 (qt p)) := by
    rw [← pow_mul, mul_comm, pow_mul]; exact (a1.pow_pow).trans associated_c0_qt_pb_pow.symm
  obtain ⟨u, hu⟩ := a2
  obtain ⟨v, hv⟩ : (w ^ p) ^ p ∣ c0 (mu p) := by
    have d : ((w ^ p) ^ p) ^ (p - 1) ∣ c0 (mu p) ^ (p - 1) := by
      rw [← reduction_q_eq_pow, qq_eq_ww_mul_qt, map_mul, ← hu, ← pow_mul (w ^ p)]
      refine ((pow_dvd_pow _ ?_).mul_right _).mul_left _
      have : p * (p - 1) + p = p * p := by rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.pos]
      omega
    rw [tilt_dvd_iff_nF_le, tiltNorm_pow₃, tiltNorm_pow₃ _ (p - 1), pow_le_pow_iff_left₀ (tiltNorm_nonneg₄ _) (tiltNorm_nonneg₄ _) (by omega)] at d
    exact (tilt_dvd_iff_nF_le _ _).2 d
  obtain ⟨e, he⟩ : w ∣ σF g w := (tilt_dvd_iff_nF_le _ _).2 (tiltNorm_galois₃ g w).le
  set ω := g π / π with hω
  have ω1 : ω ^ (p * p) = ω := by
    rw [← hs, pow_succ, hω, div_pow, ← map_pow, hπ, map_natCast, div_self (by exact_mod_cast hp.ne_zero), one_mul]
  have eω : (e.untilt : ℂ_[p]) = algebraMap (Qp p) ℂ_[p] ω := by
    have := congrArg (fun x : PadicHodge.Fl p => (x.untilt : ℂ_[p])) he
    simp only [untilt_σF, map_mul, MulMemClass.coe_mul, hw'] at this
    rw [hω, map_div₀, eq_div_iff (show algebraMap (Qp p) ℂ_[p] π ≠ 0 from π0), mul_comm]
    refine this.symm.trans ?_
    change σC g (w.untilt : ℂ_[p]) = _
    rw [hw', σC_coe]; rfl
  have e1 : e.untilt ^ (p * p) = e.untilt := Subtype.ext (by
    rw [SubmonoidClass.coe_pow, eω, ← map_pow, ω1])
  have e2 : pi0 p e ^ (p * p) = pi0 p e := by rw [← residue_untilt, ← map_pow, e1]
  obtain ⟨n, hn⟩ := fix_dom (p := p) (x := pi0 p e + pi0 p e ^ p) (by
    rw [add_pow_char, ← pow_mul, e2, add_comm])
  rw [ZMod.castHom_apply, ← ZMod.natCast_val] at hn
  refine ⟨w ^ p, u, v, e ^ p, n.val, u.isUnit, ?_, hv.symm, by rw [map_pow, he, mul_pow], ?_, ?_⟩
  · rw [← hu, ← pow_mul (w ^ p), ← hs]; ring
  · rw [map_pow, ← pow_mul, e2, hn, add_comm]
  · have := (residue_eq_zero_iff_norm_lt_one₂ (a := (n.val : PadicComplexIntegers₃ p) - (e.untilt + e.untilt ^ p))).1 (by
      rw [map_sub, map_add, map_pow, residue_untilt, map_natCast, hn, sub_self])
    push_cast at this
    rw [eω, ← map_natCast (algebraMap (Qp p) ℂ_[p]), ← map_pow, ← map_add, ← map_sub] at this
    rw [← PadicComplex.norm_extends]; exact this

variable {k : Type} [Field k] [Finite k] [Algebra ℤ_[p] k]
omit [Finite k] in
theorem f_τ (x : PadicHodge.Fl p) : fR p k (τR k x) = τR k x ^ p := by
  rw [← map_pow]; exact (fR_i _).trans (congrArg _ (frobenius_teichmuller_ainf₂ x))
omit [Finite k] in
theorem g_τ (g : PadicHodge.Γ p) (x : PadicHodge.Fl p) : gR k g (τR k x) = τR k (σF g x) := (galois_ainfInclusion _ _).trans (congrArg _ (galois_teichmuller_ainf g x))
omit [Finite k] in
theorem Pi_τ (x : PadicHodge.Fl p) : PiR p k (τR k x) = τR k (pi0 p x) :=
  (pi_apply_ainf_inclusion _).trans (congrArg _ (WittVector.map_teichmuller _ _ _))
theorem τ_add (x y : PadicHodge.Fl p) : τR k (x + y) = τR k x + τR k y := by
  have hp : (p : k) = 0 := FB.p_zero
  have := iR_eq_tauR_c0_of_char hp (tm x + tm y)
  rw [map_add c0, coeffZero_teichmuller, coeffZero_teichmuller, map_add] at this
  exact this.symm

theorem ex_N {X : GL (Fin 2) k} {ρ Y} (H : IsFontaineLaffaille (p := p) 1 X ![0, 1] ρ Y) (h0 : X.val 0 0 = 0) {t u v : AinfWithCoefficients p k}
    (hu : IsUnit u) (ft : fR p k t = t ^ p) (h1 : (t ^ p) ^ p * u = iR p k (qt p) * t) (h2 : t ^ p * v = μR p k) :
    ∃ (c : GL (Fin 2) k) (N : Matrix (Fin 2) (Fin 2) (AinfWithCoefficients p k)), IsUnit N ∧
      c.val.map (aR p k) * (N * diagonal ![t, t ^ p]) = Y := by
  have := module_finite_padicInt₂ (p := p) (A := k)
  have hp := (Fact.out : p.Prime)
  have tp : t ^ p = t * t ^ (p - 1) := by rw [← pow_succ', Nat.sub_add_cancel hp.pos]
  let Q : Matrix (Fin 2) (Fin 2) (AinfWithCoefficients p k) := !![0, aR p k (X.val 0 1) * u;
    aR p k (X.val 1 0), aR p k (X.val 1 1) * u * t ^ (p - 1)]
  have hQ : IsUnit Q := by
    have := (Matrix.isUnit_iff_isUnit_det _).1 X.isUnit
    rw [det_fin_two, h0] at this
    have := (this.map (aR p k)).mul hu
    rw [Matrix.isUnit_iff_isUnit_det, det_fin_two_of]
    convert this using 1
    simp only [map_sub, map_mul, map_zero]; ring
  obtain ⟨N, hN, dN⟩ := ex_Y (p := p) (h := 0) (P := Q) ⟨hQ.unit⁻¹.val, by rw [pow_zero, one_smul, hQ.mul_val_inv]⟩
  have uN : IsUnit N := dN.unit (by simp)
  have e : Q * (diagonal ![t, t ^ p]).map (fR p k) = diagonal ![t, t ^ p] * WachFrobeniusMatrix X ![0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Q, WachFrobeniusMatrix, Matrix.mul_apply, diagonal, ft, h0]
    · linear_combination aR p k (X.val 0 1) * h1
    · ring
    · rw [tp] at h1 ⊢; linear_combination aR p k (X.val 1 1) * t ^ (p - 1) * h1
  obtain ⟨c, hc⟩ := exists_gl_mul_eq_of_frobenius_solutions (h := 1) (Y := N * diagonal ![t, t ^ p]) (Y' := Y) (P := WachFrobeniusMatrix X ![0, 1])
    (HasScaledRightInverse.unit_mul ⟨diagonal ![t ^ (p - 1) * v, v], by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [← h2, tp, mul_assoc]⟩ uN)
    (by rw [Matrix.map_mul, hN, Matrix.mul_assoc, e, Matrix.mul_assoc]) H.inv H.phi
  exact ⟨c, N, uN, hc⟩
end TotallyRealModularity.FontaineLaffaille.s

namespace TotallyRealModularity.FontaineLaffaille
open s
theorem ss (p : ℕ) [Fact p.Prime] : AntidiagonalLevelTwoStatement p := by
  intro k _ _ _ X ρ Y h11 H h0 π hπ g hg
  have hp : (p : k) = 0 := FB.p_zero
  have := module_finite_padicInt₂ (p := p) (A := k)
  obtain ⟨z, u, v, e, n, hu, h1, h2, h3, h4, h5⟩ := ex_z hπ g
  refine ⟨n, h5, coeffInclusion_injective (p := p) ?_⟩
  have h2' : τR k z ^ p * τR k v = μR p k := by rw [μR, iR_eq_tauR_c0_of_char hp, ← h2, map_mul, map_pow]
  obtain ⟨c, N, uN, hY⟩ := ex_N H h0 (hu.map (τR k)) (f_τ z)
    (by rw [iR_eq_tauR_c0_of_char hp, ← map_mul, ← h1, map_mul, map_pow, map_pow]) h2'
  obtain ⟨W, hW⟩ := H.gal g
  set t := τR k z with ht
  set D : Matrix (Fin 2) (Fin 2) (AinfWithCoefficients p k) := diagonal ![t, t ^ p] with hD
  have tp : t ^ p = t * t ^ (p - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  set D' : Matrix (Fin 2) (Fin 2) (AinfWithCoefficients p k) := diagonal ![t ^ (p - 1) * τR k v, τR k v] with hD'
  have DD : D * D' = μR p k • (1 : Matrix (Fin 2) (Fin 2) _) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hD, hD', ← h2', tp, mul_assoc]
  have DD' : D' * D = μR p k • (1 : Matrix (Fin 2) (Fin 2) _) := by
    rw [← DD, hD, hD', diagonal_mul_diagonal, diagonal_mul_diagonal]
    exact congrArg _ (funext fun _ => mul_comm _ _)
  set E : Matrix (Fin 2) (Fin 2) (AinfWithCoefficients p k) := diagonal ![τR k e, τR k e ^ p] with hE
  have gD : D.map (gR k g) = E * D := by
    have : gR k g t = τR k e * t := by rw [ht, g_τ, h3, map_mul, mul_comm]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hD, hE, diagonal, Matrix.mul_apply, this, mul_pow]
  set M := c.val.map (aR p k) * N with hM
  have uM : IsUnit M := (a_unit c).mul uN
  have key : (ρ g).val.map (aR p k) * M.map (gR k g) * E = M * (1 + μR p k ^ (p - 2) • (D * W * D')) := by
    refine AinfFrobeniusEquations.right_cancel (by simpa using mu_pow_mem_nonZeroDivisors (p := p) (A := k) 1) DD ?_
    rw [← hY, ← Matrix.mul_assoc _ N, ← hM, Matrix.map_mul] at hW
    erw [gD] at hW
    rw [Matrix.mul_assoc, Matrix.mul_assoc]
    refine hW.trans ?_
    rw [Matrix.mul_assoc M, Matrix.mul_assoc M, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_assoc _ D',
      DD', Matrix.mul_smul, Matrix.mul_smul, smul_smul, ← pow_succ, show p - 2 + 1 = p - 1 by omega]
    simp
  have k2 := congrArg (PiR p k).mapMatrix key
  have a1 : ∀ B : Matrix (Fin 2) (Fin 2) k, (PiR p k).mapMatrix (B.map (aR p k)) = B.map (aR p k) :=
    fun B => Matrix.ext fun i j => pi_apply_coeff_inclusion _
  have a2 : (PiR p k).mapMatrix (M.map (gR k g)) = (PiR p k).mapMatrix M := Matrix.ext fun i j => Pi_g hp hg _
  have a3 : (PiR p k).mapMatrix (μR p k ^ (p - 2) • (D * W * D')) = 0 := Matrix.ext fun i j => by
    simp [Pi_mu hp, show p - 2 ≠ 0 by omega]
  rw [map_mul, map_mul, map_mul, map_add, map_one, a1, a2, a3, add_zero, mul_one] at k2
  obtain ⟨U, hU⟩ := uM.map (PiR p k).mapMatrix
  rw [← hU] at k2
  have k3 : (ρ g)⁻¹.val.map (aR p k) = U.val * (PiR p k).mapMatrix E * U⁻¹.val := by
    rw [Units.eq_mul_inv_iff_mul_eq]
    conv_lhs => rw [← k2]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.map_mul, Units.inv_mul, matrix_one_map_ringHom, Matrix.one_mul]
  rw [AddMonoidHom.map_trace, map_natCast]
  erw [k3]
  rw [Matrix.trace_units_conj, ← map_natCast (iR p k), iR_eq_tauR_c0_of_char hp, map_natCast, ← h4, τ_add, map_pow]
  simp [hE, Pi_τ]
end TotallyRealModularity.FontaineLaffaille
end
end
