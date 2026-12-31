import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.FormalGeometry.NodeJets.HurwitzSeries
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.LegendreDisc.TensorTransport
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.Jets.TaylorCoefficientHeight

open Filter Topology Matrix Fintype NumberField
noncomputable section
namespace TranscendenceDegreeOne.E
open Classical MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw MumfordTateTateForms.LU
open MumfordTateTateForms (slotwiseTensorAction)
open MvPowerSeries (coeff)
variable {K₀ : IntermediateField ℚ ℂ} {n g l M N s : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}

theorem symplecticMatrix_mulVec_apply {S : Type} [CommRing S] (v : Fin (g + g) → S) (a : Fin g) :
    ((StandardIntegerMatrix g).map (↑) *ᵥ v) (a.castAdd g) = v (a.natAdd g) ∧ ((StandardIntegerMatrix g).map (↑) *ᵥ v) (a.natAdd g) = -v (a.castAdd g) := by
  have := a.2
  constructor
  · rw [mulVec, dotProduct, Finset.sum_eq_single (a.natAdd g) _ (by simp)]
    · simp [StandardIntegerMatrix, add_comm]
    · intro b _ h
      have : (b : ℕ) ≠ g + a := fun e => h (Fin.ext e)
      rw [map_apply, StandardIntegerMatrix, if_neg (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega), if_neg (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega)]; simp
  · rw [mulVec, dotProduct, Finset.sum_eq_single (a.castAdd g) _ (by simp)]
    · rw [map_apply, StandardIntegerMatrix, if_neg (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega), if_pos (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega)]; simp
    · intro b _ h
      have : (b : ℕ) ≠ a := fun e => h (Fin.ext e)
      have := b.2
      rw [map_apply, StandardIntegerMatrix, if_neg (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega), if_neg (by simp only [Fin.val_castAdd, Fin.val_natAdd]; omega)]; simp
theorem symplecticMatrix_mul_self (S : Type) [CommRing S] : ((StandardIntegerMatrix g).map (↑) : Mx g S) * (StandardIntegerMatrix g).map (↑) = -1 := by
  refine Matrix.ext_of_mulVec_single fun i => ?_
  rw [← mulVec_mulVec, neg_mulVec, one_mulVec]
  funext a
  induction a using Fin.addCases with
  | left a => rw [(symplecticMatrix_mulVec_apply _ a).1, (symplecticMatrix_mulVec_apply _ a).2]; rfl
  | right a => rw [(symplecticMatrix_mulVec_apply _ a).2, (symplecticMatrix_mulVec_apply _ a).1]; rfl
theorem period_transpose_mul_symplectic_mul (f : Φ.Fam l) {z} (hz : z ∈ Φ.T) : (Φ.per z)ᵀ * ((StandardIntegerMatrix g).map (↑) * Φ.per z) = (2 * Real.pi * Complex.I : ℂ)⁻¹ • Φ.E.map (↑) := by
  obtain ⟨Θ, -, hE, hP, hη, -⟩ := f.klein z hz
  ext x y
  have := Θ.leg (Pi.single x 1) (Pi.single y 1)
  simp only [hE, hP, hη, mulVec_single_one, MumfordTateTateForms.IntMatrixBilinearForm, Pi.single_apply, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, dotProduct, col_apply] at this
  have e : ∀ a, ((StandardIntegerMatrix g).map (↑) * Φ.per z : Mx g ℂ) a y = ((StandardIntegerMatrix g).map (↑) *ᵥ fun b => Φ.per z b y) a := fun _ => rfl
  rw [mul_apply, Fin.sum_univ_add]
  simp only [e, symplecticMatrix_mulVec_apply, transpose_apply]
  have p1 : ∀ a x, Φ.per z (Fin.castAdd g a) x = (2 * Real.pi * Complex.I : ℂ)⁻¹ * Φ.P z a x := fun a x => congrArg (_ * · x)
    (Fin.addCases_left (motive := fun _ => Fin (g + g) → ℂ) (left := Φ.P z) (right := Φ.η z) a)
  have p2 : ∀ a x, Φ.per z (Fin.natAdd g a) x = (2 * Real.pi * Complex.I : ℂ)⁻¹ * Φ.η z a x := fun a x => congrArg (_ * · x)
    (Fin.addCases_right (motive := fun _ => Fin (g + g) → ℂ) (left := Φ.P z) (right := Φ.η z) a)
  simp only [p1, p2, Matrix.smul_apply, smul_eq_mul, map_apply]
  rw [← inv_mul_cancel_left₀ Complex.two_pi_I_ne_zero (Φ.E x y : ℂ), ← this, mul_sub, mul_sub, sub_eq_add_neg, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_neg_distrib]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
theorem period_ratio_symplectic (f : Φ.Fam l) {z y} (hz : z ∈ Φ.T) (hy : y ∈ Φ.T) :
    (Φ.per y * (Φ.per z)⁻¹)ᵀ * ((StandardIntegerMatrix g).map (↑) * (Φ.per y * (Φ.per z)⁻¹)) = (StandardIntegerMatrix g).map (↑) := by
  have : ∀ A : Mx g ℂ, (A * (Φ.per z)⁻¹)ᵀ * ((StandardIntegerMatrix g).map (↑) * (A * (Φ.per z)⁻¹)) = ((Φ.per z)⁻¹)ᵀ * (Aᵀ * ((StandardIntegerMatrix g).map (↑) * A)) * (Φ.per z)⁻¹ := fun A => by
    simp only [transpose_mul, Matrix.mul_assoc]
  rw [this, period_transpose_mul_symplectic_mul f hy, ← period_transpose_mul_symplectic_mul f hz, ← this, mul_nonsing_inv _ (f.per_unit hz)]; simp

def IsNodeValue (N e : ℕ) (x : ℂ) : Prop := IsIntegral ℤ ((N : ℂ) ^ e * x) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ x‖ ≤ N ^ e
theorem IsNodeValue.mono {e N' e' x} (h : IsNodeValue N e x) (d : N ^ e ∣ N' ^ e') (z : N' ≠ 0) : IsNodeValue N' e' x :=
  ⟨by exact_mod_cast h_dvd (a := N ^ e) (by exact_mod_cast h.1) d, fun σ => (h.2 σ).trans (by exact_mod_cast Nat.le_of_dvd (by positivity) d)⟩
theorem hurwitz_of_coeff {F : PS n ℂ} (h : ∀ β : Fin n →₀ ℕ, β.degree ≤ M → IsNodeValue N (β.degree + (s + 1)) (fac β * coeff β F)) : Hur M N (s + 1) F := fun β b =>
  ⟨by simpa [mul_assoc] using (h β b).1, fun σ => ((h β b).2 σ).trans (by
    rw [pow_add]; gcongr; exact le_mul_of_one_le_left (by positivity) (by simp))⟩
theorem Hur.sq {F : PS n ℂ} (h : Hur M N 2 F) (t : 2 ≤ N) : Hur M (N ^ 2) 1 F := fun β b => by
  refine ⟨h_dvd (h β b).1 (Nat.mul_dvd_mul_right (by rw [← pow_mul]; exact pow_dvd_pow _ (by omega)) _), fun σ => ((h β b).2 σ).trans ?_⟩
  have : (2 : ℝ) ≤ N := by exact_mod_cast t
  push_cast
  rw [one_mul, pow_one, pow_two]; gcongr
theorem lb_pos (M) : 1 ≤ lb M := Nat.log_pos (by norm_num) (by omega)
theorem lb_mono {a} (h : a ≤ M) : lb a ≤ lb M := Nat.log_mono_right (by omega)

theorem sz_val (h : Std Φ K l) (z : Φ.T) (hz : Φ.fld z ≤ K) : ∃ N ≠ 0, ∀ N' (X : Tow Φ K N') s f, X.HasIntegralSize s f → IsNodeValue N s (f.1 z) := by
  haveI := h.3
  have F := h.fam
  let x : Option (Fin n) → ℂ := (·.elim (bd Φ z)⁻¹ (Φ.y z))
  have ax : ∀ i, IsAlgebraic ℚ (x i) := fun i => isAlgebraic_of_mem_finiteDimensional (K := K) (by
    cases i with
    | none => exact inv_mem (regular_apply_mem_field h z hz (pol_le (denominator_mem_polynomial_ring h)))
    | some i => exact regular_apply_mem_field h z hz (f := yy Φ i) (pol_le (Subring.subset_closure (.inr ⟨i, rfl⟩))))
  obtain ⟨u, u0, hu⟩ := exists_common_denominator_of_isAlgebraic x ax
  obtain ⟨B, hB⟩ := exists_common_bound_conjugates x ax
  refine ⟨(u * (2 + B)) ^ (cc Φ ^ 2 + 1 + 1), by positivity, fun N' X s f ⟨w, e, i, bd'⟩ => ?_⟩
  let φ : X.S →+* ℂ := (Pi.evalRingHom _ z).comp X.S.subtype
  have e' : f.1 z = φ w * x none ^ s := by
    show _ = w.1 z * (bd Φ z)⁻¹ ^ s
    have := bd_ne F z
    rw [e, Pi.mul_apply, Pi.pow_apply, mul_right_comm, ← mul_pow, mul_inv_cancel₀ this, one_pow, one_mul]
  have hPS : Pol Φ K ≤ X.S := (pol_le (Φ := Φ) (K := K)).trans X.le
  letI := polAlg hPS
  haveI : IsDomain X.S := isDomain_of_le_analyticSubring F (X.an' F)
  haveI : FaithfulSMul (MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) X.S := polynomialAlgebra_faithful F hPS
  haveI : Algebra.IsAlgebraic (MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) X.S := polAlg_alg h hPS fun f hf => X.int f hf
  have hX : ∀ i, algebraMap (MvPolynomial (Fin n) (IntegersAwayFrom₂ K 1)) X.S (MvPolynomial.X i) = X.y i := fun i => Subtype.ext (MvPolynomial.eval₂_X _ _ _)
  have q := scale_int ((polAlg_int hPS w).2 i) (fun φ' => by simp only [hX]; exact bd' φ') φ (h_int u) fun i => by rw [hX]; exact hu (some i)
  rw [e']
  refine ⟨?_, fun σ => ?_⟩
  · convert ((h_int (2 + B)).pow ((cc Φ ^ 2 + 1 + 1) * s)).mul (q.mul ((hu none).pow s)) using 1
    rw [Nat.cast_pow, Nat.cast_mul]
    generalize ((2 + B : ℕ) : ℂ) = b
    ring
  · have a := bd' (σ.toRingHom.comp φ)
    have b : ‖fun i => σ.toRingHom.comp φ (X.y i)‖ ≤ B := (pi_norm_le_iff_of_nonneg B.cast_nonneg).2 fun i => hB (some i) σ
    have c : (2 + B : ℝ) ≤ u * (2 + B) := le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 (Nat.pos_of_ne_zero u0))
    rw [map_mul, map_pow, norm_mul, norm_pow]
    push_cast
    rw [← pow_mul, add_mul _ 1, one_mul, pow_add]
    exact mul_le_mul (a.trans (pow_le_pow_left₀ (by positivity) (by linarith) _))
      (pow_le_pow_left₀ (norm_nonneg _) (by linarith [hB none σ]) _) (by positivity) (by positivity)

theorem node_values_holds : NodeJetsExist := fun K₀ n g l _ Φ K F le fd ze z hz => by
  have h : Std Φ K l := ⟨F, le, fd⟩
  haveI : NumberField K := ⟨⟩
  obtain ⟨N₀, N0, sz⟩ := sz_val h z hz
  obtain ⟨C, fl⟩ := flatFrameAtMovingPoint_holds K₀ n g l Φ K F le fd ze
  obtain ⟨X⟩ := h.fam.cover _ h.le h.fin 0
  choose s hs using fun f : RegK Φ K => ser_K h z hz f.2
  let S := (MumfordTateTateForms.LG.serHom F z).comp (Subring.inclusion (regularSubring_le_analyticSubring (K := K) F))
  have hS : ∀ f, Cx.toC (s f) = S f := hs
  have f0 : ∀ β : Fin n →₀ ℕ, (fac β : ℂ) ≠ 0 := fun β => Nat.cast_ne_zero.2 (Finset.prod_pos fun _ _ => Nat.factorial_pos _).ne'
  let T : Mx g (Φ.AnalyticSubring z) := fun a a' => ⟨_, F.period_mul_inv_mem_analyticSubring z.2 a a'⟩
  obtain ⟨J, hJ⟩ : ∃ J : Mx g (PS n K), J.map Cx.toC = T.map (Φ.serHom z) := ⟨fun a a' β => ⟨coeff β (Φ.serHom z (T a a')), by
    obtain ⟨f, m, -, e⟩ := fl _ X β a a'
    have := mul_mem (inv_mem (natCast_mem K (fac β))) (regular_apply_mem_field h z hz m)
    rwa [e, ← fac, inv_mul_cancel_left₀ (f0 β)] at this⟩, rfl⟩
  have hJ' : ∀ a a', Cx.toC (J a a') = Φ.serHom z (T a a') := fun a a' => congrFun₂ hJ a a'
  have sy : Jᵀ * ((StandardIntegerMatrix g).map (↑) * J) = (StandardIntegerMatrix g).map (↑) := Matrix.ext fun a a' => Cx.toC_inj (by
    have : Φ.serHom z ((Tᵀ * ((StandardIntegerMatrix g).map ((↑) : ℤ → Φ.AnalyticSubring z) * T)) a a') = Φ.serHom z (StandardIntegerMatrix g a a') := F.ser_congr z.2 fun τ hτ => by
      have := congrFun₂ (period_ratio_symplectic F z.2 hτ) a a'
      let ε : Φ.AnalyticSubring z →+* ℂ := (Pi.evalRingHom _ τ).comp (Φ.AnalyticSubring z).subtype
      rw [show Φ.per τ * (Φ.per z)⁻¹ = T.map ε from rfl] at this
      show ε ((Tᵀ * ((StandardIntegerMatrix g).map ((↑) : ℤ → Φ.AnalyticSubring z) * T)) a a') = ε (StandardIntegerMatrix g a a')
      simpa only [mul_apply, map_sum, map_mul, transpose_apply, map_apply, map_intCast] using this
    simpa only [mul_apply, map_sum, map_mul, transpose_apply, map_apply, map_intCast, hJ'] using this)
  have iv : -((StandardIntegerMatrix g).map (↑) * Jᵀ * (StandardIntegerMatrix g).map (↑)) * J = 1 := by
    rw [neg_mul, mul_assoc, mul_assoc, sy, symplecticMatrix_mul_self, neg_neg]
  let A : ℕ := 2 + card (Fin (g + g) × Fin (g + g))
  let N := A * N₀ ^ (C + 1)
  have A0 : A ≠ 0 := by positivity
  have z1 : N ≠ 0 := by positivity
  have d0 : N₀ ∣ N ^ 2 := (dvd_pow_self _ (by omega)).trans ((dvd_mul_left _ _).trans (dvd_pow_self _ two_ne_zero))
  have AN : ∀ M, A ≤ N ^ lb M := fun M => Nat.le_of_dvd (by positivity) ((dvd_mul_right _ _).trans (dvd_pow_self _ (Nat.ne_of_gt (lb_pos M))))
  have H : ∀ M a a', Hur M (N ^ lb M) 1 (Cx.toC (J a a')) := fun M a a' => hurwitz_of_coeff fun β b => by
    obtain ⟨f, -, m, e⟩ := fl _ X β a a'
    have := sz _ _ _ _ m
    rw [e] at this
    rw [hJ']
    refine this.mono ((pow_dvd_pow _ ?_).trans (?_ : N₀ ^ ((C + 1) * lb M * (β.degree + 1)) ∣ _)) (by positivity)
    · rw [mul_right_comm]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (lb_mono b))
    · rw [pow_mul, pow_mul]; exact pow_dvd_pow_of_dvd (pow_dvd_pow_of_dvd (dvd_mul_left _ _) _) _
  have j1 : ∀ a a', |StandardIntegerMatrix g a a'| ≤ 1 := fun a a' => by unfold StandardIntegerMatrix; split_ifs <;> simp
  refine ⟨{ y := fun i => ⟨_, regular_apply_mem_field h z hz (f := yy Φ i) (pol_le (Subring.subset_closure (.inr ⟨i, rfl⟩)))⟩
            y_eq := fun _ => rfl
            s := { toFun := s
                   map_one' := Cx.toC_inj (by rw [hS, map_one, map_one])
                   map_zero' := Cx.toC_inj (by rw [hS, map_zero, map_zero])
                   map_mul' := fun a b => Cx.toC_inj (by rw [map_mul, hS, hS, hS, map_mul])
                   map_add' := fun a b => Cx.toC_inj (by rw [map_add, hS, hS, hS, map_add]) }
            s_eq := hs
            J := ⟨J, _, mul_eq_one_comm.1 iv, iv⟩
            J_eq := hJ'
            J_inv := rfl
            dR := fun δ e e' he t => ?_
            N := N ^ 2
            two := le_trans (by omega : 2 ≤ A) (Nat.le_of_dvd (by positivity) ((dvd_mul_right _ _).trans (dvd_pow_self _ two_ne_zero)))
            hur := fun M a a' => ⟨(H M a a').mono le_rfl (pow_dvd_pow_of_dvd (dvd_pow_self _ two_ne_zero) _) (by positivity), ?_⟩
            sz := fun N' X s f m => (sz _ _ _ _ m).mono (pow_dvd_pow_of_dvd d0 _) (by positivity)
            nice := fun N' X t s f M m => hurwitz_of_coeff fun β b => (sz _ _ _ _ (m β)).mono ?_ (by positivity) }⟩
  · let G : Φ.AnalyticSubring z := ∑ b : Fin (2 * δ) → Fin (g + g), (∏ i, T (t i) (b i)) * ⟨fun _ => Φ.deRhamFormOfTensor e b z, analyticAt_const⟩
    have : Φ.deRhamFormOfTensor e t = G := funext fun y => by
      have := tensorPower_mul₃ (Φ.per y * (Φ.per z)⁻¹) (Φ.per z) (fun t => (e t : ℂ))
      rw [Matrix.nonsing_inv_mul_cancel_right _ _ (F.per_unit z.2)] at this
      rw [deRhamFormOfTensor, this, slotwiseTensorAction, Finset.mul_sum]
      simp only [G, T, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul, SubmonoidClass.coe_finsetProd, Finset.sum_apply, Pi.mul_apply,
        Finset.prod_apply, deRhamFormOfTensor, mul_left_comm]
    rw [this, slotwiseTensorAction, map_sum]
    refine ((map_sum (Φ.serHom z) _ _).trans (Finset.sum_congr rfl fun b _ => ?_)).symm
    rw [map_mul, map_mul, map_prod, map_prod, MvPowerSeries.map_C]
    exact congrArg₂ _ (Finset.prod_congr rfl fun i _ => (hJ' _ _).symm) ((Raw.ser_const _).trans (congrArg _ (he b).symm))
  · have := (Hur.sum (A := Finset.univ) (a := fun x : Fin (g + g) × Fin (g + g) => -(StandardIntegerMatrix g a x.2 * StandardIntegerMatrix g x.1 a')) (t := 1) (fun x _ => H M x.1 x.2)
      ((Finset.sum_le_sum (g := fun _ => 1) fun x _ => by rw [abs_neg, abs_mul]; exact mul_le_one₀ (j1 _ _) (abs_nonneg _) (j1 _ _)).trans (by
        rw [Finset.sum_const, pow_one, nsmul_one]; exact Nat.cast_le.2 (le_trans (Nat.le_add_left _ 2) (AN M))))).sq (le_trans (by omega) (AN M))
    rw [pow_right_comm]
    convert this using 1
    show Cx.toC ((-((StandardIntegerMatrix g).map (↑) * Jᵀ * (StandardIntegerMatrix g).map (↑)) : Mx g _) a a') = _
    simp only [Matrix.neg_apply, mul_apply, map_neg, map_sum, map_mul, map_apply, map_intCast, transpose_apply, Fintype.sum_prod_type, Finset.sum_mul, ← Finset.sum_neg_distrib,
      zsmul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by push_cast; ring
  · rw [← pow_mul (N ^ 2)]
    refine pow_dvd_pow_of_dvd_of_le d0 ?_
    have a : t * β.degree * lb β.degree ≤ (t + 1) * lb M * β.degree := by
      rw [mul_right_comm]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (lb_mono b))
    have c : 1 * (s + 1) ≤ (t + 1) * lb M * (s + 1) := Nat.mul_le_mul_right _ (Nat.mul_pos (by omega) (lb_pos M))
    rw [mul_add]
    exact (add_comm _ _).le.trans (add_le_add a (by omega))

end TranscendenceDegreeOne.E
