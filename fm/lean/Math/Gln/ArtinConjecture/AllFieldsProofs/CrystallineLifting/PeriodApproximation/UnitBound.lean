import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.GaloisActionSpecialisation
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.Main
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Weights
set_option autoImplicit false
open scoped TensorProduct Matrix
open Ideal PadicHodge
noncomputable section
namespace ArtinAllFieldsProofs.SuccessiveApproximationLemma
variable {p : ℕ} [Fact p.Prime]

theorem coef_padicInt₃ : Coef p ℤ_[p] := ⟨fun a h => (mul_eq_zero.1 h).resolve_left
    (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero), by
  rw [← PadicInt.maximalIdeal_eq_span_p]; infer_instance⟩

theorem coef_ringOfIntegers (E : PadicCoeffField p) (hE : FiniteDimensional ℚ_[p] E) : Coef p (OE E) := (PadicHodge.nat.fin E hE).1

theorem fs1_unif (h : ℕ) : ∃ c : ℕ, ∀ (E : PadicCoeffField p), FiniteDimensional ℚ_[p] E → ∀ r : AinfWithCoefficients p (OE E),
    ∃ x : BmaxPlusWithCoefficients p (OE E), IsPowMultipleOfAmax p (OE E) 0 ((p : BmaxPlusWithCoefficients p (OE E)) ^ c * x) ∧
      (mφ p (OE E)).B x = (p : BmaxPlusWithCoefficients p (OE E)) ^ h * x ∧ xiD p (OE E) ^ h ∣ iota p (OE E) x - coeffAinfToBdRPlus p (OE E) r := by
  obtain ⟨c, hc⟩ := (PadicHodge.fs ℤ_[p] coef_padicInt₃).fs1 h
  refine ⟨c, fun E hE r => ?_⟩
  have hA := coef_ringOfIntegers E hE
  have hD := PadicHodge.drs (OE E) hA
  obtain ⟨z, rfl⟩ := ((PadicHodge.nat.fin E hE).2.1).2 r
  rw [← ιH_eq hD]
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, ⟨0, by simp⟩, by simp, by simp⟩
  | tmul a b =>
    obtain ⟨x, ⟨w, h1⟩, h2, e, h3⟩ := hc (iR p ℤ_[p] b)
    let o : ℤ_[p] →ₐ[ℤ_[p]] OE E := Algebra.ofId _ _
    refine ⟨rB p (OE E) (aR p (OE E) a) * (mx o).B x, ?_, ?_,
      ⟨coeffAinfToBdRPlus p (OE E) (aR p (OE E) a) * xD o e, ?_⟩⟩
    · refine ⟨algebraMap (AinfWithCoefficients p (OE E)) (AmaxWithCoefficients p (OE E)) (aR p (OE E) a) * (mx o).M w, ?_⟩
      have := congrArg (mx o).B h1
      simp only [pow_zero, one_mul, map_mul, map_pow, map_natCast, Mor.B_alg] at this ⊢
      rw [mul_left_comm, this]
      rfl
    · rw [map_mul, Mor.morphism_map_toBmax, Mor.morphism_map_coeff, ← coeffMap_frobenius_comm, h2, map_mul, map_pow, map_natCast]
      change rB p (OE E) (aR p (OE E) a) * _ = _
      ring
    · have e1 : algebraMap (IntegersTensorAinf E) (AinfWithCoefficients p (OE E)) (a ⊗ₜ[ℤ_[p]] b) = aR p (OE E) a * iR p (OE E) b := by
        simp [aR, iR, ← map_mul]
      have e2 : coeffAinfToBdRPlus p (OE E) (iR p (OE E) b) = xD o (coeffAinfToBdRPlus p ℤ_[p] (iR p ℤ_[p] b)) := by
        rw [xD_rD_eq_rD_mx]; exact congrArg _ (Mor.morphism_map_ainf (mx o) b).symm
      have := congrArg (xD o) h3
      rw [map_sub, map_mul, map_pow, xD_xiD, ← PadicHodge.nat.iota_x _ _ o coef_padicInt₃ hA, ← e2, ← ιH_eq hD] at this
      rw [map_mul, deRhamEmbedding_toBmax hD, e1, map_mul]
      linear_combination coeffAinfToBdRPlus p (OE E) (aR p (OE E) a) * this
  | add z w hz hw =>
    obtain ⟨x, ⟨s, a1⟩, a2, a3⟩ := hz
    obtain ⟨y, ⟨t, b1⟩, b2, b3⟩ := hw
    refine ⟨x + y, ⟨s + t, by rw [mul_add, a1, b1, map_add, mul_add]⟩, by rw [map_add, a2, b2, mul_add], ?_⟩
    rw [map_add (ιH hD), map_add (algebraMap _ _), map_add]
    convert dvd_add a3 b3 using 1
    ring

theorem fs1_ab (h : ℕ) : ∃ c : ℕ, ∀ (E : PadicCoeffField p) (hE : FiniteDimensional ℚ_[p] E),
    ∀ (a : ℤ), ∀ y ∈ PrimeXiPowerSubgroup (PadicHodge.drs (OE E) (coef_ringOfIntegers E hE)) h a, ∃ x ∈ FB p (OE E) (a - c),
      (mφ p (OE E)).B x = (p : BmaxPlusWithCoefficients p (OE E)) ^ h * x ∧
      xiD p (OE E) ^ h ∣ ιH (PadicHodge.drs (OE E) (coef_ringOfIntegers E hE)) x - y := by
  obtain ⟨c, hc⟩ := fs1_unif (p := p) h
  refine ⟨c, fun E hE a y => ?_⟩
  rintro ⟨r, d, rfl⟩
  have hD := PadicHodge.drs (OE E) (coef_ringOfIntegers E hE)
  obtain ⟨x, h1, h2, e, he⟩ := hc E hE r
  refine ⟨(primeUnitBmaxPlus p (OE E) ^ a : _ˣ) * x, (pU_zpow_mul_mem_FB_add_iff (-c) a x).2 ((pU_zpow_mul_mem_FB_add_iff _ c _).1 ?_), ?_,
    ⟨(pV hD ^ a : _ˣ) * e - d, ?_⟩⟩
  · simpa [unit_p_val_bmaxPlus] using (mem_FB_natCast_iff_SmB 0 _).2 h1
  · have : Units.map (mφ p (OE E)).B.toMonoidHom (primeUnitBmaxPlus p (OE E)) = primeUnitBmaxPlus p (OE E) :=
      Units.ext (map_natCast (mφ p (OE E)).B p)
    have h3 : (mφ p (OE E)).B ((primeUnitBmaxPlus p (OE E) ^ a : _ˣ) : BmaxPlusWithCoefficients p (OE E)) = (primeUnitBmaxPlus p (OE E) ^ a : _ˣ) := by
      conv_rhs => rw [← this, ← map_zpow]
      rfl
    rw [map_mul, h2, h3]; ring
  · rw [map_mul, ι_zpow, ιH_eq]
    linear_combination ((pV hD ^ a : _ˣ) : BdRPlusWithCoefficients p (OE E)) * he

theorem unit_bound (κ m : ℕ) : ∃ au : ℕ, ∀ (E : PadicCoeffField p), FiniteDimensional ℚ_[p] E → ∃ u : (BdRPlusWithCoefficients p (OE E))ˣ,
    iota p (OE E) (tB p (OE E)) = xiD p (OE E) * u ∧
    IsSmallInDeRham p (OE E) κ 0 ((p : BdRPlusWithCoefficients p (OE E)) ^ au * ((u⁻¹ ^ m : _ˣ) : BdRPlusWithCoefficients p (OE E))) := by
  have hD := PadicHodge.drs ℤ_[p] (coef_padicInt₃ (p := p))
  obtain ⟨u, hu⟩ := hD.iota_t.symm
  obtain ⟨au, hau⟩ := hD.bdd κ ((u⁻¹ ^ m : _ˣ) : BdRPlusWithCoefficients p ℤ_[p])
  refine ⟨au, fun E hE => ?_⟩
  let o : ℤ_[p] →ₐ[ℤ_[p]] OE E := Algebra.ofId _ _
  refine ⟨Units.map (xD o).toMonoidHom u, ?_, ?_⟩
  · have := congrArg (xD o) hu
    rw [map_mul, xD_xiD, ← PadicHodge.nat.iota_x _ _ o coef_padicInt₃ (coef_ringOfIntegers E hE), coeffMap_period_t] at this
    exact this.symm
  · have := hau.map o
    rw [map_mul, map_pow, map_natCast, Units.val_pow_eq_pow_val, map_pow] at this
    rw [Units.val_pow_eq_pow_val]
    exact this

theorem nontrivial_D (E : PadicCoeffField p) (hE : FiniteDimensional ℚ_[p] E) : Nontrivial (BdRPlusWithCoefficients p (OE E)) := by
  have hA := coef_ringOfIntegers E hE
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  have hB : ∀ x y : BmaxPlusWithCoefficients p (OE E), x = y := fun x y => (PadicHodge.drs (OE E) hA).iota_inj (Subsingleton.elim _ _)
  obtain ⟨c, hc⟩ := (PadicHodge.max (OE E) hA).fs3 0
  obtain ⟨q, hq⟩ := hc 1 1 ⟨0, hB _ _⟩
  have := congrArg (fun x : OE E => ‖(x : Qp p)‖) hq
  simp only [pow_one, MulMemClass.coe_mul, OneMemClass.coe_one, norm_one, norm_mul] at this
  have h1 : ‖((p : OE E) : Qp p)‖ < 1 := by
    rw [show ((p : OE E) : Qp p) = algebraMap ℚ_[p] (Qp p) p by simp, norm_algebraMap',
      Padic.norm_p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  nlinarith [q.2.2, norm_nonneg (q : Qp p), norm_nonneg ((p : OE E) : Qp p)]

end ArtinAllFieldsProofs.SuccessiveApproximationLemma
