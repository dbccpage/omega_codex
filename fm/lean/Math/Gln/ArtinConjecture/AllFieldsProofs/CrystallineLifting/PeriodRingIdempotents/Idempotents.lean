import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.AinfCompleteness
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.DeRhamCoefficients
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Weights
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.AdmissibilityOpen
set_option autoImplicit false
noncomputable section
open Finset Polynomial
namespace ArtinAllFieldsProofs.AinfIdempotents
variable {p : ℕ} [hp : Fact p.Prime]

omit hp in
theorem d_facts (hp : p.Prime) : 0 < p ^ 2 - 1 ∧ p < p ^ 2 - 1 ∧ ¬ p ∣ p ^ 2 - 1 := by
  have h2 := hp.two_le
  have h4 : 2 * p ≤ p ^ 2 := by nlinarith
  refine ⟨by omega, by omega, fun h => ?_⟩
  have h5 : p ∣ p ^ 2 := dvd_pow_self p two_ne_zero
  have h6 := (Nat.dvd_add_right h).1 (show p ∣ p ^ 2 - 1 + 1 from by rw [Nat.sub_add_cancel (by omega)]; exact h5)
  exact hp.one_lt.ne' (Nat.dvd_one.1 h6)

theorem eq_one_of_untilt {η : PadicHodge.Fl p} (h : η ^ (p ^ 2 - 1) = 1) (hu : η.untilt = 1) : η = 1 := by
  have h0 : PreTilt.coeff 0 η = 1 := by rw [← PreTilt.mk_untilt_eq_coeff_zero, hu, map_one]
  have h1 : η ^ p ^ 2 = η := by
    rw [← Nat.sub_add_cancel (Nat.one_le_pow 2 p hp.out.pos), pow_succ, h, one_mul]
  have h2 : ∀ n : ℕ, η ^ p ^ (2 * n) = η := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h1]
  refine Perfection.ext fun n => ?_
  calc PreTilt.coeff n η = PreTilt.coeff n (η ^ p ^ (2 * n)) := by rw [h2]
    _ = PreTilt.coeff (0 + n) ((⇑(frobenius (PadicHodge.Fl p) p))^[n] (η ^ p ^ n)) := by
        rw [← coe_iterateFrobenius, iterateFrobenius_def, ← pow_mul, ← pow_add, two_mul, zero_add]
    _ = PreTilt.coeff 0 (η ^ p ^ n) := PreTilt.coeff_iterate_frobenius 0 n _
    _ = PreTilt.coeff n 1 := by simp [h0]

theorem exists_lift : ∃ (z : PadicAlgCl p) (ζ : PadicHodge.Fl p), IsPrimitiveRoot z (p ^ 2 - 1) ∧
    IsPrimitiveRoot ζ (p ^ 2 - 1) ∧ ((PreTilt.untilt ζ : PadicHodge.PadicComplexIntegers₃ p) : ℂ_[p]) = (z : ℂ_[p]) := by
  obtain ⟨hd, -, hpd⟩ := d_facts (p := p) hp.out
  have : NeZero (((p ^ 2 - 1 : ℕ)) : PadicAlgCl p) := ⟨Nat.cast_ne_zero.2 hd.ne'⟩
  have : NeZero (((p ^ 2 - 1 : ℕ)) : PadicHodge.Fl p) := ⟨fun h => hpd ((CharP.cast_eq_zero_iff (PadicHodge.Fl p) p _).1 h)⟩
  have : NeZero (p ^ 2 - 1) := ⟨hd.ne'⟩
  obtain ⟨ζ, hζ⟩ := PadicHodge.fl1.root (cyclotomic (p ^ 2 - 1) (PadicHodge.Fl p)) (cyclotomic.monic _ _)
    (by rw [natDegree_cyclotomic]; exact Nat.totient_pos.2 hd)
  rw [isRoot_cyclotomic_iff] at hζ
  obtain ⟨z₀, hz₀⟩ := IsAlgClosed.exists_root (cyclotomic (p ^ 2 - 1) (PadicAlgCl p))
    (degree_cyclotomic_pos _ _ hd).ne'
  rw [isRoot_cyclotomic_iff] at hz₀
  have hu : IsPrimitiveRoot (PreTilt.untilt ζ : PadicHodge.PadicComplexIntegers₃ p) (p ^ 2 - 1) := by
    refine IsPrimitiveRoot.mk_of_lt _ hd (by rw [← map_pow, hζ.pow_eq_one, map_one]) fun k hk hkd e => ?_
    exact hζ.pow_ne_one_of_pos_of_lt hk.ne' hkd (eq_one_of_untilt
      (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]) (by rw [map_pow, e]))
  have hu' : IsPrimitiveRoot ((PreTilt.untilt ζ : PadicHodge.PadicComplexIntegers₃ p) : ℂ_[p]) (p ^ 2 - 1) :=
    hu.map_of_injective (f := (𝓞_ℂ_[p]).subtype) Subtype.val_injective
  have hz₀' : IsPrimitiveRoot (algebraMap (PadicAlgCl p) ℂ_[p] z₀) (p ^ 2 - 1) :=
    hz₀.map_of_injective (RingHom.injective _)
  obtain ⟨i, -, hi⟩ := hz₀'.eq_pow_of_pow_eq_one hu'.pow_eq_one
  have e : algebraMap (PadicAlgCl p) ℂ_[p] (z₀ ^ i) = ((PreTilt.untilt ζ : PadicHodge.PadicComplexIntegers₃ p) : ℂ_[p]) := by
    rw [map_pow, hi]
  refine ⟨z₀ ^ i, ζ, ?_, hζ, by rw [← e, PadicComplex.coe_eq]⟩
  rw [← e] at hu'
  exact hu'.of_map_of_injective (RingHom.injective _)

theorem geom_zero {R : Type} [CommRing R] [IsDomain R] {w : R} {d : ℕ} (h : w ^ d = 1) (h1 : w ≠ 1) :
    ∑ j ∈ range d, w ^ j = 0 := by
  have e := mul_geom_sum w d
  rw [h, sub_self] at e
  exact (mul_eq_zero.1 e).resolve_left (sub_ne_zero.2 h1)

section
variable {A : Type} [CommRing A] [Algebra ℤ_[p] A]

theorem coefficient_algebraMap_eq_ainf_algebraMap (c : ℤ_[p]) : PadicHodge.aR p A (algebraMap _ _ c) = PadicHodge.iR p A (algebraMap _ _ c) := by
  unfold PadicHodge.aR PadicHodge.iR
  simp [Algebra.TensorProduct.algebraMap_apply]

theorem frobenius_ainf_teichmuller (x : PadicHodge.Fl p) : PadicHodge.φA (PadicHodge.tm x) = PadicHodge.tm (x ^ p) :=
  (WittVector.map_teichmuller p (frobenius (PadicHodge.Fl p) p) x).trans (by rw [frobenius_def])

theorem frobenius_tensor_teichmuller (x : PadicHodge.Fl p) : (PadicHodge.mφ p A).R (PadicHodge.iR p A (PadicHodge.tm x)) = PadicHodge.iR p A (PadicHodge.tm (x ^ p)) := by
  rw [PadicHodge.Mor.morphism_map_ainf]; exact congrArg _ (frobenius_ainf_teichmuller x)

theorem frobenius_tensor_coefficient (a : A) : (PadicHodge.mφ p A).R (PadicHodge.aR p A a) = PadicHodge.aR p A a := PadicHodge.Mor.morphism_map_coeff _ a
end

theorem exists_trace (z : PadicAlgCl p) (ζ : PadicHodge.Fl p) (hζ : ζ ^ (p ^ 2 - 1) = 1)
    (e : ((PreTilt.untilt ζ : PadicHodge.PadicComplexIntegers₃ p) : ℂ_[p]) = (z : ℂ_[p])) :
    ∃ c : ℤ_[p], algebraMap ℤ_[p] (PadicAlgCl p) c = z + z ^ p ∧
      algebraMap ℤ_[p] (PadicHodge.Ainf p) c = PadicHodge.tm ζ + PadicHodge.tm (ζ ^ p) := by
  have h1 : ζ ^ p ^ 2 = ζ := by
    rw [← Nat.sub_add_cancel (Nat.one_le_pow 2 p hp.out.pos), pow_succ, hζ, one_mul]
  obtain ⟨c, hc⟩ := PadicHodge.ai.fix (PadicHodge.tm ζ + PadicHodge.tm (ζ ^ p))
    (by rw [map_add, frobenius_ainf_teichmuller, frobenius_ainf_teichmuller, ← pow_mul, ← sq, h1, add_comm])
  refine ⟨c, (algebraMap (PadicAlgCl p) ℂ_[p]).injective ?_, hc.symm⟩
  have h := PadicHodge.ai.θ_alg c
  rw [← hc, map_add, PadicHodge.theta_teichmuller_eq_untilt₂, PadicHodge.theta_teichmuller_eq_untilt₂, map_pow] at h
  push_cast at h
  rw [e] at h
  rw [map_add, map_pow, ← PadicComplex.coe_eq, ← PadicComplex.coe_eq, h]
  rw [IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] (PadicAlgCl p), PadicComplex.coe_eq, ← IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p]]
  rfl

theorem exists_idem (E : PadicHodge.PadicCoeffField p) (hK : ∀ x : PadicAlgCl p, x ^ (p ^ 2 - 1) = 1 → x ∈ E) :
    ∃ e₀ e₁ : PadicHodge.AinfWithCoefficients p (PadicHodge.OE E), e₀ * e₀ = e₀ ∧ e₀ + e₁ = 1 ∧ (PadicHodge.mφ p (PadicHodge.OE E)).R e₀ = e₁ ∧
      (PadicHodge.mφ p (PadicHodge.OE E)).R e₁ = e₀ ∧
      ∀ (z : PadicHodge.OE E) (ζ : PadicHodge.Fl p), (z : PadicAlgCl p) ^ (p ^ 2 - 1) = 1 → ζ ^ (p ^ 2 - 1) = 1 →
        ((PreTilt.untilt ζ : PadicHodge.PadicComplexIntegers₃ p) : ℂ_[p]) = ((z : PadicAlgCl p) : ℂ_[p]) →
        PadicHodge.aR p (PadicHodge.OE E) z * e₀ = PadicHodge.iR p (PadicHodge.OE E) (PadicHodge.tm ζ) * e₀ := by
  obtain ⟨hd, hpd', hpd⟩ := d_facts (p := p) hp.out
  obtain ⟨z, ζ, hz, hζ, hu⟩ := exists_lift (p := p)
  set d := p ^ 2 - 1 with hd_def
  have hsq : p ^ 2 = d + 1 := by rw [hd_def, Nat.sub_add_cancel (Nat.one_le_pow 2 p hp.out.pos)]
  have : NeZero d := ⟨hd.ne'⟩
  have hzn : ‖z‖ ≤ 1 := ((pow_eq_one_iff_of_nonneg (norm_nonneg z) hd.ne').1 (by rw [← norm_pow, hz.pow_eq_one, norm_one])).le
  let Z : PadicHodge.OE E := ⟨z, hK z hz.pow_eq_one, hzn⟩
  have hZ : Z ^ d = 1 := Subtype.ext (by simpa [Z] using hz.pow_eq_one)
  obtain ⟨v, hv⟩ : IsUnit (d : ℤ_[p]) := PadicInt.isUnit_iff.2 (le_antisymm (PadicInt.norm_le_one _)
    (not_lt.1 fun h => hpd (by exact_mod_cast (PadicInt.norm_intCast_lt_one_iff (z := (d : ℤ))).1 (by exact_mod_cast h))))
  let f := PadicHodge.aR p (PadicHodge.OE E)
  let g : PadicHodge.Fl p →* PadicHodge.AinfWithCoefficients p (PadicHodge.OE E) := (PadicHodge.iR p (PadicHodge.OE E)).toMonoidHom.comp (WittVector.teichmuller p)
  set a := f Z with ha
  set b := g ζ with hb
  set b' := g (ζ ^ (d - 1)) with hb'
  set u := f (algebraMap ℤ_[p] (PadicHodge.OE E) (↑v⁻¹ : ℤ_[p])) with hu'
  have hud : u * (d : PadicHodge.AinfWithCoefficients p (PadicHodge.OE E)) = 1 := by
    rw [hu', ← map_natCast f, ← map_mul, ← map_natCast (algebraMap ℤ_[p] (PadicHodge.OE E)), ← map_mul, ← hv,
      Units.inv_mul, map_one, map_one]
  have had : a ^ d = 1 := by rw [ha, ← map_pow, hZ, map_one]
  have hbb : b' * b = 1 := by
    rw [hb', hb, ← map_mul, ← pow_succ, Nat.sub_add_cancel hd, hζ.pow_eq_one, map_one]
  have hb'd : b' ^ d = 1 := by rw [hb', ← map_pow, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, map_one]
  let X := a * b'
  have hX : X ^ d = 1 := by rw [mul_pow, had, hb'd, one_mul]
  set e := u * ∑ j ∈ range d, X ^ j with he
  have hXe : X * e = e := by
    have h := mul_geom_sum X d
    rw [hX, sub_self] at h
    linear_combination u * h
  have hXj : ∀ j : ℕ, X ^ j * e = e := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, mul_assoc, hXe, ih]
  have hee : e * e = e := by
    calc e * e = u * (∑ j ∈ range d, X ^ j) * e := rfl
      _ = u * ∑ j ∈ range d, X ^ j * e := by rw [mul_assoc, Finset.sum_mul]
      _ = u * (d * e) := by simp [hXj]
      _ = e := by rw [← mul_assoc, hud, one_mul]
  have hab : a * e = b * e := by linear_combination b * hXe - a * e * hbb
  let φ := (PadicHodge.mφ p (PadicHodge.OE E)).R
  have hφa : φ a = a := frobenius_tensor_coefficient _
  have hφu : φ u = u := frobenius_tensor_coefficient _
  have hφb : φ b' = b' ^ p := (frobenius_tensor_teichmuller _).trans (map_pow g _ _)
  have hb'p : b' ^ p ^ 2 = b' := by rw [hsq, pow_succ, hb'd, one_mul]
  have hφe : φ e = u * ∑ j ∈ range d, (a * b' ^ p) ^ j := by
    rw [he, map_mul, map_sum, hφu]
    simp only [map_pow, X, map_mul, hφa, hφb]
  have hφφ : φ (φ e) = e := by
    rw [hφe, map_mul, map_sum, hφu]
    simp only [map_pow, map_mul, hφa, hφb, ← pow_mul, ← sq, hb'p, he, X]
  have key : ∀ j : ℕ, b' ^ j + (b' ^ p) ^ j = (a ^ (d - 1)) ^ j + ((a ^ (d - 1)) ^ p) ^ j := by
    intro j
    have hζj : (ζ ^ ((d - 1) * j)) ^ (p ^ 2 - 1) = 1 := by
      rw [← hd_def, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    obtain ⟨c, c1, c2⟩ := exists_trace (z ^ ((d - 1) * j)) (ζ ^ ((d - 1) * j)) hζj
      (by rw [map_pow, SubmonoidClass.coe_pow, hu]; simp [PadicComplex.coe_eq])
    have c1' : algebraMap ℤ_[p] (PadicHodge.OE E) c = Z ^ ((d - 1) * j) + (Z ^ ((d - 1) * j)) ^ p :=
      Subtype.ext (c1.trans (by simp [Z]))
    have := coefficient_algebraMap_eq_ainf_algebraMap (A := PadicHodge.OE E) c
    rw [c1', c2] at this
    simp only [map_add, map_pow] at this
    rw [hb', ha]
    simp only [g, MonoidHom.coe_comp, Function.comp_apply, map_pow, ← pow_mul] at this ⊢
    rw [show (d - 1) * j * p = (d - 1) * p * j by ring] at this
    exact this.symm
  have hw1 : Z ^ (1 + (d - 1) * p) ≠ 1 := by
    intro h
    have h' : z ^ (1 + (d - 1) * p) = 1 := by simpa [Z] using congrArg Subtype.val h
    have e1 : z ^ (d * p) = z ^ ((d - 1) * p) * z ^ p := by
      rw [← pow_add, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hd]
    rw [pow_mul, hz.pow_eq_one, one_pow] at e1
    have e2 : z ^ 1 = z ^ p := by
      calc z ^ 1 = z ^ 1 * (z ^ ((d - 1) * p) * z ^ p) := by rw [← e1, mul_one]
        _ = z ^ p := by rw [← mul_assoc, ← pow_add, h', one_mul]
    exact hp.out.one_lt.ne (hz.pow_inj (by have := hp.out.one_lt; omega) hpd' e2)
  have hsum : e + φ e = 1 := by
    have hterm : ∀ j, (a * b') ^ j + (a * b' ^ p) ^ j = 1 + f (Z ^ (1 + (d - 1) * p)) ^ j := by
      intro j
      rw [mul_pow, mul_pow, ← mul_add, key, mul_add, ← mul_pow, ← mul_pow, ← pow_succ',
        Nat.sub_add_cancel hd, had, one_pow, map_pow, ← ha, ← pow_mul a (d - 1) p, ← pow_succ', Nat.add_comm ((d - 1) * p) 1]
    have hs : ∑ j ∈ range d, f (Z ^ (1 + (d - 1) * p)) ^ j = 0 := by
      simp only [← map_pow f]
      rw [← map_sum, geom_zero (by rw [← pow_mul, mul_comm, pow_mul, hZ, one_pow]) hw1, map_zero]
    rw [hφe, he, ← mul_add, ← Finset.sum_add_distrib]
    simp only [X, hterm]
    rw [Finset.sum_add_distrib, hs, add_zero]
    simpa using hud
  refine ⟨e, φ e, hee, hsum, rfl, hφφ, fun z' ζ' _ hζ' hu2 => ?_⟩
  obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one hζ'
  have hz' : z' = Z ^ i := by
    refine Subtype.ext ((algebraMap (PadicAlgCl p) ℂ_[p]).injective ?_)
    rw [← PadicComplex.coe_eq, ← hu2, ← hi, map_pow, SubmonoidClass.coe_pow, hu]
    simp [Z, PadicComplex.coe_eq]
  have hi' : ∀ j : ℕ, a ^ j * e = b ^ j * e := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => linear_combination a * ih + b ^ j * hab
  rw [hz', ← hi, map_pow, ← ha, hi', hb, ← map_pow]
  rfl

end ArtinAllFieldsProofs.AinfIdempotents
