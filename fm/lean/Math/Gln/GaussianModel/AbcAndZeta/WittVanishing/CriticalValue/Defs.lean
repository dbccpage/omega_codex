import Gln.ForMathlib.CommutativeAlgebra.Augmentation
import Gln.ForMathlib.NumberField.House.Ball
import Gln.ForMathlib.NumberField.Presentation.Separation
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open NumberField MvPolynomial IsDedekindDomain

noncomputable section

namespace WittVanishing

open IntegerVarPolynomial

variable {F : Type} [Field F] {S : Finset (𝓞 F)} {k m n : ℕ} {x : 𝓞 F}
  {P : MvPolynomial (𝓞 F) (𝓞 F)}

variable (F n) in
def intCoeffsToOrder : Subring (MvPolynomial (𝓞 F) (𝓞 F)) :=
  ((Ideal.Quotient.mk (vanishingIdealAt ^ n)).comp (map (algebraMap ℤ F))).range.comap
    ((Ideal.Quotient.mk _).comp (map (algebraMap _ F)))

theorem mem_intCoeffsToOrder : P ∈ intCoeffsToOrder F n ↔
    ∃ c, map (algebraMap ℤ F) c - map (algebraMap _ F) P ∈ vanishingIdealAt ^ n := by
  simp [intCoeffsToOrder, Ideal.Quotient.eq]

theorem X_mem_intCoeffsToOrder : X x ∈ intCoeffsToOrder F n := mem_intCoeffsToOrder.2 ⟨X x, by simp⟩

def IsCriticalValue (n : ℕ) (x : 𝓞 F) : Prop := C x ∈ intCoeffsToOrder F n

section

variable (presented : ∀ a : 𝓞 F, ∃ c ∈ ofDegreeLE ℤ S k, value c = a)
include presented

theorem ofDegreeLE_add_le_sup_pow (n : ℕ) : ofDegreeLE ℤ S (2 * n * k + k) ≤
    ofDegreeLE ℤ S (2 * n * k) ⊔ (vanishingIdealAt ^ n).restrictScalars ℤ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) * k + k = 2 * k + (2 * n * k + k) by ring, ofDegreeLE_add]
    refine Submodule.mul_le.2 fun u hu v hv => ?_
    obtain ⟨a, ha⟩ := exists_coe_eq_value (mem_ofDegreeLE_of_tower _ hu)
    obtain ⟨u', hu', value_eq⟩ := presented a
    obtain ⟨v', hv', w, hw, eq⟩ := Submodule.mem_sup.1 (ih hv)
    have difference : u - u' ∈ ofDegreeLE ℤ S (2 * k) :=
      sub_mem hu (ofDegreeLE_mono (by omega) subset_rfl hu')
    have low : u' * v + (u - u') * v' ∈ ofDegreeLE ℤ S (2 * (n + 1) * k) :=
      add_mem (ofDegreeLE_mono (by linarith) subset_rfl (SetLike.mul_mem_graded hu' hv))
        (ofDegreeLE_mono (by linarith) subset_rfl (SetLike.mul_mem_graded difference hv'))
    have high : w * (u - u') ∈ vanishingIdealAt ^ (n + 1) :=
      Ideal.mul_mem_mul hw (by simp [value_eq, ha])
    exact Submodule.mem_sup.2 ⟨_, low, _, high, by linear_combination (u - u') * eq⟩

theorem IsCriticalValue.exists_mem_ofDegreeLE (hx : IsCriticalValue n x) :
    ∃ c ∈ ofDegreeLE ℤ S (2 * n * k), c - C (x : F) ∈ vanishingIdealAt ^ n := by
  have lower := ofDegreeLE_add_le_sup_pow presented n
  choose T hT value_T using presented
  obtain ⟨c, hc⟩ := mem_intCoeffsToOrder.1 hx
  let φ : IntegerVarPolynomial F →ₐ[F] IntegerVarPolynomial F := aeval T
  have value_eq : value.comp φ = value := algHom_ext (by simp [φ, value_T])
  have le : vanishingIdealAt ≤ vanishingIdealAt.comap φ := fun P hP => congr($value_eq P).trans hP
  have near : aeval T c - C (x : F) ∈ vanishingIdealAt ^ n := by
    simpa [φ, ← aeval_map_algebraMap F T c] using
      Ideal.le_comap_pow φ n (Ideal.pow_right_mono le n hc)
  have reduced (P : MvPolynomial (𝓞 F) ℤ) :
      aeval T P ∈ ofDegreeLE ℤ S (2 * n * k) ⊔ (vanishingIdealAt ^ n).restrictScalars ℤ := by
    induction P using MvPolynomial.induction_on with
    | C z => exact Submodule.mem_sup_left (by simpa using zsmul_mem one_mem_ofDegreeLE z)
    | add P P' hP hP' => simpa using add_mem hP hP'
    | mul_X P b hP =>
      obtain ⟨u, hu, w, hw, eq⟩ := Submodule.mem_sup.1 hP
      rw [map_mul, aeval_X, ← eq, add_mul]
      exact add_mem (lower (SetLike.mul_mem_graded hu (hT b)))
        (Submodule.mem_sup_right (Ideal.mul_mem_right _ _ hw))
  obtain ⟨u, hu, w, hw, eq⟩ := Submodule.mem_sup.1 (reduced c)
  exact ⟨u, hu, by simpa [← eq, sub_right_comm] using sub_mem near hw⟩

end

theorem map_mem_vanishingIdealAt_pow (hP : P ∈ RingHom.ker (eval id) ^ n) :
    map (algebraMap _ F) P ∈ vanishingIdealAt ^ n := by
  refine Ideal.le_comap_pow _ n (Ideal.pow_right_mono (fun Q hQ => ?_) n hP)
  simpa [value, aeval_def, eval₂_map, eval₂_comp, Function.comp_def] using congr(algebraMap _ F $hQ)

theorem mem_intCoeffsToOrder_of_mem_ker_pow (hP : P ∈ RingHom.ker (eval id) ^ n) :
    P ∈ intCoeffsToOrder F n :=
  mem_intCoeffsToOrder.2 ⟨0, by simpa using map_mem_vanishingIdealAt_pow hP⟩

variable [NumberField F]

theorem mem_intCoeffsToOrder_of_mem_map_different_pow_sup {i : ℕ} (hi : (m + 1) * m ≤ i + 1)
    (hP : P ∈ (differentIdeal ℤ (𝓞 F) ^ i).map C ⊔ RingHom.ker (eval id) ^ (m + 1))
    (zero : eval id P = 0) : P ∈ intCoeffsToOrder F (m + 1) := by
  obtain ⟨P, coeff_mem, ν, hν, rfl⟩ := Submodule.mem_sup.1 hP
  refine add_mem ?_ (mem_intCoeffsToOrder_of_mem_ker_pow hν)
  replace zero : eval id P = 0 := by simpa using sub_mem zero (Ideal.pow_le_self m.succ_ne_zero hν)
  obtain ⟨E, E_mem, hE, value_eq⟩ := exists_separatesConjugates_mem_coeffsIn_inverseDifferent F
  set I := inverseDifferent F
  let Q := map (algebraMap _ F) P
  let R := 1 - (1 - E ^ (m + 1)) ^ m
  have near : trace (Q * R) - Q ∈ vanishingIdealAt ^ (m + 1) :=
    hE.trace_hermite_interpolation value_eq (map_mem_vanishingIdealAt_pow (by simpa)) (add_comm m 1)
  let M := coeffsIn (𝓞 F) I
  have one_le : 1 ≤ M := by simpa [M] using Submodule.one_le_traceDual_one
  have one_mem (j : ℕ) : 1 ∈ M ^ j := Submodule.one_le.1 (one_le_pow_of_one_le' one_le j)
  have power : (1 - E ^ (m + 1)) ^ m ∈ M ^ ((m + 1) * m) :=
    pow_mul M .. ▸ Submodule.pow_mem_pow _ (sub_mem (one_mem _) (M.pow_mem_pow E_mem _)) m
  have R_mem : R ∈ M ^ (i + 1) := pow_le_pow_right' one_le hi (sub_mem (one_mem _) power)
  have Q_mem : Q ∈ coeffsIn (𝓞 F) ((1 / I) ^ i) := fun a => by
    rw [coeff_map, ← coeSubmodule_differentIdeal ℤ ℚ]
    exact (Submodule.map_pow _ (Algebra.ofId _ F) _).le
      (Submodule.mem_map_of_mem (mem_map_C_iff.1 coeff_mem a))
  have cleared : (1 / I) ^ i * I ^ (i + 1) ≤ I := by
    grw [pow_succ, ← mul_assoc, ← mul_pow, mul_comm (1 / I), Submodule.mul_one_div_le_one, one_pow,
      one_mul]
  have product : Q * R ∈ coeffsIn (𝓞 F) ((1 / I) ^ i * I ^ (i + 1)) :=
    (coeffsIn_mul ..).ge (Submodule.mul_mem_mul Q_mem (le_coeffsIn_pow R_mem))
  obtain ⟨c, hc⟩ : trace (Q * R) ∈ Set.range (map (algebraMap ℤ F)) :=
    mem_range_map_iff_coeffs_subset.2 fun z hz => by
      obtain ⟨a, -, rfl⟩ := mem_coeffs_iff.1 hz
      exact (mem_inverseDifferent.1 (cleared (product a)) 1).imp fun c hc => by simp_all
  exact mem_intCoeffsToOrder.2 ⟨c, by rwa [hc]⟩

variable (n) in
def criticalValueExponent (δ : ℕ) : ℕ := if δ = 0 then 0 else δ * (n * (n - 1) - 1) + (n - 1)

theorem criticalValueExponent_le (δ : ℕ) : criticalValueExponent n δ ≤ n ^ 2 * δ := by
  obtain rfl | pos := δ.eq_zero_or_pos
  · simp [criticalValueExponent]
  calc _ ≤ δ * (n * (n - 1)) + δ * n := by
        grw [criticalValueExponent, if_neg pos.ne', Nat.sub_le (_ * _),
          ← Nat.le_mul_of_pos_left n pos]
        omega
    _ = n ^ 2 * δ := by cases n <;> grind

theorem exists_mul_mem_intCoeffsToOrder (v : HeightOneSpectrum (𝓞 F))
    (hP : P ∈ v.asIdeal.comap (eval id) ^ criticalValueExponent (m + 1) (v.differentExponent ℚ))
    (zero : eval id P = 0) : ∃ s ∈ intCoeffsToOrder F (m + 1),
      eval id s ∉ v.asIdeal ∧ s * P ∈ intCoeffsToOrder F (m + 1) := by
  set δ := v.differentExponent ℚ
  obtain ⟨J, split, not_dvd⟩ : ∃ J, differentIdeal (𝓞 ℚ) (𝓞 F) = v.asIdeal ^ δ * J ∧
      ¬ v.asIdeal ∣ J :=
    (FiniteMultiplicity.of_prime_left v.prime differentIdeal_ne_bot).exists_eq_pow_mul_and_not_dvd
  obtain ⟨z, hz, notMem⟩ := SetLike.not_le_iff_exists.1 (mt Ideal.dvd_iff_le.2 not_dvd)
  let i := (m + 1) * m - 1
  refine ⟨X z ^ (i + m), pow_mem X_mem_intCoeffsToOrder _,
    by simpa using mt (v.isPrime.mem_of_pow_mem _) notMem, ?_⟩
  let W (I : Ideal (𝓞 F)) := I.map C ⊔ RingHom.ker (eval id) ^ (m + 1)
  have taylor (I : Ideal (𝓞 F)) (j) : I.comap (eval id) ^ (j + m) ≤ W (I ^ j) :=
    Ideal.comap_pow_le_map_sup_ker_pow (aeval id) I j m
  have s_mem : X z ^ (i + m) ∈ W (J ^ i) := taylor J i (Ideal.pow_mem_pow (by simpa) _)
  have P_mem : P ∈ W (v.asIdeal ^ (δ * i)) := by
    by_cases unramified : δ = 0
    · simp [W, unramified, Ideal.map_top]
    · exact taylor _ _ ((if_neg unramified : criticalValueExponent (m + 1) δ = _) ▸ hP)
  have product : W (v.asIdeal ^ (δ * i)) * W (J ^ i) ≤ W (differentIdeal ℤ (𝓞 F) ^ i) := by
    rw [differentIdeal_int_eq, split, mul_pow, ← pow_mul]
    simp only [W, Ideal.map_mul, Ideal.sup_mul, Ideal.mul_sup, sup_assoc]
    gcongr
    simp [Ideal.mul_le_left, Ideal.mul_le_right]
  exact mem_intCoeffsToOrder_of_mem_map_different_pow_sup (by omega)
    (product (Ideal.mul_mem_mul_rev P_mem s_mem)) (by simp [zero])

theorem isCriticalValue_of_locally_intCoeffsToOrder
    (near : ∀ v : HeightOneSpectrum (𝓞 F), ∃ Q ∈ intCoeffsToOrder F n, C x - Q ∈
      v.asIdeal.comap (eval id) ^ criticalValueExponent n (v.differentExponent ℚ)) :
    IsCriticalValue n x := by
  obtain _ | m := n
  · simp [IsCriticalValue, mem_intCoeffsToOrder]
  set R := intCoeffsToOrder F (m + 1)
  let π := (eval id).comp R.subtype
  have onto : Function.Surjective π := fun a => ⟨⟨_, X_mem_intCoeffsToOrder⟩, eval_X a⟩
  refine Subring.mem_of_forall_exists_mul_mem onto (fun _ => mem_intCoeffsToOrder_of_mem_ker_pow)
    fun 𝔭 maximal => ?_
  let v : HeightOneSpectrum (𝓞 F) := ⟨𝔭, maximal.isPrime, NeZero.ne 𝔭⟩
  obtain ⟨Q, hQ, close⟩ := near v
  set e := criticalValueExponent (m + 1) (v.differentExponent ℚ)
  obtain ⟨c, hc, value_eq⟩ : ∃ c ∈ 𝔭.comap π ^ e, π c = eval id (C x - Q) := by
    rw [← Ideal.mem_map_iff_of_surjective π onto, Ideal.map_pow, 𝔭.map_comap_of_surjective π onto]
    exact Ideal.le_comap_pow _ e close
  have error : C x - Q - c.1 ∈ 𝔭.comap (eval id) ^ e :=
    sub_mem close (Ideal.le_comap_pow R.subtype (K := 𝔭.comap (eval id)) e hc)
  obtain ⟨s, hs, unit, mem⟩ :=
    exists_mul_mem_intCoeffsToOrder v error (by rw [map_sub, ← value_eq]; simp [π])
  exact ⟨s, hs, unit, by simpa [← mul_add, sub_sub] using add_mem mem (mul_mem hs (add_mem hQ c.2))⟩

theorem isCriticalValue_of_forall_sub_mem
    (near : ∀ v : HeightOneSpectrum (𝓞 F), ∃ y, IsCriticalValue n y ∧
    x - y ∈ v.asIdeal ^ criticalValueExponent n (v.differentExponent ℚ)) :
    IsCriticalValue n x :=
  isCriticalValue_of_locally_intCoeffsToOrder fun v => by
    obtain ⟨y, hy, close⟩ := near v
    have le : v.asIdeal ≤ (v.asIdeal.comap (eval id)).comap C := fun a => by simp
    exact ⟨C y, hy, by simpa using Ideal.le_comap_pow _ _ (Ideal.pow_right_mono le _ close)⟩

end WittVanishing
