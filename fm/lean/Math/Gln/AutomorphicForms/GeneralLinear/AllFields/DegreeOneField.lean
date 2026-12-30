import Gln.AutomorphicForms.GeneralLinear.AllFields.DegreeOneFieldStatement
import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.PlacesInTowers
import Gln.AutomorphicForms.GeneralLinear.InducedSystems.RootsOfUnityInertia
import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.FieldTheory.Finite.Basic

open NumberField IsDedekindDomain RamanujanSelberg

namespace GeneralLinearForms.AllFields
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.FieldsBelow GeneralLinearForms.ProductsFromTransfers

theorem eq_or_mul_eq_one_of_add_inv {L : Type} [Field L] {a b : L} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : a + a⁻¹ = b + b⁻¹) : a = b ∨ a * b = 1 := by
  have key : (a - b) * (a * b - 1) = a * b * ((a + a⁻¹) - (b + b⁻¹)) := by
    field_simp
    ring
  rw [h, sub_self, mul_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero] at key
  exact key

theorem star_eq_inv_of_pow_eq_one {z : ℂ} {m : ℕ} (hm : m ≠ 0) (h : z ^ m = 1) : star z = z⁻¹ := by
  have hn : ‖z‖ = 1 := Complex.norm_eq_one_of_pow_eq_one h hm
  have h1 : star z * z = 1 := by
    rw [show star z = (starRingEnd ℂ) z from rfl, Complex.conj_mul', hn]
    simp
  exact eq_inv_of_mul_eq_one_left h1

theorem dvd_norm_sub_or_add {E F₀ : Type} [Field E] [NumberField E] [Field F₀] [NumberField F₀]
    [Algebra E F₀] (w : Pl F₀) {m : ℕ} (hm : 0 < m) {ζ : 𝓞 F₀} (hζ : IsPrimitiveRoot ζ m)
    (hmw : (m : 𝓞 F₀) ∉ w.asIdeal) (t : 𝓞 E) (ht : algebraMap (𝓞 E) (𝓞 F₀) t = ζ + ζ ^ (m - 1)) :
    m ∣ Ideal.absNorm (w.under (𝓞 E)).asIdeal - 1 ∨ m ∣ Ideal.absNorm (w.under (𝓞 E)).asIdeal + 1 := by
  set P := w.asIdeal with hP
  set p := (w.under (𝓞 E)).asIdeal with hp
  have hPm : P.IsMaximal := w.isPrime.isMaximal w.ne_bot
  have hpm : p.IsMaximal := (w.under (𝓞 E)).isPrime.isMaximal (w.under (𝓞 E)).ne_bot
  have : P.LiesOver p := ⟨rfl⟩
  let _ : Field (𝓞 E ⧸ p) := Ideal.Quotient.field p
  let _ : Field (𝓞 F₀ ⧸ P) := Ideal.Quotient.field P
  set q' := Ideal.absNorm p with hq'
  have hq'0 : q' ≠ 0 := by rw [hq', Ne, Ideal.absNorm_eq_zero_iff]; exact (w.under (𝓞 E)).ne_bot
  have hcard : Nat.card (𝓞 E ⧸ p) = q' := by
    rw [hq', Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have : Finite (𝓞 E ⧸ p) := Nat.finite_of_card_ne_zero (hcard ▸ hq'0)
  let _ : Fintype (𝓞 E ⧸ p) := Fintype.ofFinite _
  have hfc : Fintype.card (𝓞 E ⧸ p) = q' := by rw [Fintype.card_eq_nat_card, hcard]
  set z := Ideal.Quotient.mk P ζ with hz
  have hzm : z ^ m = 1 := by rw [hz, ← map_pow, hζ.pow_eq_one, map_one]
  have hz0 : z ≠ 0 := by
    intro h0; rw [h0, zero_pow hm.ne'] at hzm; exact zero_ne_one hzm
  have hinv : ∀ y : 𝓞 F₀ ⧸ P, y ^ m = 1 → y ^ (m - 1) = y⁻¹ := by
    intro y hy
    have hy0 : y ≠ 0 := by intro h0; rw [h0, zero_pow hm.ne'] at hy; exact zero_ne_one hy
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_succ, Nat.sub_add_cancel hm, hy]
  let φ := FiniteField.frobeniusAlgHom (𝓞 E ⧸ p) (𝓞 F₀ ⧸ P)
  have hφ : ∀ y, φ y = y ^ q' := fun y => by
    rw [← hfc]; rfl
  have himg : algebraMap (𝓞 E ⧸ p) (𝓞 F₀ ⧸ P) (Ideal.Quotient.mk p t) = z + z ^ (m - 1) := by
    rw [Ideal.Quotient.algebraMap_mk_of_liesOver, ht, map_add, map_pow]
  have hfix := φ.commutes (Ideal.Quotient.mk p t)
  rw [himg, map_add, map_pow, hφ z] at hfix
  have hzq : (z ^ q') ^ m = 1 := by rw [← pow_mul, mul_comm, pow_mul, hzm, one_pow]
  rw [hinv _ hzq, hinv _ hzm] at hfix
  have hzq0 : z ^ q' ≠ 0 := pow_ne_zero _ hz0
  have back : ∀ i, z ^ i = 1 → m ∣ i := by
    intro i hi
    have hmem : ζ ^ i - 1 ∈ P := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, map_one, ← hz, hi, sub_self]
    exact hζ.dvd_of_pow_eq_one _
      (GeneralLinearForms.Proofs₂.CyclotomicInertiaOrder.pow_eq_one_of_mem P hm hζ hmw i hmem)
  rcases eq_or_mul_eq_one_of_add_inv hzq0 hz0 hfix with h | h
  · left
    apply back
    apply mul_right_cancel₀ hz0
    rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hq'0), one_mul, h]
  · right
    apply back
    rw [pow_succ, h]

theorem real : RecurrencesAndSeparation.St_cs → RecurrencesAndSeparation.St_sq →
    RecurrencesAndSeparation.CyclotomicDegreeOnePlaceExists → RecurrencesAndSeparation.St_pt → St_real := by
  intro hcs hsq hcy hpt K _ _ N S v hS hv
  have hvS : (N : 𝓞 K) ∉ v.asIdeal := fun h => hv ((hS.2.2 v).mpr h)
  have h2v : (2 : 𝓞 K) ∉ v.asIdeal := by
    intro h
    apply hvS
    have h2 : (2 : ℤ) ∣ (N : ℤ) := dvd_trans (dvd_mul_of_dvd_left (by norm_num) _) hS.2.1
    obtain ⟨c, hc⟩ := Int.natCast_dvd_natCast.mp h2
    rw [hc]
    push_cast
    exact v.asIdeal.mul_mem_right _ h
  set q := Ideal.absNorm v.asIdeal with hq
  have hq0 : q ≠ 0 := by rw [hq, Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  have hq1 : q ≠ 1 := by rw [hq, Ne, Ideal.absNorm_eq_one_iff]; exact v.isPrime.ne_top
  set m := q - 1 with hm
  have hm0 : 0 < m := by omega
  have : NeZero m := ⟨hm0.ne'⟩
  obtain ⟨K', _, _, _, hcyc⟩ := (hcs K).1 m
  obtain ⟨F₀, _, _, aF, aK, hSq, -⟩ := hsq (Module.finrank ℚ K) {m} ℚ K K' hcyc (Or.inr le_rfl)
  obtain rfl : aF = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  obtain ⟨N', hNN', hN'0, hdisc, v', hv'v, hN'v', hfK, hfF₀⟩ :=
    hcy ℚ K F₀ K' m N S v hSq hS hv (by omega)
  have hc0 : IsCyclotomicExtension {m} ℚ F₀ := hSq.2.2.1
  have : IsAbelianGalois ℚ F₀ := IsCyclotomicExtension.isAbelianGalois {m} ℚ F₀
  let F' := maximalRealSubfield F₀
  have hgal : IsGalois ℚ F' := (IsAbelianGalois.tower_bot ℚ F' F₀).toIsGalois
  have : IsScalarTower F' F₀ K' := inferInstance
  set w₀ := v'.under (𝓞 F₀) with hw₀
  have hnK := ((hpt K K').2.1 v').1
  rw [hv'v, hfK, pow_one] at hnK
  have hnF := ((hpt F₀ K').2.1 v').1
  rw [show v'.asIdeal.inertiaDeg (𝓞 F₀) = 1 from hfF₀, pow_one, hnK] at hnF
  obtain ⟨hnE, hfpos⟩ := (hpt F' F₀).2.1 w₀
  obtain ⟨-, htow⟩ := (hpt F' F₀).2.2.2 K' v'
  set f := w₀.asIdeal.inertiaDeg (𝓞 F') with hf
  set q' := Ideal.absNorm (w₀.under (𝓞 F')).asIdeal with hq'
  rw [← hnF] at hnE
  obtain ⟨ζ, hζ, -⟩ := GeneralLinearForms.Proofs₂.CyclotomicInertiaOrder.int_root hm0 (IsCyclotomicExtension.zeta_spec m ℚ F₀)
  have hζm : (ζ : F₀) ^ m = 1 := by
    have := congrArg (fun x : 𝓞 F₀ => (x : F₀)) hζ.pow_eq_one
    simpa using this
  have hζinv : (ζ : F₀) ^ (m - 1) = (ζ : F₀)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_succ, Nat.sub_add_cancel hm0, hζm]
  have hmemR : (ζ : F₀) + (ζ : F₀) ^ (m - 1) ∈ F' := by
    rw [mem_maximalRealSubfield_iff]
    intro φ
    have h1 : φ (ζ : F₀) ^ m = 1 := by rw [← map_pow, hζm, map_one]
    rw [hζinv, map_add, map_inv₀, star_add, star_inv₀, star_eq_inv_of_pow_eq_one hm0.ne' h1, inv_inv,
      add_comm]
  let tR : F' := ⟨_, hmemR⟩
  have htint : IsIntegral ℤ tR := by
    rw [← isIntegral_algebraMap_iff (B := F₀)]
    exact (ζ + ζ ^ (m - 1)).isIntegral_coe
  let t : 𝓞 F' := ⟨tR, htint⟩
  have ht : algebraMap (𝓞 F') (𝓞 F₀) t = ζ + ζ ^ (m - 1) := by
    ext
    show ((⟨_, hmemR⟩ : F') : F₀) = _
    simp
  have hmw : (m : 𝓞 F₀) ∉ w₀.asIdeal := by
    intro h
    have hqw := Ideal.absNorm_mem w₀.asIdeal
    rw [← hnF, ← hq, show q = m + 1 by omega] at hqw
    push_cast at hqw
    have h1 : (1 : 𝓞 F₀) ∈ w₀.asIdeal := by
      have := w₀.asIdeal.sub_mem hqw h
      simpa using this
    exact w₀.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  have hdvd := dvd_norm_sub_or_add w₀ hm0 hζ hmw t ht
  rw [← hq'] at hdvd
  have hq'2 : q' ≠ 2 := by
    intro h2
    apply h2v
    have hqv : ((q' ^ f : ℕ) : 𝓞 K) ∈ v.asIdeal := by rw [← hnE]; exact Ideal.absNorm_mem _
    rw [h2] at hqv
    push_cast at hqv
    exact v.isPrime.mem_of_pow_mem f hqv
  have hq'1 : 2 ≤ q' := by
    rcases Nat.lt_or_ge q' 2 with h | h
    · interval_cases q'
      · rw [zero_pow hfpos.ne'] at hnE; omega
      · rw [one_pow] at hnE; omega
    · exact h
  have hf1 : f = 1 := by
    by_contra hne
    have hf2 : 2 ≤ f := by omega
    have h3 : 3 * q' ≤ q' ^ f := by
      calc 3 * q' ≤ q' * q' := Nat.mul_le_mul_right _ (by omega)
        _ = q' ^ 2 := (sq q').symm
        _ ≤ q' ^ f := Nat.pow_le_pow_right (by omega) hf2
    rcases hdvd with h | h
    · have := Nat.le_of_dvd (by omega) h; omega
    · have := Nat.le_of_dvd (by omega) h; omega
  refine ⟨F', inferInstance, inferInstance, K', inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hgal, N', hNN', hN'0, hdisc, v', hv'v, hN'v', hfK, ?_⟩
  show v'.asIdeal.inertiaDeg (𝓞 F') = 1
  rw [htow, hf1, one_mul]
  exact hfF₀

end GeneralLinearForms.AllFields
