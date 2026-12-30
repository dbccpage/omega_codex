import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.RayClassCharacters.GlobalUnitImage
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.LocalHerbrandQuotients
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.HerbrandQuotients
set_option autoImplicit false
noncomputable section
open scoped NumberField Topology Classical

namespace ArtinGaloisProofs.RayClassCharacter
open IsDedekindDomain WeilDeligneTheory

section Local
variable {k : Type} [Field k] [NumberField k] (l : HeightOneSpectrum (𝓞 k)) {p n : ℕ} [hp : Fact p.Prime]

omit hp in
theorem pow_pred_mul (hn : 0 < n) : p ^ n = p ^ (n - 1) * p := by
  rw [← pow_succ]; congr 1; omega

theorem not_pow_mem (hn : 0 < n) {ζ : l.adicCompletion k} (hζ : IsPrimitiveRoot ζ (p ^ n))
    {t : (l.adicCompletion k)ˣ} (ht : t ∉ LocalPowerSubgroup l p) : t ^ (p ^ (n - 1)) ∉ LocalPowerSubgroup l (p ^ n) := by
  rintro ⟨z, hz⟩
  have hz' : z ^ (p ^ n) = t ^ (p ^ (n - 1)) := hz
  set ω : (l.adicCompletion k)ˣ := t * (z ^ p)⁻¹ with hωdef
  have hω : ω ^ (p ^ (n - 1)) = 1 := by
    have e : p * p ^ (n - 1) = p ^ n := by rw [mul_comm, ← pow_pred_mul hn]
    rw [hωdef, mul_pow, inv_pow, ← pow_mul, e, hz', mul_inv_cancel]
  have hω' : (ω : l.adicCompletion k) ^ (p ^ n) = 1 := by
    rw [pow_pred_mul hn, pow_mul, ← Units.val_pow_eq_pow_val, hω, Units.val_one, one_pow]
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one hω'
  have hdvd : p ^ n ∣ i * p ^ (n - 1) := hζ.dvd_of_pow_eq_one _ (by
    rw [pow_mul, hi, ← Units.val_pow_eq_pow_val, hω, Units.val_one])
  have hpi : p ∣ i := by
    rw [pow_pred_mul hn, mul_comm (p ^ (n - 1))] at hdvd
    exact Nat.dvd_of_mul_dvd_mul_right (pow_pos hp.out.pos _) hdvd
  obtain ⟨j, rfl⟩ := hpi
  apply ht
  have hζu : IsUnit ζ := hζ.isUnit (pow_ne_zero _ hp.out.ne_zero)
  refine ⟨hζu.unit ^ j * z, Units.ext ?_⟩
  have e1 : t = ω * z ^ p := by rw [hωdef, inv_mul_cancel_right]
  show ((hζu.unit ^ j * z) ^ p : (l.adicCompletion k)ˣ).val = t.val
  rw [e1, mul_pow, ← pow_mul, mul_comm j p, Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val,
    IsUnit.unit_spec, hi]

theorem dvd_of_zpow_mem (hn : 0 < n) {ζ : l.adicCompletion k} (hζ : IsPrimitiveRoot ζ (p ^ n))
    {t : (l.adicCompletion k)ˣ} (ht : t ∉ LocalPowerSubgroup l p) {c : ℤ} (hc : t ^ c ∈ LocalPowerSubgroup l (p ^ n)) :
    ((p ^ n : ℕ) : ℤ) ∣ c := by
  obtain ⟨d, hdd⟩ : ∃ d, d = Int.gcd c ((p ^ n : ℕ) : ℤ) := ⟨_, rfl⟩
  have hd : t ^ (d : ℤ) ∈ LocalPowerSubgroup l (p ^ n) := by
    rw [show (d : ℤ) = c * Int.gcdA c ((p ^ n : ℕ) : ℤ) + ((p ^ n : ℕ) : ℤ) * Int.gcdB c ((p ^ n : ℕ) : ℤ) from
      hdd ▸ Int.gcd_eq_gcd_ab _ _, zpow_add, zpow_mul, zpow_mul]
    refine mul_mem (zpow_mem hc _) (zpow_mem ?_ _)
    rw [zpow_natCast]; exact pow_mem_localPowerSubgroup l _ t
  have hdm : d ∣ p ^ n := hdd ▸ Int.natCast_dvd_natCast.1 (Int.gcd_dvd_right c ((p ^ n : ℕ) : ℤ))
  obtain ⟨s, hs, hsd⟩ := (Nat.dvd_prime_pow hp.out).1 hdm
  by_cases hsn : s = n
  · subst hsn
    have := Int.gcd_dvd_left c ((p ^ s : ℕ) : ℤ)
    rw [← hdd, hsd] at this
    exact this
  · exfalso
    apply not_pow_mem l hn hζ ht
    have e : p ^ (n - 1) = d * p ^ (n - 1 - s) := by rw [hsd, ← pow_add]; congr 1; omega
    rw [e, pow_mul]
    have := zpow_mem hd (p ^ (n - 1 - s) : ℕ)
    rw [← pow_mul]
    rwa [← zpow_mul, ← Nat.cast_mul, zpow_natCast] at this

omit hp in
theorem dvd_ord_of_mem_localPowerSubgroup {m : ℕ} {y : (l.adicCompletion k)ˣ} (hy : y ∈ LocalPowerSubgroup l m) : (m : ℤ) ∣ F.od y := by
  obtain ⟨z, rfl⟩ := hy
  show (m : ℤ) ∣ F.od (z ^ m)
  rw [← zpow_natCast, F.completion_ord_zpow]
  exact dvd_mul_right _ _

omit hp in
theorem index_localPowerSubgroup {m : ℕ} (hm0 : 0 < m) {ζ : l.adicCompletion k} (hζ : IsPrimitiveRoot ζ m)
    (hmv : Valued.v ((m : l.adicCompletion k)) = 1) : (LocalPowerSubgroup l m).index = m * m := by
  have : CharZero (l.adicCompletion k) := algebraRat.charZero _
  have hne : ((m : l.adicCompletion k)) ≠ 0 := Nat.cast_ne_zero.2 hm0.ne'
  have h := ClassFieldsTheory.locPow ClassFieldsTheory.herbrandQuotientProperties_holds k l m (Units.mk0 _ hne) rfl
  have hod : F.od (Units.mk0 ((m : l.adicCompletion k)) hne) = 0 := F.completion_ord_eq_iff.2 (by simpa using hmv)
  have hcard : Nat.card {z : l.adicCompletion k // z ^ m = 1} = m := by
    calc Nat.card {z : l.adicCompletion k // z ^ m = 1}
        = Nat.card (Polynomial.nthRootsFinset m (1 : l.adicCompletion k)) :=
          Nat.card_congr (Equiv.subtypeEquivRight fun z =>
            (Polynomial.mem_nthRootsFinset hm0 (1 : l.adicCompletion k)).symm)
      _ = (Polynomial.nthRootsFinset m (1 : l.adicCompletion k)).card := Nat.card_eq_finsetCard _
      _ = m := hζ.card_nthRootsFinset
  rw [hod, hcard] at h
  have h' : (powMonoidHom m : (l.adicCompletion k)ˣ →* (l.adicCompletion k)ˣ).range.index = m * m := by
    simpa using h
  exact h'

theorem unit_mem_zpow (hn : 0 < n) {m : ℕ} (hmn : m = p ^ n) {ζ : l.adicCompletion k} (hζ : IsPrimitiveRoot ζ m)
    {t : (l.adicCompletion k)ˣ} (ht : t ∉ LocalPowerSubgroup l p) (ht0 : F.od t = 0)
    (hidx : (LocalPowerSubgroup l m).index = m * m) (w : (l.adicCompletion k)ˣ) (hw : F.od w = 0) :
    ∃ j : ℤ, w * t ^ (-j) ∈ LocalPowerSubgroup l m := by
  have hm0 : 0 < m := hmn ▸ pow_pos hp.out.pos _
  obtain ⟨π, hπ⟩ := F.ex_pi l
  have hfi : (LocalPowerSubgroup l m).FiniteIndex := ⟨by rw [hidx]; positivity⟩
  have : Finite ((l.adicCompletion k)ˣ ⧸ LocalPowerSubgroup l m) := Subgroup.finite_quotient_of_finiteIndex
  let f : Fin m × Fin m → (l.adicCompletion k)ˣ ⧸ LocalPowerSubgroup l m :=
    fun ab => ((π ^ (ab.1 : ℕ) * t ^ (ab.2 : ℕ) : (l.adicCompletion k)ˣ) : (l.adicCompletion k)ˣ ⧸ LocalPowerSubgroup l m)
  have odf : ∀ (a b : ℕ), F.od (π ^ a * t ^ b) = a := fun a b => by
    rw [F.completion_ord_mul, ← zpow_natCast, ← zpow_natCast, F.completion_ord_zpow, F.completion_ord_zpow, hπ, ht0]; ring
  have hinj : Function.Injective f := by
    rintro ⟨a1, a2⟩ ⟨b1, b2⟩ hab
    have ha1 := a1.isLt
    have ha2 := a2.isLt
    have hb1 := b1.isLt
    have hb2 := b2.isLt
    have hy := QuotientGroup.eq.1 hab
    have h1 := dvd_ord_of_mem_localPowerSubgroup l hy
    rw [F.completion_ord_mul, ← zpow_neg_one, F.completion_ord_zpow, odf, odf] at h1
    have h1' : (m : ℤ) ∣ ((b1 : ℕ) : ℤ) - ((a1 : ℕ) : ℤ) := by
      have e : -1 * ((a1 : ℕ) : ℤ) + ((b1 : ℕ) : ℤ) = ((b1 : ℕ) : ℤ) - ((a1 : ℕ) : ℤ) := by ring
      rwa [e] at h1
    have z1 := Int.eq_zero_of_abs_lt_dvd h1' (by rw [abs_lt]; constructor <;> omega)
    have e1' : a1 = b1 := Fin.ext (by omega)
    subst e1'
    have hy' : t ^ (((b2 : ℕ) : ℤ) - ((a2 : ℕ) : ℤ)) ∈ LocalPowerSubgroup l (p ^ n) := by
      rw [← hmn]
      convert hy using 1
      rw [zpow_sub, zpow_natCast, zpow_natCast, mul_inv_rev, mul_comm, mul_assoc, inv_mul_cancel_left]
    have h2 := dvd_of_zpow_mem l hn (hmn ▸ hζ) ht hy'
    rw [← hmn] at h2
    have z2 := Int.eq_zero_of_abs_lt_dvd h2 (by rw [abs_lt]; constructor <;> omega)
    exact Prod.ext rfl (Fin.ext (show (a2 : ℕ) = b2 by omega))
  have hbij := hinj.bijective_of_nat_card_le (by
    rw [Nat.card_prod, Nat.card_fin]
    exact (show Nat.card ((l.adicCompletion k)ˣ ⧸ LocalPowerSubgroup l m) = m * m from hidx).le)
  obtain ⟨⟨a, b⟩, hab⟩ := hbij.2 (w : (l.adicCompletion k)ˣ ⧸ LocalPowerSubgroup l m)
  have haa := a.isLt
  have hy := QuotientGroup.eq.1 hab
  have h1 := dvd_ord_of_mem_localPowerSubgroup l hy
  rw [F.completion_ord_mul, ← zpow_neg_one, F.completion_ord_zpow, odf, hw] at h1
  have h1' : (m : ℤ) ∣ ((a : ℕ) : ℤ) := by
    have e : -1 * ((a : ℕ) : ℤ) + 0 = -((a : ℕ) : ℤ) := by ring
    rw [e] at h1
    exact dvd_neg.1 h1
  have z := Int.eq_zero_of_abs_lt_dvd h1' (by rw [abs_lt]; constructor <;> omega)
  have ha : (a : ℕ) = 0 := by omega
  refine ⟨(b : ℕ), ?_⟩
  convert hy using 1
  rw [ha, pow_zero, one_mul, zpow_neg, zpow_natCast, mul_comm]

end Local
end ArtinGaloisProofs.RayClassCharacter
