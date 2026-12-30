import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CyclicCovers.KummerLocalStatements
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import Gln.AnabelianGeometry.Foundations.WildCovers.BasePoints.Uniformizer

namespace PadicSections
namespace G
open B

theorem dvd_of_valuation_pow_eq_pow {R Γ : Type*} [Field R] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation R Γ) {t x : R} (ht1 : v t < 1) (htm : ∀ a : R, v a < 1 → v a ≤ v t)
    (ht0 : v t ≠ 0) {n d : ℕ} (hn : 1 ≤ n) (h : v t ^ d = v x ^ n) : n ∣ d := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [Valuation.map_zero, zero_pow (by omega)] at h
    exact pow_ne_zero d ht0 h
  have htne : t ≠ 0 := fun h' => ht0 (by rw [h', Valuation.map_zero])
  set q := d / n
  set r := d % n
  have hdr : d = n * q + r := (Nat.div_add_mod d n).symm
  have hr : r < n := Nat.mod_lt d (by omega)
  by_contra hnd
  have hr0 : r ≠ 0 := fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0)
  set z := x * (t ^ q)⁻¹
  have hz : v z ^ n = v t ^ r := by
    have : v t ^ d = v t ^ (n * q) * v t ^ r := by rw [hdr, pow_add]
    simp only [z, map_mul, map_inv₀, map_pow, mul_pow, inv_pow]
    rw [← h, this, ← pow_mul, mul_comm q n]
    field_simp
  have hvt0 : 0 < v t := zero_lt_iff.2 ht0
  have htr : v t ^ r < 1 := pow_lt_one₀ hvt0.le ht1 hr0
  have hz1 : v z < 1 := by
    by_contra hc
    rw [not_lt] at hc
    have : 1 ≤ v z ^ n := one_le_pow₀ hc
    rw [hz] at this
    exact absurd htr (not_lt.2 this)
  have hzt : v z ≤ v t := htm z hz1
  have h1 : v z ^ n ≤ v t ^ n := pow_le_pow_left₀ zero_le hzt n
  have h2 : v t ^ n < v t ^ r := pow_lt_pow_right_of_lt_one₀ hvt0 ht1 hr
  rw [hz] at h1
  exact absurd h2 (not_lt.2 h1)

end G
end PadicSections

namespace PadicSections
namespace G
open B

theorem kummerCoverDegree_holds : KummerCoverDegree := by
  intro k F _ _ _ _ hF n f D V hnk hn hD hcop C
  classical
  obtain ⟨t, ht⟩ := PadicSections.Y.exists_isUnif_of_isFunField₆ hF V
  have ht0 : V.1.valuation t ≠ 0 := Voc_unif_ne_zero V ht
  have hfv := hD V t ht
  have hn0 : n ≠ 0 := by omega
  set q : Polynomial F := Polynomial.X ^ n - Polynomial.C f with hq
  have hqm : q.Monic := Polynomial.monic_X_pow_sub_C f hn0
  have hqd : q.natDegree = n := Polynomial.natDegree_X_pow_sub_C
  have hqy : Polynomial.aeval C.y q = 0 := by simp [hq, C.pow]
  have hint : IsIntegral F C.y := ⟨q, hqm, by rw [← Polynomial.aeval_def]; exact hqy⟩
  have hg := C.gen
  have hfd0 : FiniteDimensional F (IntermediateField.adjoin F ({C.y} : Set C.E)) :=
    IntermediateField.adjoin.finiteDimensional hint
  have hfdt : FiniteDimensional F (⊤ : IntermediateField F C.E) := by rw [← hg]; exact hfd0
  have hfd : FiniteDimensional F C.E :=
    (IntermediateField.topEquiv (F := F) (E := C.E)).toLinearEquiv.finiteDimensional
  have hrank : Module.finrank F C.E = (minpoly F C.y).natDegree := by
    rw [← IntermediateField.finrank_top', ← hg, IntermediateField.adjoin.finrank hint]
  have hdvd : minpoly F C.y ∣ q := minpoly.dvd F _ hqy
  have hq0 : q ≠ 0 := hqm.ne_zero
  have hle : Module.finrank F C.E ≤ n := by
    rw [hrank]
    calc (minpoly F C.y).natDegree ≤ q.natDegree := Polynomial.natDegree_le_of_dvd hdvd hq0
      _ = n := hqd
  have hpos : 0 < Module.finrank F C.E := Module.finrank_pos
  set d := Module.finrank F C.E with hd
  set c : F := Algebra.norm F C.y with hc
  have hcn : c ^ n = f ^ d := by
    rw [hc, ← map_pow, C.pow, Algebra.norm_algebraMap]
  obtain ⟨a, b, hab⟩ := hcop
  set v := V.1.valuation
  have htne : t ≠ 0 := fun h' => ht0 (by rw [h', Valuation.map_zero])
  have hcv : v c ^ (n : ℤ) = v t ^ (D V * d) := by
    rw [zpow_natCast, ← map_pow, hcn, map_pow, hfv, ← zpow_natCast, ← zpow_mul]
  have key : v t ^ d = v (c ^ a * t ^ (b * d)) ^ n := by
    rw [map_mul, map_zpow₀, map_zpow₀, ← zpow_natCast, ← zpow_natCast, mul_zpow,
      ← zpow_mul, ← zpow_mul, mul_comm a, zpow_mul, hcv, ← zpow_mul, ← zpow_add₀ ht0]
    congr 1
    linear_combination (-(d : ℤ)) * hab
  have hnd : n ∣ d := dvd_of_valuation_pow_eq_pow v ht.1 ht.2 ht0 hn key
  have hdn : d = n := le_antisymm hle (Nat.le_of_dvd hpos hnd)
  refine ⟨hdn, ?_⟩
  have hmin : q = minpoly F C.y :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hqm hdvd
      (by rw [hqd, ← hrank, hdn])
  have : NeZero (n : k) := ⟨hnk⟩
  obtain ⟨ze, hz⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic n k)
    (Polynomial.degree_cyclotomic_pos n k (by omega)).ne'
  have hze : IsPrimitiveRoot ze n := Polynomial.isRoot_cyclotomic_iff.1 hz
  let pb := IntermediateField.adjoin.powerBasis hint
  have hroot : Polynomial.aeval (algebraMap k C.E ze * C.y) (minpoly F pb.gen) = 0 := by
    rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen, ← hmin]
    rw [hq, map_sub, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, mul_pow, ← map_pow,
      hze.pow_eq_one, map_one, one_mul, C.pow, sub_self]
  let φ0 := pb.lift (algebraMap k C.E ze * C.y) hroot
  let φ : C.E →ₐ[F] C.E := φ0.comp ((IntermediateField.equivOfEq hg).symm.toAlgHom.comp
    (IntermediateField.topEquiv (F := F) (E := C.E)).symm.toAlgHom)
  have hφ : φ C.y = algebraMap k C.E ze * C.y := by
    have he : (IntermediateField.equivOfEq hg).symm
        ((IntermediateField.topEquiv (F := F) (E := C.E)).symm C.y) = pb.gen := by
      rw [IntermediateField.adjoin.powerBasis_gen]; rfl
    change φ0 ((IntermediateField.equivOfEq hg).symm
        ((IntermediateField.topEquiv (F := F) (E := C.E)).symm C.y)) = _
    rw [he]
    exact pb.lift_gen _ hroot
  refine ⟨ze, AlgEquiv.ofBijective φ (AlgHom.bijective φ), hze, ?_⟩
  rw [AlgEquiv.ofBijective_apply]
  exact hφ

end G
end PadicSections
