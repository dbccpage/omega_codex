import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeRationality.IntegralCoefficients
import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeRationality.PowerSeriesFactorization
import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeRationality.TwistedZetaSeries

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem prod_pair_one_sub_C_mul_X {F : Type} [CommRing F] (x y : F) :
    (({x, y} : Multiset F).map fun b => 1 - PowerSeries.C b * PowerSeries.X).prod =
      (1 - PowerSeries.C x * PowerSeries.X) * (1 - PowerSeries.C y * PowerSeries.X) := by
  simp

theorem exists_powerSum_sub_of_trivial_on_degree_zero (hZ : ZetaRationalityFunctionalEquation) (hD1 : ExistsDivisorDegreeOne) (hEul : EulerProductCoefficientIdentity) (hFin : FunctionFieldDivisorFiniteness)
    (l p : ℕ) [Fact l.Prime] (hp : p.Prime) (hlp : l ≠ p)
    (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (g : ℤ) (K0 : B.HDiv ka K) (om : (B.HPlace ka K → K) →ₗ[ka] ka)
    (ψ : AddChar ka (PadicAlgCl l)) (pi : B.HPlace ka K → Kˣ) (henv : FunctionalEquationEnv g K0 om ψ pi)
    (M : Finset (B.HPlace ka K)) (ch : Ide ka K →* (PadicAlgCl l)ˣ) (hH : IsHecke M ch)
    (hdeg : ∀ (E : B.HDiv ka K) (u : Ide ka K), E.deg = 0 → IsUnitAtAllPlaces u → ch (piE pi E * u) = 1) :
    ∃ Bp Bm : Multiset (PadicAlgCl l),
      (∀ m : ℕ, 1 ≤ m →
        tS pi (HeckeConductorPlaces M ch) (fun _ => (1 : PadicAlgCl l)) ch m = ps Bm m - ps Bp m ∧
        tS pi (HeckeConductorPlaces M ch) (fun _ => (1 : PadicAlgCl l)) ch⁻¹ m =
          ps (Bm.map fun b => (Nat.card ka : PadicAlgCl l) / b) m -
            ps (Bp.map fun b => (Nat.card ka : PadicAlgCl l) / b) m) ∧
      (∀ b ∈ Bp + Bm, ‖b‖ = 1) ∧ (Bp.card : ℤ) - Bm.card = cC g M ch ∧
      (Bp.prod = epC g K0 om ψ pi M ch * Bm.prod ∨ Bp.prod = -(epC g K0 om ψ pi M ch * Bm.prod)) ∧
      (Bm = 0 ∨ ∃ ze : PadicAlgCl l, Bm = {ze, (Nat.card ka : PadicAlgCl l) * ze} ∧
        ∀ (x : Ide ka K) (D : B.HDiv ka K), IsIdDiv x D → (ch x : PadicAlgCl l) = ze ^ D.deg) := by
  have hF := henv.1
  have hWD := henv.2.1
  have hpi := henv.2.2.2
  have hfp := hFin ka K hF
  set q : PadicAlgCl l := (Nat.card ka : PadicAlgCl l) with hqdef
  have hq1 : ‖q‖ = 1 := norm_natCard_eq_one_of_ne_char hp hlp ka
  have hq0 : q ≠ 0 := by intro h; rw [h, norm_zero] at hq1; exact zero_ne_one hq1
  obtain ⟨D1, hD1d⟩ := hD1 ka K hF
  set ze : PadicAlgCl l := (ch (piE pi D1) : PadicAlgCl l) with hzedef
  have hchar : ∀ (x : Ide ka K) (D : B.HDiv ka K), IsIdDiv x D → (ch x : PadicAlgCl l) = ze ^ D.deg := by
    intro x D h
    rw [character_eq_zpow_deg_of_trivial_on_degree_zero pi hpi ch hdeg D1 hD1d x D h, Units.val_zpow_eq_zpow_val]
  have hze1 : ‖ze‖ = 1 := norm_character_eq_one_of_finite_order ch hH.1 _
  have hze0 : ze ≠ 0 := by intro h; rw [h, norm_zero] at hze1; exact zero_ne_one hze1
  have hf : HeckeConductorPlaces M ch = ∅ := conductor_eq_empty_of_trivial_on_degree_zero pi M ch hdeg
  have hχ : ∀ E : B.HDiv ka K, (ch (piE pi E) : PadicAlgCl l) = ze ^ E.deg :=
    fun E => hchar _ E (isIdeleDivisor_uniformizerIdele pi hpi E)
  have hχ' : ∀ E : B.HDiv ka K, (ch⁻¹ (piE pi E) : PadicAlgCl l) = ze⁻¹ ^ E.deg := by
    intro E; rw [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, hχ, inv_zpow]
  have hcf := cf_one_eq_zpow_mul_effectiveDivisorCount pi ch ze hχ hfp.1
  have hcf' := cf_one_eq_zpow_mul_effectiveDivisorCount pi ch⁻¹ ze⁻¹ hχ' hfp.1
  obtain ⟨hg0, a, ha, ha0, haz, hafe⟩ := hZ ka K hF g K0 om hWD
  obtain ⟨gn, hgn⟩ : ∃ gn : ℕ, g = gn := ⟨g.toNat, (Int.toNat_of_nonneg hg0).symm⟩
  have hgt : g.toNat = gn := by rw [hgn]; simp
  have hnorm : ∀ (z : PadicAlgCl l), ‖z‖ = 1 → ∀ i : ℕ, ‖z ^ (i : ℤ) * (a i : PadicAlgCl l)‖ ≤ 1 := by
    intro z hz i
    rw [norm_mul, norm_zpow, hz, one_zpow, one_mul]
    exact IsUltrametricDist.norm_intCast_le_one _ _
  have hzero : ∀ (z : PadicAlgCl l) (i : ℕ), 2 * gn < i → z ^ (i : ℤ) * (a i : PadicAlgCl l) = 0 := by
    intro z i hi
    rw [haz i (by rw [hgn]; omega), Int.cast_zero, mul_zero]
  set κ : PadicAlgCl l := (q ^ gn * ze ^ (2 * gn))⁻¹ with hκ
  have hdu : ∀ i ≤ 2 * gn, ze⁻¹ ^ (i : ℤ) * (a i : PadicAlgCl l) =
      κ * q ^ i * (ze ^ ((2 * gn - i : ℕ) : ℤ) * (a (2 * gn - i) : PadicAlgCl l)) := by
    intro i hi
    have h1 := hafe i (by rw [hgn]; omega)
    have ht : (2 * g - i).toNat = 2 * gn - i := by rw [hgn]; omega
    rw [hgt, ht] at h1
    have h2 : (q ^ gn * (a i : PadicAlgCl l)) = q ^ i * (a (2 * gn - i) : PadicAlgCl l) := by
      have := congrArg (fun x : ℤ => (x : PadicAlgCl l)) h1
      simpa [hqdef] using this
    have h3 : ze ^ (2 * gn) = ze ^ i * ze ^ (2 * gn - i) := by rw [← pow_add, Nat.add_sub_cancel' hi]
    rw [zpow_natCast, zpow_natCast, inv_pow, hκ, h3]
    have hqg : q ^ gn ≠ 0 := pow_ne_zero _ hq0
    have hzi : ze ^ i ≠ 0 := pow_ne_zero _ hze0
    have hzj : ze ^ (2 * gn - i) ≠ 0 := pow_ne_zero _ hze0
    field_simp
    rw [← h2]
    ring
  obtain ⟨Bq, hB, hBn, hP, hQ, hk⟩ := exists_dual_powerSeries_factorization
    (a := fun n : ℕ => ze ^ (n : ℤ) * (a n : PadicAlgCl l))
    (a' := fun n : ℕ => ze⁻¹ ^ (n : ℤ) * (a n : PadicAlgCl l)) (c := 2 * gn) (κ := κ) hq1
    (by simp [ha0]) (by simp [ha0]) (hnorm ze hze1) (hnorm ze⁻¹ (by rw [norm_inv, hze1, inv_one]))
    (hzero ze) (hzero ze⁻¹) hdu
  have hs1 : PowerSeries.mk (fun n : ℕ => cf pi (fun _ => (1 : PadicAlgCl l)) ch ∅ (n : ℤ)) =
      PowerSeries.mk (fun n : ℕ => ze ^ (n : ℤ) * (effectiveDivisorCount ka K n : PadicAlgCl l)) := by
    congr 1; funext n; exact hcf n
  have hs2 : PowerSeries.mk (fun n : ℕ => cf pi (fun _ => (1 : PadicAlgCl l)) ch⁻¹ ∅ (n : ℤ)) =
      PowerSeries.mk (fun n : ℕ => ze⁻¹ ^ (n : ℤ) * (effectiveDivisorCount ka K n : PadicAlgCl l)) := by
    congr 1; funext n; exact hcf' n
  have hser := twisted_zeta_series_mul_denominator_eq_mk (F := PadicAlgCl l) (effectiveDivisorCount ka K) (fun j hj => effectiveDivisorCount_of_neg hj)
    (Nat.card ka) a ha
  have hneg : (Bq.map fun b => -b).prod = q ^ gn * ze ^ (2 * gn) := by
    rw [eq_inv_of_mul_eq_one_right hk, hκ, inv_inv]
  rw [Multiset.prod_map_neg, hB, (even_two_mul gn).neg_one_pow, one_mul] at hneg
  have hK0 : (-K0).deg = -(2 * g - 2) := by
    have := map_neg (B.degHom ka K) K0
    change (-K0).deg = -K0.deg at this
    rw [this, hWD.2.1]
  have hep : epC g K0 om ψ pi M ch = q ^ (g - 1) * ze ^ (2 * g - 2) := by
    unfold epC
    rw [hf, Gs_empty_eq_character_piE_neg, hχ', hK0, inv_zpow, zpow_neg, inv_inv]
  refine ⟨Bq, {ze, q * ze}, fun m hm => ⟨?_, ?_⟩, ?_, ?_, Or.inl ?_, Or.inr ⟨ze, rfl, hchar⟩⟩
  · rw [hf]
    refine (euler_product_series_mul_prod_eq_prod hEul hF hfp pi ∅ ch Bq {ze, q * ze}).2 ?_ m hm
    rw [prod_pair_one_sub_C_mul_X, hs1, hser ze, hP]
  · rw [hf]
    refine (euler_product_series_mul_prod_eq_prod hEul hF hfp pi ∅ ch⁻¹ (Bq.map fun b => q / b)
      (({ze, q * ze} : Multiset (PadicAlgCl l)).map fun b => q / b)).2 ?_ m hm
    have hm2 : (({ze, q * ze} : Multiset (PadicAlgCl l)).map fun b => q / b) = {q / ze, q / (q * ze)} := by
      simp
    rw [hm2, prod_pair_one_sub_C_mul_X, hs2, ← hQ, ← hser ze⁻¹]
    have e1 : q / ze = q * ze⁻¹ := div_eq_mul_inv _ _
    have e2 : q / (q * ze) = ze⁻¹ := by field_simp
    rw [e1, e2, mul_comm (1 - PowerSeries.C (q * ze⁻¹) * PowerSeries.X)]
  · intro b hb
    rcases Multiset.mem_add.1 hb with h | h
    · exact hBn b h
    · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h
      rcases h with rfl | rfl
      · exact hze1
      · rw [norm_mul, hq1, hze1, one_mul]
  · unfold cC
    rw [hf, hB]
    simp [fD, B.HDiv.deg, hgn]
  · rw [hneg, hep, hgn]
    simp only [Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton]
    have e3 : q ^ ((gn : ℤ) - 1) * q = q ^ gn := by
      rw [zpow_sub_one₀ hq0, zpow_natCast, inv_mul_cancel_right₀ hq0]
    have e4 : ze ^ (2 * (gn : ℤ) - 2) * (ze * ze) = ze ^ (2 * gn) := by
      have h22 : (2 * (gn : ℤ) - 2) + 2 = ((2 * gn : ℕ) : ℤ) := by push_cast; ring
      rw [← zpow_natCast, ← h22, zpow_add₀ hze0, zpow_two]
    calc q ^ gn * ze ^ (2 * gn) = (q ^ ((gn : ℤ) - 1) * q) * (ze ^ (2 * (gn : ℤ) - 2) * (ze * ze)) := by
          rw [e3, e4]
      _ = _ := by ring

end FunctionFieldLFunctionRoots
end G
end PadicSections
