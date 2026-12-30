import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeRationality.Defs
import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeRationality.IntegralCoefficients
import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeRationality.PowerSeriesFactorization

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem exists_powerSum_sub_of_nontrivial_on_degree_zero (hHK : HeckeFunctionalEquationCoeff) (hGG : GaussSumInverseCharacterProduct) (hEul : EulerProductCoefficientIdentity) (hFin : FunctionFieldDivisorFiniteness) (hBase : Base)
    (l p : ℕ) [Fact l.Prime] (hp : p.Prime) (hlp : l ≠ p)
    (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (g : ℤ) (K0 : B.HDiv ka K) (om : (B.HPlace ka K → K) →ₗ[ka] ka)
    (ψ : AddChar ka (PadicAlgCl l)) (pi : B.HPlace ka K → Kˣ) (henv : FunctionalEquationEnv g K0 om ψ pi)
    (M : Finset (B.HPlace ka K)) (ch : Ide ka K →* (PadicAlgCl l)ˣ) (hH : IsHecke M ch)
    (hne : ∃ (E : B.HDiv ka K) (u : Ide ka K), E.deg = 0 ∧ IsUnitAtAllPlaces u ∧ ch (piE pi E * u) ≠ 1) :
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
  have hfp := hFin ka K hF
  have hd : ∀ v : B.HPlace ka K, 1 ≤ v.deg := fun v => ((hBase ka K hF).2.2.2.2.2.2.1 v).1
  set q : PadicAlgCl l := (Nat.card ka : PadicAlgCl l) with hqdef
  have hq1 : ‖q‖ = 1 := norm_natCard_eq_one_of_ne_char hp hlp ka
  have hq0 : q ≠ 0 := by intro h; rw [h, norm_zero] at hq1; exact zero_ne_one hq1
  set f := HeckeConductorPlaces M ch with hfdef
  set G := HeckeGaussSum₂ ψ om pi K0 ch⁻¹ f with hGdef
  have hG0 : G ≠ 0 := by
    intro h
    have h2 := (hGG l p hp hlp ka K g K0 om ψ pi henv M ch hH).2
    rw [← hfdef, ← hGdef, h, mul_zero] at h2
    exact (zpow_ne_zero _ hq0) h2.symm
  set c := cC g M ch with hcdef
  set a : ℤ → PadicAlgCl l := cf pi (fun _ => (1 : PadicAlgCl l)) ch f with hadef
  set a' : ℤ → PadicAlgCl l := cf pi (fun _ => (1 : PadicAlgCl l)) ch⁻¹ f with ha'def
  have hHK' : ∀ j : ℤ, a (c - j) = q ^ (g - 1 - j) * G * a' j := fun j =>
    hHK l p hp hlp ka K g K0 om ψ pi henv M ch hH hne j
  have hneg : ∀ j : ℤ, j < 0 → a j = 0 := fun j hj => cf_eq_zero_of_neg pi _ ch f hj
  have hneg' : ∀ j : ℤ, j < 0 → a' j = 0 := fun j hj => cf_eq_zero_of_neg pi _ ch⁻¹ f hj
  have ha0 : a 0 = 1 := cf_one_zero_eq_one hd pi ch f
  have ha'0 : a' 0 = 1 := cf_one_zero_eq_one hd pi ch⁻¹ f
  have hc0 : 0 ≤ c := by
    by_contra hlt
    rw [not_le] at hlt
    have := hHK' c
    rw [sub_self, ha0, hneg' c hlt, mul_zero] at this
    exact one_ne_zero this
  obtain ⟨cn, hcn⟩ : ∃ cn : ℕ, c = cn := ⟨c.toNat, (Int.toNat_of_nonneg hc0).symm⟩
  have hfac : ∀ j : ℤ, q ^ (g - 1 - j) * G ≠ 0 := fun j => mul_ne_zero (zpow_ne_zero _ hq0) hG0
  have hch1 : ∃ n : ℕ, 0 < n ∧ ∀ x, ch x ^ n = 1 := hH.1
  have hch2 : ∃ n : ℕ, 0 < n ∧ ∀ x, ch⁻¹ x ^ n = 1 := by
    obtain ⟨n, hn, h⟩ := hH.1
    exact ⟨n, hn, fun x => by rw [MonoidHom.inv_apply, inv_pow, h x, inv_one]⟩
  set κ : PadicAlgCl l := (q ^ (g - 1) * G)⁻¹ with hκ
  have hz : ∀ i : ℕ, cn < i → a i = 0 := by
    intro i hi
    have hlt : c - i < 0 := by rw [hcn]; omega
    have := hHK' (c - i)
    rw [sub_sub_cancel, hneg' (c - i) hlt, mul_zero] at this
    exact this
  have hz' : ∀ i : ℕ, cn < i → a' i = 0 := by
    intro i hi
    have hlt : c - i < 0 := by rw [hcn]; omega
    have := hHK' i
    rw [hneg (c - i) hlt] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (hfac i)
  have hdu : ∀ i : ℕ, i ≤ cn → a' i = κ * q ^ i * a ((cn - i : ℕ) : ℤ) := by
    intro i hi
    have hci : ((cn - i : ℕ) : ℤ) = c - i := by rw [hcn, Nat.cast_sub hi]
    have hz2 : q ^ (g - 1 - (i : ℤ)) = q ^ (g - 1) * (q ^ i)⁻¹ := by
      rw [zpow_sub₀ hq0 (g - 1) (i : ℤ), zpow_natCast, div_eq_mul_inv]
    have hg1 : q ^ (g - 1) ≠ 0 := zpow_ne_zero _ hq0
    rw [hci, hHK' i, hκ, hz2]
    field_simp
  obtain ⟨B, hB, hBn, hP, hQ, hk⟩ := exists_dual_powerSeries_factorization (a := fun n : ℕ => a n) (a' := fun n : ℕ => a' n)
    (c := cn) (κ := κ) hq1 (by simpa using ha0) (by simpa using ha'0)
    (fun i => norm_cf_one_le_one pi ch hch1 f _ (hfp.1 _))
    (fun i => norm_cf_one_le_one pi ch⁻¹ hch2 f _ (hfp.1 _)) hz hz' hdu
  have hep : epC g K0 om ψ pi M ch = q ^ (g - 1) * G := rfl
  have hprod : (B.map fun b => -b).prod = q ^ (g - 1) * G := by
    rw [eq_inv_of_mul_eq_one_right hk, hκ, inv_inv]
  rw [Multiset.prod_map_neg, hB] at hprod
  refine ⟨B, 0, fun m hm => ⟨?_, ?_⟩, ?_, ?_, ?_, Or.inl rfl⟩
  · exact (euler_product_series_mul_prod_eq_prod hEul hF hfp pi f ch B 0).2
      (by rw [Multiset.map_zero, Multiset.prod_zero, mul_one]; exact hP) m hm
  · exact (euler_product_series_mul_prod_eq_prod hEul hF hfp pi f ch⁻¹ (B.map fun b => q / b)
      ((0 : Multiset (PadicAlgCl l)).map fun b => q / b)).2
      (by rw [Multiset.map_zero, Multiset.map_zero, Multiset.prod_zero, mul_one]; exact hQ) m hm
  · intro b hb
    exact hBn b (by simpa using hb)
  · simp [hB, hcn]
  · rw [hep, Multiset.prod_zero, mul_one]
    rcases Nat.even_or_odd cn with he | ho
    · left
      rw [he.neg_one_pow, one_mul] at hprod
      exact hprod
    · right
      rw [ho.neg_one_pow, neg_one_mul] at hprod
      rw [← hprod, neg_neg]

end FunctionFieldLFunctionRoots
end G
end PadicSections
