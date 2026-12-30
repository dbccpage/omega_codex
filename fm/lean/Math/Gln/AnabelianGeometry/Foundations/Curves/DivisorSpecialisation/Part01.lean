import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorSpecialisation.Values
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

section Z2b2
variable {k F K L : Type} [Field k] [Field F] [Field K] [Field L] [Algebra k F] [Algebra k K] [Algebra K L] [Algebra F L]

theorem exists_val_ne_of_mem_of_not_mem [IsAlgClosed K] (hL : IsFunField K L) {R R' : HPlace K L} {y : F}
    (hy : algebraMap F L y ∈ R'.1) (hy' : algebraMap F L y ∉ R.1) :
    ∃ z : F, ∃ a a' : K, Val R (algebraMap F L z) a ∧ Val R' (algebraMap F L z) a' ∧ a ≠ a' := by
  set Y := algebraMap F L y with hYdef
  have hY0 : Y ≠ 0 := fun e => hy' (e ▸ R.1.zero_mem)
  have hRy : 1 < R.1.valuation Y := by
    rw [← not_le, R.1.valuation_le_one_iff]; exact hy'
  have hR'y : R'.1.valuation Y ≤ 1 := (R'.1.valuation_le_one_iff _).2 hy
  rcases lt_or_eq_of_le hR'y with hlt | heq
  · have h1Y : R.1.valuation (1 + Y) = R.1.valuation Y := by
      rw [add_comm]; exact Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_one]; exact hRy)
    have h1Y0 : 1 + Y ≠ 0 := by
      intro e; rw [e, Valuation.map_zero] at h1Y; rw [← h1Y] at hRy; exact not_lt_of_ge zero_le' hRy
    have h1Y' : R'.1.valuation (1 + Y) = 1 := Valuation.map_one_add_of_lt _ hlt
    have hz : algebraMap F L (y / (1 + y)) = Y / (1 + Y) := by rw [map_div₀, map_add, map_one]
    refine ⟨y / (1 + y), 1, 0, ?_, ?_, one_ne_zero⟩
    · show R.1.valuation (algebraMap F L (y / (1 + y)) - algebraMap K L 1) < 1
      have e : algebraMap F L (y / (1 + y)) - algebraMap K L 1 = -(1 + Y)⁻¹ := by
        rw [hz, map_one]; field_simp; ring
      rw [e, Valuation.map_neg, map_inv₀, h1Y]
      exact inv_lt_one_of_one_lt₀ hRy
    · show R'.1.valuation (algebraMap F L (y / (1 + y)) - algebraMap K L 0) < 1
      rw [map_zero, sub_zero, hz, map_div₀, h1Y', div_one]; exact hlt
  · have hinv : R'.1.valuation (algebraMap F L y⁻¹) = 1 := by rw [map_inv₀, map_inv₀, heq, inv_one]
    obtain ⟨a', ha'⟩ := exists_constant_valuation_sub_lt_one₂ hL R' ((R'.1.valuation_le_one_iff _).1 (le_of_eq hinv))
    refine ⟨y⁻¹, 0, a', ?_, ha', ?_⟩
    · show R.1.valuation (algebraMap F L y⁻¹ - algebraMap K L 0) < 1
      rw [map_zero, sub_zero, map_inv₀, map_inv₀]; exact inv_lt_one_of_one_lt₀ hRy
    · intro h0
      have h2 : Val R' (algebraMap F L y⁻¹) 0 := h0 ▸ ha'
      have h3 : R'.1.valuation (algebraMap F L y⁻¹ - algebraMap K L 0) < 1 := h2
      rw [map_zero, sub_zero, hinv] at h3; exact lt_irrefl _ h3

theorem exists_val_ne_of_place_ne (hy : IsConstantFieldExtension₂ k F K L) {R R' : HPlace K L} (hne : R ≠ R') :
    ∃ z : F, ∃ a a' : K, Val R (algebraMap F L z) a ∧ Val R' (algebraMap F L z) a' ∧ a ≠ a' := by
  obtain ⟨hk, hK, hF, hL, hCS, hc, hW, hQ⟩ := hy
  haveI := hK
  by_contra H
  push Not at H
  have hC : R.1.comap (algebraMap F L) = R'.1.comap (algebraMap F L) := by
    ext y; simp only [ValuationSubring.mem_comap]
    constructor
    · intro h1; by_contra h2
      obtain ⟨z, a, a', h3, h4, h5⟩ := exists_val_ne_of_mem_of_not_mem hL (R := R') (R' := R) h1 h2
      exact h5 (H z a' a h4 h3).symm
    · intro h1; by_contra h2
      obtain ⟨z, a, a', h3, h4, h5⟩ := exists_val_ne_of_mem_of_not_mem hL (R := R) (R' := R') h1 h2
      exact h5 (H z a a' h3 h4)
  by_cases htop : R.1.comap (algebraMap F L) = ⊤
  · have hmem : ∀ z : F, algebraMap F L z ∈ R.1 := fun z => by
      have h : z ∈ R.1.comap (algebraMap F L) := by rw [htop]; exact ValuationSubring.mem_top z
      exact h
    have hmem' : ∀ z : F, algebraMap F L z ∈ R'.1 := fun z => by
      have h : z ∈ R'.1.comap (algebraMap F L) := by rw [← hC, htop]; exact ValuationSubring.mem_top z
      exact h
    choose π hπ using fun z => exists_constant_valuation_sub_lt_one₂ hL R (hmem z)
    have hπv : ∀ z, Val R (algebraMap F L z) (π z) := hπ
    let ι : F →ₐ[k] K :=
      { toFun := π
        map_one' := val_at_place_unique₂ (hπv 1) (by rw [map_one, ← map_one (algebraMap K L)]; exact val_at_place_algebraMap₂ 1)
        map_mul' := fun x y => val_at_place_unique₂ (hπv (x * y)) (by rw [map_mul]; exact val_at_place_mul (hπv x) (hπv y))
        map_zero' := val_at_place_unique₂ (hπv 0) (by rw [map_zero, ← map_zero (algebraMap K L)]; exact val_at_place_algebraMap₂ 0)
        map_add' := fun x y => val_at_place_unique₂ (hπv (x + y)) (by rw [map_add]; exact val_at_place_add (hπv x) (hπv y))
        commutes' := fun c => val_at_place_unique₂ (hπv (algebraMap k F c)) (by rw [hc]; exact val_at_place_algebraMap₂ _) }
    have h1 : ∀ z, Val R (algebraMap F L z) (ι z) := hπv
    have h2 : ∀ z, Val R' (algebraMap F L z) (ι z) := fun z => by
      obtain ⟨a', ha'⟩ := exists_constant_valuation_sub_lt_one₂ hL R' (hmem' z)
      have e : π z = a' := H z (π z) a' (hπv z) ha'
      show Val R' (algebraMap F L z) (π z)
      rw [e]; exact ha'
    exact hne ((hQ ι).unique h1 h2)
  · let W : HPlace k F := ⟨R.1.comap (algebraMap F L), fun c => by
      show algebraMap F L (algebraMap k F c) ∈ R.1
      rw [hc]; exact R.2.1 _, htop⟩
    exact hne ((hW W).1.unique (y₁ := R) (y₂ := R') rfl hC.symm)

theorem LtL_Z2b_red (hc : ∀ c, algebraMap F L (algebraMap k F c) = algebraMap K L (algebraMap k K c))
    {V : ValuationSubring K} (hV : IsRationalValuationSubring (k := k) V) {R R' : HPlace K L} {z : F} {a a' : K}
    (ha : Val R (algebraMap F L z) a) (ha' : Val R' (algebraMap F L z) a') (hav : a ∈ V)
    (hd : V.valuation (a - a') = 1) {P P' : HPlace k F} (hP : IsCompositePlace V R P) (hP' : IsCompositePlace V R' P') :
    P ≠ P' := by
  intro hPP; subst hPP
  obtain ⟨c, hc'⟩ := hV.2.2 a hav
  have hy : Val R (algebraMap F L (z - algebraMap k F c)) (a - algebraMap k K c) := by
    show R.1.valuation (algebraMap F L (z - algebraMap k F c) - algebraMap K L (a - algebraMap k K c)) < 1
    have e : algebraMap F L (z - algebraMap k F c) - algebraMap K L (a - algebraMap k K c) =
        algebraMap F L z - algebraMap K L a := by rw [map_sub, map_sub, hc]; ring
    rw [e]; exact ha
  have hy' : Val R' (algebraMap F L (z - algebraMap k F c)) (a' - algebraMap k K c) := by
    show R'.1.valuation (algebraMap F L (z - algebraMap k F c) - algebraMap K L (a' - algebraMap k K c)) < 1
    have e : algebraMap F L (z - algebraMap k F c) - algebraMap K L (a' - algebraMap k K c) =
        algebraMap F L z - algebraMap K L a' := by rw [map_sub, map_sub, hc]; ring
    rw [e]; exact ha'
  have hu : V.valuation (a' - algebraMap k K c) = 1 := by
    have e : a' - algebraMap k K c = -(a - a') + (a - algebraMap k K c) := by ring
    have h3 : V.valuation (a - algebraMap k K c) < V.valuation (-(a - a')) := by
      rw [Valuation.map_neg, hd]; exact hc'
    rw [e, Valuation.map_add_eq_of_lt_left _ h3, Valuation.map_neg, hd]
  have hu0 : a' - algebraMap k K c ≠ 0 := by intro h; rw [h, Valuation.map_zero] at hu; exact zero_ne_one hu
  set y := z - algebraMap k F c
  have hinv' : Val R' (algebraMap F L y⁻¹) (a' - algebraMap k K c)⁻¹ := by
    rw [map_inv₀]; exact val_at_place_inv hy' hu0
  have hinvV : (a' - algebraMap k K c)⁻¹ ∈ V := by
    rw [← V.valuation_le_one_iff, map_inv₀, hu, inv_one]
  have hmem : y⁻¹ ∈ P.1 := (hP' y⁻¹).2 ⟨_, hinvV, hinv'⟩
  obtain ⟨b, hbV, hb⟩ := (hP y⁻¹).1 hmem
  by_cases h0 : a - algebraMap k K c = 0
  · have h4 : R.1.valuation (algebraMap F L y - algebraMap K L (a - algebraMap k K c)) < 1 := hy
    rw [h0, map_zero, sub_zero] at h4
    have h5 := valuation_le_one_of_val₃ hb
    rw [map_inv₀, map_inv₀] at h5
    have h6 : R.1.valuation (algebraMap F L y) ≠ 0 := by
      intro e; rw [e, inv_zero] at h5
      have h7 : R'.1.valuation (algebraMap F L y⁻¹) = 1 := by
        rw [map_inv₀]; exact valuation_eq_one_of_val_ne_zero₃ (val_at_place_inv hy' hu0) (inv_ne_zero hu0)
      rw [map_inv₀, map_inv₀] at h7
      have h8 : algebraMap F L y = 0 := (Valuation.zero_iff _).1 e
      rw [h8, Valuation.map_zero, inv_zero] at h7; exact zero_ne_one h7
    exact not_lt_of_ge h5 (one_lt_inv₀ (lt_of_le_of_ne zero_le' (Ne.symm h6)) |>.2 h4)
  · have h4 := val_at_place_inv hy h0
    rw [← map_inv₀] at h4
    have h5 : b = (a - algebraMap k K c)⁻¹ := val_at_place_unique₂ hb h4
    rw [h5, ← V.valuation_le_one_iff, map_inv₀] at hbV
    have h6 : V.valuation (a - algebraMap k K c) ≠ 0 := by
      intro e; exact h0 ((Valuation.zero_iff _).1 e)
    exact not_lt_of_ge hbV (one_lt_inv₀ (lt_of_le_of_ne zero_le' (Ne.symm h6)) |>.2 hc')

end Z2b2

theorem placesSeparateUnderReduction : PlacesSeparateUnderReduction₂ := by
  intro k F K L _ _ _ _ _ _ _ _ hy R R' hne
  obtain ⟨z, a, a', ha, ha', hne'⟩ := exists_val_ne_of_place_ne hy hne
  refine ⟨({a - a', a} : Finset K).filter (· ≠ 0), ?_, ?_⟩
  · intro x hx; exact (Finset.mem_filter.1 hx).2
  · intro V hV hX P P' hP hP'
    have hd : V.valuation (a - a') = 1 := hX _ (Finset.mem_filter.2 ⟨by simp, sub_ne_zero.2 hne'⟩)
    have hav : a ∈ V := by
      by_cases h : a = 0
      · rw [h]; exact V.zero_mem
      · exact (V.valuation_le_one_iff _).1 (le_of_eq (hX _ (Finset.mem_filter.2 ⟨by simp, h⟩)))
    exact LtL_Z2b_red hy.2.2.2.2.2.1 hV ha ha' hav hd hP hP'

end PadicSections.G.LocalCurveModels
