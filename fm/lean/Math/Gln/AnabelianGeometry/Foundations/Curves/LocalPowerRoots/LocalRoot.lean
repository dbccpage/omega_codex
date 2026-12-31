import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LocalPowerRoots.BranchOrderZero
noncomputable section
open Classical IntermediateField Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {b : ConstantFieldWithResidueMap l Ω κ}

theorem inv_mem_of_red_ne_zero (M : GaussModel b F) {i : Fin M.n} {x : F} (hx : x ∈ M.V i)
    (h : M.red i x ≠ 0) : x⁻¹ ∈ M.V i := by
  rw [red_eq_residue_of_mem₂ M hx] at h
  have hu : IsUnit (⟨x, hx⟩ : M.V i) := (M.rd i).2.1.map_nonunit _ (isUnit_iff_ne_zero.2 h)
  have h1 := ((M.V i).valuation_eq_one_iff _).1 hu
  exact (mem_and_inv_mem_of_valuation_eq_one₄ _ h1).2

theorem red_ne_zero_of_val_ne_zero (M : GaussModel b F) (w : M.SpecialFibrePlace) {x : F} {e : κ} (h : Val w.2 (M.red w.1 x) e)
    (he : e ≠ 0) : M.red w.1 x ≠ 0 := by
  intro h0
  have h1 : w.2.1.valuation (M.red w.1 x - algebraMap κ _ e) < 1 := h
  rw [h0, zero_sub, Valuation.map_neg, valuation_algebraMap_eq_one_of_const_mem w.2.1 w.2.2.1 he] at h1
  exact lt_irrefl _ h1

theorem exists_bezout_factorial_prime {p ν : ℕ} (hp : p.Prime) (hlt : ν < p) :
    ∃ a c : ℤ, a * (ν.factorial : ℕ) + c * p = 1 := by
  have h1 : Nat.Coprime ν.factorial p := by
    apply Nat.Coprime.symm
    apply (Nat.Prime.coprime_iff_not_dvd hp).2
    intro h; exact absurd ((Nat.Prime.dvd_factorial hp).1 h) (not_le.2 hlt)
  obtain ⟨a, c, h⟩ := Nat.isCoprime_iff_coprime.2 h1
  exact ⟨a, c, h⟩

end

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F}

theorem exists_local_root_of_unit_first_case [IsAlgClosed Ω] {w : M.SpecialFibrePlace} {f t : F} (hf : f ≠ 0) {p N : ℕ}
    (hp : p.Prime) {a c : ℤ} (hac : a * N + c * p = 1) {q1 q2 c0 : Ω} (hc0 : c0 ≠ 0)
    (hq1 : q1 ≠ 0) {k : ℤ} (hu : t - algebraMap Ω F q2 ≠ 0)
    (hU : IsUnitOfValueOneAt M w (f ^ N / (algebraMap Ω F q1 * (t - algebraMap Ω F q2) ^ ((p : ℤ) * k)) *
      algebraMap Ω F c0)) :
    ∃ h, (∀ w', M.SameChartValues w w' → h ^ p / f ∈ M.V w'.1 ∧ Val w'.2 (M.red w'.1 (h ^ p / f)) 1) ∧
      ∀ Q, M.PlaceReducesTo₂ Q w → h ^ p / f ∈ Q.1 := by
  obtain ⟨r0, hr0⟩ := IsAlgClosed.exists_pow_nat_eq (q1 / c0) hp.pos
  apply exists_local_root_of_bezout (h0 := algebraMap Ω F r0 * (t - algebraMap Ω F q2) ^ k) hf hac
  convert hU using 1
  have hc0' : algebraMap Ω F c0 ≠ 0 := (_root_.map_ne_zero _).2 hc0
  have hq1' : algebraMap Ω F q1 ≠ 0 := (_root_.map_ne_zero _).2 hq1
  have huk : (t - algebraMap Ω F q2) ^ k ≠ 0 := zpow_ne_zero _ hu
  rw [mul_pow, ← map_pow, hr0, map_div₀, ← zpow_natCast ((t - algebraMap Ω F q2) ^ k), ← zpow_mul,
    mul_comm k]
  field_simp

end

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F}

theorem exists_local_root_of_unit_second_case (hM2 : M2) (hB : PadicSections.V.CurveBasicProperties.{0}) [IsAlgClosed Ω] {w : M.SpecialFibrePlace} {f t : F}
    (hf : f ≠ 0) (ht : Transcendental Ω t) [FiniteDimensional Ω⟮t⟯ F] {p N : ℕ} (hp : p.Prime)
    (hlt : Module.finrank Ω⟮t⟯ F < p) (hKk : HasDivisibleDivisor₂ Ω p f) (hPw : M.IsResiduallyPthPower p f) {a c : ℤ}
    (hac : a * N + c * p = 1) {q1 q2 c0 : Ω} (hc0 : c0 ≠ 0) (hq1 : q1 ≠ 0) {j : ℤ}
    (hpj : ¬ (p : ℤ) ∣ j)
    (hU : IsUnitOfValueOneAt M w (f ^ N / (algebraMap Ω F q1 * (t - algebraMap Ω F q2) ^ j) *
      algebraMap Ω F c0)) :
    ∃ h, (∀ w', M.SameChartValues w w' → h ^ p / f ∈ M.V w'.1 ∧ Val w'.2 (M.red w'.1 (h ^ p / f)) 1) ∧
      ∀ Q, M.PlaceReducesTo₂ Q w → h ^ p / f ∈ Q.1 := by
  set u := t - algebraMap Ω F q2 with hudef
  have hu0 : u ≠ 0 := fun h => (transcendental_sub_algebraMap₂ ht q2) (by rw [← hudef, h]; exact isAlgebraic_zero)
  set E := f ^ N / (algebraMap Ω F q1 * u ^ j) * algebraMap Ω F c0 with hEdef
  have hc0' : algebraMap Ω F c0 ≠ 0 := (_root_.map_ne_zero _).2 hc0
  have hq1' : algebraMap Ω F q1 ≠ 0 := (_root_.map_ne_zero _).2 hq1
  have huj : u ^ j ≠ 0 := zpow_ne_zero _ hu0
  have hE : E = f ^ N * algebraMap Ω F c0 / (algebraMap Ω F q1 * u ^ j) := by
    rw [hEdef, div_mul_eq_mul_div]
  have hE0 : E ≠ 0 := by
    rw [hE]; exact div_ne_zero (mul_ne_zero (pow_ne_zero _ hf) hc0') (mul_ne_zero hq1' huj)
  have hF : IsFunField Ω F := M.ff.1
  have hpt : ∀ Q, M.PlaceReducesTo₂ Q w → Q.1.valuation u = 1 := by
    intro Q hQ
    obtain ⟨h1, h2⟩ := hU.1 Q hQ
    have hv := valuation_eq_one_of_mem_of_inv_mem₁₇ Q.1 h1 h2 hE0
    apply valuation_sub_const_eq_one_at_place hB hF ht hp hlt hKk q2 hpj Q (N := N)
    have hvu : Q.1.valuation u ^ j ≠ 0 := zpow_ne_zero _ (by rw [Valuation.ne_zero_iff]; exact hu0)
    rw [hE, map_div₀, map_mul, map_mul, map_pow, map_zpow₀, valuation_algebraMap_eq_one_of_const_mem Q.1 Q.2.1 hc0,
      valuation_algebraMap_eq_one_of_const_mem Q.1 Q.2.1 hq1, mul_one, one_mul, div_eq_one_iff_eq hvu] at hv
    exact hv
  have hcf : ∀ i, ∃ cc : Ω, (M.V i).valuation (algebraMap Ω F cc * u) = 1 :=
    fun i => LtL_holds M i u hu0
  choose cf hcf using hcf
  have hcf0 : ∀ i, cf i ≠ 0 := by
    intro i h0; have := hcf i; rw [h0, map_zero, zero_mul, map_zero] at this; exact zero_ne_one this
  have hrefl : M.SameChartValues w w := (hM2 l Ω κ F b M).1.refl w
  let I := Finset.univ.filter (fun i => ∃ w', M.SameChartValues w w' ∧ w'.1 = i)
  obtain ⟨i0, hi0, hmin⟩ := I.exists_min_image (fun i => b.O.valuation (cf i))
    ⟨w.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, w, hrefl, rfl⟩⟩
  obtain ⟨w0, hw0, hw0i⟩ := (Finset.mem_filter.1 hi0).2
  set cc := cf i0 with hccdef
  have hcc0 : cc ≠ 0 := hcf0 i0
  set g := algebraMap Ω F cc * u with hgdef
  have hgv0 : (M.V w0.1).valuation g = 1 := by rw [hw0i]; exact hcf i0
  have hgV : ∀ w', M.SameChartValues w w' → g ∈ M.V w'.1 := by
    intro w' hw'
    have hi' : w'.1 ∈ I := Finset.mem_filter.2 ⟨Finset.mem_univ _, w', hw', rfl⟩
    have hle := hmin w'.1 hi'
    have hO : cc / cf w'.1 ∈ b.O := by
      rw [← b.O.valuation_le_one_iff, map_div₀]
      exact div_le_one_of_le₀ hle zero_le
    have hcw : algebraMap Ω F (cf w'.1) ≠ 0 := (_root_.map_ne_zero _).2 (hcf0 _)
    have : g = algebraMap Ω F (cc / cf w'.1) * (algebraMap Ω F (cf w'.1) * u) := by
      rw [hgdef, map_div₀]; field_simp
    rw [this]
    exact mul_mem ((algebraMap_mem_V_iff₂ M _ _).2 hO) (mem_and_inv_mem_of_valuation_eq_one₄ _ (hcf w'.1)).1
  have hgQ : ∀ Q, M.PlaceReducesTo₂ Q w → g ∈ Q.1 ∧ g⁻¹ ∈ Q.1 := fun Q hQ =>
    mem_and_inv_mem_of_valuation_eq_one₄ Q.1 (by rw [hgdef, map_mul, valuation_algebraMap_eq_one_of_const_mem Q.1 Q.2.1 hcc0, one_mul, hpt Q hQ])
  obtain ⟨-, -, hmax⟩ := (hM2 l Ω κ F b M).2.2 w
  obtain ⟨e, he, -⟩ := hmax g (fun Q hQ => (hgQ Q hQ).1) hgV
  have hEw0 := hU.2 w0 hw0
  have hadj : Ω⟮g⟯ = Ω⟮t⟯ := adjoin_simple_affine_eq t q2 hcc0
  have : FiniteDimensional Ω⟮g⟯ F := by rw [hadj]; infer_instance
  have hbr := branch_valuation_red_eq_one M hB w0 hp (f := f) (E := E) (g1 := g) (u := u) hc0 hcc0 hq1 hpj hf hu0
    hE hEw0.1 hEw0.2.1 hEw0.2.2 rfl hgv0 (hPw w0.1) (by rw [hadj]; exact hlt)
  have he0 : e ≠ 0 := by
    intro h0
    have h1 := he w0 hw0
    rw [h0] at h1
    have h2 : w0.2.1.valuation (M.red w0.1 g - algebraMap κ _ 0) < 1 := h1
    rw [map_zero, sub_zero, hbr] at h2; exact lt_irrefl _ h2
  have hgV' : ∀ w', M.SameChartValues w w' → g⁻¹ ∈ M.V w'.1 := fun w' hw' =>
    inv_mem_of_red_ne_zero M (hgV w' hw') (red_ne_zero_of_val_ne_zero M w' (he w' hw') he0)
  have hg0 : g ≠ 0 := mul_ne_zero ((_root_.map_ne_zero _).2 hcc0) hu0
  obtain ⟨c1, hc1, hUg⟩ := exists_const_isUnitOfValueOneAt_of_integral hM2 hg0 hgQ (fun w' hw' => ⟨hgV w' hw', hgV' w' hw'⟩)
  obtain ⟨r0, hr0⟩ := IsAlgClosed.exists_pow_nat_eq (q1 / (c0 * (cc * c1) ^ j)) hp.pos
  apply exists_local_root_of_bezout (h0 := algebraMap Ω F r0) hf hac
  have hUt := isUnitOfValueOneAt_mul hU (isUnitOfValueOneAt_zpow hUg j)
  convert hUt using 1
  have hcc' : algebraMap Ω F cc ≠ 0 := (_root_.map_ne_zero _).2 hcc0
  have hc1' : algebraMap Ω F c1 ≠ 0 := (_root_.map_ne_zero _).2 hc1
  rw [← map_pow, hr0, hEdef, hgdef]
  simp only [map_div₀, map_mul, map_zpow₀, mul_zpow]
  have h3 : algebraMap Ω F cc ^ j ≠ 0 := zpow_ne_zero _ hcc'
  have h4 : algebraMap Ω F c1 ^ j ≠ 0 := zpow_ne_zero _ hc1'
  field_simp

end

section
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {b : ConstantFieldWithResidueMap l Ω κ}

def PowerMonomialQuotient (t f : F) (N : ℕ) (q : Ω × Ω × ℤ) : F :=
  f ^ N / (algebraMap Ω F q.1 * (t - algebraMap Ω F q.2.1) ^ q.2.2)

theorem exists_local_root (hDm : GaussModelUnitStatement) (hM2 : M2) (hB : PadicSections.V.CurveBasicProperties.{0}) (M : GaussModel b F) (w : M.SpecialFibrePlace)
    {t : F} (ht : Transcendental Ω t) [FiniteDimensional Ω⟮t⟯ F] {p : ℕ} (hp : p.Prime)
    (hlt : Module.finrank Ω⟮t⟯ F < p) {f : F} (hKk : HasDivisibleDivisor₂ Ω p f) (hPw : M.IsResiduallyPthPower p f)
    (S : Finset (Ω × Ω × ℤ))
    (hS : ∀ V : ValuationSubring F, (∀ c, algebraMap Ω F c ∈ V ↔ c ∈ b.O) → ∃ q ∈ S,
      V.valuation (f ^ (Module.finrank Ω⟮t⟯ F).factorial) =
        V.valuation (algebraMap Ω F q.1 * (t - algebraMap Ω F q.2.1) ^ q.2.2))
    (hG : ∀ q ∈ S, ∀ V, LiesOverGaussPoint₂ b (PowerMonomialQuotient t f (Module.finrank Ω⟮t⟯ F).factorial q) V ∨
      LiesOverGaussPoint₂ b (PowerMonomialQuotient t f (Module.finrank Ω⟮t⟯ F).factorial q)⁻¹ V → V ∈ Set.range M.V) :
    ∃ h, (∀ w', M.SameChartValues w w' → h ^ p / f ∈ M.V w'.1 ∧ Val w'.2 (M.red w'.1 (h ^ p / f)) 1) ∧
      ∀ Q, M.PlaceReducesTo₂ Q w → h ^ p / f ∈ Q.1 := by
  have : IsAlgClosed Ω := LtL_algClosed b
  have hF : IsFunField Ω F := M.ff.1
  have hf0 : f ≠ 0 := hKk.choose_spec.1
  set N := (Module.finrank Ω⟮t⟯ F).factorial with hN
  have hdeg : ∀ Q : HPlace Ω F, ∀ a ∈ Q.1, ∃ c, Val Q a c := fun Q a ha =>
    PadicSections.G.LocalCurveModels.Q.DeL.exists_value_of_deg_one Q ((hB Ω F hF).2.2.2.2.2.1 Q) ha
  obtain ⟨⟨Q0, hQ0⟩, -, -⟩ := (hM2 l Ω κ F b M).2.2 w
  obtain ⟨q, hqS, hq⟩ := hS (CompositeValuationSubring₃ Q0 b.O (hdeg Q0)) (algebraMap_mem_compositeValuationSubring_iff Q0 b.O (hdeg Q0))
  obtain ⟨hD0, hV1⟩ := valuation_div_eq_one_of_valuation_eq _ (pow_ne_zero N hf0) hq
  have heps0 : PowerMonomialQuotient t f N q ≠ 0 := div_ne_zero (pow_ne_zero N hf0) hD0
  obtain ⟨c0, hc0, hU⟩ := exists_const_isUnitOfValueOneAt_of_composite hDm hM2 M hQ0 (hdeg Q0) heps0 hV1 (hG q hqS)
  have hq1 : q.1 ≠ 0 := by rintro h; rw [h, map_zero, zero_mul] at hD0; exact hD0 rfl
  obtain ⟨a, c, hac⟩ := exists_bezout_factorial_prime hp hlt
  by_cases hpj : (p : ℤ) ∣ q.2.2
  · obtain ⟨k, hk⟩ := hpj
    have hu : t - algebraMap Ω F q.2.1 ≠ 0 := fun h =>
      (transcendental_sub_algebraMap₂ ht q.2.1) (by rw [h]; exact isAlgebraic_zero)
    refine exists_local_root_of_unit_first_case hf0 hp hac hc0 hq1 (k := k) hu ?_
    rw [← hk]; exact hU
  · exact exists_local_root_of_unit_second_case hM2 hB hf0 ht hp hlt hKk hPw hac hc0 hq1 hpj hU

end
end PadicSections.G.LocalCurveModels
