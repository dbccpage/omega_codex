import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.RegularOffDiscs.MaximumPrincipleStatement
import Gln.AnabelianGeometry.Foundations.RigidGeometry.RegularOffDiscs.Multiplication
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.AxSenTate.ValueGroup
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section EchelonConvergentSum
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
variable {M : GaussModel b F} {k : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} {r : ℕ}

theorem echelonSpanning_dec (h0 : L0) (X : DiscExpansionDatum M k τ r) (a : F) :
    (∃ B : ℝ, ∀ j i, ‖X.e a j i‖ ≤ B) ∧ ∀ j, Tendsto (X.e a j) atBot (nhds 0) := by
  obtain ⟨K, _, ⟨L⟩⟩ := h0 r ℂ_[l] (ul_padicComplex l)
  obtain ⟨ex, hex⟩ := X.rg K L
  exact (L.rg (X.e a)).mp ⟨ex a, hex a⟩

theorem echelonSpanning_alg (X : DiscExpansionDatum M k τ r) (a : F) : ∃ k' : FinitePadicSubfield l, ∀ j n, ∃ c : Ω, b.j c = X.e a j n ∧ X.e a j n ∈ k'.1 := by
  obtain ⟨k', hk'⟩ := (X.xp.2 a).1
  refine ⟨k', fun j n => ?_⟩
  have : FiniteDimensional ℚ_[l] k'.1 := k'.2
  have hal : IsAlgebraic ℚ_[l] (X.e a j n) :=
    (IntermediateField.isAlgebraic_iff (x := ⟨_, hk' j n⟩)).mp (Algebra.IsAlgebraic.isAlgebraic _)
  obtain ⟨c, hc⟩ := (b.ok.2.2.2 _).mpr hal
  exact ⟨c, hc, hk' j n⟩

theorem echelonSpanning_add (h0 : L0) (X : DiscExpansionDatum M k τ r) (x y : F) : X.e (x + y) = X.e x + X.e y := by
  obtain ⟨K, _, ⟨L⟩⟩ := h0 r ℂ_[l] (ul_padicComplex l)
  obtain ⟨ex, hex⟩ := X.rg K L
  rw [← hex, ← hex, ← hex, map_add, map_add]

theorem echelonSpanning_sub (h0 : L0) (X : DiscExpansionDatum M k τ r) (x y : F) : X.e (x - y) = X.e x - X.e y := by
  obtain ⟨K, _, ⟨L⟩⟩ := h0 r ℂ_[l] (ul_padicComplex l)
  obtain ⟨ex, hex⟩ := X.rg K L
  rw [← hex, ← hex, ← hex, map_sub, map_sub]

theorem echelonSpanning_sum (h0 : L0) (X : DiscExpansionDatum M k τ r) {ι : Type} (s : Finset ι) (f : ι → F) :
    X.e (∑ i ∈ s, f i) = ∑ i ∈ s, X.e (f i) := by
  obtain ⟨K, _, ⟨L⟩⟩ := h0 r ℂ_[l] (ul_padicComplex l)
  obtain ⟨ex, hex⟩ := X.rg K L
  simp only [← hex, map_sum]

theorem echelonSpanning_smul (h0 : L0) (X : DiscExpansionDatum M k τ r) (c : Ω) (x : F) (j : Fin (r + 1)) (n : ℤ) :
    X.e (algebraMap Ω F c * x) j n = b.j c * X.e x j n := by
  have hs := hasSum_expansion_mul h0 (ul_padicComplex l) X (algebraMap Ω F c) x j n
  rw [X.xp.1 c] at hs
  have hf : (fun i : ℤ => (fun (_ : Fin (r + 1)) (i : ℤ) => if i = 0 then b.j c else 0) j i * X.e x j (n - i)) =
      fun i => if i = 0 then b.j c * X.e x j n else 0 := by
    funext i; split_ifs with h <;> simp [h]
  rw [hf] at hs
  exact ((hasSum_ite_eq 0 _).unique hs).symm

theorem isRegularOffDiscs_iff (X : DiscExpansionDatum M k τ r) (x : F) :
    IsRegularOffDiscs X x ↔ ∀ P : HPlace Ω F, (∀ j, ¬ M.PlaceReducesTo₂ P (X.w j)) → x ∈ P.1 := by
  constructor
  · intro h P hP
    by_contra hx
    obtain ⟨j, hj⟩ := h P hx
    exact hP j hj
  · intro h P hx
    by_contra hno
    push_neg at hno
    exact hx (h P hno)

theorem isRegularOffDiscs_const (X : DiscExpansionDatum M k τ r) (c : Ω) : IsRegularOffDiscs X (algebraMap Ω F c) :=
  (isRegularOffDiscs_iff X _).mpr fun P _ => P.2.1 c

theorem isRegularOffDiscs_sub (X : DiscExpansionDatum M k τ r) {x y : F} (hx : IsRegularOffDiscs X x) (hy : IsRegularOffDiscs X y) : IsRegularOffDiscs X (x - y) :=
  (isRegularOffDiscs_iff X _).mpr fun P hP => sub_mem ((isRegularOffDiscs_iff X x).mp hx P hP) ((isRegularOffDiscs_iff X y).mp hy P hP)

theorem isRegularOffDiscs_smul (X : DiscExpansionDatum M k τ r) (c : Ω) {x : F} (hx : IsRegularOffDiscs X x) : IsRegularOffDiscs X (algebraMap Ω F c * x) :=
  (isRegularOffDiscs_iff X _).mpr fun P hP => mul_mem (P.2.1 c) ((isRegularOffDiscs_iff X x).mp hx P hP)

theorem isRegularOffDiscs_sum (X : DiscExpansionDatum M k τ r) {ι : Type} (s : Finset ι) (f : ι → F) (hf : ∀ i ∈ s, IsRegularOffDiscs X (f i)) :
    IsRegularOffDiscs X (∑ i ∈ s, f i) :=
  (isRegularOffDiscs_iff X _).mpr fun P hP => sum_mem fun i hi => (isRegularOffDiscs_iff X _).mp (hf i hi) P hP

theorem norm_coeff_le_of_polar_le (h0 : L0) (hMx : MaximumPrincipleOffDiscs) (hG : ∀ w : M.SpecialFibrePlace, M.red w.1 M.t ∉ w.2.1 → M.Gd w)
    (X : DiscExpansionDatum M k τ r) {Γ : Finset (PolarIndex r)} {fn : PolarIndex r → F} (h2 : IsPivotGapEchelonDatum X Γ fn) (a : F) (ha : IsRegularOffDiscs X a)
    (h00 : X.e a 0 0 = 0) (ε : ℝ) (hε : 0 ≤ ε) (hp : ∀ p ∉ Γ, ‖po (X.e a) p‖ ≤ ε) :
    ∀ j n, ‖X.e a j n‖ ≤ ε := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨j0, n0, hj0⟩ := hcon
  obtain ⟨k', hk'⟩ := echelonSpanning_alg X a
  obtain ⟨⟨B, hB⟩, _⟩ := echelonSpanning_dec h0 X a
  haveI : FiniteDimensional ℚ_[l] k'.1 := k'.2
  have hl : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have hd : (0 : ℝ) < (Module.finrank ℚ_[l] k'.1 : ℝ) := by
    have : 0 < Module.finrank ℚ_[l] k'.1 := Module.finrank_pos
    exact_mod_cast this
  have hnorm : ∀ j n, X.e a j n ≠ 0 → ∃ z : ℤ,
      ‖X.e a j n‖ = (l : ℝ) ^ ((z : ℝ) / (Module.finrank ℚ_[l] k'.1 : ℝ)) :=
    fun j n hne => AxV_A_norm k' _ (hk' j n).choose_spec.2 hne
  have hne0 : X.e a j0 n0 ≠ 0 := by
    intro h; rw [h, norm_zero] at hj0; linarith
  obtain ⟨z0, hz0⟩ := hnorm j0 n0 hne0
  obtain ⟨z1, ⟨j1, n1, hne1, hz1⟩, hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun z : ℤ => ∃ j n, X.e a j n ≠ 0 ∧
      ‖X.e a j n‖ = (l : ℝ) ^ ((z : ℝ) / (Module.finrank ℚ_[l] k'.1 : ℝ)))
    ⟨⌈(Module.finrank ℚ_[l] k'.1 : ℝ) * Real.logb l B⌉, fun z ⟨j, n, hne, hz⟩ => by
      have hpos : 0 < ‖X.e a j n‖ := norm_pos_iff.mpr hne
      have hb : (l : ℝ) ^ ((z : ℝ) / (Module.finrank ℚ_[l] k'.1 : ℝ)) ≤ B := by rw [← hz]; exact hB j n
      have hBpos : 0 < B := lt_of_lt_of_le hpos (hB j n)
      have h3 := (Real.le_logb_iff_rpow_le hl hBpos).mpr hb
      rw [div_le_iff₀ hd, mul_comm] at h3
      exact Int.cast_le.mp (h3.trans (Int.le_ceil _))⟩
    ⟨z0, j0, n0, hne0, hz0⟩
  have hall : ∀ j n, ‖X.e a j n‖ ≤ ‖X.e a j1 n1‖ := by
    intro j n
    by_cases hne : X.e a j n = 0
    · rw [hne, norm_zero]; exact norm_nonneg _
    · obtain ⟨z, hz⟩ := hnorm j n hne
      rw [hz, hz1]
      exact Real.rpow_le_rpow_of_exponent_le hl.le
        (div_le_div_of_nonneg_right (by exact_mod_cast hmax z ⟨j, n, hne, hz⟩) hd.le)
  have hs : ε < ‖X.e a j1 n1‖ := lt_of_lt_of_le hj0 (hall j0 n0)
  obtain ⟨σ, hσ, -⟩ := hk' j1 n1
  have he' : ∀ j n, X.e (algebraMap Ω F σ⁻¹ * a) j n = b.j σ⁻¹ * X.e a j n :=
    fun j n => echelonSpanning_smul h0 X σ⁻¹ a j n
  have hnσ : ‖b.j σ⁻¹‖ = ‖X.e a j1 n1‖⁻¹ := by rw [map_inv₀, norm_inv, hσ]
  have hspos : 0 < ‖X.e a j1 n1‖ := by linarith
  have hle : ∀ j n, ‖X.e (algebraMap Ω F σ⁻¹ * a) j n‖ ≤ 1 := by
    intro j n
    rw [he', norm_mul, hnσ, inv_mul_le_iff₀ hspos, mul_one]
    exact hall j n
  have hA' : IsRegularOffDiscs X (algebraMap Ω F σ⁻¹ * a) := isRegularOffDiscs_smul X _ ha
  have hoff : ∀ p ∉ Γ, ‖po (X.e (algebraMap Ω F σ⁻¹ * a)) p‖ < 1 := by
    intro p hp'
    show ‖X.e (algebraMap Ω F σ⁻¹ * a) p.1 (-(p.2 + 1))‖ < 1
    rw [he', norm_mul, hnσ, inv_mul_lt_iff₀ hspos, mul_one]
    exact lt_of_le_of_lt (hp p hp') hs
  have hallp := h2.2 _ hA' hle hoff
  obtain ⟨c, hc⟩ := hMx l Ω κ F b M k τ hG r X _ hA' hle hallp
  have hc0 : ‖b.j c‖ < 1 := by
    have := hc 0 0
    rw [he', h00, mul_zero, if_pos rfl, zero_sub, norm_neg] at this
    exact this
  have h1 : ‖X.e (algebraMap Ω F σ⁻¹ * a) j1 n1‖ < 1 := by
    have := hc j1 n1
    split_ifs at this with hn
    · calc ‖X.e (algebraMap Ω F σ⁻¹ * a) j1 n1‖
          = ‖(X.e (algebraMap Ω F σ⁻¹ * a) j1 n1 - b.j c) + b.j c‖ := by rw [sub_add_cancel]
        _ ≤ max ‖X.e (algebraMap Ω F σ⁻¹ * a) j1 n1 - b.j c‖ ‖b.j c‖ := IsUltrametricDist.norm_add_le_max _ _
        _ < 1 := max_lt this hc0
    · simpa using this
  have h1' : ‖X.e (algebraMap Ω F σ⁻¹ * a) j1 n1‖ = 1 := by
    rw [he', norm_mul, hnσ]; exact inv_mul_cancel₀ hspos.ne'
  linarith

end EchelonConvergentSum

theorem regularOffDiscsEchelonExpansion_isAwayFromConstantTerms (h0 : L0) (hMx : MaximumPrincipleOffDiscs) : RegularOffDiscsEchelonExpansion := by
  intro l _ Ω κ F _ _ _ _ b M k τ hG r X Γ fn h2 a ha j n
  have h := h2.1
  obtain ⟨k', hk'⟩ := echelonSpanning_alg X a
  obtain ⟨c0, hc0⟩ : ∃ c0 : Ω, b.j c0 = X.e a 0 0 := ⟨_, (hk' 0 0).choose_spec.1⟩
  have hcp' : ∀ p : PolarIndex r, ∃ c : Ω, b.j c = po (X.e a) p := fun p => ⟨_, (hk' p.1 _).choose_spec.1⟩
  choose cp hcp using hcp'
  let aS : Finset (PolarIndex r) → F := fun S =>
    a - algebraMap Ω F c0 - ∑ p ∈ S, algebraMap Ω F (cp p) * fn p
  have hAS : ∀ S, IsRegularOffDiscs X (aS S) := fun S =>
    isRegularOffDiscs_sub X (isRegularOffDiscs_sub X ha (isRegularOffDiscs_const X c0)) (isRegularOffDiscs_sum X S _ (fun p _ => isRegularOffDiscs_smul X _ (h.1 p)))
  have heS : ∀ S j n, X.e (aS S) j n =
      X.e a j n - (if n = 0 then X.e a 0 0 else 0) - ∑ p ∈ S, po (X.e a) p * X.e (fn p) j n := by
    intro S j n
    simp only [aS, echelonSpanning_sub h0, echelonSpanning_sum h0, Pi.sub_apply, Finset.sum_apply, echelonSpanning_smul h0, hcp, X.xp.1, hc0]
  have h00 : ∀ S, X.e (aS S) 0 0 = 0 := by
    intro S
    rw [heS]
    simp [h.2.2.1]
  have hpoS : ∀ S, ∀ p' ∉ Γ, ‖po (X.e (aS S)) p'‖ ≤ if p' ∈ S then 0 else ‖po (X.e a) p'‖ := by
    intro S p' hp'
    show ‖X.e (aS S) p'.1 (-((p'.2 : ℤ) + 1))‖ ≤ _
    rw [heS, if_neg (by omega), sub_zero]
    have hterm : ∀ p ∈ S, po (X.e a) p * X.e (fn p) p'.1 (-((p'.2 : ℤ) + 1)) =
        if p = p' then po (X.e a) p else 0 := by
      intro p _
      by_cases hpg : p ∈ Γ
      · rw [h.2.1 p hpg]
        have : p ≠ p' := fun hpp => hp' (hpp ▸ hpg)
        simp [this]
      · have := h.2.2.2.1 p' hp' p hpg
        simp only [po] at this
        rw [this]
        by_cases hpp : p = p'
        · subst hpp; simp
        · simp [hpp, Ne.symm hpp]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    split_ifs with hm
    · simp [po]
    · simp [po]
  have hdec : ∀ ε > 0, ∃ N : ℕ, ∀ p : PolarIndex r, N ≤ p.2 → ‖po (X.e a) p‖ < ε := by
    intro ε hε
    have ht := (echelonSpanning_dec h0 X a).2
    have hj : ∀ j, ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ‖X.e a j (-((m : ℤ) + 1))‖ < ε := by
      intro j
      have hev := (ht j).eventually (Metric.ball_mem_nhds 0 hε)
      rw [Filter.eventually_atBot] at hev
      obtain ⟨i0, hi0⟩ := hev
      refine ⟨(-i0).toNat, fun m hm => ?_⟩
      have hb := hi0 (-((m : ℤ) + 1)) (by omega)
      simpa [Metric.mem_ball, dist_zero_right] using hb
    choose Nj hNj using hj
    exact ⟨Finset.univ.sup Nj, fun p hp => hNj p.1 p.2 (le_trans (Finset.le_sup (Finset.mem_univ _)) hp)⟩
  rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := hdec (ε / 2) (by linarith)
  refine ⟨Finset.univ ×ˢ Finset.range N, fun S hS => ?_⟩
  have hb := norm_coeff_le_of_polar_le h0 hMx hG X h2 (aS S) (hAS S) (h00 S) (ε / 2) (by linarith) (fun p' hp' => by
    refine (hpoS S p' hp').trans ?_
    split_ifs with hm
    · linarith
    · have hNp : N ≤ p'.2 := by
        by_contra hlt
        push_neg at hlt
        exact hm (hS (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr hlt⟩))
      exact (hN p' hNp).le) j n
  rw [heS] at hb
  rw [dist_eq_norm, norm_sub_rev]
  linarith
end PadicSections.G.LocalCurveModels
