import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SpecialFibrePoles.UniquePointOverDisc
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
namespace LtL_D1_PtB
open LtL_D1_PtA
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
variable {M : GaussModel b F}

theorem val_pow {P : HPlace Ω F} {x : F} {c : Ω} (h : Val P x c) (n : ℕ) : Val P (x ^ n) (c ^ n) := by
  induction n with
  | zero => simpa using ResidueValueDivisor.isVal_algebraMap P (1 : Ω)
  | succ n ih => rw [pow_succ, pow_succ]; exact ResidueValueDivisor.isval_mul ih h

theorem val_zero_mul {P : HPlace Ω F} {x y : F} (hx : Val P x 0) (hy : y ∈ P.1) : Val P (x * y) 0 := by
  have h1 := ResidueValueDivisor.isVal_zero_iff_valuation_lt_one.1 hx
  have h2 : P.1.valuation y ≤ 1 := (P.1.valuation_le_one_iff y).2 hy
  refine ResidueValueDivisor.isVal_zero_iff_valuation_lt_one.2 ?_
  rw [map_mul]; exact mul_lt_one_of_lt_of_le h1 h2

theorem reg_smul {w : M.SpecialFibrePlace} {x : F} (hx : ∀ P, M.PlaceReducesTo₂ P w → x ∈ P.1) (d : Ω) :
    ∀ P, M.PlaceReducesTo₂ P w → algebraMap Ω F d * x ∈ P.1 := fun P hP => P.1.mul_mem _ _ (P.2.1 d) (hx P hP)


theorem step (hM2 : M2) {w : M.SpecialFibrePlace} (hGd : M.Gd w) {ta : F} (hvta : (M.V w.1).valuation ta = 1)
    {P0 : HPlace Ω F} (hP0 : M.PlaceReducesTo₂ P0 w) (hP0t : Val P0 ta 0) {d c0 : Ω} {x y : F}
    (hx : ∀ P, M.PlaceReducesTo₂ P w → x ∈ P.1) (hy : ∀ P, M.PlaceReducesTo₂ P w → y ∈ P.1)
    (hrel : x = algebraMap Ω F c0 + ta * y) (hxV : algebraMap Ω F d * x ∈ M.V w.1) :
    d * c0 ∈ b.O ∧ algebraMap Ω F d * y ∈ M.V w.1 := by
  have hsm : ∀ w', M.SameChartValues w w' → algebraMap Ω F d * x ∈ M.V w'.1 := fun w' h => (hGd.1 w' h) ▸ hxV
  obtain ⟨_, -, hQ⟩ := ((hM2 l Ω κ F b M).2.2 w).2.2 _ (reg_smul hx d) hsm
  obtain ⟨c', hc', -⟩ := hQ P0 hP0
  have e1 : algebraMap Ω F d * x = algebraMap Ω F (d * c0) + ta * (algebraMap Ω F d * y) := by
    rw [hrel, map_mul]; ring
  have hv : Val P0 (algebraMap Ω F d * x) (d * c0) := by
    rw [e1]; simpa using ResidueValueDivisor.isValue_add (ResidueValueDivisor.isVal_algebraMap P0 (d * c0)) (val_zero_mul hP0t (reg_smul hy d P0 hP0))
  have he : d * c0 = c'.1 := PadicSections.V.valueAtPlace_unique hv hc'
  refine ⟨he ▸ c'.2, ?_⟩
  have hm : ta * (algebraMap Ω F d * y) ∈ M.V w.1 := by
    have e2 : ta * (algebraMap Ω F d * y) = algebraMap Ω F d * x - algebraMap Ω F (d * c0) := by rw [e1]; ring
    rw [e2]; exact (M.V w.1).sub_mem hxV (const_mem.2 (he ▸ c'.2))
  have h1 := ((M.V w.1).valuation_le_one_iff _).2 hm
  rw [map_mul, hvta, one_mul] at h1
  exact ((M.V w.1).valuation_le_one_iff _).1 h1


theorem eval (hM1 : M1) (hM2 : M2) {w : M.SpecialFibrePlace} (hGd : M.Gd w) {ta : F} (hta : ta ∈ IntegralOverChart b M.t⁻¹)
    (hU : IsUnif w.2 (M.red w.1 ta)) {P0 Pz : HPlace Ω F} (hP0 : M.PlaceReducesTo₂ P0 w) (hP0t : Val P0 ta 0)
    (hPz : M.PlaceReducesTo₂ Pz w) {z : Ω} (hPzt : Val Pz ta z) (hz : ‖b.j z‖ < 1)
    {a : F} (cs : ℕ → Ω) (A : ℕ → F) (hA : ∀ N, ∀ P, M.PlaceReducesTo₂ P w → A N ∈ P.1)
    (hAe : ∀ N, a - ∑ n ∈ Finset.range N, algebraMap Ω F (cs n) * ta ^ n = ta ^ N * A N)
    {c : Ω} (hc : Val Pz a c) : HasSum (fun n => b.j (cs n) * b.j z ^ n) (b.j c) := by
  have hta0 : M.red w.1 ta ≠ 0 := fun h => Voc_unif_ne_zero w.2 hU (by rw [h, map_zero])
  have hvta : (M.V w.1).valuation ta = 1 := val_one_of_red (nm hM1 hta w.1) hta0
  have hta0' : ta ≠ 0 := by rintro rfl; rw [map_zero] at hvta; exact zero_ne_one hvta
  obtain ⟨d, hd0, hdV⟩ : ∃ d : Ω, d ≠ 0 ∧ algebraMap Ω F d * a ∈ M.V w.1 := by
    by_cases h0 : a = 0
    · exact ⟨1, one_ne_zero, by rw [h0, mul_zero]; exact (M.V w.1).zero_mem⟩
    · obtain ⟨d, hd⟩ := (hM1 l Ω κ F b M M.t⁻¹ (Or.inr rfl)).2.1 w.1 a h0
      refine ⟨d, fun h => ?_, ((M.V w.1).valuation_le_one_iff _).1 hd.le⟩
      rw [h, map_zero, zero_mul, map_zero] at hd; exact zero_ne_one hd
  have hA0 : A 0 = a := by have := hAe 0; simpa using this.symm
  have hrel : ∀ N, A N = algebraMap Ω F (cs N) + ta * A (N + 1) := by
    intro N
    have h1 := hAe N
    have h2 := hAe (N + 1)
    rw [Finset.sum_range_succ] at h2
    have h3 : ta ^ N * A N = ta ^ N * (algebraMap Ω F (cs N) + ta * A (N + 1)) := by
      rw [← h1]; linear_combination h2
    exact mul_left_cancel₀ (pow_ne_zero N hta0') h3
  have hAV : ∀ N, algebraMap Ω F d * A N ∈ M.V w.1 := by
    intro N
    induction N with
    | zero => rw [hA0]; exact hdV
    | succ N ih => exact (step hM2 hGd hvta hP0 hP0t (hA N) (hA (N+1)) (hrel N) ih).2
  have hcsO : ∀ N, d * cs N ∈ b.O := fun N =>
    (step hM2 hGd hvta hP0 hP0t (hA N) (hA (N+1)) (hrel N) (hAV N)).1
  have hvN : ∀ N, ∃ v : b.O, Val Pz (algebraMap Ω F d * A N) v.1 := by
    intro N
    have hsm : ∀ w', M.SameChartValues w w' → algebraMap Ω F d * A N ∈ M.V w'.1 := fun w' h => (hGd.1 w' h) ▸ hAV N
    obtain ⟨_, -, hQ⟩ := ((hM2 l Ω κ F b M).2.2 w).2.2 _ (reg_smul (hA N) d) hsm
    obtain ⟨v, hv, -⟩ := hQ Pz hPz
    exact ⟨v, hv⟩
  choose v hv using hvN
  have hform : ∀ N, d * c = ∑ n ∈ Finset.range N, d * (cs n * z ^ n) + z ^ N * (v N).1 := by
    intro N
    have h1 : Val Pz (algebraMap Ω F d * a) (d * c) := ResidueValueDivisor.isval_mul (ResidueValueDivisor.isVal_algebraMap Pz d) hc
    have e : algebraMap Ω F d * a = ∑ n ∈ Finset.range N, algebraMap Ω F d * (algebraMap Ω F (cs n) * ta ^ n)
        + ta ^ N * (algebraMap Ω F d * A N) := by
      rw [← Finset.mul_sum]; linear_combination (algebraMap Ω F d) * hAe N
    have h2 : Val Pz (∑ n ∈ Finset.range N, algebraMap Ω F d * (algebraMap Ω F (cs n) * ta ^ n)
        + ta ^ N * (algebraMap Ω F d * A N)) (∑ n ∈ Finset.range N, d * (cs n * z ^ n) + z ^ N * (v N).1) :=
      ResidueValueDivisor.isValue_add (ResidueValueDivisor.isValue_sum _ _ _ fun n _ => ResidueValueDivisor.isval_mul (ResidueValueDivisor.isVal_algebraMap Pz d)
        (ResidueValueDivisor.isval_mul (ResidueValueDivisor.isVal_algebraMap Pz (cs n)) (val_pow hPzt n))) (ResidueValueDivisor.isval_mul (val_pow hPzt N) (hv N))
    rw [e] at h1
    exact PadicSections.V.valueAtPlace_unique h1 h2
  have hjd : b.j d ≠ 0 := (map_ne_zero b.j).2 hd0
  have hnd : 0 < ‖b.j d‖ := norm_pos_iff.2 hjd
  have hbound : ∀ N, ‖b.j c - ∑ n ∈ Finset.range N, b.j (cs n) * b.j z ^ n‖ ≤ ‖b.j z‖ ^ N / ‖b.j d‖ := by
    intro N
    have h1 := congrArg b.j (hform N)
    simp only [map_mul, map_add, map_sum, map_pow] at h1
    have h2 : b.j d * (b.j c - ∑ n ∈ Finset.range N, b.j (cs n) * b.j z ^ n) = b.j z ^ N * b.j (v N).1 := by
      rw [mul_sub, h1, Finset.mul_sum]; ring
    have h3 := congrArg norm h2
    rw [norm_mul, norm_mul, norm_pow] at h3
    have hv1 : ‖b.j (v N).1‖ ≤ 1 := (b.ok.2.2.1 _).1 (v N).2
    rw [le_div_iff₀ hnd, mul_comm, h3]
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) N) hv1
  have hsum : Summable (fun n => b.j (cs n) * b.j z ^ n) := by
    refine Summable.of_norm_bounded (g := fun n => ‖b.j d‖⁻¹ * ‖b.j z‖ ^ n)
      ((summable_geometric_of_lt_one (norm_nonneg _) hz).mul_left _) (fun n => ?_)
    have h1 : ‖b.j d‖ * ‖b.j (cs n)‖ ≤ 1 := by
      rw [← norm_mul, ← map_mul]; exact (b.ok.2.2.1 _).1 (hcsO n)
    rw [norm_mul, norm_pow]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg _) n)
    exact le_of_mul_le_mul_left (by rw [mul_inv_cancel₀ hnd.ne']; exact h1) hnd
  refine (Summable.hasSum_iff_tendsto_nat hsum).2 ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun N : ℕ => ‖b.j z‖ ^ N / ‖b.j d‖) (fun N => norm_nonneg _) (fun N => ?_) ?_
  · rw [norm_sub_rev]; exact hbound N
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hz).div_const ‖b.j d‖

end LtL_D1_PtB

theorem pointsOverDiscs_of_modelConstants (hM1 : M1) (hM2 : M2) (hCn : ModelConstantsStatement) : PointsOverDiscs := by
  intro l _ Ω κ F _ _ _ _ b M k τ hA hG
  refine ⟨k, fun k' _ r X => ?_⟩
  have hw : ∀ j, M.red (X.w j).1 M.t ∉ (X.w j).2.1 := fun j => (X.pl.2.2.1 (X.w j)).2 ⟨j, rfl⟩
  have hk : ∀ j {z : Ω}, ‖b.j z‖ < 1 → ∃ P : HPlace Ω F,
      (∀ P', P' = P ↔ M.PlaceReducesTo₂ P' (X.w j) ∧ Val P' (X.ta j) z) ∧ IsUnif P (X.ta j - algebraMap Ω F z) :=
    fun j z hz => LtL_D1_PtA.key hM1 hM2 hCn (X.w j) (X.pl.2.2.2 j).1 (hw j) (X.pl.2.2.2 j).2.1
      (X.pl.2.2.2 j).2.2.1 hz
  have h00 : ‖b.j (0 : Ω)‖ < 1 := by simp
  refine ⟨fun j z => if h : ‖b.j z‖ < 1 then (hk j h).choose else (hk 0 h00).choose, ?_⟩
  intro j z hz
  dsimp only
  rw [dif_pos hz]
  obtain ⟨h1, h2⟩ := (hk j hz).choose_spec
  refine ⟨h1, h2, fun a c ha hv => ?_⟩
  have hreg : ∀ P, M.PlaceReducesTo₂ P (X.w j) → a ∈ P.1 := ((X.xp.2 a).2.2 j).2.1.2 ha
  obtain ⟨cs, hcs, hN⟩ := X.se j a hreg
  choose A hA hAe using hN
  obtain ⟨hP0o, hP0t⟩ := ((hk j h00).choose_spec.1 _).1 rfl
  obtain ⟨hPzo, hPzt⟩ := (h1 _).1 rfl
  have hs := LtL_D1_PtB.eval hM1 hM2 (X.pl.2.2.2 j).1 (X.pl.2.2.2 j).2.1 (X.pl.2.2.2 j).2.2.1 hP0o hP0t hPzo hPzt hz
    cs A hA hAe hv
  simp only [← hcs]
  exact hs.tsum_eq.symm

end PadicSections.G.LocalCurveModels
