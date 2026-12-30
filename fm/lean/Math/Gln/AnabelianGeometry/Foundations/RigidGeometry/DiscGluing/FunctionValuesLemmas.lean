import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.CoefficientField
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisors.ExpansionOnDisc
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisors.RegularOffDiscs
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSeries.SubringEvaluation
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.LocalCurveModels PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels.Q.DeL
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

theorem ev_mul_of_coeff_neg_eq_zero (hL1 : L1) {l : ℕ} [Fact l.Prime] {r : ℕ} {K : Type} [NormedCommRing K] (L : Lr r ℂ_[l] K)
    {x y : K} (j : Fin (r + 1)) (hx : ∀ n < (0 : ℤ), L.co x j n = 0) (hy : ∀ n < (0 : ℤ), L.co y j n = 0)
    {z : ℂ_[l]} (hz : ‖z‖ < 1) : L.ev (x * y) j z = L.ev x j z * L.ev y j z := by
  have cut : ∀ w : K, (∀ n < (0 : ℤ), L.co w j n = 0) → ∃ w' : K, L.co w' j = L.co w j ∧ po (L.co w') = 0 := by
    intro w hw
    have hco : L.co (L.of (fun j' n => if j' = j then L.co w j n else 0)) = fun j' n => if j' = j then L.co w j n else 0 := by
      refine co_of_eq_of_bounded_of_tendsto L ⟨‖w‖, fun j' i => ?_⟩ fun j' => ?_
      · split_ifs
        · exact norm_co_le_norm L w j i
        · simp
      · refine (tendsto_const_nhds (x := (0 : ℂ_[l]))).congr' (Filter.eventually_atBot.2 ⟨-1, fun n hn => ?_⟩)
        split_ifs
        · exact (hw n (by omega)).symm
        · rfl
    refine ⟨L.of (fun j' n => if j' = j then L.co w j n else 0), ?_, ?_⟩
    · rw [hco]; funext n; simp
    · funext p
      simp only [po, hco, Pi.zero_apply]
      split_ifs with h
      · subst h; exact hw _ (by omega)
      · rfl
  obtain ⟨x', hx1, hx2⟩ := cut x hx
  obtain ⟨y', hy1, hy2⟩ := cut y hy
  have h := ((hL1 r ℂ_[l] K L).2.2.1 x' y' j z hx2 hy2 hz).2
  have ev_congr : ∀ a b : K, L.co a j = L.co b j → L.ev a j z = L.ev b j z := by
    intro a b hab; unfold Lr.ev; rw [hab]
  rw [ev_congr _ _ (laurent_coeff_mul_congr L j hx1.symm hy1.symm), h, ev_congr _ _ hx1, ev_congr _ _ hy1]

variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {r : ℕ} {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {b : ConstantFieldWithResidueMap l Ω κ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {C : PolarGapLaurentChart D ℂ_[l] K} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F}

theorem finite_discPoints_divisor_ne_zero (X : ModelInDiscsAtInfinity M τ C) (E : HDiv Ω F) (j : Fin (r + 1)) :
    {z : Ω | ‖b.j z‖ < 1 ∧ E (X.Q j z) ≠ 0}.Finite := by
  have hinj : Set.InjOn (X.Q j) {z : Ω | ‖b.j z‖ < 1 ∧ E (X.Q j z) ≠ 0} :=
    fun z hz z' hz' h => (discPlace_injective X hz.1 hz'.1 h).2
  refine Set.Finite.of_finite_image ?_ hinj
  refine (Finset.finite_toSet E.support).subset ?_
  rintro _ ⟨z, hz, rfl⟩
  exact Finset.mem_coe.2 (Finsupp.mem_support_iff.2 hz.2)

theorem exists_val_mul_ev_eq_ev (hL1 : L1) (X : ModelInDiscsAtInfinity M τ C) (c : F) (E : HDiv Ω F) (hE : IsPrincipalDivisorOf c E) (x2 x3 : K) (h2 : x2 ∈ C.B) (h3 : x3 ∈ C.B)
    (hc : X.ex c * x2 = x3) (j : Fin (r + 1)) {z : Ω} (hz : ‖b.j z‖ < 1) (hE0 : E (X.Q j z) = 0) :
    ∃ v, Val (X.Q j z) c v ∧ b.j v * C.ev x2 j (b.j z) = C.ev x3 j (b.j z) := by
  have : IsAlgClosed Ω := b.ok.1.1
  have hbase := PadicSections.V.CBaseT_base Ω F M.ff.1
  have hdeg : ∀ V : HPlace Ω F, V.deg = 1 := hbase.2.2.2.2.2.1
  set W : Finset Ω := (finite_discPoints_divisor_ne_zero X E j).toFinset with hWdef
  have hWmem : ∀ w, w ∈ W ↔ ‖b.j w‖ < 1 ∧ E (X.Q j w) ≠ 0 := fun w => by rw [hWdef, Set.Finite.mem_toFinset]; rfl
  set n : ℕ := ∑ P ∈ E.support, (-E P).toNat with hndef
  have hn : ∀ P, -(n : ℤ) ≤ E P := by
    intro P
    by_cases hP : P ∈ E.support
    · have h1 : (-E P).toNat ≤ n := Finset.single_le_sum (f := fun P => (-E P).toNat) (fun _ _ => Nat.zero_le _) hP
      have h2 : -E P ≤ ((-E P).toNat : ℤ) := Int.self_le_toNat _
      omega
    · rw [Finsupp.notMem_support_iff.1 hP]; omega
  set p : F := ∏ w ∈ W, (X.ta j - algebraMap Ω F w) ^ n with hpdef
  have fac_le : ∀ z' : Ω, ‖b.j z'‖ < 1 → ∀ w, (X.Q j z').1.valuation (X.ta j - algebraMap Ω F w) ≤ 1 := by
    intro z' hz' w
    rw [valuation_discParameter_sub_const X j hz' w]
    split_ifs
    · rw [zpow_one]; exact (X.pt j z' hz').2.1.1.le
    · rw [zpow_zero]
  have pmem : ∀ z' : Ω, ‖b.j z'‖ < 1 → p ∈ (X.Q j z').1 := by
    intro z' hz'
    exact prod_mem fun w _ => pow_mem (((X.Q j z').1.valuation_le_one_iff _).1 (fac_le z' hz' w)) n
  have cpmem : ∀ z' : Ω, ‖b.j z'‖ < 1 → c * p ∈ (X.Q j z').1 := by
    intro z' hz'
    have hu' := (X.pt j z' hz').2.1
    have hpos := isUnif_valuation_pos _ hu'
    have hne : (X.Q j z').1.valuation (X.ta j - algebraMap Ω F z') ≠ 0 := ne_of_gt hpos
    have hvc := hE.2 (X.Q j z') (X.ta j - algebraMap Ω F z') hu'
    refine ((X.Q j z').1.valuation_le_one_iff _).1 ?_
    by_cases hW : z' ∈ W
    · have hsplit := Finset.mul_prod_erase W (fun w => (X.ta j - algebraMap Ω F w) ^ n) hW
      have hrest : (X.Q j z').1.valuation (∏ w ∈ W.erase z', (X.ta j - algebraMap Ω F w) ^ n) ≤ 1 :=
        ((X.Q j z').1.valuation_le_one_iff _).2
          (prod_mem fun w _ => pow_mem (((X.Q j z').1.valuation_le_one_iff _).1 (fac_le z' hz' w)) n)
      calc (X.Q j z').1.valuation (c * p)
          = (X.Q j z').1.valuation (X.ta j - algebraMap Ω F z') ^ E (X.Q j z') *
              ((X.Q j z').1.valuation (X.ta j - algebraMap Ω F z') ^ n *
                (X.Q j z').1.valuation (∏ w ∈ W.erase z', (X.ta j - algebraMap Ω F w) ^ n)) := by
            rw [map_mul, hpdef, ← hsplit, map_mul, map_pow, hvc]
        _ ≤ (X.Q j z').1.valuation (X.ta j - algebraMap Ω F z') ^ E (X.Q j z') *
              (X.Q j z').1.valuation (X.ta j - algebraMap Ω F z') ^ n :=
            mul_le_mul' le_rfl (mul_le_of_le_one_right' hrest)
        _ = (X.Q j z').1.valuation (X.ta j - algebraMap Ω F z') ^ (E (X.Q j z') + (n : ℤ)) := by
            rw [zpow_add₀ hne, zpow_natCast]
        _ ≤ 1 := (zpow_le_one_iff_right_of_lt_one₀ hpos hu'.1).2 (by linarith [hn (X.Q j z')])
    · have hE' : E (X.Q j z') = 0 := by
        by_contra h; exact hW ((hWmem z').2 ⟨hz', h⟩)
      rw [map_mul, hvc, hE', zpow_zero, one_mul]
      exact ((X.Q j z').1.valuation_le_one_iff _).2 (pmem z' hz')
  have hvp1 : (X.Q j z).1.valuation p = 1 := by
    rw [hpdef, map_prod]
    refine Finset.prod_eq_one fun w hw => ?_
    have hwz : w ≠ z := by
      rintro rfl; exact ((hWmem w).1 hw).2 hE0
    rw [map_pow, valuation_discParameter_sub_const X j hz w, if_neg hwz, zpow_zero, one_pow]
  obtain ⟨u, hu⟩ := exists_value_of_deg_one (X.Q j z) (hdeg _) (pmem z hz)
  obtain ⟨w0, hw0⟩ := exists_value_of_deg_one (X.Q j z) (hdeg _) (cpmem z hz)
  have hu0 : u ≠ 0 := by
    rintro rfl
    have h : (X.Q j z).1.valuation (p - algebraMap Ω F 0) < 1 := hu
    rw [map_zero, sub_zero, hvp1] at h
    exact lt_irrefl _ h
  have pt3 := (X.pt j z hz).2.2.1
  have hpneg := (coeff_neg_eq_zero_iff_regular_on_disc X j p).2 pmem
  have hcpneg := (coeff_neg_eq_zero_iff_regular_on_disc X j (c * p)).2 cpmem
  have hbu : b.j u = C.ev (X.ex p) j (b.j z) := pt3 p u hpneg hu
  have hbw : b.j w0 = C.ev (X.ex (c * p)) j (b.j z) := pt3 (c * p) w0 hcpneg hw0
  have h2neg := (mem_B_iff_coeff_neg_eq_zero C x2).1 h2 j
  have hser : X.ex (c * p) * x2 = X.ex p * x3 := by rw [map_mul, ← hc]; ring
  have hpneg' : ∀ n < (0 : ℤ), C.co (X.ex p) j n = 0 := hpneg
  have key : b.j w0 * C.ev x2 j (b.j z) = b.j u * C.ev x3 j (b.j z) := by
    have e1 := ev_mul_of_coeff_neg_eq_zero hL1 C.toLr j hcpneg h2neg hz
    rw [hbw, hbu, ← e1, hser]
    have h3neg := (mem_B_iff_coeff_neg_eq_zero C x3).1 h3 j
    exact ev_mul_of_coeff_neg_eq_zero hL1 C.toLr j hpneg' h3neg hz
  have hbu0 : b.j u ≠ 0 := (map_ne_zero b.j).2 hu0
  have hp0 : p ≠ 0 := by
    intro h; rw [h, map_zero] at hvp1; exact zero_ne_one hvp1
  refine ⟨w0 / u, ?_, ?_⟩
  · have hmul : algebraMap Ω F (w0 / u) * algebraMap Ω F u = algebraMap Ω F w0 := by
      rw [← map_mul, div_mul_cancel₀ _ hu0]
    have e : c - algebraMap Ω F (w0 / u) =
        ((c * p - algebraMap Ω F w0) - algebraMap Ω F (w0 / u) * (p - algebraMap Ω F u)) * p⁻¹ := by
      rw [eq_comm, mul_inv_eq_iff_eq_mul₀ hp0]
      linear_combination hmul
    have hav : (X.Q j z).1.valuation (algebraMap Ω F (w0 / u)) ≤ 1 :=
      ((X.Q j z).1.valuation_le_one_iff _).2 ((X.Q j z).2.1 _)
    have hw0' : (X.Q j z).1.valuation (c * p - algebraMap Ω F w0) < 1 := hw0
    have hu' : (X.Q j z).1.valuation (p - algebraMap Ω F u) < 1 := hu
    show (X.Q j z).1.valuation (c - algebraMap Ω F (w0 / u)) < 1
    rw [e, map_mul, map_inv₀, hvp1, inv_one, mul_one]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hw0' ?_)
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hav) hu'
  · rw [map_div₀, div_mul_eq_mul_div, div_eq_iff hbu0, key, mul_comm]
