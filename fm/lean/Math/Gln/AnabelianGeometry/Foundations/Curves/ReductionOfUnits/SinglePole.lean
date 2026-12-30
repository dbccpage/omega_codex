import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicStatements
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfUnits.FromSinglePole
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfUnits.SinglePoleStatements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.ReductionOfUnitDivisors.Orders
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.FunctionFields.ReductionDegreeZero

noncomputable section

namespace PadicSections
namespace G
namespace K

open PadicSections.K

open B V

theorem prod_zpowG {ι Γ : Type} [CommGroupWithZero Γ] (s : Finset ι) {a : Γ} (ha : a ≠ 0)
    (e : ι → ℤ) : ∏ i ∈ s, a ^ e i = a ^ (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih => rw [Finset.prod_insert hb, Finset.sum_insert hb, ih, zpow_add₀ ha]

theorem red_coeG {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F]
    [Algebra E F] {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (G : GoodRed E O F Fb) (a : G.A) : G.red (a : F) = G.res a := by
  rw [Defs_red_mem G a.2]

open Classical in
theorem singlePoleUnit_keyG (hPole : SinglePoleReductionBound) (hEx : RUnitS_ExistG)
    {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F] [Algebra E F]
    {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (hC : ClosedRk1G E O) (G : GoodRed E O F Fb) (hN : G.NoDefect) (h : G.DegreeOnePlaceReductionUnique)
    (hunF : ∀ V : HPlace E F, ∃ t : F, IsUnif V t)
    (hunB : ∀ W : HPlace (IsLocalRing.ResidueField O) Fb, ∃ t : Fb, IsUnif W t)
    (hdegF : ∀ V : HPlace E F, V.deg = 1)
    (V₀ : HPlace E F) (f : F) (D : HDiv E F) (hfA : f ∈ G.A)
    (hfr : ∀ V : HPlace E F, V ≠ V₀ → f ∈ V.1) (hfD : IsDivOf E F f D)
    (Db : HDiv (IsLocalRing.ResidueField O) Fb)
    (hDb : IsDivOf (IsLocalRing.ResidueField O) Fb (G.red f) Db)
    (W : HPlace (IsLocalRing.ResidueField O) Fb) : G.redDiv2 h D W ≤ Db W := by
  set S : Finset (HPlace E F) :=
    D.support.filter (fun V => G.redPt2 h V (hdegF V) = W ∧ 0 < D V) with hS
  set kk : ℕ := 2 * G.genus.toNat + 1 with hkk
  set mV : HPlace E F → ℕ := fun V => kk * max 1 (D V).toNat with hmV
  have hm : ∀ V, 2 * G.genus ≤ (mV V : ℤ) := by
    intro V
    have h1 : (1 : ℕ) ≤ max 1 (D V).toNat := le_max_left _ _
    have h2 : kk ≤ mV V := by
      simp only [hmV]
      exact Nat.le_mul_of_pos_right kk h1
    have h3 : 2 * G.genus ≤ (kk : ℤ) := by
      simp only [hkk]
      push_cast
      have := Int.self_le_toNat G.genus
      omega
    exact h3.trans (by exact_mod_cast h2)
  have hex := fun V => hEx E O F Fb hC G hN h V (hdegF V) (mV V) (hm V)
  choose χ hχA hχr hχL hχv using hex
  set n₀ : ℕ := (-D V₀).toNat with hn₀
  have hψA : f ^ kk * ∏ V ∈ S, χ V ∈ G.A :=
    mul_mem (pow_mem hfA _) (prod_mem fun V _ => hχA V)
  have hψL : InL (-((kk : ℤ) • D) + ∑ V ∈ S, Finsupp.single V (mV V : ℤ))
      (f ^ kk * ∏ V ∈ S, χ V) :=
    inL_add_mul₂ (inL_neg_smul_pow_of_isDivOf hfD kk) (inL_sum_prod S _ χ fun V _ => hχL V)
  have hB : -((kk : ℤ) • D) + ∑ V ∈ S, Finsupp.single V (mV V : ℤ) ≤
      Finsupp.single V₀ ((kk * n₀ : ℕ) : ℤ) := by
    intro V'
    rw [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul,
      Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply, Finset.sum_ite_eq']
    by_cases hV' : V' ∈ S
    · rw [if_pos hV']
      have hpos : 0 < D V' := (Finset.mem_filter.1 hV').2.2
      have e1 : ((mV V' : ℕ) : ℤ) = kk * D V' := by
        simp only [hmV]
        rw [max_eq_right (by omega : (1 : ℕ) ≤ (D V').toNat)]
        push_cast
        rw [Int.toNat_of_nonneg hpos.le]
      rw [e1]
      split_ifs <;> (simp; try positivity)
    · rw [if_neg hV']
      by_cases h0 : V₀ = V'
      · rw [if_pos h0]
        subst h0
        push_cast
        have := Int.self_le_toNat (-D V₀)
        nlinarith
      · rw [if_neg h0]
        obtain ⟨t, ht⟩ := hunF V'
        have := divisor_apply_nonneg_of_mem_place hfD (hfr V' (Ne.symm h0)) ht
        nlinarith
  have hψL0 := inL_of_inL_of_le hψL hB
  have hψr : ∀ V' : HPlace E F, V' ≠ V₀ → f ^ kk * ∏ V ∈ S, χ V ∈ V'.1 := by
    intro V' hV'
    obtain ⟨t, ht⟩ := hunF V'
    exact mem_place_of_inL_of_apply_eq_zero hψL0 (by rw [Finsupp.single_apply, if_neg (Ne.symm hV')]) ht
  have hP := hPole E O F Fb hC G hN h V₀ (hdegF V₀) _ (kk * n₀) hψA hψr hψL0
  obtain ⟨t, ht⟩ := hunB W
  have hval := hP W t ht
  have hψeq : f ^ kk * ∏ V ∈ S, χ V =
      (((⟨f, hfA⟩ : G.A) ^ kk * ∏ V ∈ S, (⟨χ V, hχA V⟩ : G.A) : G.A) : F) := by
    simp
  have hredψ : G.red (f ^ kk * ∏ V ∈ S, χ V) = G.red f ^ kk * ∏ V ∈ S, G.red (χ V) := by
    rw [hψeq, red_coeG, map_mul, map_pow, map_prod, Defs_red_mem G hfA]
    congr 1
    refine Finset.prod_congr rfl fun V _ => ?_
    rw [Defs_red_mem G (hχA V)]
  have ht0 := Voc_unif_ne_zero W ht
  have hprodv : ∏ V ∈ S, W.1.valuation (G.red (χ V)) =
      ∏ V ∈ S, W.1.valuation t ^ (-(mV V : ℤ)) := by
    refine Finset.prod_congr rfl fun V hV => ?_
    have hrV : G.redPt2 h V (hdegF V) = W := (Finset.mem_filter.1 hV).2.1
    have ht' : IsUnif (G.redPt2 h V (hdegF V)) t := by rw [hrV]; exact ht
    have := hχv V t ht'
    rw [hrV] at this
    exact this
  rw [hredψ, map_mul, map_pow, map_prod, hprodv, prod_zpowG S ht0, hDb W t ht,
    ← zpow_natCast, ← zpow_mul, ← zpow_add₀ ht0, valuation_unif_zpow_le_iff₃ W ht] at hval
  have hSm : ∑ V ∈ S, (-(mV V : ℤ)) = -(kk * ∑ V ∈ S, D V) := by
    rw [Finset.sum_neg_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun V hV => ?_
    have hpos : 0 < D V := (Finset.mem_filter.1 hV).2.2
    simp only [hmV]
    rw [max_eq_right (by omega : (1 : ℕ) ≤ (D V).toNat)]
    push_cast
    rw [Int.toNat_of_nonneg hpos.le]
  rw [hSm] at hval
  rw [redDiv_apply_eq_sum_support₃ G h hdegF D W]
  have hsplit : ∑ V ∈ D.support, (if G.redPt2 h V (hdegF V) = W then D V else 0) =
      ∑ V ∈ S, D V + ∑ V ∈ D.support,
        (if G.redPt2 h V (hdegF V) = W ∧ ¬ 0 < D V then D V else 0) := by
    rw [hS, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun V _ => ?_
    by_cases h1 : G.redPt2 h V (hdegF V) = W <;> by_cases h2 : 0 < D V <;> simp [h1, h2]
  have hT : ∑ V ∈ D.support, (if G.redPt2 h V (hdegF V) = W ∧ ¬ 0 < D V then D V else 0) =
      if G.redPt2 h V₀ (hdegF V₀) = W ∧ ¬ 0 < D V₀ then D V₀ else 0 := by
    rw [Finset.sum_eq_single V₀]
    · intro V _ hV
      obtain ⟨t', ht'⟩ := hunF V
      have := divisor_apply_nonneg_of_mem_place hfD (hfr V hV) ht'
      split_ifs with hc
      · omega
      · rfl
    · intro hV₀
      have : D V₀ = 0 := by simpa using hV₀
      simp [this]
  rw [hsplit, hT]
  have hsing : (Finsupp.single (G.redPt2 h V₀ (hdegF V₀)) ((kk * n₀ : ℕ) : ℤ)) W =
      if G.redPt2 h V₀ (hdegF V₀) = W then (kk : ℤ) * n₀ else 0 := by
    rw [Finsupp.single_apply]
    push_cast
    rfl
  rw [hsing] at hval
  have hkpos : (0 : ℤ) < kk := by positivity
  have hmain : ∑ V ∈ S, D V - Db W ≤
      if G.redPt2 h V₀ (hdegF V₀) = W then (n₀ : ℤ) else 0 := by
    have : (kk : ℤ) * (∑ V ∈ S, D V - Db W) ≤
        (kk : ℤ) * (if G.redPt2 h V₀ (hdegF V₀) = W then (n₀ : ℤ) else 0) := by
      split_ifs at hval ⊢ <;> nlinarith
    exact le_of_mul_le_mul_left this hkpos
  by_cases hc : G.redPt2 h V₀ (hdegF V₀) = W <;> by_cases hd : 0 < D V₀ <;>
    simp only [hc, hd, not_true_eq_false, not_false_eq_true, and_true, and_false,
      if_true, if_false] at hmain ⊢ <;> omega

theorem singlePoleUnitReduction_of_bound_of_exists (hR : RiemannRochAlgClosed.{0}) (hPole : SinglePoleReductionBound) (hEx : RUnitS_ExistG) :
    RUnitCut_SingleG := by
  intro E _ O F _ _ Fb _ _ hC G hN h V₀ f D hfA hf1 hfr hfD
  have : IsAlgClosed E := hC.1
  have : IsAlgClosed (IsLocalRing.ResidueField O) := hC.2.2.2.1
  obtain ⟨-, hunF, -, -, -, hdegF, -⟩ := CBaseT_base E F G.fun_F
  obtain ⟨-, hunB, hdivB, -, -, hdegB, -⟩ := CBaseT_base _ Fb G.isFunField_reduction
  have hDP := principal_degree_zero_of_riemannRoch CBaseT_base hR
  have hf0 : f ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hf1
    exact zero_ne_one hf1
  have hfb0 : G.red f ≠ 0 := by
    rw [Defs_red_mem G hfA]
    intro h0
    have hlt := (G.res_eq_zero ⟨f, hfA⟩).1 h0
    rw [hf1] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨Db, hDb⟩ := hdivB _ hfb0
  have hkey := singlePoleUnit_keyG hPole hEx hC G hN h hunF hunB hdegF V₀ f D hfA hfr hfD Db hDb
  have hD0 : D ∈ DegreeZeroDivisors E F := AddMonoidHom.mem_ker.2 (hDP E F G.fun_F D ⟨f, hf0, hfD⟩)
  have hR0 := AddMonoidHom.mem_ker.1 (reduction_degreeZero_holds E O F Fb G h hdegF D hD0)
  have hDb0 : HDiv.deg Db = 0 := hDP _ Fb G.isFunField_reduction Db ⟨_, hfb0, hDb⟩
  have hX : Db - G.redDiv2 h D = 0 := by
    refine divisor_eq_zero_of_nonneg_of_deg_eq_zero₆ hdegB (fun W => ?_) ?_
    · rw [Finsupp.sub_apply]
      exact sub_nonneg.2 (hkey W)
    · have e := (degHom (IsLocalRing.ResidueField O) Fb).map_sub Db (G.redDiv2 h D)
      have e1 : degHom (IsLocalRing.ResidueField O) Fb Db = 0 := hDb0
      rw [e1, hR0, sub_zero] at e
      exact e
  rw [← sub_eq_zero.1 hX]
  exact hDb

end K
end G
end PadicSections
