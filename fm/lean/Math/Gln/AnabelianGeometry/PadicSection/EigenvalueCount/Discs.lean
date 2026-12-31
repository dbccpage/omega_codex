import Gln.AnabelianGeometry.PadicSection.EigenvalueCount.DiscChart
import Gln.AnabelianGeometry.PadicSection.EigenvalueCount.Statements
import Gln.AnabelianGeometry.PadicSection.EigenvalueCount.Weierstrass

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Count
open SectionsAndComplements.FunctionField₂ Curve
open scoped Pointwise IntermediateField

variable {p : ℕ} [Fact p.Prime] {X : Curve p}

namespace Disc
variable {Z : X.Cover} {σ : X.Galois} {v v₀ w : ValuationSubring X.Ω} {t x f u : X.Ω}

def fixedPowers (σ : X.Galois) : Submonoid X.Ω where
  carrier := {f | ∃ y, σ y = y ∧ y ^ p = f}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro _ _ ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩
    exact ⟨y * z, by simp [hy, hz, mul_pow]⟩

theorem zpow_mem_fixedPowers (h : f ∈ fixedPowers σ) (m : ℤ) : f ^ m ∈ fixedPowers σ := by
  obtain ⟨y, hy, rfl⟩ := h
  exact ⟨y ^ m, by simp [hy], by simpa using zpow_comm y m p⟩

theorem apply_eq_of_pow_mem_fixedPowers (hσ : σ ∈ X.geometric.fixingSubgroup) (h0 : f ^ p ≠ 0)
    (h : f ^ p ∈ fixedPowers σ) : σ f = f := by
  obtain ⟨y, hy, e⟩ := h
  have := mem_fixingSubgroup_geometric.1 hσ (f / y)
    (isAlgebraic_of_pow_eq_one (NeZero.ne p) (by rw [div_pow, e, div_self h0]))
  rwa [map_div₀, hy, div_left_inj' (ne_zero_pow (NeZero.ne p) (e ▸ h0))] at this

theorem eq_one_of_valuation_lt (hu : u ^ p = 1) (h : v.valuation (u - 1) < v.valuation p) :
    u = 1 := by
  by_contra h1
  have hv : u ∈ v := v.mem_of_valuation_le_one _ <|
    (pow_le_one_iff (NeZero.ne p)).1 (by rw [← map_pow, hu, map_one])
  refine h.not_ge ?_
  calc v.valuation p = v.valuation (∑ i ∈ Finset.range p, (u ^ i - 1)) := by
        simp [geom_sum_eq h1, hu]
    _ ≤ _ := v.valuation.map_sum_le fun i _ => (v.valuation_le_iff _ _).2
        ⟨⟨∑ j ∈ Finset.range i, u ^ j, sum_mem fun j _ => pow_mem hv j⟩, geom_sum_mul u i⟩

theorem mem_fixedPowers_of_valuation_lt (hσ : σ • v = v) (hu : σ u = u)
    (h : v.valuation (u - 1) < v.valuation p ^ p) : u ∈ fixedPowers σ := by
  obtain ⟨y, hy, h1⟩ : ∃ y, y ^ p = u ∧ v.valuation (y - 1) < v.valuation p := by
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot X.Ω p
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq u (NeZero.pos p)
    have e : 1 - u = ∏ i ∈ Finset.range p, (1 - ζ ^ i * y) := by
      simpa [Polynomial.eval_prod] using
        congrArg (Polynomial.eval 1) (X_pow_sub_C_eq_prod hζ (NeZero.pos p) hy)
    simp only [v.valuation.map_sub_swap _ 1] at h ⊢
    contrapose! h
    rw [e, map_prod]
    simpa using (Finset.range p).pow_card_le_prod _ _ fun i _ =>
      h (ζ ^ i * y) (by rw [mul_pow, pow_right_comm, hζ.pow_eq_one, one_pow, one_mul, hy])
  have hv : v.valuation y = 1 := by
    simpa using v.valuation.map_one_add_of_lt
      (h1.trans_le ((v.valuation_le_one_iff _).2 (natCast_mem v p)))
  have h0 : y ≠ 0 := by rintro rfl; simp at hv
  refine ⟨y, eq_of_div_eq_one (eq_one_of_valuation_lt (v := v) ?_ ?_), hy⟩
  · rw [div_pow, ← map_pow, hy, hu, div_self (hy ▸ pow_ne_zero p h0)]
  · simpa [div_sub_one h0, hv] using
      v.valuation.map_sub_lt ((valuation_apply_of_smul_eq hσ _).trans_lt h1) h1

theorem mem_fixedPowers_of_const_mul (hσ : σ • v = v) (hg : σ ∈ X.geometric.fixingSubgroup)
    (hu : σ u = u) (β : X.constants) (h : v.valuation (β * u - 1) < v.valuation p ^ p) :
    u ∈ fixedPowers σ := by
  have hc (c : X.constants) : σ c = c := mem_fixingSubgroup_geometric.1 hg _ (isAlgebraic_constant c)
  have h0 : (β : X.Ω) ≠ 0 := fun e => h.not_ge <| by
    simpa [e] using (v.valuation_le_one_iff _).2 (pow_mem (natCast_mem v p) p)
  have := IsAlgClosure.isAlgClosed X.k (K := X.constants)
  obtain ⟨c, e⟩ := IsAlgClosed.exists_pow_nat_eq β⁻¹ (NeZero.pos p)
  rw [← inv_mul_cancel_left₀ h0 u]
  exact mul_mem ⟨c, hc c, congrArg Subtype.val e⟩
    (mem_fixedPowers_of_valuation_lt hσ (by rw [map_mul, hc, hu]) h)

theorem sub_constant_mem (hf : f ∈ Z) (a : X.constants) : f - a ∈ Z ⊔ X.geometric :=
  sub_mem (le_sup_left (a := Z) hf)
    (le_sup_right (a := Z) (mem_geometric_of_isAlgebraic (isAlgebraic_constant a)))

theorem isDiscPoint_smul (hv₀ : X.IsPadic v₀) {a : integers v₀} (hw : IsDiscPoint _ t x a w)
    (ht : σ t = t) (hx : σ x = x) (ha : σ a = a) : IsDiscPoint _ t x a (σ • w) := by
  obtain ⟨hc, hw, b, hb⟩ := hw
  refine ⟨fun c => ?_, ?_, ⟨X.restrictConstants σ b, ?_⟩, ?_⟩
  · exact ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem.2
      (hc ⟨σ⁻¹ c, mem_algebraicClosure_iff.2 (by simpa using isAlgebraic_constant c)⟩)
  · simpa only [map_sub, IntermediateField.algebraMap_apply, ht, ha] using
      apply_mem_nonunits_smul (σ := σ).2 hw
  · rw [ValuationSubring.mem_comap, IntermediateField.algebraMap_apply, coe_restrictConstants,
      ← v₀.valuation_le_one_iff, hv₀.valuation_apply σ (isAlgebraic_constant _)]
    exact (v₀.valuation_le_one_iff _).2 b.2
  · simpa only [map_sub, IntermediateField.algebraMap_apply, hx, coe_restrictConstants] using
      apply_mem_nonunits_smul (σ := σ).2 hb

namespace AreCoordinates
variable (h : AreCoordinates Z t x) {a : integers v₀}
include h

theorem sub_ne_zero (c : X.constants) : t - c ≠ 0 :=
  _root_.sub_ne_zero.2 fun e => h.transcendental (e ▸ isAlgebraic_constant c)

theorem sub_mem (c : X.constants) : t - c ∈ Z ⊔ X.geometric :=
  sub_constant_mem (bot_le (a := Z) h.left_mem) c

theorem isPlace (hw : IsDiscPoint _ t x a w) : IsPlace X.k w := by
  refine ⟨?_, fun c => hw.const (algebraMap _ _ c)⟩
  rintro rfl
  simpa [ValuationSubring.mem_nonunits_iff_or, h.sub_ne_zero] using hw.coord

theorem valuation_eq (hw : IsDiscPoint _ t x a w) (n : integers v₀ →₀ ℤ)
    (hu : IsDiscUnit (integers v₀) t x u) :
    w.valuation ((n.prod fun b m => (t - b) ^ m) * u) = w.valuation ((t - a) ^ n a) := by
  rw [map_mul, hu.valuation_eq_one a w hw, mul_one, map_finsuppProd]
  refine Finsupp.prod_eq_single a (fun b _ hb => ?_) (by simp)
  have e : w.valuation (a - b : X.Ω) = 1 := valuation_eq_one_of_isAlgebraic (h.isPlace hw)
    (isAlgebraic_constant (a.1 - b.1)) (by simpa [sub_eq_zero] using hb.symm)
  rw [map_zpow₀, ← sub_add_sub_cancel t a b,
    w.valuation.map_add_eq_of_lt_right (e.symm ▸ hw.coord), e, one_zpow]

variable (hP : HasPreparation (integers v₀) t x)
include hP

theorem hasOrder (hw : IsDiscPoint _ t x a w) (n : integers v₀ →₀ ℤ)
    (hu : IsDiscUnit (integers v₀) t x u) :
    X.HasOrder w ((n.prod fun b m => (t - b) ^ m) * u) (n a) := by
  have hp := h.isPlace hw
  obtain ⟨m, hm⟩ := exists_hasOrder hp (sup_le bot_le X.geometric_le_universalCover
    (sub_constant_mem h.left_mem a)) (h.sub_ne_zero a)
  obtain ⟨π, hπF, hπ⟩ := exists_uniformizer hp
  obtain ⟨n', u', hu', rfl⟩ := hP.factorization π
    (h.generate π (bot_le (a := Z ⊔ X.geometric) hπF)) (hπ.ne_zero hp)
  obtain rfl : m = 1 := Int.eq_one_of_mul_eq_one_left ((hm.mem_nonunits_iff hp).1 hw.coord).le <|
    (hm.zpow (n' a)).unique ((hasOrder_iff hπ).2 ((h.valuation_eq hw n' hu').symm.trans
      (zpow_one _).symm)) hp
  rw [hasOrder_iff hm, h.valuation_eq hw n hu, map_zpow₀]

theorem isRational (hv₀ : X.IsPadic v₀) (hw : IsDiscPoint _ t x a w)
    (ha : ∀ σ : X.Galois, σ a = a) : X.IsRational Z w := by
  refine isRational_iff_isGaloisFixed.2 ⟨h.isPlace hw, fun σ hσ f hf => ?_⟩
  have hw' := isDiscPoint_smul hv₀ hw (hσ ⟨t, bot_le (a := Z) h.left_mem⟩) (hσ ⟨x, h.right_mem⟩) (ha σ)
  obtain rfl | h0 := eq_or_ne f 0
  · simp
  obtain ⟨n, u, hu, rfl⟩ := hP.factorization f (h.generate f hf) h0
  exact ((h.hasOrder hP hw' n hu).mem_iff (h.isPlace hw')).trans
    ((h.hasOrder hP hw n hu).mem_iff (h.isPlace hw)).symm

theorem apply_eq (hv : integers v = integers v₀) (hx : x ∈ v)
    (ht : v.valuation (t - a) < v.valuation p ^ p) {η : ValuationSubring X.Ω}
    (hη : ∀ b : integers v₀, t - b ∈ η.nonunits → IsUnit (a - b)) (hf : f ^ p ∈ Z ⊔ X.geometric)
    (hD : X.HasDivisorMod p (f ^ p) (X.fibre X.geometric η))
    (hσ : σ ∈ (Z ⊔ X.geometric).fixingSubgroup) (hσv : σ • v = v) : σ f = f := by
  have hg := (mem_fixingSubgroup_sup.1 hσ).2
  have hO (b : integers v₀) : (b : X.Ω) ∈ v := hv.ge b.2
  obtain ⟨n, u, hu, e⟩ := hP.factorization _ (h.generate _ hf) hD.ne_zero
  refine apply_eq_of_pow_mem_fixedPowers hg hD.ne_zero ?_
  rw [e]
  refine mul_mem (prod_mem fun b _ => ?_) ?_
  · have hb : σ (t - b) = t - b := hσ ⟨_, h.sub_mem b⟩
    obtain ⟨w, hw⟩ := hP.exists_point b
    by_cases hwη : w ∈ X.fibre X.geometric η
    · obtain ⟨β, hβ⟩ := (hη b ((mem_nonunits_of_mem_fibre hwη
        (by simpa using sub_constant_mem h.left_mem b)).1 hw.coord)).exists_left_inv
      have hβ : (β * (a - b) : X.Ω) = 1 := congrArg (·.1.1) hβ
      exact zpow_mem_fixedPowers (mem_fixedPowers_of_const_mul hσv hg hb β
        (((v.valuation_le_iff _ _).2 ⟨⟨β, hO β⟩, by linear_combination -hβ⟩).trans_lt ht)) _
    · obtain ⟨m, hm, -, hd⟩ := hD w (h.isPlace hw)
      obtain ⟨d, rfl⟩ := hd hwη
      rw [(h.hasOrder hP hw n hu).unique (e ▸ hm) (h.isPlace hw)]
      exact ⟨(t - b) ^ d, by rw [map_zpow₀, hb], by simp [zpow_mul']⟩
  · obtain ⟨β, hβ⟩ := hu.schwarz a
    have htv : t - a ∈ v := v.mem_of_valuation_le_one _ <| ht.le.trans <|
      pow_le_one' ((v.valuation_le_one_iff _).2 (natCast_mem v p)) p
    refine mem_fixedPowers_of_const_mul hσv hg (hσ ⟨u, ?_⟩) β
      ((hβ v hv (by simpa using add_mem htv (hO a)) hx).trans_lt ht)
    rw [← mul_div_cancel_left₀ u (left_ne_zero_of_mul (e ▸ hD.ne_zero)), ← e]
    exact div_mem hf (prod_mem fun b _ => zpow_mem (h.sub_mem b) _)

end AreCoordinates

theorem exists_isUnit_sub (hw : IsPlace X.k w) (t : X.Ω) (O : ValuationSubring X.constants) :
    ∃ i : Fin 2, ∀ b : O, t - b ∈ w.nonunits → IsUnit ((i.1 : O) - b) := by
  by_contra! h
  obtain ⟨⟨b, hb, h0⟩, c, hc, h1⟩ := Fin.forall_fin_two.1 h
  obtain rfl : b = c := Subtype.ext <| Subtype.ext <|
    value_unique hw (isAlgebraic_constant _) (isAlgebraic_constant _) hb hc
  exact (IsLocalRing.isUnit_or_isUnit_one_sub_self b).elim (by simpa using h0) (by simpa using h1)

end Disc

open Disc in
theorem hasTwoDiscs (X : Curve p) : HasTwoDiscs X := by
  classical
  intro Z z₀ hZ hc hz₀
  obtain ⟨v₀, hv₀⟩ := X.exists_isPadic
  obtain ⟨t, x, h, comp_eq_chart⟩ := exists_isDiscChart hZ hc hz₀ hv₀
  have := IsAlgClosure.isAlgClosed X.k (K := X.constants)
  have hP := comp_eq_chart.hasPreparation
  choose z hz using fun i : Fin 2 => hP.exists_point i.1
  choose b hb using fun i => (hz i).integral
  refine ⟨z, fun i => {(t - i.1) / p ^ (p + 1), x - b i},
    fun i => ⟨h.isRational hP hv₀ (hz i) (by simp), ?_⟩, fun η y hη hy hD => ?_⟩
  · simp only [VanishAt, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    refine ⟨⟨div_mem (h.sub_mem i.1) (pow_mem (natCast_mem _ p) _), ?_⟩,
      sub_constant_mem h.right_mem _, hb i⟩
    rw [div_eq_mul_inv]
    exact mul_mem_nonunits (hz i).coord ((hz i).const (p ^ (p + 1))⁻¹)
  obtain ⟨i, hi⟩ := exists_isUnit_sub hη t (integers v₀)
  refine ⟨i, fun v hv hT σ => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hT
  have e : integers v = integers v₀ := SetLike.ext fun a => hv.mem_iff hv₀ (isAlgebraic_constant a)
  refine h.apply_eq hP e (by simpa using v.add_mem _ (b i) hT.2 (e.ge (b i).2)) ?_ hi hy hD
  calc _ ≤ v.valuation (p ^ (p + 1)) :=
        (v.valuation_le_iff _ _).2 ⟨⟨_, hT.1⟩, div_mul_cancel₀ _ (NeZero.ne _)⟩
    _ < _ := (map_pow ..).trans_lt <| pow_lt_pow_right_of_lt_one₀
        (v.valuation.pos_iff.2 (NeZero.ne _)) (hv.natCast_mem_nonunits.2 dvd_rfl) p.lt_succ_self

end MainClauses.AnabelianReciprocity.PadicSection.Count
