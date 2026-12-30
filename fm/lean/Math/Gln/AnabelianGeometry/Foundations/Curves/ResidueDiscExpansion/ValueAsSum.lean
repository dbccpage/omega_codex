import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristicStatements
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscExpansion.Statements

noncomputable section

namespace PadicSections
namespace G
namespace K



open PadicSections.B PadicSections.V

theorem eq_zero_of_place_valuation_algebraMap_lt_one {K L : Type} [Field K] [Field L] [Algebra K L] (V : HPlace K L) {x : K}
    (h : V.1.valuation (algebraMap K L x) < 1) : x = 0 := by
  by_contra hx
  have h1 : algebraMap K L x * algebraMap K L x⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  have h2 : V.1.valuation (algebraMap K L x⁻¹) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 _)
  have h3 := congrArg V.1.valuation h1
  rw [map_mul, map_one] at h3
  have h4 : V.1.valuation (algebraMap K L x) * V.1.valuation (algebraMap K L x⁻¹) < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right' h2) h
  rw [h3] at h4
  exact lt_irrefl _ h4

theorem exists_const_valuation_sub_lt_one_of_deg_eq_one {K L : Type} [Field K] [Field L] [Algebra K L] {V : HPlace K L}
    (hV : V.deg = 1) {a : L} (ha : a ∈ V.1) :
    ∃ c : K, V.1.valuation (a - algebraMap K L c) < 1 := by
  let one : V.ring := ⟨1, V.1.one_mem⟩
  have nz : (Submodule.Quotient.mk one : V.ring ⧸ (V.max).comap V.ring.subtype) ≠ 0 := by
    intro h
    rw [Submodule.Quotient.mk_eq_zero] at h
    have h1 : V.1.valuation (1 : L) < 1 := h
    rw [map_one] at h1
    exact lt_irrefl _ h1
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ nz).1 hV (Submodule.Quotient.mk ⟨a, ha⟩)
  refine ⟨c, ?_⟩
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at hc
  have h2 : V.1.valuation (c • (1 : L) - a) < 1 := hc
  rw [Algebra.smul_def, mul_one, Valuation.map_sub_swap] at h2
  exact h2

theorem RDiscC4_smallG {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F]
    [Algebra E F] {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]
    (G : GoodRed E O F Fb) {c : E} (hc : c ∈ O) (hv : O.valuation c < 1) :
    G.A.valuation (algebraMap E F c) < 1 := by
  have h := G.res_const c hc
  have hm : (⟨c, hc⟩ : O) ∈ IsLocalRing.maximalIdeal O :=
    (ValuationSubring.valuation_lt_one_iff O _).2 hv
  rw [(IsLocalRing.residue_eq_zero_iff _).2 hm, map_zero] at h
  exact (G.res_eq_zero _).1 h

theorem value_mem_of_regular_on_residueDisc (hZ : DiscUnitReductionVanishing) {E : Type} [Field E] {O : ValuationSubring E}
    {F : Type} [Field F] [Algebra E F] {Fb : Type} [Field Fb]
    [Algebra (IsLocalRing.ResidueField O) Fb] (hE : ClosedRk1G E O) (G : GoodRed E O F Fb)
    (hND : G.NoDefect) (h : G.DegreeOnePlaceReductionUnique) (W : HPlace (IsLocalRing.ResidueField O) Fb)
    {f : F} (hfA : f ∈ G.A) (hreg : ∀ V' : HPlace E F, G.RedAt V' W → f ∈ V'.1)
    {V : HPlace E F} (hVW : G.RedAt V W) {γ : E}
    (hγ : V.1.valuation (f - algebraMap E F γ) < 1) : γ ∈ O := by
  by_contra hγO
  have hγ0 : γ ≠ 0 := fun h0 => hγO (h0 ▸ O.zero_mem)
  have hiO : γ⁻¹ ∈ O := (O.mem_or_inv_mem γ).resolve_left hγO
  have hiv : O.valuation γ⁻¹ < 1 := by
    have h1 : ¬ O.valuation γ ≤ 1 := fun h1 => hγO ((O.valuation_le_one_iff γ).1 h1)
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ (lt_of_not_ge h1)
  have hcA : algebraMap E F γ⁻¹ ∈ G.A := (G.int_iff _).2 hiO
  have hsA : algebraMap E F γ⁻¹ * f ∈ G.A := G.A.mul_mem _ _ hcA hfA
  have hsv : G.A.valuation (algebraMap E F γ⁻¹ * f) < 1 := by
    rw [map_mul]
    exact (mul_le_of_le_one_right' ((G.A.valuation_le_one_iff _).2 hfA)).trans_lt
      (RDiscC4_smallG G hiO hiv)
  have huA : 1 - algebraMap E F γ⁻¹ * f ∈ G.A := G.A.sub_mem G.A.one_mem hsA
  have huv : G.A.valuation (1 - algebraMap E F γ⁻¹ * f) = 1 := Valuation.map_one_sub_of_lt _ hsv
  have hureg : ∀ V' : HPlace E F, G.RedAt V' W → 1 - algebraMap E F γ⁻¹ * f ∈ V'.1 :=
    fun V' hV' => V'.1.sub_mem V'.1.one_mem (V'.1.mul_mem _ _ (V'.2.1 _) (hreg V' hV'))
  obtain ⟨-, hz, -⟩ := hZ E O F Fb hE G hND h W _ huA huv hureg
  have hVu : V.1.valuation (1 - algebraMap E F γ⁻¹ * f) < 1 := by
    have he : 1 - algebraMap E F γ⁻¹ * f = algebraMap E F γ⁻¹ * (-(f - algebraMap E F γ)) := by
      rw [mul_neg, mul_sub, ← map_mul, inv_mul_cancel₀ hγ0, map_one]
      ring
    rw [he, map_mul, Valuation.map_neg]
    exact (mul_le_of_le_one_left' ((V.1.valuation_le_one_iff _).2 (V.2.1 _))).trans_lt hγ
  have hW := hz ⟨V, hVW, hVu⟩
  have hr : G.red (1 - algebraMap E F γ⁻¹ * f) = 1 := by
    rw [Defs_red_mem G huA]
    have he : (⟨1 - algebraMap E F γ⁻¹ * f, huA⟩ : G.A) = 1 - ⟨_, hsA⟩ := rfl
    rw [he, map_sub, map_one, (G.res_eq_zero _).2 hsv, sub_zero]
  rw [hr, map_one] at hW
  exact lt_irrefl _ hW

theorem valuation_parameter_value_lt_one (hZ : DiscUnitReductionVanishing) {E : Type} [Field E] {O : ValuationSubring E}
    {F : Type} [Field F] [Algebra E F] {Fb : Type} [Field Fb]
    [Algebra (IsLocalRing.ResidueField O) Fb] (hE : ClosedRk1G E O) (G : GoodRed E O F Fb)
    (hND : G.NoDefect) (h : G.DegreeOnePlaceReductionUnique) (W : HPlace (IsLocalRing.ResidueField O) Fb)
    {t : F} (ht : t ∈ G.discRing2 W) (htu : IsUnif W (G.red t))
    {V : HPlace E F} (hVW : G.RedAt V W) {ta : E} (hta : ta ∈ O)
    (hVt : V.1.valuation (t - algebraMap E F ta) < 1) : O.valuation ta < 1 := by
  by_contra hv
  have hv1 : O.valuation ta = 1 := le_antisymm ((O.valuation_le_one_iff _).2 hta) (not_lt.1 hv)
  have hr0 : IsLocalRing.residue O ⟨ta, hta⟩ ≠ 0 := by
    intro h0
    rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff] at h0
    exact hv (by simpa using h0)
  have htA : t ∈ G.A := ht.1
  have hcA : algebraMap E F ta ∈ G.A := (G.int_iff ta).2 hta
  have huA : t - algebraMap E F ta ∈ G.A := G.A.sub_mem htA hcA
  have hreg : ∀ V' : HPlace E F, G.RedAt V' W → t - algebraMap E F ta ∈ V'.1 := fun V' hV' =>
    V'.1.sub_mem (ht.2.2 V' hV') (V'.2.1 ta)
  have hred : G.red (t - algebraMap E F ta) = G.red t -
      algebraMap (IsLocalRing.ResidueField O) Fb (IsLocalRing.residue O ⟨ta, hta⟩) := by
    rw [Defs_red_mem G huA, Defs_red_mem G htA]
    have he : (⟨t - algebraMap E F ta, huA⟩ : G.A) = ⟨t, htA⟩ - ⟨algebraMap E F ta, hcA⟩ := rfl
    rw [he, map_sub, G.res_const ta hta]
  have hsm : W.1.valuation (G.red (t - algebraMap E F ta)) < 1 := by
    have h1 : G.A.valuation (t - algebraMap E F ta) ≤ 1 := (G.A.valuation_le_one_iff _).2 huA
    rcases h1.lt_or_eq with h1 | h1
    · rw [Defs_red_mem G huA, (G.res_eq_zero ⟨_, huA⟩).2 h1, map_zero]
      exact zero_lt_one
    · exact (hZ E O F Fb hE G hND h W _ huA h1 hreg).2.1 ⟨V, hVW, hVt⟩
  have hc : W.1.valuation (algebraMap (IsLocalRing.ResidueField O) Fb
      (IsLocalRing.residue O ⟨ta, hta⟩)) < 1 := by
    have he : algebraMap (IsLocalRing.ResidueField O) Fb (IsLocalRing.residue O ⟨ta, hta⟩) =
        G.red t - G.red (t - algebraMap E F ta) := by
      rw [hred]
      ring
    rw [he]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt htu.1 hsm)
  exact hr0 (eq_zero_of_place_valuation_algebraMap_lt_one W hc)

theorem discExpansionValues_of_unitReductionVanishing (hZ : DiscUnitReductionVanishing) : DiscExpansionValues := by
  intro E _ O F _ _ Fb _ _ G W t io hH hg V hV hVW ta hVt
  obtain ⟨hE, hND, h, -, ht, htu⟩ := hH
  obtain ⟨-, -, hexp⟩ := hg
  have htaO : ta ∈ O := value_mem_of_regular_on_residueDisc hZ hE G hND h W ht.1 ht.2.2 hVW hVt
  refine ⟨htaO, valuation_parameter_value_lt_one hZ hE G hND h W ht htu hVW htaO hVt, ?_⟩
  intro f c hfc n
  obtain ⟨g, hfg⟩ := hexp f n
  have hgV : (g : F) ∈ V.1 := g.2.2.2 V hVW
  have hfV : (f : F) ∈ V.1 := f.2.2.2 V hVW
  have htV : t ∈ V.1 := ht.2.2 V hVW
  obtain ⟨γ, hγ⟩ := exists_const_valuation_sub_lt_one_of_deg_eq_one hV hgV
  have hγO : γ ∈ O := value_mem_of_regular_on_residueDisc hZ hE G hND h W g.2.1 g.2.2.2 hVW hγ
  let ι : E →+* V.1 := (algebraMap E F).codRestrict V.1 (fun x => V.2.1 x)
  have hι : ∀ x : E, ((ι x : V.1) : F) = algebraMap E F x := fun x => rfl
  have hev : ∀ (x : V.1) (y : E), V.1.valuation ((x : F) - algebraMap E F y) < 1 →
      IsLocalRing.residue V.1 x = IsLocalRing.residue V.1 (ι y) := by
    intro x y hxy
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
      ValuationSubring.valuation_lt_one_iff]
    exact hxy
  have key' : (⟨(f : F), hfV⟩ : V.1) = (∑ i ∈ Finset.range n,
      ι ((PowerSeries.coeff i (io f) : O) : E) * ⟨t, htV⟩ ^ i) + ⟨t, htV⟩ ^ n * ⟨(g : F), hgV⟩ := by
    apply Subtype.ext
    push_cast
    simp only [hι]
    exact hfg
  have hr := congrArg (IsLocalRing.residue V.1) key'
  simp only [map_add, map_sum, map_mul, map_pow] at hr
  rw [hev ⟨_, hfV⟩ c hfc, hev ⟨t, htV⟩ ta hVt, hev ⟨_, hgV⟩ γ hγ] at hr
  have hinj : Function.Injective ((IsLocalRing.residue V.1).comp ι) := RingHom.injective _
  have key : c - ∑ i ∈ Finset.range n, ((PowerSeries.coeff i (io f) : O) : E) * ta ^ i =
      ta ^ n * γ := by
    apply hinj
    simp only [RingHom.comp_apply, map_sub, map_sum, map_mul, map_pow]
    rw [hr]
    ring
  rw [key, map_mul, map_pow]
  exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 hγO)

end K
end G
end PadicSections
