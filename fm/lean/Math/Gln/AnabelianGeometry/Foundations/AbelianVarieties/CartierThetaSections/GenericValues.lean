import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CartierThetaSections.TelescopedPower
import Gln.AnabelianGeometry.Foundations.Curves.GaloisOrbits.GenericPointInfiniteOrbit

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem value_genericPoint_mem_sup_pointField (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) {L : IntermediateField K Ω} (hL : IsAlgClosedFiniteTrdeg L) {P : C.CurvePlace₂} (hP : C.IsGenericPointOver L P)
    {f : C.F} (hf : f ∈ C.FunctionSubfieldOver L) : C.vl P f ∈ L ⊔ C.ptF (k0 K k Ω) P := by
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  have hk0L : k0 K k Ω ≤ L := baseFixedField_le_of_closed hU L hL
  have hmem : ∀ g ∈ C.FunctionSubfieldOver L, g ∈ P.1 := ((genericValuesStatement_holds p K k Ω hp hU C hC L).2 P).1.1 hP
  have hP0 : C.IsGenericPointOver (k0 K k Ω) P := PadicSections.G.GenericPointInfiniteOrbit.isGenericPoint_of_le hp hU C hC hk0L P hP
  have hmem0 : ∀ g ∈ C.FunctionSubfieldOver (k0 K k Ω), g ∈ P.1 := ((genericValuesStatement_holds p K k Ω hp hU C hC _).2 P).1.1 hP0
  have hu := isUnif_chosenUniformizer C hC.1 P
  have hcf := laurentExpansion_Cf_holds p K k Ω hp hU C hC P (un C P) hu
  have cf0 : ∀ j, C.cf P (un C P) j 0 = 0 := by
    intro j
    have := (hcf.2.2.1 0 (j - 1)).1 (by rw [map_zero]; exact zero_le)
    exact this j (by omega)
  have vadd : ∀ g g', g ∈ P.1 → g' ∈ P.1 → C.vl P (g + g') = C.vl P g + C.vl P g' := by
    intro g g' hg hg'
    rw [hcf.2.2.2 _ (P.1.add_mem _ _ hg hg'), hcf.2.2.2 _ hg, hcf.2.2.2 _ hg']
    have := hcf.2.1 0 1 g g'
    rwa [one_smul, one_mul] at this
  have vneg : ∀ g, g ∈ P.1 → C.vl P (-g) = -C.vl P g := by
    intro g hg
    rw [hcf.2.2.2 _ (P.1.neg_mem _ hg), hcf.2.2.2 _ hg]
    have := hcf.2.1 0 (-1) g 0
    rwa [add_zero, neg_one_smul, cf0, add_zero, neg_one_mul] at this
  set M : IntermediateField K Ω := L ⊔ C.ptF (k0 K k Ω) P
  have hLM : L ≤ M := le_sup_left
  refine Subfield.closure_induction (p := fun g _ => C.vl P g ∈ M) ?_ ?_ ?_ ?_ ?_ ?_ hf
  · rintro g (hg | ⟨c, hc, rfl⟩)
    · have hg0 : g ∈ C.FunctionSubfieldOver (k0 K k Ω) := Subfield.subset_closure (Or.inl hg)
      exact (le_sup_right : C.ptF (k0 K k Ω) P ≤ M) (placeValue_mem_ptF C _ P g hg0 (hmem0 g hg0))
    · rw [curve_value_const]; exact hLM hc
  · rw [← map_one (algebraMap Ω C.F), curve_value_const]; exact M.one_mem
  · intro g g' hg hg' ig ig'
    rw [vadd g g' (hmem g hg) (hmem g' hg')]; exact M.add_mem ig ig'
  · intro g hg ig
    rw [vneg g (hmem g hg)]; exact M.neg_mem ig
  · intro g hg ig
    by_cases h0 : g = 0
    · rw [h0, inv_zero]; have := cf0 0; rw [hcf.2.2.2 _ P.1.zero_mem, this]; exact M.zero_mem
    have hgi : g⁻¹ ∈ C.FunctionSubfieldOver L := (C.FunctionSubfieldOver L).inv_mem hg
    have e1 := value_mul_of_regular p K k Ω hp hU C hC P (hmem g hg) (hmem _ hgi)
    rw [mul_inv_cancel₀ h0, ← map_one (algebraMap Ω C.F), curve_value_const] at e1
    have hv0 : C.vl P g ≠ 0 := fun h => by rw [h, zero_mul] at e1; exact zero_ne_one e1.symm
    have : C.vl P g⁻¹ = (C.vl P g)⁻¹ := by
      exact (eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact e1.symm))
    rw [this]; exact M.inv_mem ig
  · intro g g' hg hg' ig ig'
    rw [value_mul_of_regular p K k Ω hp hU C hC P (hmem g hg) (hmem g' hg')]; exact M.mul_mem ig ig'

theorem divisor_apply_eq_zero_of_theta_ne_zero (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) (T : ThetaVarietyData K Ω) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) {L : IntermediateField K Ω}
    {P : C.CurvePlace₂} (hP : C.IsGenericPointOver L P) {a : T.M} {D : C.Dv} {e : T.M → C.F} {c : C.CurvePlace₂ → T.M → Ωˣ}
    (he : Kvc C T π a D e c) {y b : T.M} (hy : π P = ZarhinThetaJacobians.cl T y) (hb : T.ϑ (y + b) ≠ 0)
    (hab : T.ϑ (y + a + b) ≠ 0) (heb : e b ∈ C.FunctionSubfieldOver L) : D P = 0 := by
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  have hmem : ∀ g ∈ C.FunctionSubfieldOver L, g ∈ P.1 := ((genericValuesStatement_holds p K k Ω hp hU C hC L).2 P).1.1 hP
  have hu := isUnif_chosenUniformizer C hC.1 P
  have hcf := laurentExpansion_Cf_holds p K k Ω hp hU C hC P (un C P) hu
  have cf0 : ∀ j, C.cf P (un C P) j 0 = 0 := by
    intro j
    have := (hcf.2.2.1 0 (j - 1)).1 (by rw [map_zero]; exact zero_le)
    exact this j (by omega)
  obtain ⟨h1, h2⟩ := he P y b (un C P) hy rfl hb
  have hc0 : C.cf P (un C P) (D P) (e b) ≠ 0 := by
    rw [h2]; exact mul_ne_zero (Units.ne_zero _) (div_ne_zero hab hb)
  have hne : e b ≠ 0 := by
    intro h; rw [h] at hc0; exact hc0 (cf0 _)
  have m1 : e b ∈ P.1 := hmem _ heb
  have m2 : (e b)⁻¹ ∈ P.1 := hmem _ ((C.FunctionSubfieldOver L).inv_mem heb)
  have hpos : 0 < P.1.valuation (e b) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hne)
  have hv1 : P.1.valuation (e b) = 1 := by
    have a1 := (P.1.valuation_le_one_iff _).2 m1
    have a2 := (P.1.valuation_le_one_iff _).2 m2
    rw [map_inv₀] at a2
    exact le_antisymm a1 ((inv_le_one₀ hpos).1 a2)
  have h0 : 0 < P.1.valuation (un C P) := zero_lt_iff.2 (B.Voc_unif_ne_zero P hu)
  rcases lt_trichotomy (D P) 0 with hlt | heq | hgt
  · exfalso
    rw [hv1] at h1
    have := (one_le_zpow_iff_right_of_lt_one₀ h0 hu.1).1 h1
    omega
  · exact heq
  · exfalso
    have := (hcf.2.2.1 (e b) 0).1 (by rw [neg_zero, zpow_zero, hv1])
    exact hc0 (this _ hgt)

theorem theta_add_lattice_mul_theta {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {p : ℕ} {k : Type}
    [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω] {h : ℕ} {T : ThetaVarietyData K Ω}
    (hT : T.IsThetaVariety p k h) (lam : T.Λ) (Z a : T.M) :
    T.ϑ (Z + lam + a) * T.ϑ Z = T.χv lam a * T.ϑ (Z + a) * T.ϑ (Z + lam) := by
  have e1 : Z + lam + a = (Z + a) + lam := by abel
  rw [e1, hT.o1 (Z + a) lam, hT.o1 Z lam]
  have : T.χv lam (Z + a) = T.χv lam Z * T.χv lam a := by
    unfold ThetaVarietyData.χv; rw [map_add, toMul_add, Units.val_mul]
  rw [this]; ring

theorem theta_cross_ratio_eq {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {p : ℕ} {k : Type}
    [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω] {h : ℕ} {T : ThetaVarietyData K Ω}
    (hT : T.IsThetaVariety p k h) (Y y Y' y' a b b' : T.M) (hY : y - Y ∈ T.Λ) (hs : y + y' = Y + Y') :
    T.ϑ (y + a + b) * T.ϑ (y' + a + b') * (T.ϑ (Y + b) * T.ϑ (Y' + b')) =
      T.ϑ (Y + a + b) * T.ϑ (Y' + a + b') * (T.ϑ (y + b) * T.ϑ (y' + b')) := by
  set lam : T.Λ := ⟨y - Y, hY⟩
  have hl : (lam : T.M) = y - Y := rfl
  have s1 := theta_add_lattice_mul_theta hT lam (Y + b) a
  have s2 := theta_add_lattice_mul_theta hT (-lam) (Y' + b') a
  have q1 : Y + b + lam + a = y + a + b := by rw [hl]; abel
  have q2 : Y + b + lam = y + b := by rw [hl]; abel
  have q3 : Y' + b' + ((-lam : T.Λ) : T.M) + a = y' + a + b' := by
    have : y' = Y + Y' - y := by rw [← hs]; abel
    rw [AddSubgroup.coe_neg, hl, this]; abel
  have q4 : Y' + b' + ((-lam : T.Λ) : T.M) = y' + b' := by
    have : y' = Y + Y' - y := by rw [← hs]; abel
    rw [AddSubgroup.coe_neg, hl, this]; abel
  rw [q1, q2] at s1
  rw [q3, q4] at s2
  have hinv : T.χv lam a * T.χv (-lam) a = 1 := by
    unfold ThetaVarietyData.χv
    rw [map_neg, AddMonoidHom.neg_apply, toMul_neg, Units.val_inv_eq_inv_val]
    exact mul_inv_cancel₀ (Units.ne_zero _)
  have e3 : Y + a + b = Y + b + a := by abel
  have e4 : Y' + a + b' = Y' + b' + a := by abel
  rw [e3, e4]
  calc T.ϑ (y + a + b) * T.ϑ (y' + a + b') * (T.ϑ (Y + b) * T.ϑ (Y' + b'))
      = (T.ϑ (y + a + b) * T.ϑ (Y + b)) * (T.ϑ (y' + a + b') * T.ϑ (Y' + b')) := by ring
    _ = (T.χv lam a * T.ϑ (Y + b + a) * T.ϑ (y + b)) *
        (T.χv (-lam) a * T.ϑ (Y' + b' + a) * T.ϑ (y' + b')) := by rw [s1, s2]
    _ = (T.χv lam a * T.χv (-lam) a) * (T.ϑ (Y + b + a) * T.ϑ (Y' + b' + a) *
        (T.ϑ (y + b) * T.ϑ (y' + b'))) := by ring
    _ = _ := by rw [hinv, one_mul]

end PadicSections.G.Mv
