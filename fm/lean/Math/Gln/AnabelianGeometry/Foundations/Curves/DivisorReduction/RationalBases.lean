import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorReduction.NonvanishingFunction

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem mul_mem_riemannRochSpace_add {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {D D' : B.HDiv Ω F}
    {f f' : F} (hf : f ∈ B.LSp D) (hf' : f' ∈ B.LSp D') : f * f' ∈ B.LSp (D + D') := by
  rw [PadicSections.G.mem_riemannRochSpace_iff_inL₃] at hf hf' ⊢
  intro V t ht
  have h0 : V.1.valuation t ≠ 0 := B.Voc_unif_ne_zero V ht
  rw [map_mul, Finsupp.add_apply, neg_add, zpow_add₀ h0]
  exact mul_le_mul' (hf V t ht) (hf' V t ht)

section
variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω] {p : ℕ} {C : Cv K Ω} {s : Sp Ω} {u : ValuationSubring C.F}
  {rd : u →+* C.F} {rp : C.CurvePlace₂ → C.CurvePlace₂}

def HasRationalBasesOfPoleSpaces (k : Type) [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω] (C : Cv K Ω) (P : C.CurvePlace₂) : Prop :=
  ∀ N : ℕ, ∃ (n : ℕ) (e : Fin n → C.F), (∀ i, e i ∈ C.FunctionSubfieldOver (k0 K k Ω)) ∧ LinearIndependent Ω e ∧
    Submodule.span Ω (Set.range e) = B.LSp ((N : ℤ) • Finsupp.single P 1)

def IsUnitDenominatorQuotient (rd : u →+* C.F) (P y : C.CurvePlace₂) (c : C.F) : Prop :=
  ∃ (N : ℕ) (a b : u), (a : C.F) ∈ B.LSp ((N : ℤ) • Finsupp.single P 1) ∧
    (b : C.F) ∈ B.LSp ((N : ℤ) • Finsupp.single P 1) ∧ rd b ∈ y.1 ∧ C.vl y (rd b) ≠ 0 ∧
    c = a * (b : C.F)⁻¹

theorem exists_reduction_mem_of_isUnitDenominatorQuotient (H : IsReductionSetting k p C s u rd rp) {P y : C.CurvePlace₂} (hyP : y ≠ P)
    (hEB : HasRationalBasesOfPoleSpaces k C P) {c : C.F} (hc : IsUnitDenominatorQuotient rd P y c) :
    ∃ cu : u, (cu : C.F) = c ∧ rd cu ∈ y.1 ∧
      ∀ x, rp x = y → c ∈ x.1 ∧ s.SpecializesTo₂ (C.vl x c) (C.vl y (rd cu)) := by
  have hF : B.IsFunField Ω C.F := H.2.2.1.1
  have hΩ : IsAlgClosed Ω := H.2.1.2.2.1
  haveI := hΩ
  obtain ⟨N, a, b, ha, hb, hby, hbv, rfl⟩ := hc
  obtain ⟨n, e, he, hei, hsp⟩ := hEB N
  have hDy : ((N : ℤ) • Finsupp.single P 1 : C.Dv) y = 0 := by
    simp [Finsupp.single_apply, Ne.symm hyP]
  have hrb0 : rd b ≠ 0 := by
    intro h; apply hbv; rw [h, C.placeValue_zero hF hΩ y]
  obtain ⟨v, hv⟩ := isUnit_of_reduction_ne_zero_of_isReductionSetting H hrb0
  have hbF0 : (b : C.F) ≠ 0 := fun h => hrb0 (by rw [show b = 0 from Subtype.ext h, map_zero])
  let cu : u := a * ((v⁻¹ : uˣ) : u)
  have h5 : ((v⁻¹ : uˣ) : u) * b = 1 := by rw [← hv]; exact v.inv_mul
  have hcoe : (cu : C.F) = a * (b : C.F)⁻¹ := by
    show (a : C.F) * (((v⁻¹ : uˣ) : u) : C.F) = _
    congr 1
    exact eq_inv_of_mul_eq_one_left (congr_arg Subtype.val h5)
  have hrdv : rd ((v⁻¹ : uˣ) : u) = (rd b)⁻¹ := by
    have := congr_arg rd h5
    rw [map_mul, map_one] at this
    exact eq_inv_of_mul_eq_one_left this
  have hrdcu : rd cu = rd a * (rd b)⁻¹ := by
    show rd (a * ((v⁻¹ : uˣ) : u)) = _
    rw [map_mul, hrdv]
  obtain ⟨hraL, hax⟩ := reduction_mem_span_and_value_specialises H e he hei (hsp ▸ ha) a.2
  obtain ⟨-, hbx⟩ := reduction_mem_span_and_value_specialises H e he hei (hsp ▸ hb) b.2
  rw [hsp] at hraL
  have hray : rd a ∈ y.1 := C.mem_place_of_mem_riemannRochSpace_of_apply_eq_zero hF hΩ hDy hraL
  have hereg : ∀ i, e i ∈ y.1 := fun i =>
    C.mem_place_of_mem_riemannRochSpace_of_apply_eq_zero hF hΩ hDy (hsp ▸ Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨hbi, hbvi⟩ := C.inv_mem_and_placeValue_inv_of_ne_zero hF hΩ y hby hbv
  refine ⟨cu, hcoe, by rw [hrdcu]; exact mul_mem hray hbi, fun x hx => ?_⟩
  have hex : ∀ i, e i ∈ (rp x).1 := fun i => hx ▸ hereg i
  obtain ⟨hax', hwa, hρa⟩ := hax x hex
  obtain ⟨hbx', hwb, hρb⟩ := hbx x hex
  have hb0x : C.vl x b ≠ 0 := by
    intro h0
    apply hbv
    rw [← hx, ← hρb]
    have : (⟨C.vl x b, hwb⟩ : s.w) = 0 := Subtype.ext h0
    rw [this, map_zero]
  obtain ⟨hbix, hbvix⟩ := C.inv_mem_and_placeValue_inv_of_ne_zero hF hΩ x hbx' hb0x
  have hρne : s.ρ ⟨C.vl x b, hwb⟩ ≠ 0 := by rw [hρb, hx]; exact hbv
  haveI := s.loc
  obtain ⟨uu, huu⟩ := isUnit_of_map_unit s.ρ _ (isUnit_iff_ne_zero.2 hρne)
  have h6 : ((uu⁻¹ : (s.w)ˣ) : s.w) * ⟨C.vl x b, hwb⟩ = 1 := by rw [← huu]; exact uu.inv_mul
  have hinvw : ((((uu⁻¹ : (s.w)ˣ) : s.w)) : Ω) = (C.vl x b)⁻¹ :=
    eq_inv_of_mul_eq_one_left (congr_arg Subtype.val h6)
  have hρinv : s.ρ ((uu⁻¹ : (s.w)ˣ) : s.w) = (C.vl (rp x) (rd b))⁻¹ := by
    have := congr_arg s.ρ h6
    rw [map_mul, map_one, hρb] at this
    exact eq_inv_of_mul_eq_one_left this
  refine ⟨mul_mem hax' hbix, ?_⟩
  rw [C.placeValue_mul₃ hF hΩ x hax' hbix, hbvix, hrdcu, C.placeValue_mul₃ hF hΩ y hray hbi, hbvi]
  have hmw : C.vl x a * (C.vl x b)⁻¹ ∈ s.w := mul_mem hwa (hinvw ▸ ((uu⁻¹ : (s.w)ˣ) : s.w).2)
  refine ⟨hmw, ?_⟩
  have e7 : (⟨C.vl x a * (C.vl x b)⁻¹, hmw⟩ : s.w) = ⟨C.vl x a, hwa⟩ * ((uu⁻¹ : (s.w)ˣ) : s.w) :=
    Subtype.ext (by rw [Subring.coe_mul, hinvw])
  rw [e7, map_mul, hρa, hρinv, hx]

end

end PadicSections.G.ThetaVarieties
