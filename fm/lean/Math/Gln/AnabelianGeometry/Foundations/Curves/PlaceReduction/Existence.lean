import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PlaceReduction.NonconstantElement

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem everyPlaceHasReduction_of_linearDisjoint (hLD : ConstantExtensionLinearDisjoint₂) : EveryPlaceHasReduction := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC s hs x
  have hF : B.IsFunField Ω C.F := hC.1
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  have htop : C.FunctionSubfieldOver ⊤ = ⊤ := hC.2.2.2.2.1
  have hLD' := hLD p K k Ω hp hU C hC
  set E := C.FunctionSubfieldOver (k0 K k Ω) with hE
  have hkE : ∀ c : k0 K k Ω, algebraMap Ω C.F (c : Ω) ∈ E := fun c =>
    Subfield.subset_closure (Or.inr ⟨c, c.2, rfl⟩)
  let W : Subring C.F :=
    { carrier := {f | f ∈ E ∧ f ∈ x.1 ∧ C.vl x f ∈ s.w}
      zero_mem' := ⟨zero_mem _, zero_mem _, by
        rw [C.placeValue_zero hF hΩ x]; exact zero_mem _⟩
      one_mem' := ⟨one_mem _, one_mem _, by
        rw [C.placeValue_one_eq_one hF hΩ x]; exact one_mem _⟩
      add_mem' := fun {a b} ha hb => ⟨add_mem ha.1 hb.1, add_mem ha.2.1 hb.2.1, by
        rw [C.placeValue_add₂ hF hΩ x ha.2.1 hb.2.1]; exact add_mem ha.2.2 hb.2.2⟩
      mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, mul_mem ha.2.1 hb.2.1, by
        rw [C.placeValue_mul₃ hF hΩ x ha.2.1 hb.2.1]; exact mul_mem ha.2.2 hb.2.2⟩
      neg_mem' := fun {a} ha => ⟨neg_mem ha.1, neg_mem ha.2.1, by
        rw [C.placeValue_neg₂ hF hΩ x ha.2.1]; exact neg_mem ha.2.2⟩ }
  have memW : ∀ {f : C.F}, f ∈ W ↔ f ∈ E ∧ f ∈ x.1 ∧ C.vl x f ∈ s.w := Iff.rfl
  have hvW : ∀ f : W, C.vl x (f : C.F) ∈ s.w := fun f => (memW.1 f.2).2.2
  have hLW : ∀ c : k0 K k Ω, algebraMap (k0 K k Ω) C.F c ∈ W := by
    intro c
    change algebraMap Ω C.F (c : Ω) ∈ W
    refine memW.2 ⟨hkE c, x.2.1 _, ?_⟩
    rw [C.placeValue_algebraMap₂ hF hΩ x]
    exact (hs _ c.2).1
  let τ : W →+* Ω :=
    { toFun := fun f => s.ρ ⟨C.vl x f, hvW f⟩
      map_one' := by
        show s.ρ ⟨C.vl x 1, _⟩ = 1
        have : (⟨C.vl x 1, hvW 1⟩ : s.w) = 1 := Subtype.ext (C.placeValue_one_eq_one hF hΩ x)
        rw [this, map_one]
      map_mul' := fun f g => by
        show s.ρ ⟨C.vl x ((f : C.F) * g), _⟩ = s.ρ ⟨C.vl x f, _⟩ * s.ρ ⟨C.vl x g, _⟩
        rw [← map_mul]
        congr 1
        exact Subtype.ext (C.placeValue_mul₃ hF hΩ x (memW.1 f.2).2.1 (memW.1 g.2).2.1)
      map_zero' := by
        show s.ρ ⟨C.vl x 0, _⟩ = 0
        have : (⟨C.vl x 0, hvW 0⟩ : s.w) = 0 := Subtype.ext (C.placeValue_zero hF hΩ x)
        rw [this, map_zero]
      map_add' := fun f g => by
        show s.ρ ⟨C.vl x ((f : C.F) + g), _⟩ = s.ρ ⟨C.vl x f, _⟩ + s.ρ ⟨C.vl x g, _⟩
        rw [← map_add]
        congr 1
        exact Subtype.ext (C.placeValue_add₂ hF hΩ x (memW.1 f.2).2.1 (memW.1 g.2).2.1) }
  have hτv : ∀ f : W, τ f = s.ρ ⟨C.vl x f, hvW f⟩ := fun _ => rfl
  have hτ : ∀ c : k0 K k Ω, τ ⟨_, hLW c⟩ = algebraMap (k0 K k Ω) Ω c := by
    intro c
    rw [hτv]
    obtain ⟨h, e⟩ := hs _ c.2
    have : (⟨C.vl x (algebraMap (k0 K k Ω) C.F c), hvW ⟨_, hLW c⟩⟩ : s.w) = ⟨(c : Ω), h⟩ :=
      Subtype.ext (C.placeValue_algebraMap₂ hF hΩ x (c : Ω))
    rw [this, e]; rfl
  have hli : ∀ (ι : Type) (b : ι → C.F), (∀ i, b i ∈ W) →
      LinearIndependent (k0 K k Ω) b →
      LinearIndependent Ω b := fun ι b hb hbi => hLD' ι b (fun i => (memW.1 (hb i)).1) hbi
  obtain ⟨S, lam, hconst, hWS⟩ := exists_ringHom_extension_span_of_linearDisjoint (L := k0 K k Ω) W hLW τ hτ hli
  let L' : Subfield C.F := (algebraMap Ω C.F).fieldRange
  have hL' : IsAlgClosed L' := by
    let e : Ω ≃+* L' := RingEquiv.ofBijective ((algebraMap Ω C.F).rangeRestrictField)
      ⟨fun a b h => (algebraMap Ω C.F).injective (congr_arg Subtype.val h),
        fun ⟨_, ⟨a, ha⟩⟩ => ⟨a, Subtype.ext ha⟩⟩
    exact IsAlgClosed.of_ringEquiv Ω L' e
  obtain ⟨s', hTo, -⟩ := ringHomExtendsToSpecialization_holds C.F S L' ((algebraMap Ω C.F).comp lam) hL'
    (fun a => ⟨lam a, rfl⟩)
  have hker : ∀ g : S, lam g = 0 → s'.w.valuation (g : C.F) < 1 := by
    intro g hg
    obtain ⟨hgw, e⟩ := hTo g
    have h0 : s'.ρ ⟨g, hgw⟩ = 0 := by rw [e]; simp [hg]
    exact (specialization_eq_zero_iff_valuation_lt_one s' ⟨g, hgw⟩).1 h0
  have hsub : ∀ (f : C.F) (hf : f ∈ S), s'.w.valuation (f - algebraMap Ω C.F (lam ⟨f, hf⟩)) < 1 := by
    intro f hf
    obtain ⟨hc, hcl⟩ := hconst (lam ⟨f, hf⟩)
    have := hker (⟨f, hf⟩ - ⟨_, hc⟩) (by rw [map_sub, hcl, sub_self])
    simpa using this
  have hinv : ∀ f ∈ E, f ∉ W → ∃ h : f⁻¹ ∈ W, τ ⟨f⁻¹, h⟩ = 0 := by
    intro f hfE hfW
    by_cases hx : f ∈ x.1
    · have hv : C.vl x f ∉ s.w := fun h => hfW (memW.2 ⟨hfE, hx, h⟩)
      have h0 : C.vl x f ≠ 0 := fun h => hv (h ▸ zero_mem _)
      obtain ⟨hi, hvi⟩ := C.inv_mem_and_placeValue_inv_of_ne_zero hF hΩ x hx h0
      have hw' : (C.vl x f)⁻¹ ∈ s.w := (s.w.mem_or_inv_mem _).resolve_left hv
      have hmem : f⁻¹ ∈ W := memW.2 ⟨inv_mem hfE, hi, hvi ▸ hw'⟩
      refine ⟨hmem, ?_⟩
      rw [hτv]
      rw [specialization_eq_zero_iff_valuation_lt_one]
      change s.w.valuation (C.vl x f⁻¹) < 1
      rw [hvi, map_inv₀]
      have h1 : 1 < s.w.valuation (C.vl x f) := by
        rw [← not_le, s.w.valuation_le_one_iff]; exact hv
      exact inv_lt_one_of_one_lt₀ h1
    · obtain ⟨hi, hvi⟩ := C.inv_mem_and_placeValue_inv_eq_zero_of_notMem hF hΩ x hx
      have hmem : f⁻¹ ∈ W := memW.2 ⟨inv_mem hfE, hi, hvi ▸ zero_mem _⟩
      refine ⟨hmem, ?_⟩
      rw [hτv, specialization_eq_zero_iff_valuation_lt_one]
      change s.w.valuation (C.vl x f⁻¹) < 1
      rw [hvi, map_zero]; exact zero_lt_one
  obtain ⟨t0, ht0F, ht0c⟩ := exists_nonconstant_of_FL_top C hF htop
  have ht0E : t0 ∈ E := Subfield.subset_closure (Or.inl ht0F)
  have hnt : ∃ t ∈ W, t ∉ Set.range (algebraMap Ω C.F) := by
    by_cases h : t0 ∈ W
    · exact ⟨t0, h, ht0c⟩
    · obtain ⟨hi, -⟩ := hinv t0 ht0E h
      refine ⟨t0⁻¹, hi, fun ⟨a, ha⟩ => ht0c ⟨a⁻¹, by rw [map_inv₀, ha, inv_inv]⟩⟩
  obtain ⟨t, htW, htc⟩ := hnt
  have hne : s'.w ≠ ⊤ := by
    intro htop'
    obtain ⟨htS, -⟩ := hWS t htW
    have h1 := hsub t htS
    set g := t - algebraMap Ω C.F (lam ⟨t, htS⟩)
    have hg0 : g ≠ 0 := fun h => htc ⟨lam ⟨t, htS⟩, (sub_eq_zero.1 h).symm⟩
    have h2 : g⁻¹ ∈ s'.w := htop' ▸ ValuationSubring.mem_top _
    have h3 := (s'.w.valuation_le_one_iff _).2 h2
    rw [map_inv₀] at h3
    have h4 : 1 ≤ s'.w.valuation g := by
      by_contra h5; push_neg at h5
      have h6 : s'.w.valuation g ≠ 0 := by simpa using hg0
      exact absurd h3 (not_le.2 (one_lt_inv₀ (zero_lt_iff.2 h6) |>.2 h5))
    exact absurd h1 (not_lt.2 h4)
  let y : C.CurvePlace₂ := ⟨s'.w, fun c => (hTo ⟨_, (hconst c).1⟩).1, hne⟩
  refine ⟨y, fun f hfE hfy => ?_⟩
  by_cases hfW : f ∈ W
  · obtain ⟨hS, hl⟩ := hWS f hfW
    refine ⟨(memW.1 hfW).2.1, (memW.1 hfW).2.2, ?_⟩
    rw [C.placeValue_eq_of_valuation_sub_lt_one_of_isAlgClosed hF hΩ y (hsub f hS), hl]
    rfl
  · exfalso
    obtain ⟨hi, hτ0⟩ := hinv f hfE hfW
    obtain ⟨hS, hl⟩ := hWS _ hi
    have h1 := hker ⟨f⁻¹, hS⟩ (by rw [hl, hτ0])
    have hf0 : f ≠ 0 := fun h => hfW (h ▸ zero_mem _)
    have h2 := (y.1.valuation_le_one_iff _).2 hfy
    have h3 : y.1.valuation f * y.1.valuation f⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hf0, map_one]
    have h4 : y.1.valuation f * y.1.valuation f⁻¹ < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_left' h2) h1
    rw [h3] at h4
    exact lt_irrefl _ h4

end PadicSections.G.ThetaVarieties
