import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ExactFormsSpecialization.VanishingCoefficients
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.Main

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv Matrix

theorem specialization_closure_mem_subring {Ω : Type} [Field Ω] (S : Set Ω) (sp : Sp Ω) (L : Subring Ω)
    (h : ∀ a ∈ S, ∃ b ∈ L, sp.SpecializesTo₂ a b) : ∀ a ∈ Subring.closure S, ∃ b ∈ L, sp.SpecializesTo₂ a b := by
  intro a ha
  induction ha using Subring.closure_induction with
  | mem x hx => exact h x hx
  | zero => exact ⟨0, L.zero_mem, zero_mem sp.w, map_zero sp.ρ⟩
  | one => exact ⟨1, L.one_mem, one_mem sp.w, map_one sp.ρ⟩
  | add x y _ _ hx hy =>
    obtain ⟨b, hb, h1, h1'⟩ := hx
    obtain ⟨c, hc, h3, h3'⟩ := hy
    refine ⟨b + c, L.add_mem hb hc, add_mem h1 h3, ?_⟩
    have : (⟨x + y, add_mem h1 h3⟩ : sp.w) = ⟨x, h1⟩ + ⟨y, h3⟩ := rfl
    rw [this, map_add, h1', h3']
  | neg x _ hx =>
    obtain ⟨b, hb, h1, h1'⟩ := hx
    refine ⟨-b, L.neg_mem hb, neg_mem h1, ?_⟩
    have : (⟨-x, neg_mem h1⟩ : sp.w) = -⟨x, h1⟩ := rfl
    rw [this, map_neg, h1']
  | mul x y _ _ hx hy =>
    obtain ⟨b, hb, h1, h1'⟩ := hx
    obtain ⟨c, hc, h3, h3'⟩ := hy
    refine ⟨b * c, L.mul_mem hb hc, mul_mem h1 h3, ?_⟩
    have : (⟨x * y, mul_mem h1 h3⟩ : sp.w) = ⟨x, h1⟩ * ⟨y, h3⟩ := rfl
    rw [this, map_mul, h1', h3']

theorem exists_second_specialization (hJR : CurveWithFormFifthStatement) (hJ8 : J8) (hSp0 : RingHomExtendsToSpecialization) {p : ℕ} {K k Ω : Type} [Field K] [Field k]
    [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (Q : Fin C.g → C.CurvePlace₂)
    (hQ : IsNonspecialPointFamily C (k0 K k Ω) Q) (P : Fin C.g → C.CurvePlace₂)
    (sp₀ : Sp Ω) (hsp₀ : SpecializesValues C (k0 K k Ω) p Q P sp₀) (sp' : Sp Ω)
    (hOv : sp'.IsSpecializationOver (k0 K k Ω)) (hRw : ∀ a ∈ GenericValueRing C (k0 K k Ω) p Q P, a ∈ sp'.w)
    (hker : ∀ a ∈ GenericValueRing C (k0 K k Ω) p Q P, sp'.SpecializesTo₂ a 0 → sp₀.SpecializesTo₂ a 0) (rp : C.CurvePlace₂ → C.CurvePlace₂)
    (hspec : ∀ j (f : C.F), f ∈ (Q j).1 → f ^ p ∈ C.FunctionSubfieldOver (k0 K k Ω) →
        f ∈ (rp (P j)).1 ∧ sp'.SpecializesTo₂ (C.vl (P j) f) (C.vl (rp (P j)) f)) :
    ∃ (s' : Sp Ω) (u' : ValuationSubring C.F) (rd' : u' →+* C.F) (rp' : C.CurvePlace₂ → C.CurvePlace₂),
      s'.IsSpecializationOver (k0 K k Ω) ∧ C.IsCurveReductionAlong (k0 K k Ω) s' u' rd' rp' ∧ (∀ j, rp' (rp (P j)) = Q j) ∧
      (∀ j, rp' (Q j) = Q j) := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := hU.1
  have : CharP C.F p := charP_of_injective_algebraMap (algebraMap K C.F).injective p
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have : IsAlgClosed Ω := hU.2.2.1
  have hF := hC.1
  have hCl : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (c0_of p K k Ω hp hU).1
  have : IsAlgClosed (k0 K k Ω) := hCl.1
  set R := GenericValueRing C (k0 K k Ω) p Q P with hRdef
  have hRle : R ≤ sp'.w.toSubring := fun a ha => hRw a ha
  let ρR : R →+* Ω := sp'.ρ.comp (Subring.inclusion hRle)
  have hρ : ∀ a : R, sp'.SpecializesTo₂ a (ρR a) := fun a => ⟨hRle a.2, rfl⟩
  have hgen0 : ∀ a ∈ {z | ∃ i, ∃ f : C.F, f ∈ (Q i).1 ∧ f ^ p ∈ C.FunctionSubfieldOver (k0 K k Ω) ∧ z = C.vl (P i) f},
      a ∈ sp₀.w := by
    rintro _ ⟨i, f, hf, hfp, rfl⟩; exact (hsp₀.2 i f hf hfp).1
  have hRle0 : R ≤ sp₀.w.toSubring := fun a ha => closure_subset_specialization_ring _ sp₀ hgen0 a ha
  let e0 : R →+* Ω := sp₀.ρ.comp (Subring.inclusion hRle0)
  have he0 : ∀ a : R, sp₀.SpecializesTo₂ a (e0 a) := fun a => ⟨hRle0 a.2, rfl⟩
  have hval : ∀ a ∈ R, ∃ b ∈ (k0 K k Ω).toSubfield.toSubring, sp₀.SpecializesTo₂ a b := by
    apply specialization_closure_mem_subring
    rintro _ ⟨i, f, hf, hfp, rfl⟩
    refine ⟨C.vl (Q i) f, ?_, hsp₀.2 i f hf hfp⟩
    obtain ⟨-, hpt⟩ := hQ.2.1 i
    obtain ⟨b, hb, hbv⟩ := hpt (f ^ p) hfp (pow_mem hf p)
    have h1 : C.vl (Q i) (f ^ p) = b := PlaceValueLinearity.value_eq_of_valuation_sub_lt_one₃ C (Q i) _ b hbv
    rw [placeValue_pow_char hF (Q i) f hf] at h1
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (⟨b, hb⟩ : k0 K k Ω) hp.pos
    have : C.vl (Q i) f = r := by
      apply (frobenius_inj Ω p)
      simp only [frobenius_def]
      rw [h1]; exact congrArg Subtype.val hr.symm
    rw [this]; exact r.2
  have hker' : RingHom.ker ρR ≤ RingHom.ker e0 := by
    intro a ha
    rw [RingHom.mem_ker] at ha ⊢
    have h1 : sp'.SpecializesTo₂ a 0 := by have := hρ a; rwa [ha] at this
    exact specialization_value_unique₂ sp₀ (he0 a) (hker a a.2 h1)
  let e'' : ρR.range →+* Ω :=
    (Ideal.Quotient.lift (RingHom.ker ρR) e0 (fun a ha => hker' ha)).comp
      (RingHom.quotientKerEquivRange ρR).symm.toRingHom
  have he'' : ∀ a : R, e'' ⟨ρR a, ⟨a, rfl⟩⟩ = e0 a := by
    intro a
    have : (RingHom.quotientKerEquivRange ρR).symm ⟨ρR a, ⟨a, rfl⟩⟩ = Ideal.Quotient.mk _ a := by
      rw [RingEquiv.symm_apply_eq]; rfl
    simp only [e'', RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, this]
    rfl
  have he''L : ∀ a, e'' a ∈ (k0 K k Ω).toSubfield := by
    rintro ⟨_, ⟨a, rfl⟩⟩
    rw [he'']
    obtain ⟨b, hb, hto⟩ := hval a a.2
    rw [specialization_value_unique₂ sp₀ (he0 a) hto]; exact hb
  obtain ⟨s', hs'To, -⟩ := hSp0 Ω ρR.range (k0 K k Ω).toSubfield e''
    (inferInstanceAs (IsAlgClosed (k0 K k Ω))) he''L
  have hk0R : ∀ c ∈ k0 K k Ω, c ∈ R := by
    intro c hc
    refine Subring.subset_closure ⟨⟨0, hC.2.2.1⟩, algebraMap Ω C.F c, (Q _).2.1 c,
      (C.FunctionSubfieldOver (k0 K k Ω)).pow_mem (Subfield.subset_closure (Or.inr ⟨c, hc, rfl⟩)) p, ?_⟩
    rw [PlaceValueLinearity.value_algebraMap₃]
  have hOv' : s'.IsSpecializationOver (k0 K k Ω) := by
    intro c hc
    have h1 : ρR ⟨c, hk0R c hc⟩ = c := specialization_value_unique₂ sp' (hρ _) (hOv c hc)
    have h2 : e0 ⟨c, hk0R c hc⟩ = c := specialization_value_unique₂ sp₀ (he0 _) (hsp₀.1 c hc)
    have := hs'To ⟨ρR ⟨c, hk0R c hc⟩, ⟨_, rfl⟩⟩
    rw [he'', h2] at this
    simpa only [h1] using this
  obtain ⟨u', rd', rp', hRj'⟩ := hJR p K k Ω hp hU C hC s' hOv'
  have hj8' := hJ8 p K k Ω hp hU C hC s' u' rd' rp' hOv' hRj'
  refine ⟨s', u', rd', rp', hOv', hRj', fun j => ?_, fun j => hj8'.2.1 _ (Q j) hOv' hCl (hQ.2.1 j)⟩
  rw [hj8'.1]
  intro f hfFL hf
  have hfp : f ^ p ∈ C.FunctionSubfieldOver (k0 K k Ω) := (C.FunctionSubfieldOver _).pow_mem hfFL p
  obtain ⟨hf', hto⟩ := hspec j f hf hfp
  refine ⟨hf', ?_⟩
  have hgen : C.vl (P j) f ∈ R := Subring.subset_closure ⟨j, f, hf, hfp, rfl⟩
  have h1 : ρR ⟨_, hgen⟩ = C.vl (rp (P j)) f := specialization_value_unique₂ sp' (hρ _) hto
  have h2 : e0 ⟨_, hgen⟩ = C.vl (Q j) f := specialization_value_unique₂ sp₀ (he0 _) (hsp₀.2 j f hf hfp)
  have := hs'To ⟨ρR ⟨_, hgen⟩, ⟨_, rfl⟩⟩
  rw [he'', h2] at this
  simpa only [h1] using this

end PadicSections.G
