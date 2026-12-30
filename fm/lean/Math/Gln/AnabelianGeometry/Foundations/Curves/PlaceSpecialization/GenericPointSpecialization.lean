import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors
import Gln.AnabelianGeometry.Foundations.Curves.RationalModel.Main
import Gln.AnabelianGeometry.Foundations.Curves.RationalPlaces.Values
import Gln.AnabelianGeometry.Foundations.Curves.PlaceSpecialization.Main
import Gln.AnabelianGeometry.Foundations.Valuations.PlaceExtension.Main
import Gln.AnabelianGeometry.Foundations.Curves.GenericValues.ConstantField
import Gln.AnabelianGeometry.Foundations.Curves.PlaceReduction.PlaceValue

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

theorem exists_specialization_generic_point (hJR : CurveWithFormFifthStatement) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) (C : Cv K Ω) (hC : C.IsCurveModel) (L : IntermediateField K Ω) (P : C.CurvePlace₂)
    (hkL : k0 K k Ω ≤ L) (hP : C.IsGenericPointOver L P) (s₀ : Sp Ω) (Q : C.CurvePlace₂) (hs₀ : s₀.IsSpecializationOver (k0 K k Ω)) :
    ∃ s : Sp Ω, (∀ a ∈ L, ∀ b, s₀.SpecializesTo₂ a b → s.SpecializesTo₂ a b) ∧
      ∀ (u : ValuationSubring C.F) (rd : u →+* C.F) (rp : C.CurvePlace₂ → C.CurvePlace₂),
        C.IsCurveReductionAlong (k0 K k Ω) s u rd rp → rp P = Q := by
  have hF := hC.1
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  have hPin : ∀ f ∈ C.FunctionSubfieldOver L, f ∈ P.1 := (C.generic_place_iff_forall_mem hF hΩ L P).1 hP
  obtain ⟨u₀, rd₀, rp₀, hR⟩ := hJR p K k Ω hp hU C hC s₀ hs₀
  let rdF : C.F → C.F := fun f => if h : f ∈ u₀ then rd₀ ⟨f, h⟩ else 0
  have rdF_of : ∀ {f : C.F} (h : f ∈ u₀), rdF f = rd₀ ⟨f, h⟩ := fun h => dif_pos h
  have rdF_add : ∀ {f g : C.F} (hf : f ∈ u₀) (hg : g ∈ u₀), rdF (f + g) = rdF f + rdF g := by
    intro f g hf hg
    rw [rdF_of (add_mem hf hg), rdF_of hf, rdF_of hg, ← map_add]
    rfl
  have rdF_mul : ∀ {f g : C.F} (hf : f ∈ u₀) (hg : g ∈ u₀), rdF (f * g) = rdF f * rdF g := by
    intro f g hf hg
    rw [rdF_of (mul_mem hf hg), rdF_of hf, rdF_of hg, ← map_mul]
    rfl
  have rdF_neg : ∀ {f : C.F} (hf : f ∈ u₀), rdF (-f) = -rdF f := by
    intro f hf
    rw [rdF_of (neg_mem hf), rdF_of hf, ← map_neg]
    rfl
  have rdF_one : rdF 1 = 1 := by
    rw [rdF_of (one_mem u₀)]
    exact map_one rd₀
  have rdF_zero : rdF 0 = 0 := by
    rw [rdF_of (zero_mem u₀)]
    exact map_zero rd₀
  let A : Subring C.F :=
    { carrier := {f | f ∈ C.FunctionSubfieldOver L ∧ f ∈ u₀ ∧ rdF f ∈ Q.1}
      mul_mem' := fun {f g} hf hg => ⟨mul_mem hf.1 hg.1, mul_mem hf.2.1 hg.2.1,
        by rw [rdF_mul hf.2.1 hg.2.1]; exact mul_mem hf.2.2 hg.2.2⟩
      one_mem' := ⟨one_mem _, one_mem _, by rw [rdF_one]; exact one_mem _⟩
      add_mem' := fun {f g} hf hg => ⟨add_mem hf.1 hg.1, add_mem hf.2.1 hg.2.1,
        by rw [rdF_add hf.2.1 hg.2.1]; exact add_mem hf.2.2 hg.2.2⟩
      zero_mem' := ⟨zero_mem _, zero_mem _, by rw [rdF_zero]; exact zero_mem _⟩
      neg_mem' := fun {f} hf => ⟨neg_mem hf.1, neg_mem hf.2.1,
        by rw [rdF_neg hf.2.1]; exact neg_mem hf.2.2⟩ }
  have vl_one : ∀ V : C.CurvePlace₂, C.vl V 1 = 1 := fun V => by
    have := C.placeValue_algebraMap₂ hF hΩ V 1
    rwa [map_one] at this
  have vl_zero : ∀ V : C.CurvePlace₂, C.vl V 0 = 0 := fun V => by
    have := C.placeValue_algebraMap₂ hF hΩ V 0
    rwa [map_zero] at this
  let ev : A →+* Ω :=
    { toFun := fun f => C.vl P f
      map_one' := vl_one P
      map_mul' := fun f g => C.placeValue_mul₃ hF hΩ P (hPin _ f.2.1) (hPin _ g.2.1)
      map_zero' := vl_zero P
      map_add' := fun f g => C.placeValue_add₂ hF hΩ P (hPin _ f.2.1) (hPin _ g.2.1) }
  let τ₀ : A →+* Ω :=
    { toFun := fun f => C.vl Q (rdF f)
      map_one' := by
        show C.vl Q (rdF 1) = 1
        rw [rdF_one, vl_one]
      map_mul' := fun f g => by
        show C.vl Q (rdF (f.1 * g.1)) = C.vl Q (rdF f.1) * C.vl Q (rdF g.1)
        rw [rdF_mul f.2.2.1 g.2.2.1, C.placeValue_mul₃ hF hΩ Q f.2.2.2 g.2.2.2]
      map_zero' := by
        show C.vl Q (rdF 0) = 0
        rw [rdF_zero, vl_zero]
      map_add' := fun f g => by
        show C.vl Q (rdF (f.1 + g.1)) = C.vl Q (rdF f.1) + C.vl Q (rdF g.1)
        rw [rdF_add f.2.2.1 g.2.2.1, C.placeValue_add₂ hF hΩ Q f.2.2.2 g.2.2.2] }
  have hinj : Function.Injective ev := fun f g h =>
    Subtype.ext (C.eq_of_placeValue_eq_of_generic_place hF hΩ L P hP f.2.1 g.2.1 h)
  let e : A ≃+* ev.range := RingEquiv.ofBijective ev.rangeRestrict
    ⟨fun x y h => hinj (congrArg Subtype.val h), ev.rangeRestrict_surjective⟩
  let τ : ev.range →+* Ω := τ₀.comp e.symm.toRingHom
  have hTop : IsAlgClosed (⊤ : Subfield Ω) := IsAlgClosed.of_ringEquiv Ω _ Subfield.topEquiv.symm
  obtain ⟨s, hs, -⟩ := ringHomExtendsToSpecialization_holds Ω ev.range ⊤ τ hTop (fun _ => Subfield.mem_top _)
  have hkey : ∀ (f : C.F) (hf : f ∈ A), s.SpecializesTo₂ (C.vl P f) (C.vl Q (rdF f)) := by
    intro f hf
    have h1 := hs (e ⟨f, hf⟩)
    have h2 : τ (e ⟨f, hf⟩) = C.vl Q (rdF f) := by
      simp only [τ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
        RingEquiv.symm_apply_apply]
      rfl
    rw [h2] at h1
    exact h1
  have hext : ∀ a ∈ L, ∀ b, s₀.SpecializesTo₂ a b → s.SpecializesTo₂ a b := by
    rintro a haL b ⟨ha, hb⟩
    obtain ⟨h', hrd⟩ := hR.2.2.1 a ha
    have hA : algebraMap Ω C.F a ∈ A := ⟨C.const_mem_functionSubfieldOver L haL, h', by
      rw [rdF_of h', hrd]; exact C.const_mem_place Q _⟩
    have := hkey _ hA
    rwa [C.placeValue_algebraMap₂ hF hΩ P, rdF_of h', hrd, hb, C.placeValue_algebraMap₂ hF hΩ Q] at this
  refine ⟨s, hext, fun u rd rp hRj => ?_⟩
  have hsOv : s.IsSpecializationOver (k0 K k Ω) := fun c hc => hext c (hkL hc) c (hs₀ c hc)
  have hJ8 := placeSpecialization_of gn_holds₃ placeDivisorSecondStatement_holds p K k Ω hp hU C hC s u rd rp hsOv hRj
  have hFLm : C.FunctionSubfieldOver (k0 K k Ω) ≤ C.FunctionSubfieldOver L :=
    Subfield.closure_mono (Set.union_subset_union_right _ (Set.image_mono hkL))
  refine ((hJ8.1 P Q).2 fun f hf hfQ => ⟨hPin f (hFLm hf), ?_⟩)
  obtain ⟨hfu, hrdf⟩ := hR.2.2.2.1 f hf
  have hA : f ∈ A := ⟨hFLm hf, hfu, by rw [rdF_of hfu, hrdf]; exact hfQ⟩
  have := hkey f hA
  rwa [rdF_of hfu, hrdf] at this

end PadicSections.G.ThetaVarieties
