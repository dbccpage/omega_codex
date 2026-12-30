import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalVanishingOrder.AutomorphismFixesFunctions
import Gln.AnabelianGeometry.Foundations.Curves.RationalModel.Main

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.ThetaVarieties.SpecializationComposition

theorem value_linear_combination {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (C : Cv K Ω) (hcj : C.HasLaurentCoefficients)
    (hun : ∀ V : C.CurvePlace₂, ∃ t, B.IsUnif V t) (V : C.CurvePlace₂) {n : ℕ} (u : Fin n → Ω) (f : Fin n → C.F)
    (hf : ∀ i, f i ∈ V.1) : C.vl V (∑ i, u i • f i) = ∑ i, u i * C.vl V (f i) := by
  rw [value_sum_of_mem C hcj hun V _ _ (fun i _ => by rw [Algebra.smul_def]; exact V.1.mul_mem _ _ (V.2.1 _) (hf i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, value_mul_of_mem C hcj hun V (V.2.1 _) (hf i), value_algebraMap₂]

theorem specialization_to_sum_mul {Ω : Type} [Field Ω] (s : Sp Ω) {n : ℕ} (u a b : Fin n → Ω)
    (hu : ∀ i, s.SpecializesTo₂ (u i) (u i)) (hab : ∀ i, s.SpecializesTo₂ (a i) (b i)) :
    s.SpecializesTo₂ (∑ i, u i * a i) (∑ i, u i * b i) :=
  ImplicitDifferentiationAtPlace.to_sum s _ _ _ fun i _ => to_mul s (hu i) (hab i)

theorem to_vl_of_mem_FL_ptF (hLD : PlaceDivisorFirstStatement) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω]
    [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω)
    (C : Cv K Ω) (hC : C.IsCurveModel) (P₁ P₂ : C.CurvePlace₂) (s : Sp Ω)
    (hsL : s.IsSpecializationOver (C.ptF (k0 K k Ω) P₂)) (hct : PlaceSpecializesTo C (k0 K k Ω) s P₁ P₂)
    (hG : C.IsGenericPointOver (C.ptF (k0 K k Ω) P₂) P₁) (F : C.F) (hF : F ∈ C.FunctionSubfieldOver (C.ptF (k0 K k Ω) P₂)) (hF2 : F ∈ P₂.1) :
    s.SpecializesTo₂ (C.vl P₁ F) (C.vl P₂ F) := by
  haveI : IsAlgClosed Ω := hU.2.2.1
  have hcj : C.HasLaurentCoefficients := hasLaurentCoefficients_of_isUniversalDomain laurentExpansion_Cf_holds p K k Ω hp hU C hC
  have hun : ∀ W : C.CurvePlace₂, ∃ t, B.IsUnif W t := fun W => (PadicSections.V.CBaseT_base Ω C.F hC.1).2.1 W
  set L := C.ptF (k0 K k Ω) P₂
  have hkL : k0 K k Ω ≤ L := fun c hc => IntermediateField.subset_adjoin K _ (Or.inl hc)
  have hF0L : ∀ f ∈ C.F₀, f ∈ C.FunctionSubfieldOver L := fun f hf => Subfield.subset_closure (Or.inl hf)
  have hreg1 : ∀ f ∈ C.FunctionSubfieldOver L, f ∈ P₁.1 := fun f hf => mem_place_of_genericPoint C L P₁ hG f hf
  obtain ⟨b, c, hb, hc, hc1, hbc⟩ := (gn_holds₃ p K k Ω hp hU C hC).2.2.2 P₂ F hF2
  obtain ⟨n₁, γ, g, hg⟩ := Submodule.mem_span_set'.1 hc
  obtain ⟨n₂, β, e, he⟩ := Submodule.mem_span_set'.1 hb
  have hg0 : ∀ i, (g i : C.F) ∈ C.F₀ := fun i => (g i).2.1
  have hg2 : ∀ i, (g i : C.F) ∈ P₂.1 := fun i => (g i).2.2
  have he0 : ∀ j, (e j : C.F) ∈ C.F₀ := fun j => (e j).2.1
  have he2 : ∀ j, (e j : C.F) ∈ P₂.1 := fun j => (e j).2.2
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap L Ω)
    (LinearMap.ker_eq_bot.2 (algebraMap L Ω).injective)
  have hπL : ∀ l : L, π (l : Ω) = l := fun l => by
    have := congrArg (fun q => q l) hπ
    simpa using this
  have hπsmul : ∀ (l : L) (y : Ω), ((π ((l : Ω) * y) : L) : Ω) = (l : Ω) * (π y : Ω) := by
    intro l y
    have : (l : Ω) * y = l • y := (Algebra.smul_def l y).symm
    rw [this, map_smul]; rfl
  set x : Fin (n₁ + n₂) → C.F := Fin.append (fun i => F * (g i : C.F)) (fun j => (e j : C.F))
  set a : Fin (n₁ + n₂) → Ω := Fin.append γ (fun j => -β j)
  have hx : ∀ i, x i ∈ C.FunctionSubfieldOver L := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp only [x, Fin.append_left]; exact mul_mem hF (hF0L _ (hg0 i))
    · simp only [x, Fin.append_right]; exact hF0L _ (he0 j)
  have hsum : ∑ i, a i • x i = 0 := by
    rw [Fin.sum_univ_add]
    simp only [a, x, Fin.append_left, Fin.append_right]
    have e1 : ∑ i, γ i • (F * (g i : C.F)) = F * c := by
      rw [← hg, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => (mul_smul_comm _ _ _).symm
    have e2 : ∑ j, (-β j) • (e j : C.F) = -b := by
      rw [← he, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => neg_smul _ _
    rw [e1, e2, hbc, add_neg_cancel]
  have hproj := hLD p K k Ω hp hU C hC L π (n₁ + n₂) a x hx hsum
  rw [Fin.sum_univ_add] at hproj
  simp only [a, x, Fin.append_left, Fin.append_right, map_neg, NegMemClass.coe_neg, neg_smul] at hproj
  set c' : C.F := ∑ i, ((π (γ i) : L) : Ω) • (g i : C.F)
  set b' : C.F := ∑ j, ((π (β j) : L) : Ω) • (e j : C.F)
  have hrel : F * c' = b' := by
    have e1 : ∑ i, ((π (γ i) : L) : Ω) • (F * (g i : C.F)) = F * c' := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => (mul_smul_comm _ _ _).symm
    rw [e1, Finset.sum_neg_distrib] at hproj
    exact sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact hproj)
  have hwL : ∀ i, C.vl P₂ (g i : C.F) ∈ L := fun i =>
    value_mem_pointField_of_mem_functionsOver C _ P₂ _ (Subfield.subset_closure (Or.inl (hg0 i)))
  have hvc : C.vl P₂ c = ∑ i, γ i * C.vl P₂ (g i : C.F) := by
    rw [← hg]; exact value_linear_combination C hcj hun P₂ γ _ hg2
  have hvc' : C.vl P₂ c' = 1 := by
    rw [value_linear_combination C hcj hun P₂ _ _ hg2]
    have h1 : ((π 1 : L) : Ω) = 1 := by
      have := hπL 1; rw [OneMemClass.coe_one] at this; rw [this]; rfl
    rw [← h1, ← hc1, hvc, map_sum, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm (γ i), show C.vl P₂ (g i : C.F) = ((⟨_, hwL i⟩ : L) : Ω) from rfl, hπsmul, mul_comm]
  have hu : ∀ (y : Ω), ((π y : L) : Ω) ∈ L := fun y => (π y).2
  have tc : s.SpecializesTo₂ (C.vl P₁ c') 1 := by
    rw [← hvc', value_linear_combination C hcj hun P₁ _ _ (fun i => hreg1 _ (hF0L _ (hg0 i))),
      value_linear_combination C hcj hun P₂ _ _ hg2]
    exact specialization_to_sum_mul s _ _ _ (fun i => hsL _ (hu _))
      (fun i => hct _ (Subfield.subset_closure (Or.inl (hg0 i))) (hg2 i))
  have tb : s.SpecializesTo₂ (C.vl P₁ b') (C.vl P₂ b') := by
    rw [value_linear_combination C hcj hun P₁ _ _ (fun j => hreg1 _ (hF0L _ (he0 j))),
      value_linear_combination C hcj hun P₂ _ _ he2]
    exact specialization_to_sum_mul s _ _ _ (fun j => hsL _ (hu _))
      (fun j => hct _ (Subfield.subset_closure (Or.inl (he0 j))) (he2 j))
  have hc'F : c' ∈ C.FunctionSubfieldOver L := sum_mem fun i _ => by
    rw [Algebra.smul_def]; exact mul_mem (Subfield.subset_closure (Or.inr ⟨_, hu _, rfl⟩)) (hF0L _ (hg0 i))
  have hc'2 : c' ∈ P₂.1 := by
    exact sum_mem fun i _ => by rw [Algebra.smul_def]; exact P₂.1.mul_mem _ _ (P₂.2.1 _) (hg2 i)
  have hv1 : C.vl P₁ F * C.vl P₁ c' = C.vl P₁ b' := by
    rw [← value_mul_of_mem C hcj hun P₁ (hreg1 _ hF) (hreg1 _ hc'F), hrel]
  have hv2 : C.vl P₂ F * C.vl P₂ c' = C.vl P₂ b' := by
    rw [← value_mul_of_mem C hcj hun P₂ hF2 hc'2, hrel]
  rw [hvc', mul_one] at hv2
  have hne : C.vl P₁ c' ≠ 0 := by
    intro h0; rw [h0] at tc; exact one_ne_zero (to_unique s tc (ImplicitDifferentiationAtPlace.to_zero s))
  have eF : C.vl P₁ F = C.vl P₁ b' / C.vl P₁ c' := by rw [eq_div_iff hne, hv1]
  rw [eF, hv2, ← div_one (C.vl P₂ b')]
  exact to_div s tb tc one_ne_zero

end PadicSections.G
