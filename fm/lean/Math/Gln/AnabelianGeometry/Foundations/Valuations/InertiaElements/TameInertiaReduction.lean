import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProjectiveLineHomomorphism.InertiaCorrespondence
import Gln.AnabelianGeometry.Foundations.FieldTheory.FunctionFieldGaloisGroup.Statements

noncomputable section

namespace PadicSections
namespace G

def RatFuncProRFixesAtMostOnePlace : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (r : ℕ), r.Prime → r ≠ p →
    ProRFixesAtMostOnePlace (RatFunc (ZMod p)) (HE.Cl (RatFunc (ZMod p))) r

def InertiaGroupClosed : Prop :=
  ∀ (C : Type) [Field C] (w : ValuationSubring (HE.Cl C)) (g : HE.GK C), HE.InertAt g w →
    ∀ y ∈ closure (Subgroup.zpowers g : Set (HE.GK C)), HE.InertAt y w

def TameInertiaProperty : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F K' : Type) [Field F] [Finite F] [CharP F p] [Field K']
    [Algebra F K'], B.IsFunField F K' → ∀ (r r' : ℕ) (s : ValuationSubring (HE.Cl K'))
    (ta ta' : HE.GK K'), r.Prime → r'.Prime → r ≠ p → r' ≠ p → HE.IsProLElement r ta → HE.InertAt ta s →
    (∀ x, HE.InertAt x s → HE.IsProLElement r x → ∃ g, HE.InertAt g s ∧
      g * x * g⁻¹ ∈ closure (Subgroup.zpowers ta : Set (HE.GK K'))) →
    HE.IsProLElement r' ta' → HE.InertAt ta' s → ∃ h, HE.InertAt h s ∧
      (h⁻¹ * ta' * h) * ta * (h⁻¹ * ta' * h)⁻¹ ∈ closure (Subgroup.zpowers ta : Set (HE.GK K'))

namespace ProPrimeInertiaAction

variable {E : Type} [Field E]

theorem act_mul (g k : HE.GK E) (W : ValuationSubring (HE.Cl E)) :
    HE.act (g * k) W = HE.act g (HE.act k W) := by
  ext x; simp [HE.act, ValuationSubring.mem_comap]; rfl

theorem act_one (W : ValuationSubring (HE.Cl E)) : HE.act 1 W = W := by
  ext x; simp [HE.act, ValuationSubring.mem_comap]; rfl

theorem act_of_keeps (g : HE.GK E) (W : ValuationSubring (HE.Cl E))
    (h : ∀ a, g a ∈ W ↔ a ∈ W) : HE.act g W = W := by
  ext x
  simp only [HE.act, ValuationSubring.mem_comap]
  have := h (g.symm x)
  simp only [AlgEquiv.apply_symm_apply] at this
  exact this.symm

theorem ne_top (y : HE.GK E) (W : ValuationSubring (HE.Cl E)) (hy : y ≠ 1)
    (hi : HE.InertAt y W) : W ≠ ⊤ := by
  rintro rfl
  apply hy
  ext a
  have h1 := hi.2 a (ValuationSubring.mem_top a)
  have h2 := (ValuationSubring.valuation_lt_one_iff (⊤ : ValuationSubring (HE.Cl E))
    ⟨y a - a, ValuationSubring.mem_top _⟩).2 h1
  have hd : y a - a = 0 := by
    by_contra hne
    apply (IsLocalRing.mem_maximalIdeal _).1 h2
    refine ⟨⟨⟨y a - a, ValuationSubring.mem_top _⟩, ⟨(y a - a)⁻¹, ValuationSubring.mem_top _⟩,
      ?_, ?_⟩, rfl⟩
    · ext; simp [mul_inv_cancel₀ hne]
    · ext; simp [inv_mul_cancel₀ hne]
  simpa [sub_eq_zero] using hd

theorem act_top (g : HE.GK E) : HE.act g ⊤ = ⊤ := by
  ext x; simp [HE.act]

theorem proL_map {C : Type} [Field C] (f : HE.GK E →* HE.GK C) (hf : Continuous f) (r : ℕ)
    (x : HE.GK E) (hx : HE.IsProLElement r x) : HE.IsProLElement r (f x) := by
  intro N hN
  obtain ⟨a, ha⟩ := hx (N.comap f) (hN.preimage hf)
  exact ⟨a, by simpa [map_pow] using ha⟩

theorem proL_conj (r : ℕ) (g x : HE.GK E) (hx : HE.IsProLElement r x) : HE.IsProLElement r (g * x * g⁻¹) := by
  have := proL_map (MulAut.conj g).toMonoidHom
    (show Continuous (fun y : HE.GK E => g * y * g⁻¹) from
      (continuous_const.mul continuous_id).mul continuous_const) r x hx
  simpa using this

theorem isProPrimeElement_of_proL (r : ℕ) (g : HE.GK E) (h : HE.IsProLElement r g) :
    IsProPrimeElement (E := E) (A := HE.Cl E) r g := by
  intro a
  have hint : IsIntegral E a := Algebra.IsIntegral.isIntegral a
  have := IntermediateField.adjoin.finiteDimensional hint
  obtain ⟨n, hn⟩ := h (IntermediateField.adjoin E {a}).fixingSubgroup
    (IntermediateField.fixingSubgroup_isOpen _)
  exact ⟨n, (IntermediateField.mem_fixingSubgroup_iff _ _).1 hn a
    (IntermediateField.mem_adjoin_simple_self E a)⟩

end ProPrimeInertiaAction

open ProPrimeInertiaAction in
theorem inertialPairUniqueUpToInertia_of_tameInertia (hN : RatFuncProRFixesAtMostOnePlace) (hC : InertiaGroupClosed) (hT : TameInertiaProperty) : InertialPairUniqueUpToInertia := by
  intro p l _ hl hpl F K' _ _ _ _ _ hK th a hin r r' s W W' hr hr' hrp hrp' h1 h2
  obtain ⟨ta, ph, n, hta, hits, hsyl, hne, hiW, -, -⟩ := h1
  obtain ⟨ta', ph', n', hta', hits', -, hne', hiW', -, -⟩ := h2
  obtain ⟨h, hh, hu⟩ := hT p F K' hK r r' s ta ta' hr hr' hrp hrp' hta hits hsyl hta' hits'
  set u := h⁻¹ * ta' * h with hudef
  clear_value u
  have hz : HE.InertAt (th (u * ta * u⁻¹)) W := by
    apply hC _ W (th ta) hiW
    have h3 : th (u * ta * u⁻¹) ∈ th '' closure (Subgroup.zpowers ta : Set (HE.GK K')) :=
      ⟨_, hu, rfl⟩
    refine closure_mono ?_ (image_closure_subset_closure_image hin.cont h3)
    rintro _ ⟨y, ⟨k, rfl⟩, rfl⟩
    exact ⟨k, by simp⟩
  have hzdef : th (u * ta * u⁻¹) = th u * th ta * (th u)⁻¹ := by simp [map_mul, map_inv]
  have hz1 : th (u * ta * u⁻¹) ≠ 1 := by
    intro h0
    apply hne
    rw [hzdef] at h0
    calc th ta = (th u)⁻¹ * (th u * th ta * (th u)⁻¹) * th u := by group
      _ = 1 := by rw [h0]; group
  have hWt : W ≠ ⊤ := ne_top _ _ hne hiW
  have hW'' : HE.act (th u) W ≠ ⊤ := by
    intro h0; apply hWt
    have := congrArg (HE.act (th u)⁻¹) h0
    rwa [← act_mul, inv_mul_cancel, act_one, act_top] at this
  have fixW : HE.act (th ta) W = W := act_of_keeps _ _ hiW.1
  have e1 : HE.act (th (u * ta * u⁻¹)) W = W := act_of_keeps _ _ hz.1
  have e2 : HE.act (th (u * ta * u⁻¹)) (HE.act (th u) W) = HE.act (th u) W := by
    rw [hzdef, act_mul, act_mul, ← act_mul (th u)⁻¹ (th u), inv_mul_cancel, act_one, fixW]
  have hpr : IsProPrimeElement (E := RatFunc (ZMod p)) (A := HE.Cl (RatFunc (ZMod p))) r
      (th (u * ta * u⁻¹)) :=
    isProPrimeElement_of_proL _ _ (proL_map th hin.cont _ _ (proL_conj _ _ _ hta))
  have hWeq : W = HE.act (th u) W := hN p r hr hrp _ hz1 hpr W _ hWt hW'' e1 e2
  have hu1 : th u ≠ 1 := by
    intro h0; apply hne'
    rw [hudef, map_mul, map_mul, map_inv] at h0
    calc th ta' = th h * ((th h)⁻¹ * th ta' * th h) * (th h)⁻¹ := by group
      _ = 1 := by rw [h0]; group
  have hpr' : IsProPrimeElement (E := RatFunc (ZMod p)) (A := HE.Cl (RatFunc (ZMod p))) r' (th u) := by
    refine isProPrimeElement_of_proL _ _ (proL_map th hin.cont _ _ ?_)
    rw [hudef]
    simpa using proL_conj r' h⁻¹ ta' hta'
  have hW't : W' ≠ ⊤ := ne_top _ _ hne' hiW'
  have hV : HE.act (th h)⁻¹ W' ≠ ⊤ := by
    intro h0; apply hW't
    have := congrArg (HE.act (th h)) h0
    rwa [← act_mul, mul_inv_cancel, act_one, act_top] at this
  have fixW' : HE.act (th ta') W' = W' := act_of_keeps _ _ hiW'.1
  have f2 : HE.act (th u) (HE.act (th h)⁻¹ W') = HE.act (th h)⁻¹ W' := by
    rw [hudef, map_mul, map_mul, map_inv, act_mul, act_mul, ← act_mul (th h) (th h)⁻¹,
      mul_inv_cancel, act_one, fixW']
  have := hN p r' hr' hrp' _ hu1 hpr' W _ hWt hV hWeq.symm f2
  refine ⟨h, hh, ?_⟩
  rw [this, ← act_mul, mul_inv_cancel, act_one]

end G
end PadicSections
