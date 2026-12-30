import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
noncomputable section
open Classical Pointwise
namespace PadicSections.G.FunctionFieldLanglands.B2
open DoubleCosetMass
section
variable {G : Type} [Group G] {Om : Type} [Field Om] {Γ J Γ' J' : Subgroup G}

def StabilizerTranslateEquiv (x y : G) (hx : ∀ a, a ∈ Γ' ↔ x⁻¹ * a * x ∈ Γ) (hy : ∀ a, a ∈ J' ↔ y⁻¹ * a * y ∈ J) (g : G) :
    DoubleCosetMass.DoubleCosetStabilizer Γ' J' g ≃ DoubleCosetMass.DoubleCosetStabilizer Γ J (x⁻¹ * g * y) where
  toFun s := ⟨⟨x⁻¹ * s.1.1 * x, (hx _).1 s.1.2⟩, by
    have := (hy _).1 s.2
    convert this using 1
    group⟩
  invFun s := ⟨⟨x * s.1.1 * x⁻¹, (hx _).2 (by
    convert s.1.2 using 1
    group)⟩, (hy _).2 (by
    convert s.2 using 1
    group)⟩
  left_inv s := Subtype.ext (Subtype.ext (by simp [mul_assoc]))
  right_inv s := Subtype.ext (Subtype.ext (by simp [mul_assoc]))

theorem mem_iff_inv_mul_mul_mem {x : G} (hx : x ∈ Γ) (a : G) : a ∈ Γ ↔ x⁻¹ * a * x ∈ Γ := by
  rw [mul_mem_cancel_right hx, mul_mem_cancel_left (inv_mem hx)]

theorem card_doubleCoset_stabilizer_mul_mul (g γ : G) (hγ : γ ∈ Γ) (h : G) (hh : h ∈ J) :
    Nat.card (DoubleCosetMass.DoubleCosetStabilizer Γ J (γ * g * h)) = Nat.card (DoubleCosetMass.DoubleCosetStabilizer Γ J g) := by
  have := Nat.card_congr (StabilizerTranslateEquiv γ⁻¹ h (mem_iff_inv_mul_mul_mem (inv_mem hγ)) (mem_iff_inv_mul_mul_mem hh) g)
  rw [inv_inv] at this
  exact this.symm

theorem apply_doubleCoset_out_of_biInvariant {A : Type} (k : G → A) (hk : ∀ g, ∀ γ ∈ Γ, ∀ h ∈ J, k (γ * g * h) = k g) (g : G) :
    k (Quot.out (Quot.mk _ g : DoubleCosetMass.DoubleCosetQuotient₃ Γ J)) = k g := by
  have h0 : ∀ a b : G, (∃ γ ∈ Γ, ∃ h ∈ J, b = γ * a * h) → k a = k b := by
    rintro a b ⟨γ, hγ, h, hh, rfl⟩
    exact (hk a γ hγ h hh).symm
  exact congrArg (Quot.lift k h0) (Quot.out_eq (Quot.mk _ g : DoubleCosetMass.DoubleCosetQuotient₃ Γ J))

def DoubleCosetTranslateEquiv (x y : G) (hx : ∀ a, a ∈ Γ' ↔ x⁻¹ * a * x ∈ Γ) (hy : ∀ a, a ∈ J' ↔ y⁻¹ * a * y ∈ J) :
    DoubleCosetMass.DoubleCosetQuotient₃ Γ' J' ≃ DoubleCosetMass.DoubleCosetQuotient₃ Γ J :=
  Quot.congr ((Equiv.mulLeft x⁻¹).trans (Equiv.mulRight y)) (by
    intro a b
    simp only [Equiv.trans_apply, Equiv.coe_mulLeft, Equiv.coe_mulRight]
    constructor
    · rintro ⟨γ, hγ, h, hh, rfl⟩
      exact ⟨_, (hx _).1 hγ, _, (hy _).1 hh, by group⟩
    · rintro ⟨γ, hγ, h, hh, e⟩
      refine ⟨x * γ * x⁻¹, (hx _).2 (by simpa [mul_assoc] using hγ), y * h * y⁻¹,
        (hy _).2 (by simpa [mul_assoc] using hh), ?_⟩
      calc b = x * (x⁻¹ * b * y) * y⁻¹ := by group
        _ = _ := by rw [e]; group)

theorem doubleCosetTranslateEquiv_out (x y : G) (hx : ∀ a, a ∈ Γ' ↔ x⁻¹ * a * x ∈ Γ) (hy : ∀ a, a ∈ J' ↔ y⁻¹ * a * y ∈ J)
    {A : Type} (k : G → A) (hk : ∀ g, ∀ γ ∈ Γ, ∀ h ∈ J, k (γ * g * h) = k g) (c : DoubleCosetMass.DoubleCosetQuotient₃ Γ' J') :
    k (Quot.out (DoubleCosetTranslateEquiv x y hx hy c)) = k (x⁻¹ * Quot.out c * y) := by
  rw [← apply_doubleCoset_out_of_biInvariant k hk (x⁻¹ * Quot.out c * y)]
  congr 2
  conv_lhs => rw [← Quot.out_eq c]
  rfl

theorem finiteSupport_and_mass_translate (x y : G) (hx : ∀ a, a ∈ Γ' ↔ x⁻¹ * a * x ∈ Γ) (hy : ∀ a, a ∈ J' ↔ y⁻¹ * a * y ∈ J)
    (f : G → Om) (hf : DoubleCosetMass.HasFiniteDoubleCosetSupport Γ J f) : DoubleCosetMass.HasFiniteDoubleCosetSupport Γ' J' (fun g => f (x⁻¹ * g * y)) ∧
      DoubleCosetMass.ms Γ' J' (fun g => f (x⁻¹ * g * y)) = DoubleCosetMass.ms Γ J f := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro g γ hγ h hh
    have := hf.1 (x⁻¹ * g * y) _ ((hx _).1 hγ) _ ((hy _).1 hh)
    show f _ = f _
    rw [← this]
    congr 1
    group
  · refine (hf.2.1.preimage (DoubleCosetTranslateEquiv x y hx hy).injective.injOn).subset ?_
    intro c hc
    show f _ ≠ 0
    rw [doubleCosetTranslateEquiv_out x y hx hy f hf.1]
    exact hc
  · intro g hg
    have := hf.2.2 _ hg
    exact Finite.of_equiv _ (StabilizerTranslateEquiv x y hx hy g).symm
  · unfold DoubleCosetMass.ms
    refine Eq.trans ?_ (finsum_comp_equiv (DoubleCosetTranslateEquiv x y hx hy))
    refine finsum_congr fun c => ?_
    rw [doubleCosetTranslateEquiv_out x y hx hy f hf.1,
      doubleCosetTranslateEquiv_out x y hx hy (fun g => Nat.card (DoubleCosetMass.DoubleCosetStabilizer Γ J g)) card_doubleCoset_stabilizer_mul_mul,
      Nat.card_congr (StabilizerTranslateEquiv x y hx hy (Quot.out c))]

theorem finite_support_div_card_stabilizer {f : G → Om} (hf : DoubleCosetMass.HasFiniteDoubleCosetSupport Γ J f) : (Function.support fun c : DoubleCosetMass.DoubleCosetQuotient₃ Γ J =>
    f (Quot.out c) / (Nat.card (DoubleCosetMass.DoubleCosetStabilizer Γ J (Quot.out c)) : Om)).Finite :=
  hf.2.1.subset fun c hc h => hc (by simp only [h, zero_div])
end

theorem mass_properties_holds : DoubleCosetMass.M0 := by
  intro G Om _ _ _ Γ J f f' hf
  refine ⟨fun hf' => ⟨⟨?_, ?_, ?_⟩, ?_⟩, fun hf' => ⟨?_, ?_, ?_⟩, fun c => ?_, fun x y => ?_⟩
  · intro g γ hγ h hh
    simp only [Pi.add_apply, hf.1 g γ hγ h hh, hf'.1 g γ hγ h hh]
  · refine (hf.2.1.union hf'.2.1).subset fun c hc => ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at h
    exact hc (by simp [h.1, h.2])
  · intro g hg
    by_cases h : f g = 0
    · exact hf'.2.2 g fun h' => hg (by simp [h, h'])
    · exact hf.2.2 g h
  · unfold DoubleCosetMass.ms
    rw [← finsum_add_distrib (finite_support_div_card_stabilizer hf) (finite_support_div_card_stabilizer hf')]
    exact finsum_congr fun c => add_div _ _ _
  · intro g γ hγ h hh
    simp only [Pi.mul_apply, hf.1 g γ hγ h hh, hf' g γ hγ h hh]
  · exact hf.2.1.subset fun c hc => left_ne_zero_of_mul hc
  · exact fun g hg => hf.2.2 g (left_ne_zero_of_mul hg)
  · unfold DoubleCosetMass.ms
    have := (AddMonoidHom.mulLeft c).map_finsum (finite_support_div_card_stabilizer hf)
    refine Eq.trans ?_ this.symm
    exact finsum_congr fun d => mul_div_assoc _ _ _
  · refine finiteSupport_and_mass_translate x y (fun a => ?_) (fun a => ?_) f hf <;>
      simp [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
end PadicSections.G.FunctionFieldLanglands.B2
