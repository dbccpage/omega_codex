import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.RRegular2
open RingTheory.Sequence Submodule
open scoped Pointwise

variable {A : Type} [CommRing A]

noncomputable def kerQuotEquiv {F M : Type} [AddCommGroup F] [Module A F] [AddCommGroup M] [Module A M]
    (g : F →ₗ[A] M) (hg : Function.Surjective g) (x : A) (hx : IsSMulRegular M x) :
    QuotSMulTop x (LinearMap.ker g) ≃ₗ[A] LinearMap.ker (QuotSMulTop.map x g) := by
  let φ : LinearMap.ker g →ₗ[A] LinearMap.ker (QuotSMulTop.map x g) :=
    LinearMap.codRestrict _ ((x • (⊤ : Submodule A F)).mkQ.comp (LinearMap.ker g).subtype) (by
      intro k
      simp only [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
        Submodule.mkQ_apply]
      rw [QuotSMulTop.map_apply_mk, LinearMap.mem_ker.mp k.2, Submodule.Quotient.mk_zero])
  have hφ : x • (⊤ : Submodule A (LinearMap.ker g)) ≤ LinearMap.ker φ := by
    intro k hk
    obtain ⟨b, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hk
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    simp only [φ, LinearMap.codRestrict_apply, LinearMap.coe_comp, Function.comp_apply,
      Submodule.coe_subtype, Submodule.mkQ_apply, ZeroMemClass.coe_zero, Submodule.coe_smul]
    rw [Submodule.Quotient.mk_eq_zero]
    exact (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨b, Submodule.mem_top, rfl⟩
  refine LinearEquiv.ofBijective (Submodule.liftQ _ φ hφ) ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro q hq
    induction q using Submodule.Quotient.induction_on with
    | H k =>
    rw [LinearMap.mem_ker, Submodule.liftQ_apply] at hq
    have h1 : ((k : F) : F) ∈ x • (⊤ : Submodule A F) := by
      rw [← Submodule.Quotient.mk_eq_zero]
      have := congrArg Subtype.val hq
      simpa [φ] using this
    obtain ⟨f, _, hf⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp h1
    have hgf : g f = 0 := by
      apply hx
      simp only [smul_zero]
      rw [← map_smul, hf]
      exact LinearMap.mem_ker.mp k.2
    rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
    refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨⟨f, LinearMap.mem_ker.mpr hgf⟩,
      Submodule.mem_top, ?_⟩
    apply Subtype.ext
    simp [hf]
  · rintro ⟨y, hy⟩
    induction y using Submodule.Quotient.induction_on with
    | H f =>
    rw [LinearMap.mem_ker, QuotSMulTop.map_apply_mk, Submodule.Quotient.mk_eq_zero] at hy
    obtain ⟨m, _, hm⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hy
    obtain ⟨f₁, rfl⟩ := hg m
    have hk : f - x • f₁ ∈ LinearMap.ker g := by
      rw [LinearMap.mem_ker, map_sub, map_smul, hm, sub_self]
    refine ⟨Submodule.Quotient.mk ⟨f - x • f₁, hk⟩, ?_⟩
    rw [Submodule.liftQ_apply]
    apply Subtype.ext
    simp only [φ, LinearMap.codRestrict_apply, LinearMap.coe_comp, Function.comp_apply,
      Submodule.coe_subtype, Submodule.mkQ_apply]
    rw [Submodule.Quotient.eq]
    simp only [sub_sub_cancel_left]
    exact Submodule.neg_mem _ ((Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
      ⟨f₁, Submodule.mem_top, rfl⟩)

theorem quotSMulTop_map_surjective {F M : Type} [AddCommGroup F] [Module A F] [AddCommGroup M]
    [Module A M] (g : F →ₗ[A] M) (hg : Function.Surjective g) (x : A) :
    Function.Surjective (QuotSMulTop.map x g) := by
  intro y
  induction y using Submodule.Quotient.induction_on with
  | H m =>
  obtain ⟨f, rfl⟩ := hg m
  exact ⟨Submodule.Quotient.mk f, QuotSMulTop.map_apply_mk _ _ _⟩

theorem isWeaklyRegular_ker : ∀ (l : List A) {F M : Type} [AddCommGroup F] [Module A F]
    [AddCommGroup M] [Module A M] (g : F →ₗ[A] M), Function.Surjective g →
    IsWeaklyRegular F l → IsWeaklyRegular M l.dropLast → IsWeaklyRegular (LinearMap.ker g) l
  | [], _, _, _, _, _, _, _, _, _, _ => IsWeaklyRegular.nil _ _
  | x :: rest, F, M, _, _, _, _, g, hg, hF, hM => by
    rw [isWeaklyRegular_cons_iff] at hF ⊢
    refine ⟨?_, ?_⟩
    · intro a b h
      exact Subtype.ext (hF.1 (congrArg Subtype.val h))
    · rcases eq_or_ne rest [] with hr | hr
      · subst hr; exact IsWeaklyRegular.nil _ _
      rw [List.dropLast_cons_of_ne_nil hr, isWeaklyRegular_cons_iff] at hM
      have ih := isWeaklyRegular_ker rest (QuotSMulTop.map x g)
        (quotSMulTop_map_surjective g hg x) hF.2 hM.2
      exact (LinearEquiv.isWeaklyRegular_congr (kerQuotEquiv g hg x hM.1) rest).mpr ih

end ArtinAllFieldsProofs.RRegular2
