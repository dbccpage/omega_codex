import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part06

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion.C
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv LL dm IsRiemannGenus)
open scoped Classical IntermediateField
section
variable {k : Type} [Field k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
theorem exists_function_with_single_pole (V : Place k F) : ∃ f : F, ord V f < 0 ∧ ∀ Q : Place k F, Q ≠ V → 0 ≤ ord Q f := by
  obtain ⟨γ, hγ, -⟩ := riemann (k := k) (F := F)
  set D : Dv k F := Finsupp.single V (max γ 0 + 1) with hD
  have h1 := hγ D
  rw [deg_single] at h1
  have h2 : 1 < Module.finrank k (RiemannRochSubmodule₅ D) := by
    rw [← riemannRochDim_eq_finrank]
    have : (2 : ℤ) ≤ dm k (LL D) := by omega
    omega
  have hnle : ¬ RiemannRochSubmodule₅ D ≤ k ∙ (1 : F) := fun hle => by
    have := Submodule.finrank_mono hle
    rw [finrank_span_singleton one_ne_zero] at this
    omega
  obtain ⟨f, hfL, hfK⟩ := SetLike.not_le_iff_exists.mp hnle
  have hf0 : f ≠ 0 := fun h => hfK (h ▸ (k ∙ (1 : F)).zero_mem)
  have hf := ((mem_riemannRochSpace D f).mp hfL).resolve_left hf0
  have hQ : ∀ Q : Place k F, Q ≠ V → 0 ≤ ord Q f := fun Q hQ => by
    have h3 := hf Q
    rw [hD, Finsupp.single_apply, if_neg (Ne.symm hQ), neg_zero] at h3
    exact h3
  refine ⟨f, not_le.1 fun hV => ?_, hQ⟩
  obtain ⟨c, hc⟩ := const_of_regular (fun Q => if h : Q = V then (by rw [h]; exact hV) else hQ Q h)
  exact hfK (by rw [hc, Algebra.algebraMap_eq_smul_one]; exact (k ∙ (1 : F)).smul_mem c (Submodule.mem_span_singleton_self 1))
variable {F' : Type} [Field F'] [Algebra (RatFunc k) F'] [FiniteDimensional (RatFunc k) F'] [Algebra k F'] [IsScalarTower k (RatFunc k) F']
section
variable {ψ : F →ₐ[k] F'} {τ : Place k F'} {V : Place k F} (h : ∀ a, ψ a ∈ τ.1 ↔ a ∈ V.1) {t : F} (ht : IsUnif V t)
include h ht
theorem one_le_ord_map_uniformizer : 1 ≤ ord τ (ψ t) := by
  have h1 : 0 ≤ ord τ (ψ t) := by
    rw [← mem_iff_ord, h, mem_iff_ord, ord_unif V ht]; norm_num
  have h2 : ¬ 0 ≤ ord τ (ψ t)⁻¹ := by
    rw [← map_inv₀, ← mem_iff_ord, h, mem_iff_ord, ord_inv, ord_unif V ht]; norm_num
  rw [ord_inv] at h2
  omega
theorem ord_map_eq_ord_mul_ramificationIndex (f : F) : ord τ (ψ f) = ord V f * ord τ (ψ t) := by
  by_cases hf : f = 0
  · subst hf; simp [ord_zero]
  have htn : t ^ ord V f ≠ 0 := zpow_ne_zero _ ht.1
  have hu0 : f / t ^ ord V f ≠ 0 := div_ne_zero hf htn
  have hou : ord V (f / t ^ ord V f) = 0 := by
    rw [ord_div V hf htn, ord_zpow, ord_unif V ht]; ring
  have hm1 : ψ (f / t ^ ord V f) ∈ τ.1 := (h _).2 (by rw [mem_iff_ord, hou])
  have hm2 : ψ (f / t ^ ord V f)⁻¹ ∈ τ.1 := (h _).2 (by rw [mem_iff_ord, ord_inv, hou]; norm_num)
  rw [mem_iff_ord] at hm1 hm2
  rw [map_inv₀, ord_inv] at hm2
  have hfu : ψ f = ψ (f / t ^ ord V f) * ψ t ^ ord V f := by rw [← map_zpow₀, ← map_mul, div_mul_cancel₀ _ htn]
  rw [hfu, ord_mul τ ((_root_.map_ne_zero ψ).2 hu0) (zpow_ne_zero _ ((_root_.map_ne_zero ψ).2 ht.1)), ord_zpow]
  omega
end
theorem exists_place_below₂ (ψ : F →ₐ[k] F') (τ : Place k F') : ∃ V : Place k F, ∀ a, ψ a ∈ τ.1 ↔ a ∈ V.1 := by
  refine ⟨⟨τ.1.comap ψ.toRingHom, fun c => ?_, fun o => ?_⟩, fun a => Iff.rfl⟩
  · show ψ (algebraMap k F c) ∈ τ.1
    rw [ψ.commutes]; exact τ.2.1 c
  · have all : ∀ a, ψ a ∈ τ.1 := fun a => show a ∈ τ.1.comap ψ.toRingHom from o ▸ ValuationSubring.mem_top a
    obtain ⟨f, hf⟩ := exists_transcendental_functionField (k := k) (F := F)
    obtain ⟨c, hc⟩ := exists_value_thm τ (all f)
    have e : ψ f - algebraMap k F' c = ψ (f - algebraMap k F c) := by rw [map_sub, ψ.commutes]
    have n0 : f - algebraMap k F c ≠ 0 := fun z => hf (by rw [sub_eq_zero.1 z]; exact isAlgebraic_algebraMap c)
    rw [e, val_lt_one_iff] at hc
    have h1 := hc.resolve_left ((_root_.map_ne_zero ψ).2 n0)
    have h2 := (mem_iff_ord τ _).1 (all (f - algebraMap k F c)⁻¹)
    rw [map_inv₀, ord_inv] at h2
    omega
theorem finrank_adjoin_map_eq_mul_finrank_fieldRange (ψ : F →ₐ[k] F') (f : F) : Module.finrank k⟮ψ f⟯ F' = Module.finrank k⟮f⟯ F * Module.finrank ψ.fieldRange F' := by
  letI := ψ.toRingHom.toAlgebra
  haveI : IsScalarTower k F F' := IsScalarTower.of_algebraMap_eq fun c => (ψ.commutes c).symm
  have e1 : Module.finrank ψ.fieldRange F' = Module.finrank F F' :=
    (Algebra.finrank_eq_of_equiv_equiv (AlgEquiv.ofInjectiveField ψ).toRingEquiv (RingEquiv.refl F') (by ext x; rfl)).symm
  rw [e1, Module.finrank_mul_finrank k⟮f⟯ F F']
  have heq : k⟮ψ f⟯ = (k⟮f⟯).map ψ := by rw [IntermediateField.adjoin_map, Set.image_singleton]
  rw [heq]
  exact (Algebra.finrank_eq_of_equiv_equiv (IntermediateField.equivMap k⟮f⟯ ψ).toRingEquiv (RingEquiv.refl F') (by ext x; rfl)).symm
theorem finsum_ramificationIndex_eq_finrank_fieldRange (ψ : F →ₐ[k] F') (V : Place k F) {t : F} (ht : IsUnif V t) :
    {τ : Place k F' | ∀ a, ψ a ∈ τ.1 ↔ a ∈ V.1}.Finite ∧ Module.finrank ψ.fieldRange F' ≠ 0 ∧
    ∑ᶠ τ ∈ {τ : Place k F' | ∀ a, ψ a ∈ τ.1 ↔ a ∈ V.1}, ord τ (ψ t) = Module.finrank ψ.fieldRange F' := by
  set S := {τ : Place k F' | ∀ a, ψ a ∈ τ.1 ↔ a ∈ V.1} with hS
  obtain ⟨f, hfV, hfQ⟩ := exists_function_with_single_pole V
  have hord : ∀ τ : Place k F', max 0 (-ord τ (ψ f)) = S.indicator (fun τ => -ord V f * ord τ (ψ t)) τ := by
    intro τ
    rw [Set.indicator_apply]
    by_cases h : τ ∈ S
    · rw [if_pos h, ord_map_eq_ord_mul_ramificationIndex h ht f]
      have := one_le_ord_map_uniformizer h ht
      rw [max_eq_right (by nlinarith)]
      ring
    · rw [if_neg h]
      obtain ⟨V₁, h₁⟩ := exists_place_below₂ ψ τ
      obtain ⟨s, hs⟩ := exists_isUnif_thm V₁
      rw [ord_map_eq_ord_mul_ramificationIndex h₁ hs f]
      have := hfQ V₁ fun h' => h (show ∀ a, ψ a ∈ τ.1 ↔ a ∈ V.1 from fun a => h' ▸ h₁ a)
      have := one_le_ord_map_uniformizer h₁ hs
      exact max_eq_left (by nlinarith)
  have hfin : S.Finite := (ord_finite (k := k) (F := F') (ψ f)).subset fun τ hτ => by
    simp only [Function.mem_support]
    rw [ord_map_eq_ord_mul_ramificationIndex hτ ht f]
    have := one_le_ord_map_uniformizer hτ ht
    exact mul_ne_zero (by omega) (by omega)
  have htr : Transcendental k f := fun halg => by
    obtain ⟨c, hc⟩ := const_of_algebraic halg
    rw [hc, ord_const] at hfV
    omega
  have inj : Function.Injective ψ := ψ.toRingHom.injective
  have htr' : Transcendental k (ψ f) := fun halg => htr ((isAlgebraic_algHom_iff ψ inj).mp halg)
  obtain ⟨-, hpr⟩ := finrank_eq_deg_poleDivisor₂ (k := k) (F := F) htr
  obtain ⟨fd, hpr'⟩ := finrank_eq_deg_poleDivisor₂ (k := k) (F := F') htr'
  rw [deg_poleDivisor_eq_finsum] at hpr hpr'
  have hpr1 : (Module.finrank k⟮f⟯ F : ℤ) = -ord V f := by
    rw [hpr, finsum_eq_single _ V (fun Q hQ => by have := hfQ Q hQ; exact max_eq_left (by omega))]
    exact max_eq_right (by omega)
  have hpr2 : (Module.finrank k⟮ψ f⟯ F' : ℤ) = -ord V f * ∑ᶠ τ ∈ S, ord τ (ψ t) := by
    rw [hpr', finsum_congr hord, ← finsum_mem_def, finsum_mem_eq_finite_toFinset_sum _ hfin, finsum_mem_eq_finite_toFinset_sum _ hfin, Finset.mul_sum]
  have h3 : -ord V f * ∑ᶠ τ ∈ S, ord τ (ψ t) = -ord V f * (Module.finrank ψ.fieldRange F' : ℤ) := by
    rw [← hpr2, finrank_adjoin_map_eq_mul_finrank_fieldRange, Nat.cast_mul, hpr1]
  refine ⟨hfin, fun z => ?_, mul_left_cancel₀ (by omega) h3⟩
  have := Module.finrank_pos (R := k⟮ψ f⟯) (M := F')
  rw [finrank_adjoin_map_eq_mul_finrank_fieldRange, z, mul_zero] at this
  exact lt_irrefl _ this
theorem finsum_pullback_eq_finrank_mul_finsum₂ (ψ : F →ₐ[k] F') (π : Place k F' → Place k F) (hπ : ∀ τ a, ψ a ∈ τ.1 ↔ a ∈ (π τ).1) (u : Place k F → F) (hu : ∀ V, IsUnif V (u V))
    (g : Place k F → ℤ) (hg : (Function.support g).Finite) : (Function.support fun τ : Place k F' => g (π τ) * ord τ (ψ (u (π τ)))).Finite ∧
      ∑ᶠ τ : Place k F', g (π τ) * ord τ (ψ (u (π τ))) = (Module.finrank ψ.fieldRange F' : ℤ) * ∑ᶠ V : Place k F, g V := by
  have exists_place_above₆ := fun V : Place k F => finsum_ramificationIndex_eq_finrank_fieldRange ψ V (hu V)
  have hπV : ∀ τ V, (∀ a, ψ a ∈ τ.1 ↔ a ∈ V.1) → π τ = V := fun τ V h => Subtype.ext (SetLike.ext fun a => (hπ τ a).symm.trans (h a))
  let fib : Place k F → Finset (Place k F') := fun V => (exists_place_above₆ V).1.toFinset
  have mfib : ∀ V τ, τ ∈ fib V ↔ ∀ a, ψ a ∈ τ.1 ↔ a ∈ V.1 := fun V τ => Set.Finite.mem_toFinset _
  have hsupp : (Function.support fun τ => g (π τ) * ord τ (ψ (u (π τ)))) ⊆ ↑(hg.toFinset.biUnion fib) := by
    intro τ hτ
    simp only [Function.mem_support] at hτ
    rw [Finset.mem_coe, Finset.mem_biUnion]
    exact ⟨π τ, (Set.Finite.mem_toFinset _).2 (left_ne_zero_of_mul hτ), (mfib _ _).2 (hπ τ)⟩
  refine ⟨(Finset.finite_toSet _).subset hsupp, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_biUnion]
  · rw [finsum_eq_sum_of_support_subset g (s := hg.toFinset) (fun V hV => by rw [Finset.mem_coe, Set.Finite.mem_toFinset]; exact hV), Finset.mul_sum]
    refine Finset.sum_congr rfl fun V _ => ?_
    have h1 : ∀ τ ∈ fib V, g (π τ) * ord τ (ψ (u (π τ))) = g V * ord τ (ψ (u V)) := fun τ hτ => by rw [hπV τ V ((mfib _ _).1 hτ)]
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, ← (exists_place_above₆ V).2.2, finsum_mem_eq_finite_toFinset_sum _ (exists_place_above₆ V).1, mul_comm]
  · intro V₁ _ V₂ _ hne
    show Disjoint (fib V₁) (fib V₂)
    rw [Finset.disjoint_left]
    intro τ h1 h2
    exact hne ((hπV τ V₁ ((mfib _ _).1 h1)).symm.trans (hπV τ V₂ ((mfib _ _).1 h2)))
end
theorem curvePullbackStatement_holds : CurvePullbackStatement := by
  intro k _ _ Y T
  refine ⟨fun ψ => ?_, fun m u hu => ?_⟩
  · choose π hπ using exists_place_below₂ (F := Y.F) (F' := T.F) ψ
    exact ⟨⟨ψ, π, hπ⟩, rfl⟩
  · have one := fun V => finsum_ramificationIndex_eq_finrank_fieldRange m.ψ V (hu V)
    refine ⟨fun V => ?_, (one (Classical.choice exists_place)).2.1, fun τ a => ⟨by have := one_le_ord_map_uniformizer (m.ov τ) (hu _); omega, ord_map_eq_ord_mul_ramificationIndex (m.ov τ) (hu _) a⟩, fun E => ?_⟩
    · by_contra hn
      have he : {τ : Place k T.F | ∀ a, m.ψ a ∈ τ.1 ↔ a ∈ V.1} = ∅ :=
        Set.eq_empty_of_forall_notMem fun τ hτ => hn ⟨τ, Subtype.ext (SetLike.ext fun a => (m.ov τ a).symm.trans (hτ a))⟩
      have h := (one V).2.2
      rw [he, finsum_mem_empty] at h
      exact (one V).2.1 (by exact_mod_cast h.symm)
    · obtain ⟨fs, sm⟩ := finsum_pullback_eq_finrank_mul_finsum₂ m.ψ m.π m.ov u hu E E.finite_support
      refine ⟨Finsupp.ofSupportFinite _ fs, fun τ => rfl, ?_⟩
      rw [deg_eq_finsum, deg_eq_finsum]
      exact sm
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
