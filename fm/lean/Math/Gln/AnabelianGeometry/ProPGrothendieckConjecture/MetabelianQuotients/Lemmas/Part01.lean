import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MetabelianQuotients.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFieldTheorems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.Main

noncomputable section
namespace ProPGrothendieck.MetabelianQuotients
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch IntermediateField
open AbsoluteGrothendieck.L0 (Qb)
section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  {M : Type} [Field M] [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]

theorem span_eq_WS_zero_of_coe_eq_WW {m : ℕ} {g : Fin m → M} (hs : (Submodule.span k (Set.range g) : Set M) = WW (0 : Dv k M)) :
    Submodule.span k (Set.range g) = FormSubspaceOfDivisor (0 : Dv k M) := by
  rw [FormSubspaceOfDivisor, ← hs, Submodule.span_eq]

theorem mem_of_canonical_ratios_and_derivs_mem (hg : 2 ≤ gen k M) {m : ℕ} {g : Fin m → M}
    (hs : (Submodule.span k (Set.range g) : Set M) = WW (0 : Dv k M)) (E : IntermediateField k M)
    (h1 : ∀ a b, g a / g b ∈ E) (h2 : ∀ j a b, dx k M (g a / g b) / g j ∈ E) (z : M) : z ∈ E := by
  obtain ⟨b, hb⟩ : ∃ b, g b ≠ 0 := by
    by_contra h
    push Not at h
    have a1 : FormSubspaceOfDivisor (0 : Dv k M) = ⊥ := by
      rw [← span_eq_WS_zero_of_coe_eq_WW hs, Submodule.span_eq_bot]
      rintro _ ⟨j, rfl⟩
      exact h j
    rw [gen, dm_WW_eq_finrank_WS, a1, finrank_bot] at hg
    omega
  have key : ∀ u ∈ WW (0 : Dv k M), u / g b ∈ E ∧ dx k M (u / g b) / g b ∈ E := by
    intro u hu
    rw [← hs] at hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact ⟨h1 j b, h2 b j b⟩
    | zero => simp
    | add x y _ _ hx hy =>
      rw [add_div, map_add, add_div]
      exact ⟨add_mem hx.1 hy.1, add_mem hx.2 hy.2⟩
    | smul c x _ hx =>
      rw [smul_div_assoc, Derivation.map_smul, smul_div_assoc]
      exact ⟨E.smul_mem hx.1, E.smul_mem hx.2⟩
  refine (?_ : ⊤ ≤ E) mem_top
  rw [← canonicalRatiosGenerate_holds₂ k M hg, adjoin_le_iff]
  rintro _ (⟨u, hu, w, hw, rfl⟩ | ⟨f, hf, _, ⟨u, hu, w, hw, rfl⟩, rfl⟩)
  · rw [← div_div_div_cancel_right₀ hb]
    exact div_mem (key u hu).1 (key w hw).1
  · rw [← div_div_div_cancel_right₀ hb, ← div_div_div_cancel_right₀ hb u w, Derivation.leibniz_div]
    refine div_mem (key f hf).1 ?_
    simp only [smul_eq_mul]
    rw [mul_div_assoc, sub_div, mul_div_assoc, mul_div_assoc]
    exact mul_mem (pow_mem (inv_mem (key w hw).1) _)
      (sub_mem (mul_mem (key w hw).1 (key u hu).2) (mul_mem (key u hu).1 (key w hw).2))

theorem hom_ext_of_canonical_ratios_and_derivs (hg : 2 ≤ gen k M) {m : ℕ} {g : Fin m → M}
    (hs : (Submodule.span k (Set.range g) : Set M) = WW (0 : Dv k M)) {Ω : Type} [Field Ω] [Algebra k Ω]
    (φ φ' : M →ₐ[k] Ω) (h1 : ∀ a b, φ (g a / g b) = φ' (g a / g b))
    (h2 : ∀ j a b, φ (dx k M (g a / g b) / g j) = φ' (dx k M (g a / g b) / g j)) : φ = φ' :=
  AlgHom.ext fun z => mem_of_canonical_ratios_and_derivs_mem hg hs ((RingHom.eqLocusField (φ : M →+* Ω) (φ' : M →+* Ω)).toIntermediateField
    fun s => (φ.commutes s).trans (φ'.commutes s).symm) h1 h2 z

theorem exists_dx_canonical_ratio_ne_zero (hg : 2 ≤ gen k M) {m : ℕ} {g : Fin m → M}
    (hs : (Submodule.span k (Set.range g) : Set M) = WW (0 : Dv k M)) : ∃ a b, dx k M (g a / g b) ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨c, hc⟩ := mem_bot.1 (mem_of_canonical_ratios_and_derivs_mem hg hs ⊥ (fun a b => by
    obtain ⟨c, hc⟩ := exists_const_of_dx_eq_zero (h a b)
    exact mem_bot.2 ⟨c, hc.symm⟩) (fun j a b => by rw [h, zero_div]; exact zero_mem _)
    (algebraMap (RatFunc k) M RatFunc.X))
  have h1 := dx_algebraMap_ratFunc_X (k := k) (F := M)
  rw [← hc, Derivation.map_algebraMap] at h1
  exact zero_ne_one h1

theorem exists_linearIndependent_span_eq_two_le {m : ℕ} (g : Fin m → M) (h2 : 2 ≤ Module.finrank k (Submodule.span k (Set.range g))) :
    ∃ (r : ℕ) (f : Fin (r + 1) → M), 1 ≤ r ∧ LinearIndependent k f ∧
      Submodule.span k (Set.range f) = Submodule.span k (Set.range g) := by
  have : FiniteDimensional k (Submodule.span k (Set.range g)) := FiniteDimensional.span_of_finite _ (Set.finite_range g)
  obtain ⟨r, hr⟩ : ∃ r, Module.finrank k (Submodule.span k (Set.range g)) = r + 1 :=
    ⟨_, (Nat.sub_add_cancel (by omega)).symm⟩
  let B := Module.finBasisOfFinrankEq k _ hr
  refine ⟨r, (Submodule.subtype _) ∘ B, by omega, B.linearIndependent.map' _ (Submodule.ker_subtype _), ?_⟩
  rw [Set.range_comp, Submodule.span_image, B.span_eq, Submodule.map_subtype_top]

theorem sysDeg_canonical_eq_two_mul_genus_sub_two (hg : 1 ≤ gen k M) {r : ℕ} (f : Fin (r + 1) → M) (hf : ∀ i, f i ≠ 0)
    (hs : Submodule.span k (Set.range f) = FormSubspaceOfDivisor (0 : Dv k M)) : sysDeg k f = 2 * (gen k M : ℤ) - 2 := by
  classical
  have hw : ∀ i (V : Place k M), 0 ≤ formOrder₂ V (f i) := fun i V =>
    ((mem_formSubspaceOfDivisor_iff 0 (f i)).1 (hs ▸ Submodule.subset_span ⟨i, rfl⟩)).resolve_left (hf i) V
  rw [← ((riemannRochTheorem_holds k M 0).2.2.2 1 one_ne_zero).2, sysDeg, ← finsum_neg_distrib]
  refine finsum_congr fun V => ?_
  rw [iInf_ord_eq_of_le_of_exists_eq V f (n := -formOrder₂ V (1 : M)), neg_neg]
  · intro i
    have := hw i V
    rw [ordw_eq_ord_add_ordw_one V (hf i)] at this
    omega
  · by_contra h
    push Not at h
    have a1 : FormSubspaceOfDivisor (0 : Dv k M) ≤ FormSubspaceOfDivisor (Finsupp.single V 1) := by
      rw [← hs, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine (mem_formSubspaceOfDivisor_iff _ _).2 (Or.inr fun W => ?_)
      rw [Finsupp.single_apply]
      split_ifs with e
      · subst e
        have a2 := hw i V
        have a3 := h i
        rw [ordw_eq_ord_add_ordw_one V (hf i)] at a2 ⊢
        omega
      · exact hw i W
    have := finiteDimensional_WS (Finsupp.single V 1 : Dv k M)
    have a4 := Submodule.finrank_mono a1
    have a5 := (canonicalSystemSeparates_holds k M hg).1 V
    rw [gen, dm_WW_eq_finrank_WS, dm_WW_eq_finrank_WS] at a5
    omega

variable {M' : Type} [Field M'] [Algebra (RatFunc k) M'] [FiniteDimensional (RatFunc k) M'] [Algebra k M']
  [IsScalarTower k (RatFunc k) M']

theorem dx_algHom_chain_rule (f : M' →ₐ[k] M) (z : M') :
    dx k M (f z) = f (dx k M' z) * dx k M (f (algebraMap (RatFunc k) M' RatFunc.X)) :=
  TowerFormsPoints.chainOfLevels_holds k M' M (f : M' →+* M) (algebraMap k M).fieldRange ⊤ (dx k M)
    ⟨fun a _ b _ => ⟨map_add _ a b, (dx k M).leibniz a b⟩, le_top, by
      rintro _ ⟨c, rfl⟩
      exact (dx k M).map_algebraMap c⟩ (fun c => ⟨c, (f.commutes c).symm⟩) (fun _ => trivial) z

theorem differential_map_X_ne_zero (f : M' →ₐ[k] M) : dx k M (f (algebraMap (RatFunc k) M' RatFunc.X)) ≠ 0 := fun h => by
  obtain ⟨c, hc⟩ := exists_const_of_dx_eq_zero h
  rw [← f.commutes] at hc
  have h1 := dx_algebraMap_ratFunc_X (k := k) (F := M')
  rw [(f : M' →+* M).injective hc, Derivation.map_algebraMap] at h1
  exact zero_ne_one h1

theorem map_ratios_and_derivs_of_pullback_forms (f : M' →ₐ[k] M) {m : ℕ} (g' : Fin m → M') (g : Fin m → M)
    (h : ∀ j, f (g' j) * dx k M (f (algebraMap (RatFunc k) M' RatFunc.X)) = g j) :
    (∀ a b, f (g' a / g' b) = g a / g b) ∧ ∀ j a b, f (dx k M' (g' a / g' b) / g' j) = dx k M (g a / g b) / g j := by
  have h1 : ∀ a b, f (g' a / g' b) = g a / g b := fun a b => by
    rw [← h, ← h, mul_div_mul_right _ _ (differential_map_X_ne_zero f), map_div₀]
  exact ⟨h1, fun j a b => by rw [← h1, dx_algHom_chain_rule, ← h j, mul_div_mul_right _ _ (differential_map_X_ne_zero f), map_div₀]⟩

theorem exists_algHom_pullback_forms (hg : 2 ≤ gen k M') {m : ℕ} {g' : Fin m → M'}
    (hs : (Submodule.span k (Set.range g') : Set M') = WW (0 : Dv k M')) (g : Fin m → M) {Ω : Type} [Field Ω] [Algebra k Ω]
    (φ : M →ₐ[k] Ω) (φ' : M' →ₐ[k] Ω) (h1 : ∀ a b, φ (g a / g b) = φ' (g' a / g' b))
    (h2 : ∀ j a b, φ (dx k M (g a / g b) / g j) = φ' (dx k M' (g' a / g' b) / g' j)) :
    ∃ f : M' →ₐ[k] M, ∀ j, g j = f (g' j) * dx k M (f (algebraMap (RatFunc k) M' RatFunc.X)) := by
  have hi : Function.Injective φ := (φ : M →+* Ω).injective
  have h3 : ∀ z, ∃ y, φ y = φ' z := fun z =>
    mem_of_canonical_ratios_and_derivs_mem hg hs (φ.fieldRange.comap φ') (fun a b => ⟨_, h1 a b⟩) (fun j a b => ⟨_, h2 j a b⟩) z
  choose F hF using h3
  let f : M' →ₐ[k] M :=
    { toFun := F
      map_one' := hi (by rw [hF, map_one, map_one])
      map_mul' := fun a b => hi (by rw [map_mul, hF, hF, hF, map_mul])
      map_zero' := hi (by rw [hF, map_zero, map_zero])
      map_add' := fun a b => hi (by rw [map_add, hF, hF, hF, map_add])
      commutes' := fun c => hi (by rw [hF, φ.commutes, φ'.commutes]) }
  have hf : ∀ z, φ (f z) = φ' z := hF
  refine ⟨f, fun j => ?_⟩
  obtain ⟨a, b, hab⟩ := exists_dx_canonical_ratio_ne_zero hg hs
  have e1 : ∀ a b, g a / g b = f (g' a / g' b) := fun a b => hi (by rw [h1, hf])
  have e2 : dx k M (g a / g b) / g j = f (dx k M' (g' a / g' b) / g' j) := hi (by rw [h2, hf])
  rw [e1, dx_algHom_chain_rule, map_div₀ f, mul_div_assoc, div_eq_mul_inv (f _)] at e2
  have e3 := mul_left_cancel₀ ((map_ne_zero f).2 hab) e2
  have e4 := congrArg (·⁻¹) e3
  simp only [inv_div, inv_inv] at e4
  exact (div_eq_iff (differential_map_X_ne_zero f)).1 e4
end

theorem metabelianLemma_main : aFF := by
  classical
  intro p _ M _ _ _ _ _ M' _ _ _ _ _ hg m g' hs
  refine ⟨fun f f' h => ?_, fun g Ω _ _ _ _ θ Y hθ hY h2 hz' hz => ?_⟩
  · obtain ⟨a1, a2⟩ := map_ratios_and_derivs_of_pullback_forms f g' _ h
    obtain ⟨b1, b2⟩ := map_ratios_and_derivs_of_pullback_forms f' g' _ fun _ => rfl
    exact hom_ext_of_canonical_ratios_and_derivs hg hs f f' (fun a b => (a1 a b).trans (b1 a b).symm) fun j a b => (a2 j a b).trans (b2 j a b).symm
  · obtain ⟨φ, hφ⟩ : (TowerFormsPoints.HyperplanePointSet (Qb p) g θ).Nonempty := by
      obtain ⟨r, f, hr, hf, e⟩ := exists_linearIndependent_span_eq_two_le g h2
      have a1 := (TowerFormsPoints.orbitCountBound_holds₅ (Qb p) M Ω m (r + 1) g θ f hθ hf (by omega) e).2.1
      have a2 := (le_sysDeg_and_rational_of_eq f hf hr).1
      exact Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨r, f, -, hf, e⟩ := exists_linearIndependent_span_eq_two_le (k := Qb p) g' (by rw [span_eq_WS_zero_of_coe_eq_WW hs]; exact hg)
    obtain ⟨-, a1, -⟩ := TowerFormsPoints.orbitCountBound_holds₅ (Qb p) M' Ω m (r + 1) g' θ f hθ hf (by omega) e
    rw [sysDeg_canonical_eq_two_mul_genus_sub_two (by omega) f hf.ne_zero (e.trans (span_eq_WS_zero_of_coe_eq_WW hs))] at a1
    have hinj : Function.Injective (tup p (Ω := Ω) g') := fun a b e =>
      hom_ext_of_canonical_ratios_and_derivs hg hs a b (fun i j => congrFun (congrFun (congrArg Prod.fst e) i) j)
        fun l i j => congrFun (congrFun (congrFun (congrArg Prod.snd e) l) i) j
    have a2 : tup p g' '' TowerFormsPoints.HyperplanePointSet (Qb p) g' θ = Y := Set.eq_of_subset_of_ncard_le
      (by rintro _ ⟨a, ha, rfl⟩; exact hz' a ha)
      (by rw [Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]; omega) Y.finite_toSet
    obtain ⟨φ', -, e'⟩ := a2.ge (hz φ hφ)
    exact exists_algHom_pullback_forms hg hs g φ φ' (fun i j => congrFun (congrFun (congrArg Prod.fst e'.symm) i) j)
      fun l i j => congrFun (congrFun (congrFun (congrArg Prod.snd e'.symm) l) i) j
end ProPGrothendieck.MetabelianQuotients
