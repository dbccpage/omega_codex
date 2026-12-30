import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFieldTheorems

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField
variable {k k' : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field k'] [CharZero k'] [IsAlgClosed k']

theorem genus_le_of_finite_extension {M M' : Type} [Field M] [Algebra k M] [Field M'] [Algebra k M'] [Algebra M' M] [IsScalarTower k M' M]
    [FiniteDimensional M' M] {n m : ℕ} (h : IsFunctionFieldOfGenus k M n) (h' : IsFunctionFieldOfGenus k M' m) :
    m ≤ n ∧ (2 ≤ m → m = n → Module.finrank M' M = 1) := by
  obtain ⟨i, j, l, rfl⟩ := h
  obtain ⟨i', j', l', rfl⟩ := h'
  have := FunctionFieldAdelesRiemannRoch.curveUniqueness_holds₂ k M' M
  exact ⟨this.1, fun h2 he => this.2 h2 he.symm⟩

theorem genus_unique₂ {M : Type} [Field M] [Algebra k M] {n m : ℕ} (h : IsFunctionFieldOfGenus k M n) (h' : IsFunctionFieldOfGenus k M m) : m = n :=
  le_antisymm (genus_le_of_finite_extension h h').1 (genus_le_of_finite_extension h' h).1

omit [IsAlgClosed k'] in
theorem cst_surj [Algebra k k'] (hs : Function.Surjective (algebraMap k k')) :
    Function.Surjective (constExt k k') := by
  intro u
  obtain ⟨A, hA⟩ := Polynomial.map_surjective _ hs u.num
  obtain ⟨B, hB⟩ := Polynomial.map_surjective _ hs u.denom
  exact ⟨_, by rw [disj_constExt_div A B, hA, hB, RatFunc.num_div_denom]⟩

theorem genus_transport_of_ringEquiv [Algebra k k'] (hs : Function.Surjective (algebraMap k k')) {M M' : Type} [Field M] [Algebra k M]
    [Field M'] [Algebra k' M'] (e : M ≃+* M') (he : ∀ c, e (algebraMap k M c) = algebraMap k' M' (algebraMap k k' c))
    {n : ℕ} (h : IsFunctionFieldOfGenus k M n) : IsFunctionFieldOfGenus k' M' n := by
  obtain ⟨i, j, l, rfl⟩ := h
  let ψ : RatFunc k ≃+* RatFunc k' := RingEquiv.ofBijective (constExt k k') ⟨(constExt k k').injective, cst_surj hs⟩
  have hψ : ∀ u, ψ u = constExt k k' u := fun _ => rfl
  let i' : Algebra (RatFunc k') M' := ((e.toRingHom.comp (algebraMap (RatFunc k) M)).comp ψ.symm.toRingHom).toAlgebra
  have hi : ∀ u, algebraMap (RatFunc k') M' (ψ u) = e (algebraMap (RatFunc k) M u) := fun u => by
    change e (algebraMap (RatFunc k) M (ψ.symm (ψ u))) = _
    rw [ψ.symm_apply_apply]
  have hc : (algebraMap (RatFunc k') M').comp ψ.toRingHom = e.toRingHom.comp (algebraMap (RatFunc k) M) :=
    RingHom.ext hi
  have l' : IsScalarTower k' (RatFunc k') M' := IsScalarTower.of_algebraMap_eq fun c => by
    obtain ⟨c, rfl⟩ := hs c
    rw [← ext_constExt_C, ← hψ, hi, ← IsScalarTower.algebraMap_apply k (RatFunc k) M, he]
  have j' : FiniteDimensional (RatFunc k') M' := Module.Finite.of_equiv_equiv ψ e hc
  refine ⟨i', j', l', (FunctionFieldAdelesRiemannRoch.functionField_extensionStatement_holds k M k' M' e.toRingHom ⟨fun u => (hi u).symm, he, ?_⟩).1⟩
  exact (Algebra.finrank_eq_of_equiv_equiv ψ e hc).symm

theorem finiteDimensional_and_genus_of_subfield_ne_bot {M M' : Type} [Field M] [Algebra k M] [Field M'] [Algebra k M'] [Algebra M' M] [IsScalarTower k M' M]
    {n : ℕ} (h : IsFunctionFieldOfGenus k M n) (x : M') (hx : algebraMap M' M x ∉ (⊥ : IntermediateField k M)) :
    FiniteDimensional M' M ∧ ∃ m, IsFunctionFieldOfGenus k M' m := by
  have ht : Transcendental k (algebraMap M' M x) := fun ha => hx <| by
    have := minpoly.mem_range_of_degree_eq_one k _
      (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible ha.isIntegral))
    exact mem_bot.2 this
  have ht' : Transcendental k x := fun ha => ht (ha.algebraMap)
  have hf : FiniteDimensional k⟮algebraMap M' M x⟯ M := by
    obtain ⟨i, j, l, -⟩ := h
    exact (FunctionFieldAdelesRiemannRoch.poleDivisorDegree_holds k M _ ht).1
  let φ := RatFunc.algEquivOfTranscendental x ht'
  let φ' := RatFunc.algEquivOfTranscendental _ ht
  let i' : Algebra (RatFunc k) M' := ((algebraMap k⟮x⟯ M').comp φ.toRingEquiv.toRingHom).toAlgebra
  let i : Algebra (RatFunc k) M := ((algebraMap k⟮algebraMap M' M x⟯ M).comp φ'.toRingEquiv.toRingHom).toAlgebra
  have l' : IsScalarTower k (RatFunc k) M' := IsScalarTower.of_algebraMap_eq fun c => by
    change _ = algebraMap k⟮x⟯ M' (φ _)
    rw [φ.commutes, ← IsScalarTower.algebraMap_apply]
  have l : IsScalarTower (RatFunc k) M' M := IsScalarTower.of_algebraMap_eq fun u => by
    change ((φ' u : k⟮algebraMap M' M x⟯) : M) = algebraMap M' M ((φ u : k⟮x⟯) : M')
    rw [RatFunc.algEquivOfTranscendental_apply, RatFunc.algEquivOfTranscendental_apply, map_div₀,
      Polynomial.aeval_algebraMap_apply, Polynomial.aeval_algebraMap_apply]
  have j : FiniteDimensional (RatFunc k) M :=
    Module.Finite.of_equiv_equiv φ'.symm.toRingEquiv (RingEquiv.refl M) (RingHom.ext fun u => by
      change algebraMap k⟮algebraMap M' M x⟯ M (φ' (φ'.symm u)) = algebraMap _ M u
      rw [φ'.apply_symm_apply])
  exact ⟨Module.Finite.of_restrictScalars_finite (RatFunc k) M' M, _, i', Module.Finite.left (RatFunc k) M' M, l', rfl⟩

variable (k) in
theorem genusBasicProperties_holds : GenusBasicProperties k := by
  intro M M' _ _ _ _ n h
  refine ⟨fun σ e he m => ?_, fun j hj => ?_⟩
  · have h' : IsFunctionFieldOfGenus k M' n := @genus_transport_of_ringEquiv k k _ _ _ _ _ _ σ.toRingHom.toAlgebra σ.surjective M M' _ _ _ _ e he n h
    exact ⟨fun hm => genus_unique₂ h' hm, fun hm => hm ▸ h'⟩
  · let _ : Algebra M' M := j.toRingHom.toAlgebra
    have : IsScalarTower k M' M := IsScalarTower.of_algebraMap_eq fun c => (j.commutes c).symm
    obtain ⟨y, hy, hy'⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.2 hj)
    obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hy
    obtain ⟨hf, m, hm⟩ := finiteDimensional_and_genus_of_subfield_ne_bot h x hy'
    refine ⟨m, (genus_le_of_finite_extension h hm).1, hm, fun h2 he z => ?_⟩
    have h1 := IntermediateField.bot_eq_top_iff_finrank_eq_one.2 ((genus_le_of_finite_extension h hm).2 h2 he)
    exact mem_bot.1 (h1 ▸ mem_top : z ∈ (⊥ : IntermediateField M' M))

variable (k) in
theorem exists_function_field_of_genus (n : ℕ) : ∃ (M : Type) (_ : Field M) (_ : Algebra k M), IsFunctionFieldOfGenus k M n ∧ (AlgHom.id k M).fieldRange ≠ ⊥ := by
  obtain ⟨M, _, i, j, _, l, h⟩ := FunctionFieldAdelesRiemannRoch.everyGenusOccurs_holds k n
  refine ⟨M, _, _, ⟨i, j, l, h⟩, fun hb => ?_⟩
  have hx : algebraMap (RatFunc k) M RatFunc.X ∈ (⊥ : IntermediateField k M) := hb ▸ ⟨_, rfl⟩
  obtain ⟨c, hc⟩ := mem_bot.1 hx
  rw [IsScalarTower.algebraMap_apply k (RatFunc k) M] at hc
  exact RatFunc.transcendental_X (K := k) ((algebraMap (RatFunc k) M).injective hc ▸ isAlgebraic_algebraMap c)

end ProPGrothendieck
