import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part09
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.FiniteFieldRank.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.FrobeniusAutomorphism.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.ZetaFunction.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.DivisorCounting.EulerProduct
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.DivisorCounting.ClassNumber

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv LL dm IsRiemannGenus)
section
variable {k k' F : Type} [Field k] [Field k'] [Field F] [Algebra k F] [Algebra k' F] (e : k' ≃+* k) (h : ∀ c, algebraMap k' F c = algebraMap k F (e c))
include h
theorem dim_eq_dim_of_constantField_change (S : Set F) : dm k S = dm k' S := by
  have s1 : ∀ (c : k') (x : F), c • x = e c • x := fun c x => by rw [Algebra.smul_def, Algebra.smul_def, h]
  have l1 : ∀ x, x ∈ Submodule.span k' S → x ∈ Submodule.span k S := fun x hx =>
    (Submodule.span_le (p := { carrier := Submodule.span k S, add_mem' := add_mem, zero_mem' := zero_mem _, smul_mem' := fun c x hx => (by rw [s1]; exact Submodule.smul_mem _ _ hx) })).2 Submodule.subset_span hx
  have l2 : ∀ x, x ∈ Submodule.span k S → x ∈ Submodule.span k' S := fun x hx =>
    (Submodule.span_le (p := { carrier := Submodule.span k' S, add_mem' := add_mem, zero_mem' := zero_mem _, smul_mem' := fun c x hx => (by rw [← e.apply_symm_apply c, ← s1]; exact Submodule.smul_mem _ _ hx) })).2 Submodule.subset_span hx
  let j : Submodule.span k' S ≃+ Submodule.span k S := { toFun := fun x => ⟨x.1, l1 _ x.2⟩, invFun := fun x => ⟨x.1, l2 _ x.2⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_add' := fun _ _ => rfl }
  exact (congrArg Cardinal.toNat (rank_eq_of_equiv_equiv e j e.bijective fun c m => Subtype.ext (s1 c m.1))).symm
theorem exists_place_equiv_ord_genus_constantFieldChange : ∃ φ : Place k' F ≃ Place k F, (∀ V f, ord (φ V) f = ord V f) ∧ ∀ γ, IsRiemannGenus k F γ → IsRiemannGenus k' F γ := by
  let φ : Place k' F ≃ Place k F :=
    { toFun := fun V => ⟨V.1, fun c => by have := V.2.1 (e.symm c); rwa [h, e.apply_symm_apply] at this, V.2.2⟩
      invFun := fun W => ⟨W.1, fun c => h c ▸ W.2.1 (e c), W.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have o : ∀ V f, ord (φ V) f = ord V f := fun _ _ => rfl
  have key : ∀ D : Dv k' F, deg (D.equivMapDomain φ) = deg D ∧ dm k (LL (D.equivMapDomain φ)) = dm k' (LL D) := fun D => by
    refine ⟨Finsupp.sum_equivMapDomain _ _ _, ?_⟩
    rw [dim_eq_dim_of_constantField_change e h]
    congr 1
    ext f
    refine or_congr Iff.rfl ⟨fun a V => ?_, fun a V => ?_⟩
    · simpa [o] using a (φ V)
    · have t := a (φ.symm V)
      rw [← o, φ.apply_symm_apply] at t
      simpa using t
  refine ⟨φ, o, fun γ hG => ⟨fun D => ?_, ?_⟩⟩
  · have := hG.1 (D.equivMapDomain φ)
    rwa [(key D).1, (key D).2] at this
  · obtain ⟨D, hD⟩ := hG.2
    have a := key (D.equivMapDomain φ.symm)
    rw [show (D.equivMapDomain φ.symm).equivMapDomain φ = D by ext; simp] at a
    exact ⟨_, by rw [← a.1, ← a.2]; exact hD⟩
end
theorem torsionRank_holds : TorsionRank := by
  intro p _ k _ _ _ Y d x _ g t K hG _ _ hk l _ r f ind dd
  let _ : Algebra (ZMod p) k := ZMod.algebra k p
  have : IsAlgClosure (ZMod p) k := ⟨inferInstance, ⟨fun c => by
    obtain ⟨n, n0, hc⟩ := hk c
    exact ⟨_, FiniteField.X_pow_card_pow_sub_X_ne_zero (ZMod p) n0 (Fact.out : p.Prime).one_lt, by simp [hc]⟩⟩⟩
  let e : AbsoluteGrothendieck.ClassGroupPTorsion.Fb p ≃+* k := (IsAlgClosure.equiv (ZMod p) (AbsoluteGrothendieck.ClassGroupPTorsion.Fb p) k).toRingEquiv
  let ρ : RatFunc (AbsoluteGrothendieck.ClassGroupPTorsion.Fb p) ≃+* RatFunc k := IsFractionRing.ringEquivOfRingEquiv (Polynomial.mapEquiv e)
  let a1 : Algebra (AbsoluteGrothendieck.ClassGroupPTorsion.Fb p) Y.F := ((algebraMap k Y.F).comp e.toRingHom).toAlgebra
  let a2 : Algebra (RatFunc (AbsoluteGrothendieck.ClassGroupPTorsion.Fb p)) Y.F := ((algebraMap (RatFunc k) Y.F).comp ρ.toRingHom).toAlgebra
  have a3 : FiniteDimensional (RatFunc (AbsoluteGrothendieck.ClassGroupPTorsion.Fb p)) Y.F :=
    Module.finite_of_finrank_pos ((Algebra.finrank_eq_of_equiv_equiv ρ (RingEquiv.refl Y.F) (RingHom.ext fun _ => rfl)).symm ▸ Module.finrank_pos)
  have a4 : IsScalarTower (AbsoluteGrothendieck.ClassGroupPTorsion.Fb p) (RatFunc (AbsoluteGrothendieck.ClassGroupPTorsion.Fb p)) Y.F := IsScalarTower.of_algebraMap_eq fun c => by
    show algebraMap k Y.F (e c) = algebraMap (RatFunc k) Y.F (ρ (algebraMap (AbsoluteGrothendieck.ClassGroupPTorsion.Fb p) (RatFunc (AbsoluteGrothendieck.ClassGroupPTorsion.Fb p)) c))
    rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, IsFractionRing.ringEquivOfRingEquiv_algebraMap, Polynomial.mapEquiv_apply, Polynomial.map_C, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C,
      ← IsScalarTower.algebraMap_apply]
    rfl
  obtain ⟨φ, h1, h2⟩ := exists_place_equiv_ord_genus_constantFieldChange (F := Y.F) e fun _ => rfl
  exact AbsoluteGrothendieck.ClassGroupPTorsion.pf AbsoluteGrothendieck.ClassGroupPTorsion.fr (AbsoluteGrothendieck.ClassGroupPTorsion.pRankBoundOfDivisorCount_of_newtonEulerProduct AbsoluteGrothendieck.ClassGroupPTorsion.zn AbsoluteGrothendieck.ClassGroupPTorsion.zc) l p Y.F g r f (h2 g hG) ind fun i V => by
    rw [← h1]
    exact dd i (φ V)
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
