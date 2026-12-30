import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.RiemannHurwitz.SplitPlaces
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.RiemannHurwitz.RamificationSum
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFieldTheorems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.FundamentalEquality

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.RiemannHurwitz₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion

theorem riemannHurwitzOpenSubgroup_of_place_orbits (hOrb : Orb_Cut) : RiemannHurwitzOpenSubgroup := by
  intro k _ _ _ M _ _ _ _ _ G _ _ _ _ _ _ KK _ _ af j U N S hlin hfix hU hN hNU hker hS
  classical
  obtain ⟨B, _, _, j', i, hfix', hji, hdeg⟩ := exists_fixedField_open_subgroup j hlin hfix U hU fun f hf => hNU (hker f hf)
  letI : Algebra M B := i.toRingHom.toAlgebra
  have hdeg' : Module.finrank M B = U.index := hdeg
  letI : Algebra (RatFunc k) B := ((algebraMap M B).comp (algebraMap (RatFunc k) M)).toAlgebra
  haveI : IsScalarTower (RatFunc k) M B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower k M B := IsScalarTower.of_algebraMap_eq fun c => (i.commutes c).symm
  haveI : IsScalarTower k (RatFunc k) B := IsScalarTower.of_algebraMap_eq fun c => by
    show algebraMap k B c = i (algebraMap (RatFunc k) M (algebraMap k (RatFunc k) c))
    rw [← IsScalarTower.algebraMap_apply k (RatFunc k) M c, i.commutes]
  have : Finite (G ⧸ U) := Subgroup.quotient_finite_of_isOpen U hU
  have hpos : 0 < Module.finrank M B := Nat.pos_of_ne_zero (by rw [hdeg']; exact Subgroup.index_ne_zero_of_finite)
  haveI : FiniteDimensional M B := Module.finite_of_finrank_pos hpos
  haveI : FiniteDimensional (RatFunc k) B := Module.Finite.trans M B
  obtain ⟨hπ0, hF2⟩ := FunctionFieldAdelesRiemannRoch.fundamentalEquality_holds k M B
  choose π hπ using hπ0
  choose tb htb using fun b : Place k M => exists_isUnif_thm b
  let e : Place k B → ℤ := fun V' => FunctionFieldAdelesRiemannRoch.ord V' (algebraMap M B (tb (π V')))
  have he : ∀ (V' : Place k B) (V0 : Place k M) (s : M),
      V'.1.comap (algebraMap M B) = V0.1 → IsUnif V0 s → e V' = FunctionFieldAdelesRiemannRoch.ord V' (algebraMap M B s) := by
    intro V' V0 s hV0 hs
    have e0 : V0 = π V' := Subtype.ext (hV0.symm.trans (hπ V'))
    subst e0
    show FunctionFieldAdelesRiemannRoch.ord V' _ = _
    rw [FunctionFieldAdelesRiemannRoch.ord_algebraMap_eq_ramification_mul hV0 (htb _) s, FunctionFieldAdelesRiemannRoch.ord_unif _ hs, mul_one]
  obtain ⟨-, hrh⟩ := FunctionFieldAdelesRiemannRoch.riemannHurwitzFormula_holds₄ k M B e he
  have hset : ∀ b : Place k M, {V' : Place k B | V'.1.comap (algebraMap M B) = b.1} = {V' | π V' = b} :=
    fun b => Set.ext fun V' => ⟨fun h => Subtype.ext ((hπ V').symm.trans h), fun h => by
      show _ = _
      rw [hπ V', show π V' = b from h]⟩
  have hsum : ∀ b : Place k M, ∑ᶠ V' ∈ {V' : Place k B | π V' = b}, e V' = (Module.finrank M B : ℤ) := fun b => by
    rw [← (hF2 b _ (htb b)).2.2, hset b]
    exact finsum_mem_congr rfl fun V' hV' => by
      show FunctionFieldAdelesRiemannRoch.ord V' _ = _
      rw [show π V' = b from hV']
  have h1 : ∀ V' : Place k B, 1 ≤ e V' := fun V' => (hF2 (π V') _ (htb _)).2.1 V' (hπ V')
  have hfinb : ∀ b : Place k M, {V' : Place k B | π V' = b}.Finite := fun b => hset b ▸ (hF2 b _ (htb b)).1
  have hout : ∀ V' : Place k B, π V' ∉ S → e V' = 1 := by
    intro V' hV'
    have hc := index_le_ncard_places_over hOrb j j' i hlin hfix U N hU hfix' hji hN hNU (π V')
      (fun O hO f hf => hS O (π V') hO hV' f hf) (hset (π V') ▸ hfinb (π V'))
    have hc2 : {V'' : Place k B | V''.1.comap (i : M →+* B) = (π V').1} = {V'' | π V'' = π V'} := hset (π V')
    rw [hc2, Set.ncard_eq_toFinset_card _ (hfinb (π V'))] at hc
    refine eq_one_of_sum_eq_of_le_card (hfinb (π V')).toFinset e (Module.finrank M B) (fun a _ => h1 a) ?_ (hdeg' ▸ hc) V'
      ((Set.Finite.mem_toFinset _).2 rfl)
    rw [← finsum_mem_eq_finite_toFinset_sum _ (hfinb (π V'))]
    exact hsum (π V')
  have hfinS : {V' : Place k B | π V' ∈ S}.Finite :=
    (S.finite_toSet.biUnion fun b _ => hfinb b).subset fun V' hV' => Set.mem_biUnion (Finset.mem_coe.2 hV') rfl
  let S' : Finset (Place k B) := hfinS.toFinset
  have hS'm : ∀ V' : Place k B, V' ∈ S' ↔ π V' ∈ S := fun V' => Set.Finite.mem_toFinset _
  refine ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, j', i, S', hfix', hji,
    fun V' => ?_, ?_⟩
  · rw [hS'm]
    refine ⟨fun h => ⟨π V', h, hπ V'⟩, ?_⟩
    rintro ⟨V, hV, h⟩
    exact (show π V' = V from Subtype.ext ((hπ V').symm.trans h)) ▸ hV
  · have htot := finsum_sub_one_eq_mul_card_sub_card π e (Module.finrank M B) S S' hS'm hout fun b _ => hsum b
    rw [hrh, htot, hdeg']
    ring

end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.RiemannHurwitz₂
