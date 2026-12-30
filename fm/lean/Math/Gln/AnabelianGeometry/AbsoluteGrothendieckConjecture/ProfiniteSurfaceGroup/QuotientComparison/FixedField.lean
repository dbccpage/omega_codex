import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.QuotientComparison.FixedFieldAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFieldTheorems

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.QuotientComparison
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial
open scoped IntermediateField
noncomputable section

section
variable {k Mf : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field Mf] [Algebra (RatFunc k) Mf]
  [FiniteDimensional (RatFunc k) Mf] [Algebra k Mf] [IsScalarTower k (RatFunc k) Mf]

theorem cm_qr_trans (M0 : IntermediateField k Mf) [FiniteDimensional M0 Mf] :
    ∃ u : Mf, u ∈ M0 ∧ Transcendental k u := by
  by_contra hc
  push Not at hc
  have : Algebra.IsAlgebraic k M0 := ⟨fun z => by
    have h : IsAlgebraic k (algebraMap M0 Mf z) := by
      by_contra h'
      exact hc z z.2 h'
    exact (isAlgebraic_algebraMap_iff (algebraMap M0 Mf).injective).1 h⟩
  have : Algebra.IsAlgebraic k Mf := Algebra.IsAlgebraic.trans k M0 Mf
  obtain ⟨f, hf⟩ := FunctionFieldAdelesRiemannRoch.exists_transcendental_function (k := k) (F := Mf)
  exact hf (Algebra.IsAlgebraic.isAlgebraic f)

theorem cm_qr (M0 : IntermediateField k Mf) [FiniteDimensional M0 Mf] :
    ∃ (_ : Algebra (RatFunc k) M0) (_ : FiniteDimensional (RatFunc k) M0), IsScalarTower k (RatFunc k) M0 := by
  classical
  obtain ⟨u, huM, hu⟩ := cm_qr_trans M0
  have hinj : Function.Injective (Polynomial.aeval (R := k) u) := transcendental_iff_injective.mp hu
  let ψ : RatFunc k →ₐ[k] Mf :=
    RatFunc.liftAlgHom (Polynomial.aeval u) (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ hinj)
  have hψX : ψ RatFunc.X = u := by
    rw [← RatFunc.algebraMap_X, ← div_one (algebraMap k[X] (RatFunc k) Polynomial.X),
      ← map_one (algebraMap k[X] (RatFunc k)), RatFunc.liftAlgHom_apply_div, map_one, div_one, aeval_X]
  let L : IntermediateField k Mf := k⟮u⟯
  have huL : u ∈ L := IntermediateField.mem_adjoin_simple_self k u
  have hL : ∀ r, ψ r ∈ L := fun r => by
    have h1 : ∀ q : k[X], Polynomial.aeval u q ∈ L := fun q => by
      have := Polynomial.aeval_algebraMap_apply (R := k) (A := L) Mf (⟨u, huL⟩ : L) q
      rw [show (algebraMap L Mf ⟨u, huL⟩ : Mf) = u from rfl] at this
      rw [this]; exact SetLike.coe_mem _
    show RatFunc.liftAlgHom _ _ r ∈ L
    rw [RatFunc.liftAlgHom_apply]
    exact div_mem (h1 _) (h1 _)
  let θ : RatFunc k →+* L := ψ.toRingHom.codRestrict L hL
  have hθ : Function.Surjective θ := fun l => by
    have : (l : Mf) ∈ ψ.fieldRange :=
      (IntermediateField.adjoin_simple_le_iff.2 (AlgHom.mem_fieldRange.2 ⟨_, hψX⟩)) l.2
    obtain ⟨r, hr⟩ := AlgHom.mem_fieldRange.1 this
    exact ⟨r, Subtype.ext hr⟩
  have hLM : L ≤ M0 := IntermediateField.adjoin_simple_le_iff.2 huM
  letI iLM : Algebra L M0 := (IntermediateField.inclusion hLM).toRingHom.toAlgebra
  letI iRL : Algebra (RatFunc k) L := θ.toAlgebra
  letI iRM : Algebra (RatFunc k) M0 := ((algebraMap L M0).comp θ).toAlgebra
  haveI : IsScalarTower (RatFunc k) L M0 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower L M0 Mf := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : FiniteDimensional L Mf := (FunctionFieldAdelesRiemannRoch.poleDivisorDegree_holds k Mf u hu).1
  haveI : Module.Finite L M0 := FiniteDimensional.left L M0 Mf
  haveI : Module.Finite (RatFunc k) L := Module.Finite.of_surjective (Algebra.linearMap (RatFunc k) L) hθ
  haveI : Module.Finite (RatFunc k) M0 := Module.Finite.trans L M0
  refine ⟨iRM, this, IsScalarTower.of_algebraMap_eq fun s => Subtype.ext ?_⟩
  show algebraMap k Mf s = ψ (algebraMap k (RatFunc k) s)
  exact (ψ.commutes s).symm

end

section
variable {k : Type} [Field k] {F : Type} [Group F] {U : Subgroup F} {F1 : Type} [Group F1]
  [TopologicalSpace F1] {q : U →* F1} {KK : Type} [Field KK] [Algebra k KK] {ac : F →* RingAut KK}
  {af : F1 →* RingAut KK} {M1 : Type} [Field M1] [Algebra k M1] {j1 : M1 →ₐ[k] KK}
  (H : FixedFieldActionHypotheses k U q ac af j1)

def cm_M0 : IntermediateField k M1 :=
  { FixedPoints.subfield (cm_Phi H).range M1 with algebraMap_mem' := fun s g => range_fixedFieldAction_fixes_algebraMap H g.1 g.2 s }

theorem cm_M0_mem (z : M1) : z ∈ cm_M0 H ↔ ∀ f : F, cm_Phi H f z = z :=
  ⟨fun hz f => hz ⟨cm_Phi H f, f, rfl⟩, fun hz g => by
    obtain ⟨f, hf⟩ := g.2
    show (g : RingAut M1) z = z
    rw [← hf]; exact hz f⟩

theorem cm_M0_finrank [IsTopologicalGroup F1] [CompactSpace F1] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] (hU : IsOpen (U : Set F)) :
    Module.finrank (cm_M0 H) M1 = U.index ∧ FiniteDimensional (cm_M0 H) M1 := by
  have hi : U.index ≠ 0 := by
    have := Subgroup.quotient_finite_of_isOpen U hU
    exact Subgroup.index_ne_zero_of_finite
  have hc := cm_card H
  have : Finite (cm_Phi H).range := Nat.finite_of_card_ne_zero (by rw [hc]; exact hi)
  have : Fintype (cm_Phi H).range := Fintype.ofFinite _
  have e : Module.finrank (cm_M0 H) M1 = U.index := by
    rw [← hc, Nat.card_eq_fintype_card]
    exact FixedPoints.finrank_eq_card (cm_Phi H).range M1
  exact ⟨e, FiniteDimensional.of_finrank_pos (by rw [e]; exact Nat.pos_of_ne_zero hi)⟩

def cm_j : cm_M0 H →ₐ[k] KK := j1.comp (cm_M0 H).val

theorem cm_fix : Fix ac (cm_j H) := fun z => by
  constructor
  · intro hz
    obtain ⟨m, rfl⟩ := (H.hF1 z).1 fun f1 => by
      obtain ⟨u, rfl⟩ := H.hq f1
      rw [← H.hac]; exact hz u
    exact ⟨⟨m, (cm_M0_mem H m).2 fun f => fixedFieldEmbedding_injective (by rw [cm_Phi_spec]; exact hz f)⟩, rfl⟩
  · rintro ⟨m, rfl⟩ f
    show ac f (j1 m) = j1 m
    rw [← cm_Phi_spec H, (cm_M0_mem H m).1 m.2 f]

end

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.QuotientComparison
