import Gln.Functoriality.SmallRank.HomologicalAlgebra.FunctorCohomology.ProjectiveResolutions
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineComparison.Statement

open CategoryTheory CategoryTheory.Abelian Function PadicHodge

namespace PerfectRingCohomology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
namespace Q
variable {R : Type} [CommRing R] [Algebra (Ainf p) R]
theorem isoUp_finsupp_mapRange {N N' : Type*} [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N'] {c : R}
    {f : N →ₗ[R] N'} (h : IsoUp c f) (J : Type) : IsoUp c (Finsupp.mapRange.linearMap (α := J) f) := by
  refine ⟨fun y hy => Finsupp.ext fun k => ?_, fun z => ?_⟩
  · exact h.1 _ (DFunLike.congr_fun hy k)
  · induction z using Finsupp.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add x y u v =>
      obtain ⟨a, ha⟩ := u
      obtain ⟨b, hb⟩ := v
      exact ⟨a + b, by rw [map_add, ha, hb, smul_add]⟩
    | single k x =>
      obtain ⟨y, hy⟩ := h.2 x
      exact ⟨Finsupp.single k y, by simp [hy]⟩
omit [Algebra (Ainf p) R] in
theorem Corepresentation.im_uniq {hX : PerfectTestObject p ⥤ Type} {h : hX.Elements ⥤ Type} {B : Pf p} (r : CorepresentationOver h B)
    (F : Pf p ⥤ ModuleCat.{0} R) (b : F.obj B) {y y' : FunctorExtGroup (FreeAbelianFunctor.obj h) (onE hX F) 0} (e : r.Im F b y)
    (e' : r.Im F b y') : y = y' := by
  refine Ext.homEquiv₀.injective (NatTrans.ext (funext fun c => AddCommGrpCat.hom_ext
    (FreeAbelianGroup.lift_ext _ _ fun z => ?_)))
  exact (e c z.down).trans (e' c z.down).symm
omit [Algebra (Ainf p) R] in
theorem sum_zero {hX : PerfectTestObject p ⥤ Type} {h : hX.Elements ⥤ Type} {B : Pf p} (r : CorepresentationOver h B)
    (F : Pf p ⥤ ModuleCat.{0} R) (J : Type) (j : F.obj B →ₗ[R] FunctorExtGroup (FreeAbelianFunctor.obj h) (onE hX F) 0)
    (hj : ∀ b, r.Im F b (j b)) (j' : (F ⋙ sf R J).obj B →ₗ[R] FunctorExtGroup (FreeAbelianFunctor.obj h) (onE hX (F ⋙ sf R J)) 0)
    (hj' : ∀ b, r.Im (F ⋙ sf R J) b (j' b)) (b : J →₀ F.obj B) :
    FunctorExtGroup.sum (FreeAbelianFunctor.obj h) (onE hX F) J 0 (Finsupp.mapRange.linearMap j b) = j' b := by
  induction b using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero]; exact (map_zero j').symm
  | add x y u v => rw [map_add, map_add, u, v]; exact (map_add j' x y).symm
  | single k x =>
    refine Eq.trans (b := FunctorExtGroup.map (finsuppInclusion (onE hX F) k) (j x)) ?_
      (Corepresentation.im_uniq r (F ⋙ sf R J) _ ?_ (hj' (Finsupp.single k x)))
    · rw [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, FunctorExtGroup.sum, Finsupp.lsum_single]
    · intro c z
      have h1 : (FunctorExtGroup.hom (j x)).app c (FreeAbelianGroup.of (ULift.up z)) = _ := hj x c z
      have h2 : FunctorExtGroup.hom (FunctorExtGroup.map (finsuppInclusion (onE hX F) k) (j x)) = FunctorExtGroup.hom (j x) ≫ (ab R).map (finsuppInclusion (onE hX F) k) :=
        FunctorExtGroup.hom_map _ _
      have h3 := ConcreteCategory.congr_hom (NatTrans.congr_app h2 c) (FreeAbelianGroup.of (ULift.up z))
      refine h3.trans ?_
      refine (rfl : _ = ((ab R).map (finsuppInclusion (onE hX F) k)).app c
        ((FunctorExtGroup.hom (j x)).app c (FreeAbelianGroup.of (ULift.up z)))).trans ?_
      rw [h1]
      exact congrArg ULift.up (Finsupp.mapRange_single (hf := map_zero (F.map (r.e c z)).hom)).symm
theorem sum' (hX : PerfectTestObject p ⥤ Type) (h₀ : hX.Elements ⥤ Type) (u : h₀ ⟶ ptF _)
    (hu : ∀ c, Surjective (u.app c)) (hB : ∀ a, ∃ B : Pf p, B.IsTiltParameterTorsionFree ∧ Nonempty (CorepresentationOver (cechNerveTuples u a) B))
    (R : Type) [CommRing R] [Algebra (Ainf p) R] (F : Pf p ⥤ ModuleCat.{0} R) (hF : Good F)
    (J : Type) (hJ : Good (F ⋙ sf R J)) (q : ℕ) : IsAlmostIso p (FunctorExtGroup.sum (ZZ _) (onE hX F) J q) := by
  have key : ∀ q a, IsAlmostIso p (FunctorExtGroup.sum (FreeAbelianFunctor.obj (cechNerveTuples u a)) (onE hX F) J q) := fun q a => by
    obtain ⟨B, tf, ⟨r⟩⟩ := hB a
    cases q with
    | succ q =>
      intro x hx
      exact ⟨fun y e => by rw [FunctorExtGroup.sum_inj _ _ _ _ (e.trans (map_zero _).symm), smul_zero],
        fun z => ⟨0, by rw [map_zero, ((hJ hX _ B r tf).1 q x hx z)]⟩⟩
    | zero =>
      obtain ⟨j, hj, aj⟩ := (hF hX _ B r tf).2
      obtain ⟨j', hj', aj'⟩ := (hJ hX _ B r tf).2
      have e : FunctorExtGroup.sum (FreeAbelianFunctor.obj (cechNerveTuples u a)) (onE hX F) J 0 ∘ₗ Finsupp.mapRange.linearMap j = j' :=
        LinearMap.ext (sum_zero r F J j hj j' hj')
      refine IsAlmostIso.of_pow 2 fun x hx => ?_
      rw [sq]
      exact IsoUp.of_comp_right (isoUp_finsupp_mapRange (aj x hx) J) (e ▸ aj' x hx)
  exact ((nerve u hu).coupleSumHom (onE hX F) J).aIso_e_of_aIso_f key q 0
end Q
end
end PerfectRingCohomology
