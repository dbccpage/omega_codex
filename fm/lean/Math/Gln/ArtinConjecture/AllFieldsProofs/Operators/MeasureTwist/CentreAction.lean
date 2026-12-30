import Gln.ArtinConjecture.AllFields.EveryField.Operators.WittRing
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open Matrix Filter Topology Function IsLocalRing
namespace ArtinAllFieldsProofs.CentralActionTwist
open ArtinAllFields.EF.Op
open ArtinSoluble (PComplete IsFiniteZpModule)
open ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec
open ArtinSoluble.C.Rec (Pole)
open ArtinAllFields.Kron (IsTest IsDist)
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K) (s : Bool) {N : ℕ}
  [NeZero N] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} (S : Site K E)


variable (N) in
@[reducible] def act : MulAction (Z2 p)ˣ (GL (Fin N) K) := MulAction.compHom _ (cen N F)

theorem act_smul (z : (Z2 p)ˣ) (g : GL (Fin N) K) : (act F N).smul z g = cen N F z * g := rfl

theorem act_cont : @ContinuousSMul (Z2 p)ˣ (GL (Fin N) K) (act F N).toSMul _ _ := by
  have hof : Continuous (fun x : Z2 p => (ofUnramifiedQuadraticIntegers F x : K)) := by
    refine continuous_induced_rng.2 ?_
    exact continuous_subtype_val
  have hc : Continuous (cen N F) := by
    apply Continuous.units_map
    show Continuous (fun x : Z2 p => algebraMap K (Matrix (Fin N) (Fin N) K) (ofUnramifiedQuadraticIntegers F x))
    simp only [Algebra.algebraMap_eq_smul_one]
    exact hof.smul continuous_const
  exact @ContinuousSMul.mk _ _ (act F N).toSMul _ _ ((hc.comp continuous_fst).mul continuous_snd)

theorem act_free (z : (Z2 p)ˣ) (g : GL (Fin N) K) (h : cen N F z * g = g) : z = 1 := by
  have h1 : cen N F z = 1 := mul_eq_right.mp h
  have h2 : algebraMap K (Matrix (Fin N) (Fin N) K) (ofUnramifiedQuadraticIntegers F (z : Z2 p)) = algebraMap K (Matrix (Fin N) (Fin N) K) 1 := by
    rw [map_one]
    exact congrArg Units.val h1
  have h4 := (algebraMap K (Matrix (Fin N) (Fin N) K)).injective h2
  apply Units.ext
  apply Subtype.ext
  have h5 := congrArg (fun k : K => (k : PadicAlgCl p)) h4
  exact h5

instance totDisc_units : TotallyDisconnectedSpace (Z2 p)ˣ := by
  have hZ : TotallyDisconnectedSpace (Z2 p) := inferInstance
  refine ⟨fun s _ hs => ?_⟩
  have hi : Injective (Units.val : (Z2 p)ˣ → Z2 p) := Units.val_injective
  have h1 : (Units.val '' s).Subsingleton :=
    TotallyDisconnectedSpace.isTotallyDisconnected_univ _ (Set.subset_univ _) (hs.image _ Units.continuous_val.continuousOn)
  intro x hx y hy
  exact hi (h1 (Set.mem_image_of_mem _ hx) (Set.mem_image_of_mem _ hy))

end ArtinAllFieldsProofs.CentralActionTwist
