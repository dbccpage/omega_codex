import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.Ordinary.ComplexBaseChange
import Gln.ArtinConjecture.GaloisFields.Families.CochainModel.Main
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyFiniteness.StabilizerResolution
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyFiniteness.DoubleCosetDecomposition
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.OpenCompact
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.CongruenceBound
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorsAtP.PartialOperators
noncomputable section
namespace ArtinSoluble.L.PatchedFamilies.OrdinaryEulerFactors
open CategoryTheory ArtinGalois.Fam ArtinGaloisProofs.CochainModelStabilisers
variable {J : ArtinGalois.Fam.Base} {D : Datum J} {Λ K M M' : Type} [CommRing Λ] [CommRing K] {σ : Λ →+* K} [AddCommGroup M] [Module Λ M]
  [AddCommGroup M'] [Module K M'] {q : M →ₛₗ[σ] M'}

def cochainsScalarExtension {G : Type} [Group G] {A : Rep Λ G} {A' : Rep K G} (q : A →ₛₗ[σ] A') (h : ∀ g x, A'.ρ g (q x) = q (A.ρ g x)) :
    Ov σ (groupCohomology.inhomogeneousCochains A) (groupCohomology.inhomogeneousCochains A') where
  q k := show ((Fin k → G) → A) →ₛₗ[σ] (Fin k → G) → A' from ⟨⟨(q ∘ ·), fun _ _ => funext fun _ => q.map_add ..⟩, fun _ _ => funext fun _ => q.map_smulₛₗ ..⟩
  d' k (x : (Fin k → G) → A) := by
    rw [groupCohomology.inhomogeneousCochains.d_def, groupCohomology.inhomogeneousCochains.d_def]
    funext g
    change A'.ρ _ (q _) + ∑ j : Fin (k + 1), (-1 : K) ^ (j.1 + 1) • q _ = q (A.ρ _ _ + ∑ j : Fin (k + 1), (-1 : Λ) ^ (j.1 + 1) • _)
    simp [h]

section
variable {U : Subgroup (FiniteAdelicGL₁₁ D)} {ρ : Representation Λ U M} {ρ' : Representation K U M'} (hq : ∀ u m, q (ρ u m) = ρ' u (q m))

def cochainBaseChange : Ov σ (LevelCochainComplex₃ D U ρ) (LevelCochainComplex₃ D U ρ') := cochainsScalarExtension (A := FuR D U ρ) (A' := FuR D U ρ')
  { pointwiseReductionHom ρ ρ' q.toAddMonoidHom hq with map_smul' := fun _ _ => Subtype.ext (funext fun _ => q.map_smulₛₗ ..) } fun _ _ => rfl

open ArtinGaloisProofs.UOperatorCommutation in
theorem exists_ops (fr : Free q) {A A'} (hA : ∀ m, q ((A : M →ₗ[Λ] M) m) = (A' : M' →ₗ[K] M') (q m)) {w a} (co : ∀ t, IsLocAt D w a t → Comm D U ρ t A) :
    ∃ ψ ψ', (∀ t, IsLocAt D w a t → IsDoubleCosetOperatorOnReps D U ρ t A ψ) ∧ (∀ t, IsLocAt D w a t → IsDoubleCosetOperatorOnReps D U ρ' t A' ψ') ∧
      Rel (cochainBaseChange hq) (cochainBaseChange hq) (cochainMapOfHom D ψ) (cochainMapOfHom D ψ') := by
  by_cases ex : ∃ t, IsLocAt D w a t ∧ ∃ Rs, Good D U t Rs
  swap
  · exact ⟨𝟙 _, 𝟙 _, fun t h Rs a b => (ex ⟨t, h, Rs, a, b⟩).elim, fun t h Rs a b => (ex ⟨t, h, Rs, a, b⟩).elim, fun _ _ => rfl⟩
  obtain ⟨t, ht, Rs, gd⟩ := ex
  have co' : Comm D U ρ' t A' := fun u h => LinearMap.congr_fun (fr.ext (f := A' ∘ₗ ρ' u) (g := ρ' ⟨_, h⟩ ∘ₗ A') (by simp [← hq, ← hA, co t ht u h]))
  refine ⟨doubleCosetOperatorBy D U ρ t A, doubleCosetOperatorBy D U ρ' t A', fun s h => locAt_unique ht h ▸ isDoubleCosetOperatorOnReps_dop (co t ht), fun s h => locAt_unique ht h ▸ isDoubleCosetOperatorOnReps_dop co',
    fun k x => funext fun s => Subtype.ext (funext fun g => ?_)⟩
  refine (isDoubleCosetOperatorOnReps_dop co' Rs gd.1 gd.2 _ g).trans (.trans ?_ (congrArg q (isDoubleCosetOperatorOnReps_dop (co t ht) Rs gd.1 gd.2 _ g)).symm)
  rw [map_sum]
  refine Finset.sum_congr rfl fun y m => ?_
  simp only [dif_pos (gd.2 y m), LinearMap.comp_apply, hq, hA]; rfl

open IntegralDuality IntegralDuality.FreeResolutionFromExactness IntegralDuality.IntegralCochainIdentification ArtinGaloisProofs.HomComplexBarResolution in
set_option maxHeartbeats 800000 in
theorem exists_out' (fr : Free q) {r} (g : Fin r → FiniteAdelicGL₁₁ D) (cov : ∀ x : FiniteAdelicGL₁₁ D, ∃ i γ, ∃ u ∈ U, x = iK D γ * g i * u)
    (dis : ∀ i j γ, ∀ u ∈ U, g j = iK D γ * g i * u → i = j) (Fr : ∀ i, FiniteFreeGroupRingResolution (arithmeticStabiliser D U (g i)) PUnit) :
    ∃ (Y Y' : _) (b : Ov σ Y Y') (e : HomotopyEquiv (LevelCochainComplex₃ D U ρ) Y) (e' : _), (∀ k, Free (b.q k)) ∧ Rel (cochainBaseChange hq) b e.hom e' := by
  refine ⟨piCochainComplex₂ fun i => cx (stabRep D U ρ (g i)) (freeResolutionComplex (Fr i)), piCochainComplex₂ fun i => cx (stabRep D U ρ' (g i)) (freeResolutionComplex (Fr i)),
    ⟨fun k => ⟨⟨fun x i => (x i : (freeResolutionComplex (Fr i)).X k ⟶ intRep₂ (stabRep D U ρ (g i))) ≫ qS ρ ρ' q.toAddMonoidHom hq g i, ?_⟩, ?_⟩, ?_⟩,
    cochainStabiliserHomotopyEquiv ρ g cov dis Fr, (cochainStabiliserHomotopyEquiv ρ' g cov dis Fr).hom, fun k => ?_, fun k x => funext fun i => ?_⟩
  · exact fun x y => funext fun i => Rep.hom_ext (DFunLike.ext _ _ fun _ => q.map_add ..)
  · exact fun x y => funext fun i => Rep.hom_ext (DFunLike.ext _ _ fun _ => q.map_smulₛₗ ..)
  · exact fun _ _ => rfl
  · obtain ⟨ι, b, b', e⟩ := fr
    exact ⟨Σ i, Σ _ : Fin ((Fr i).m k), ι, Pi.basis fun i => (Pi.basis fun _ => b).map (eqv (stabRep D U ρ (g i)) (Fin ((Fr i).m k))).symm,
      Pi.basis fun i => (Pi.basis fun _ => b').map (eqv (stabRep D U ρ' (g i)) (Fin ((Fr i).m k))).symm,
      fun x i => e (eqv (stabRep D U ρ (g i.1)) (Fin ((Fr i.1).m k)) (x i.1) i.2.1) i.2.2⟩
  · exact cochainStabiliserHomotopyEquiv_hom_nat ρ ρ' q.toAddMonoidHom hq g cov dis Fr k x _ (fun _ _ => rfl) i
end

theorem exists_out {n cc} {ρ : Representation Λ (LevelSubgroup D n cc) M} {ρ' : Representation K (LevelSubgroup D n cc) M'} (hq : ∀ u m, q (ρ u m) = ρ' u (q m))
    (fr : Free q) (neat : D.Neat) (one : 1 ≤ cc) {Z Z'} (c : Ov σ Z Z') (r : LevelCochainComplex₃ D _ ρ ⟶ Z) :
    ∃ s s', Rel (cochainBaseChange hq) c s s' ∧ Nonempty (Homotopy s r) := by
  obtain ⟨-, o, cp⟩ := levelSubgroupOpenCompact_holds D n cc one
  obtain ⟨_, g, h⟩ := double_coset_decomposition_holds J D _ o cp
  obtain ⟨_, g, cov, dis⟩ := reps_disj (iK D).range (LevelSubgroup D n cc) g fun x => let ⟨i, γ, e⟩ := h x; ⟨i, _, ⟨γ, rfl⟩, e⟩
  obtain ⟨w, hw, tf⟩ := neat
  obtain ⟨_, _, b, e, _, fr, he⟩ := exists_out' hq fr g (fun x => by obtain ⟨i, _, ⟨γ, rfl⟩, e⟩ := cov x; exact ⟨i, γ, e⟩)
    (fun i j γ => dis i j _ ⟨γ, rfl⟩) fun i => (levelStabiliserTypeFPInfinity_holds J D n cc (g i) one (levelHasTorsionFreeFactor_holds D n cc w hw tf)).choose
  obtain ⟨_, hs⟩ := exists_rel fr c (e.inv ≫ r)
  exact ⟨_, _, he.comp hs, by rw [← Category.assoc]; exact ⟨e.homotopyHomInvId.compRightId r⟩⟩

end ArtinSoluble.L.PatchedFamilies.OrdinaryEulerFactors
