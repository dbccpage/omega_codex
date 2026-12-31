import Gln.ArtinConjecture.GaloisFields.Adeles.Conjugation.GeneralLinearClosedEmbedding
import Gln.ArtinConjecture.GaloisFields.Adeles.HeckeCharacters.Restriction
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.FiniteAdeles
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open NumberField IsDedekindDomain Topology Set Filter
namespace ArtinGaloisProofs.FixedPointsIso
open ArtinGaloisProofs.HeckeCharacterRestriction

section inf
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

instance infT2 : T2Space (InfiniteAdeleRing K) :=
  inferInstanceAs (T2Space ((v : InfinitePlace K) → v.Completion))

theorem infMap_norm (u : InfinitePlace K) (x : (u.comap (algebraMap F K)).Completion) :
    ‖infMap (F := F) u x‖ = ‖x‖ := by
  have h := (infDense (F := F) (u.comap (algebraMap F K))).equalizer
    (g := fun x => ‖infMap (F := F) u x‖) (h := fun x => ‖x‖)
    (continuous_norm.comp (infMap_cont u)) continuous_norm (funext fun y => by
      simp only [Function.comp_apply]
      rw [infMap_alg]
      have e1 : ‖algebraMap K u.Completion (algebraMap F K y)‖ = u (algebraMap F K y) :=
        InfinitePlace.Completion.norm_coe (K := K) (v := u) _
      have e2 : ‖algebraMap F (u.comap (algebraMap F K)).Completion y‖ = (u.comap (algebraMap F K)) y :=
        InfinitePlace.Completion.norm_coe (K := F) (v := u.comap (algebraMap F K)) _
      rw [e1, e2]
      rfl)
  exact congrFun h x

theorem infAd_apply (a : InfiniteAdeleRing F) (u : InfinitePlace K) :
    infAd (F := F) (K := K) a u = infMap (F := F) u (a (u.comap (algebraMap F K))) := rfl

theorem infAd_alg (y : F) :
    infAd (F := F) (K := K) (algebraMap F (InfiniteAdeleRing F) y) = algebraMap K _ (algebraMap F K y) :=
  funext fun u => infMap_alg u y

theorem infAd_inj : Function.Injective (infAd (F := F) (K := K)) := by
  intro a b h
  funext v
  obtain ⟨u, rfl⟩ := InfinitePlace.comap_surjective (k := F) (K := K) v
  exact (infMap (F := F) u).injective (congrFun h u)

theorem infAd_closedEmb : IsClosedEmbedding (infAd (F := F) (K := K)) := by
  refine closedEmb_of_compact (infAd (F := F) (K := K)).toAddMonoidHom infAd_cont infAd_inj
    (Set.pi univ fun v : InfinitePlace F => {x : v.Completion | ‖x‖ ≤ 1} :
      Set ((v : InfinitePlace F) → v.Completion)) ?_
    (Set.pi univ fun u : InfinitePlace K => {x : u.Completion | ‖x‖ < 1} :
      Set ((u : InfinitePlace K) → u.Completion)) ?_ ?_
  · refine isCompact_univ_pi fun v => ?_
    have e : {x : v.Completion | ‖x‖ ≤ 1} =
        InfinitePlace.Completion.extensionEmbedding v ⁻¹' Metric.closedBall 0 1 := by
      ext x
      simp [(InfinitePlace.Completion.isometry_extensionEmbedding v).norm_map_of_map_zero (map_zero _) x]
    rw [e]
    exact (InfinitePlace.Completion.isometry_extensionEmbedding v).isClosedEmbedding.isCompact_preimage
      (isCompact_closedBall 0 1)
  · refine IsOpen.mem_nhds (isOpen_set_pi finite_univ fun u _ => isOpen_lt continuous_norm continuous_const) ?_
    intro u _
    show ‖(0 : u.Completion)‖ < 1
    simp
  · intro a ha v _
    obtain ⟨u, rfl⟩ := InfinitePlace.comap_surjective (k := F) (K := K) v
    have h1 : ‖infAd (F := F) (K := K) a u‖ < 1 := ha u (mem_univ _)
    rw [infAd_apply, infMap_norm] at h1
    exact h1.le

end inf

section fin
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
open HeightOneSpectrum

theorem exists_over' (v : HeightOneSpectrum (𝓞 F)) : ∃ u : HeightOneSpectrum (𝓞 K), u.under (𝓞 F) = v := by
  have : v.asIdeal.IsMaximal := v.isMaximal
  have hinj : Function.Injective (algebraMap (𝓞 F) (𝓞 K)) := FaithfulSMul.algebraMap_injective _ _
  obtain ⟨Q, hQ, hQv⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 K) v.asIdeal
    (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]; exact bot_le)
  refine ⟨⟨Q, hQ.isPrime, fun h => v.ne_bot ?_⟩, HeightOneSpectrum.ext hQv⟩
  rw [← hQv, h]
  exact Ideal.comap_bot_of_injective _ hinj

theorem finMap_int_iff (u : HeightOneSpectrum (𝓞 K)) (x : (u.under (𝓞 F)).adicCompletion F) :
    finMap (F := F) u x ∈ u.adicCompletionIntegers K ↔ x ∈ (u.under (𝓞 F)).adicCompletionIntegers F := by
  rw [mem_adicCompletionIntegers, mem_adicCompletionIntegers]
  show Valued.v (Extension.adicCompletionSemialgHom F K (ext' (F := F) u) x) ≤ 1 ↔ _
  rw [(ext' (F := F) u).valued_adicCompletionSemialgHom F K x, pow_le_one_iff]
  exact ramificationIdx_ne_zero (𝓞 F) (𝓞 K)
    (algebraMap_injective_of_field_isFractionRing (𝓞 F) (𝓞 K) F K) (ext' (F := F) u).1

theorem finAd_alg (y : F) :
    finAd (F := F) (K := K) (algebraMap F (FiniteAdeleRing (𝓞 F) F) y) = algebraMap K _ (algebraMap F K y) :=
  Subtype.ext (funext fun u => finMap_alg u y)

theorem finAd_inj : Function.Injective (finAd (F := F) (K := K)) := by
  intro a b h
  refine Subtype.ext (funext fun v => ?_)
  obtain ⟨u, rfl⟩ := exists_over' (K := K) v
  have := congrArg (fun z : FiniteAdeleRing (𝓞 K) K => z u) h
  simp only [finAd_apply] at this
  exact (finMap (F := F) u).injective this

theorem finAd_closedEmb : IsClosedEmbedding (finAd (F := F) (K := K)) := by
  refine closedEmb_of_compact (finAd (F := F) (K := K)).toAddMonoidHom finAd_cont finAd_inj
    (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ F : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) AutomorphicRepresentationsGL.isCompact_integralFiniteAdeles₄ (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ K : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ K))
    (AutomorphicRepresentationsGL.isOpen_integralFiniteAdeles₄.mem_nhds (AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ K).zero_mem) ?_
  intro a ha
  rw [SetLike.mem_coe, AutomorphicRepresentationsGL.mem_integralFiniteAdeles]
  intro v
  obtain ⟨u, rfl⟩ := exists_over' (K := K) v
  have h1 : ‖AutomorphicRepresentationsGL.ev u (finAd (F := F) (K := K) a)‖ ≤ 1 := AutomorphicRepresentationsGL.mem_integralFiniteAdeles.mp ha u
  rw [← SymplecticTransfer.mem_int_iff] at h1 ⊢
  exact (finMap_int_iff u _).mp h1

end fin
end ArtinGaloisProofs.FixedPointsIso
