import Gln.ArtinConjecture.GaloisFields.Statements.KTypes.TorusProjection
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.IdeleClassCompactness
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.ComplexTorusProjections
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicFormComparison

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem rightTranslate_mul₉ (g h : AutomorphicRepresentationsGL.GA K (Fin N)) (F : AutomorphicRepresentationsGL.GA K (Fin N) → ℂ) :
    SymplecticTransfer.rt (g * h) F = SymplecticTransfer.rt g (SymplecticTransfer.rt h F) := by
  funext x; simp [SymplecticTransfer.rt, mul_assoc]

theorem complexTorusEmbedding_mul (s t : AutomorphicRepresentationsGL.CP K → GL (Fin N) ℂ) : tC (s * t) = tC s * tC t := by
  unfold tC; rw [map_mul, map_mul]

theorem complexPlaceEmbedding_eq_mulSingle (w : AutomorphicRepresentationsGL.CP K) (t : GL (Fin N) ℂ) :
    AutomorphicRepresentationsGL.jC w t = tC (Pi.mulSingle w t) := by
  unfold AutomorphicRepresentationsGL.jC tC; simp only [MonoidHom.comp_apply, MonoidHom.mulSingle_apply]

theorem complexPlaceEmbedding_comm₂ {v w : AutomorphicRepresentationsGL.CP K} (h : v ≠ w) (s t : GL (Fin N) ℂ) :
    AutomorphicRepresentationsGL.jC v s * AutomorphicRepresentationsGL.jC w t = AutomorphicRepresentationsGL.jC w t * AutomorphicRepresentationsGL.jC v s := by
  rw [complexPlaceEmbedding_eq_mulSingle, complexPlaceEmbedding_eq_mulSingle, ← complexTorusEmbedding_mul, ← complexTorusEmbedding_mul,
    (Pi.mulSingle_commute (f := fun _ : AutomorphicRepresentationsGL.CP K => GL (Fin N) ℂ) h s t).eq]

def comp (P : AutomorphicRepresentationsGL.CP K → ((AutomorphicRepresentationsGL.GA K (Fin N) → ℂ) →ₗ[ℂ] (AutomorphicRepresentationsGL.GA K (Fin N) → ℂ))) :
    List (AutomorphicRepresentationsGL.CP K) → ((AutomorphicRepresentationsGL.GA K (Fin N) → ℂ) →ₗ[ℂ] (AutomorphicRepresentationsGL.GA K (Fin N) → ℂ))
  | [] => LinearMap.id
  | w :: l => (comp P l).comp (P w)

def Stab (M : Submodule ℂ (AutomorphicRepresentationsGL.GA K (Fin N) → ℂ)) (l : List (AutomorphicRepresentationsGL.CP K)) : Prop :=
  ∀ w ∈ l, ∀ t ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N), ∀ F ∈ M, SymplecticTransfer.rt (AutomorphicRepresentationsGL.jC w t) F ∈ M

theorem comp_spec (Pi : AutomorphicRepresentationsGL.Cusp K (Fin N)) (k : AutomorphicRepresentationsGL.CP K → Fin N → ℤ)
    (P : AutomorphicRepresentationsGL.CP K → ((AutomorphicRepresentationsGL.GA K (Fin N) → ℂ) →ₗ[ℂ] (AutomorphicRepresentationsGL.GA K (Fin N) → ℂ)))
    (hP : ∀ w, IsTorusProjectionOnContinuous w (k w) (P w))
    (h1 : ∀ w, ∀ M : Submodule ℂ (AutomorphicRepresentationsGL.GA K (Fin N) → ℂ), FiniteDimensional ℂ M → (∀ F ∈ M, F ∈ Pi.fin) →
      (∀ t ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N), ∀ F ∈ M, SymplecticTransfer.rt (AutomorphicRepresentationsGL.jC w t) F ∈ M) → M ≠ ⊥ → ∃ F ∈ M, P w F ≠ 0) :
    ∀ l : List (AutomorphicRepresentationsGL.CP K), l.Nodup → ∀ M : Submodule ℂ (AutomorphicRepresentationsGL.GA K (Fin N) → ℂ), FiniteDimensional ℂ M →
      (∀ F ∈ M, F ∈ Pi.fin) → Stab M l →
      (∀ F ∈ M, ∀ w ∈ l, ∀ t, IsInDiagonalUnitaryTorus t → comp P l (SymplecticTransfer.rt (AutomorphicRepresentationsGL.jC w t) F) = chT (k w) t • comp P l F) ∧
      (M ≠ ⊥ → ∃ F ∈ M, comp P l F ≠ 0) := by
  intro l
  induction l with
  | nil =>
    intro _ M _ _ _
    refine ⟨fun F _ w hw => (List.not_mem_nil hw).elim, fun hne => ?_⟩
    obtain ⟨F, hF, h0⟩ := (Submodule.ne_bot_iff _).1 hne
    exact ⟨F, hF, h0⟩
  | cons v l ih =>
    intro hnd M hfd hfin hst
    obtain ⟨hv, hl⟩ := List.nodup_cons.1 hnd
    obtain ⟨hmem, hch, -, hcom⟩ := hP v M hfd (fun F hF => AutomorphicRepresentationsGL.Cusp.cont Pi (hfin F hF).1)
      (fun t ht F hF => hst v List.mem_cons_self t ht.1 F hF)
    have hle : M.map (P v) ≤ M := by
      rintro _ ⟨F, hF, rfl⟩; exact hmem F hF
    have hfd' : FiniteDimensional ℂ (M.map (P v)) := Submodule.finiteDimensional_of_le hle
    have hcomm : ∀ w ∈ l, ∀ s ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N), ∀ F ∈ M,
        P v (SymplecticTransfer.rt (AutomorphicRepresentationsGL.jC w s) F) = SymplecticTransfer.rt (AutomorphicRepresentationsGL.jC w s) (P v F) := by
      intro w hw s hs F hF
      exact hcom F hF _ (fun t _ => complexPlaceEmbedding_comm₂ (ne_of_mem_of_not_mem hw hv) s t)
        (hst w (List.mem_cons_of_mem _ hw) s hs F hF)
    have hst' : Stab (M.map (P v)) l := by
      rintro w hw s hs _ ⟨F, hF, rfl⟩
      exact ⟨_, hst w (List.mem_cons_of_mem _ hw) s hs F hF, hcomm w hw s hs F hF⟩
    obtain ⟨ihE, ihN⟩ := ih hl (M.map (P v)) hfd' (fun F hF => hfin F (hle hF)) hst'
    refine ⟨fun F hF w hw t ht => ?_, fun hne => ?_⟩
    · show comp P l (P v (SymplecticTransfer.rt (AutomorphicRepresentationsGL.jC w t) F)) = chT (k w) t • comp P l (P v F)
      rcases List.mem_cons.1 hw with rfl | hw
      · rw [hch F hF t ht, map_smul]
      · rw [hcomm w hw t ht.1 F hF]
        exact ihE _ ⟨F, hF, rfl⟩ w hw t ht
    · obtain ⟨F, hF, h0⟩ := h1 v M hfd hfin (hst v List.mem_cons_self) hne
      obtain ⟨G, ⟨F', hF', rfl⟩, hG⟩ := ihN ((Submodule.ne_bot_iff _).2 ⟨_, ⟨F, hF, rfl⟩, h0⟩)
      exact ⟨F', hF', hG⟩

theorem rt_jC_mem_of_rt_tC_mem (w : AutomorphicRepresentationsGL.CP K) (t : GL (Fin N) ℂ) (M : Submodule ℂ (AutomorphicRepresentationsGL.GA K (Fin N) → ℂ))
    (hst : ∀ t : AutomorphicRepresentationsGL.CP K → GL (Fin N) ℂ, (∀ w, t w ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N)) → ∀ F ∈ M, SymplecticTransfer.rt (tC t) F ∈ M)
    (ht : t ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N)) : ∀ F ∈ M, SymplecticTransfer.rt (AutomorphicRepresentationsGL.jC w t) F ∈ M := by
  intro F hF
  rw [complexPlaceEmbedding_eq_mulSingle]
  refine hst _ (fun x => ?_) F hF
  rcases eq_or_ne x w with rfl | h
  · rw [Pi.mulSingle_eq_same]; exact ht
  · rw [Pi.mulSingle_eq_of_ne h]; exact one_mem _

theorem prod_spec (M : Submodule ℂ (AutomorphicRepresentationsGL.GA K (Fin N) → ℂ)) {Y : Type} [AddCommGroup Y] [Module ℂ Y]
    (E : (AutomorphicRepresentationsGL.GA K (Fin N) → ℂ) →ₗ[ℂ] Y) (k : AutomorphicRepresentationsGL.CP K → Fin N → ℤ)
    (hst : ∀ t : AutomorphicRepresentationsGL.CP K → GL (Fin N) ℂ, (∀ w, t w ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℂ (Fin N)) → ∀ F ∈ M, SymplecticTransfer.rt (tC t) F ∈ M)
    (hE : ∀ F ∈ M, ∀ w, ∀ t, IsInDiagonalUnitaryTorus t → E (SymplecticTransfer.rt (AutomorphicRepresentationsGL.jC w t) F) = chT (k w) t • E F)
    (t : AutomorphicRepresentationsGL.CP K → GL (Fin N) ℂ) (ht : ∀ w, IsInDiagonalUnitaryTorus (t w)) (s : Finset (AutomorphicRepresentationsGL.CP K)) :
    ∀ F ∈ M, E (SymplecticTransfer.rt (tC fun w => if w ∈ s then t w else 1) F) = (∏ w ∈ s, chT (k w) (t w)) • E F := by
  induction s using Finset.induction_on with
  | empty =>
    intro F _
    have e : tC (fun _ : AutomorphicRepresentationsGL.CP K => (1 : GL (Fin N) ℂ)) = 1 := by
      unfold tC; rw [← Pi.one_def, map_one, map_one]
    simp only [Finset.notMem_empty, if_false, Finset.prod_empty, one_smul, e]
    congr 1; funext x; simp [SymplecticTransfer.rt]
  | insert a s ha ih =>
    intro F hF
    have e : (fun w => if w ∈ insert a s then t w else 1) =
        Pi.mulSingle a (t a) * fun w => if w ∈ s then t w else 1 := by
      funext w
      rcases eq_or_ne w a with rfl | h
      · simp [ha]
      · simp [h]
    rw [e, complexTorusEmbedding_mul, ← complexPlaceEmbedding_eq_mulSingle, rightTranslate_mul₉, hE _ (hst _ (fun w => ?_) F hF) a (t a) (ht a), ih F hF, smul_smul,
      Finset.prod_insert ha]
    split_ifs
    · exact (ht w).1
    · exact one_mem _

end ArtinGaloisProofs.ComplexTorusProjections

namespace ArtinGalois.HarmonicFormComparison
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGaloisProofs.ComplexTorusProjections

theorem piInfOfC_holds : ArtinGalois.HarmonicFormComparison.PiInfOfC := by
  unfold ArtinGalois.HarmonicFormComparison.PiInfOfC
  intro hT h1 K _ _ N Pi k u hU hpar hu
  choose P hP using fun w => hT K N w (k w)
  refine ⟨AutomorphicRepresentationsGL.GA K (Fin N) → ℂ, inferInstance, inferInstance,
    comp P (Finset.univ : Finset (AutomorphicRepresentationsGL.CP K)).toList, fun M hfd hfin hst => ?_⟩
  obtain ⟨hE, hN⟩ := comp_spec Pi k P hP
    (fun w M hfd hfin hst hne => h1 K N Pi w (k w) (u w) hU (hpar w) (hu w) (P w) (hP w) M hfd hfin hst hne)
    _ (Finset.nodup_toList _) M hfd hfin (fun w _ t ht => rt_jC_mem_of_rt_tC_mem w t M hst ht)
  refine ⟨fun F hF t ht => ?_, hN⟩
  have := prod_spec M _ k hst (fun F hF w t ht => hE F hF w (by simp) t ht) t ht Finset.univ F hF
  simpa using this

end ArtinGalois.HarmonicFormComparison
