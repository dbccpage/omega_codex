import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalGlobalCompatibility.ClassNorms
set_option autoImplicit false
open NumberField Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeilDeligneLocalComparison
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate
open LocalCorrespondence (lf WD)
open DworkFamily.St (Fld AbsGaloisRat)

theorem cls_add {x : LocalCorrespondence.LF} (ha : ArtinGalois.EL.WDa) {n m l : ℕ} (V : WD x n) (V' : WD x m) (U : WD x l)
    (h : V.tr + V'.tr = U.tr) : cls ha V + cls ha V' = cls ha U := by
  have := cls_sums' ha (ι := Bool) (κ := Unit) (d := fun b => cond b n m)
    (fun b => match b with | true => V | false => V') (fun _ => U) (by simp [Fintype.sum_bool, h])
  simpa [Fintype.sum_bool] using this

section claim
variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (H : Hyps a ε r) (hc : CuspidalAlmostEverywhere) {F : Fld} [NumberField F]
  (hH : CharacterInductionHypothesis F) (v : RamanujanSelberg.Pl F)
include H hc hH

theorem exists_class_mem_Sp_of_ofArtin {n : ℕ} {ρ : AbsGaloisRat → GL (Fin n) ℂ} {A : Fam F} (hR : ArtinRep F ρ) (hA : OfArtin F ρ A) :
    ∃ ξ, (cls H.ha (A.fin v), ξ) ∈ CompanionPairSpan H v := by
  obtain ⟨k, d, σ, B, hB, hsum, -⟩ := (H.O.2.2.2.1 F F (le_refl F) n ρ).2.2.2 A hR hA
  have hcmp : ∀ i, ∃ X, IsCmp r F (σ i) (B i) X := fun i => by
    have hMI := ((H.MF.2.2 a ε r H.hL F (d i) (σ i) (hB i).1).2 (B i) (hB i).2.2).2 (hB i).2.1
    obtain ⟨f, X, hf, hN, hI⟩ := hc a ε r H.hL F hH (B i) hMI
    exact ⟨X, (hB i).1, (hB i).2.1, (hB i).2.2, ⟨f, hf⟩, hN, hI⟩
  choose X hX using hcmp
  refine ⟨∑ i, cls H.ha ((X i).fin v), ?_⟩
  have e : cls H.ha (A.fin v) = ∑ i, cls H.ha ((B i).fin v) := by
    have := cls_sums' H.ha (ι := Unit) (fun _ => A.fin v) (fun i => (B i).fin v) (by simpa using hsum.1 v)
    simpa using this
  have e2 : ((∑ i, cls H.ha ((B i).fin v)), (∑ i, cls H.ha ((X i).fin v))) =
      ∑ i, (cls H.ha ((B i).fin v), cls H.ha ((X i).fin v)) := by
    ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  rw [e, e2]
  exact AddSubgroup.sum_mem _ fun i _ => AddSubgroup.subset_closure ⟨d i, σ i, B i, X i, hX i, rfl⟩

theorem glob_mem {m : ℕ} (u : WD (lf v) m) (hfin : (Set.range u.ρ).Finite) : ∃ ξ, (cls H.ha u, ξ) ∈ CompanionPairSpan H v := by
  obtain ⟨m1, m2, ρ1, ρ2, A1, A2, hR1, hR2, hA1, hA2, htr⟩ := H.M.glob F v m u hfin
  obtain ⟨ξ1, h1⟩ := exists_class_mem_Sp_of_ofArtin H hc hH v hR1 hA1
  obtain ⟨ξ2, h2⟩ := exists_class_mem_Sp_of_ofArtin H hc hH v hR2 hA2
  refine ⟨ξ1 - ξ2, ?_⟩
  have e : cls H.ha u = cls H.ha (A1.fin v) - cls H.ha (A2.fin v) := by
    rw [← cls_add H.ha u (A2.fin v) (A1.fin v) htr]; abel
  rw [e]
  exact (CompanionPairSpan H v).sub_mem h1 h2

end claim
end ArtinGaloisProofs.WeilDeligneLocalComparison
