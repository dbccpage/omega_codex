import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ConjugateDual.SpecialBlockRamified
import Gln.ArtinConjecture.GaloisFields.LFunctions.InductionAdjunction.ProjectionFormula
import Gln.ArtinConjecture.GaloisFields.LocalFields.Completions.LocalDegree
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.WeakTransfers
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_b41
open LocalCorrespondence (lf WD)

section
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  (hs : Function.Surjective (algebraMap F K))
include hs

theorem fin_one : Module.finrank F K = 1 :=
  ((AlgEquiv.ofBijective (Algebra.ofId F K) ⟨(algebraMap F K).injective, hs⟩).toLinearEquiv.finrank_eq).symm.trans
    (Module.finrank_self F)

theorem ramificationIdx_eq_one_and_inertiaDeg_eq_one (w : RamanujanSelberg.Pl K) : w.asIdeal.ramificationIdx (𝓞 F) = 1 ∧ w.asIdeal.inertiaDeg (𝓞 F) = 1 := by
  have h := ArtinGaloisProofs.e_adj.sum_ramificationIdx_mul_inertiaDeg_over (F := F) (K := K) (w.under (𝓞 F))
  rw [fin_one hs] at h
  have h' : w.asIdeal.ramificationIdx (𝓞 F) * ArtinGaloisProofs.e_adj.fd F w ≤ 1 :=
    (Finset.single_le_sum (f := fun x : RamanujanSelberg.Pl K => x.asIdeal.ramificationIdx (𝓞 F) * ArtinGaloisProofs.e_adj.fd F x)
      (fun _ _ => Nat.zero_le _) ((Set.Finite.mem_toFinset _).2 (show w ∈ {x : RamanujanSelberg.Pl K | x.under (𝓞 F) = w.under (𝓞 F)} from rfl))).trans h.le
  have h2 : 0 < w.asIdeal.ramificationIdx (𝓞 F) := Ideal.ramificationIdx_pos _ _
  have h3 := ArtinGaloisProofs.e_adj.fd_pos (F := F) w
  have e3 : ArtinGaloisProofs.e_adj.fd F w = w.asIdeal.inertiaDeg (𝓞 F) := rfl
  rw [e3] at h' h3
  exact ⟨le_antisymm (by nlinarith) h2, le_antisymm (by nlinarith) h3⟩

theorem loc_ext (hL : LocalCorrespondence.LLC) (w : RamanujanSelberg.Pl K) : ∃ e : LocalCorrespondence.Ext (lf (w.under (𝓞 F))) (lf w), e.Over ∧ e.deg = 1 ∧
    (lf w).q = (lf (w.under (𝓞 F))).q := by
  obtain ⟨⟨e, he⟩, h2⟩ := ArtinGalois.AbelianUnramifiedComparison.nDeg_holds hL F K w
  obtain ⟨d1, d2⟩ := h2 e he
  obtain ⟨a1, a2⟩ := ramificationIdx_eq_one_and_inertiaDeg_eq_one hs w
  exact ⟨e, he, by rw [d1, a1, a2], by rw [d2, a2, pow_one]⟩

theorem spherical_and_datF_ae_eq_of_exactBaseChange {f : RamanujanSelberg.Form F} {g : RamanujanSelberg.Form K} (hf : ArtinGalois.Aut.Sph f.φ) (h : ArtinGalois.Par.ExB f (ArtinGalois.Par.single g)) :
    ArtinGalois.Aut.Sph g.φ ∧ ArtinGalois.Pair.EqAtAlmostAllPlaces (ArtinGalois.Pair.cuspFormDatum g) (fun w m => ArtinGalois.Pair.cuspFormDatum f (w.under (𝓞 F)) m) := by
  have hd := ArtinGalois.Pair.weakTransferIffDataEq_holds
  have hS := (hd F K).2.2.2 f _ h.1
  refine ⟨hS.2 ⟨0, Nat.one_pos⟩, ?_⟩
  refine (((hd F K).2.1 f _ hf hS).1 h.1).mono fun v hv m hm => ?_
  have e1 := hv m hm
  have e2 : ArtinGalois.Pair.isobaricSumDatum (ArtinGalois.Par.single g) v m = ArtinGalois.Pair.cuspFormDatum g v m := by
    show ∑ _i : Fin 1, ((RamanujanSelberg.q v ^ (-((0 : ℝ) * m)) : ℝ) : ℂ) * ArtinGalois.Pair.cuspFormDatum g v m = _
    simp
  rw [← e2, e1]
  show ArtinGalois.Pair.cuspFormDatum f (v.under (𝓞 F)) (v.asIdeal.inertiaDeg (𝓞 F) * m) = _
  rw [(ramificationIdx_eq_one_and_inertiaDeg_eq_one hs v).2, one_mul]

end
end ArtinGaloisProofs.a12_b41
