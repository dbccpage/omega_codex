import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.ArtinInduction
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ArtinInduction.InducedRepresentation
set_option autoImplicit false
open DworkFamily.St NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ArtinInductionFamilies
theorem co_part {F K : Fld} [NumberField F] [NumberField K] (h : F ≤ K) {n : ℕ} {ρ : AbsGaloisRat → GL (Fin n) ℂ}
    {A' : ArtinGalois.Par.Fam K} {θ : ArtinGalois.Par.Fam F} (hA' : ArtinGalois.Par.OfArtin K ρ A') (hI : letI := ArtinGalois.Top.alg h; ArtinGalois.Par.Ind A' θ)
    (w : InfinitePlace F) (hw : w.IsComplex) : θ.co w hw = Multiset.replicate θ.n ((0 : ℤ), (0 : ℂ)) := by
  letI := ArtinGalois.Top.alg h
  rw [Multiset.eq_replicate]
  refine ⟨θ.dimC w hw, fun b hb => ?_⟩
  rw [hI.2.2 w hw] at hb
  obtain ⟨w', _, hb⟩ := Multiset.mem_sum.1 hb
  split_ifs at hb with hc
  · rw [hA'.2.2.2] at hb
    unfold ArtinGalois.Aut.orient at hb
    split_ifs at hb
    · exact Multiset.eq_of_mem_replicate hb
    · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hb
      rw [Multiset.eq_of_mem_replicate ha]; simp
  · simp at hb
end ArtinGaloisProofs.ArtinInductionFamilies
open ArtinGaloisProofs.ArtinInductionFamilies in
theorem ArtinGalois.ArtinFamilyInduction.artinInductionReduction_holds : ArtinGalois.ArtinFamilyInduction.ArtinInductionReduction := by
  unfold ArtinGalois.ArtinFamilyInduction.ArtinInductionReduction
  intro hLLC hInd hRanks _
  unfold ArtinGalois.ArtinFamilyInduction.ArtinInductionCompatibility
  intro F K _ _ h n ρ A' θ hρ hA' hI
  letI := ArtinGalois.Top.alg h
  obtain ⟨T, hT, hcard⟩ := exists_tr F K h
  have hn : θ.n = T.card * n := by
    rw [hRanks.1 F K A' θ hI, hA'.1, hcard]
  let e : T × Fin n ≃ Fin θ.n := Fintype.equivFinOfCardEq (by simp [Fintype.card_prod, hn])
  have hm : ∀ a ∈ Gal K, ∀ b ∈ Gal K, (fun g => (ρ g).val) (a * b) = (fun g => (ρ g).val) a * (fun g => (ρ g).val) b :=
    fun a ha b hb => by simp only; rw [hρ.1 a ha b hb, Units.val_mul]
  have h1 : (fun g => (ρ g).val) 1 = 1 := by simp only; rw [rho_one hρ, Units.val_one]
  have hρ0 := artinRep_rho0 hT hρ e
  refine ⟨inducedRepFin ρ hT hρ e, hρ0, ⟨rfl, fun v i hi => ⟨fin_N F K h ρ A' θ hLLC hA' hI v, fun w g hg => ?_⟩,
    fun w hw c j hc hj hwj => ?_, co_part h hA' hI⟩, fun h0 y hy => inducedRepFin_invariants_eq_zero hT hρ e (gal_le h) h0 y hy,
    fun s hs1 hs2 g hg => ?_⟩
  · rw [fin_tr F K h ρ A' θ hInd hA' hI hT v i hi w g hg, trace_inducedRepFin hT hρ e (img_gal hi hg)]
  · obtain ⟨hpm, hSg⟩ := re_main h hρ hA' hI hT w hw c j hj hwj
    have hsq : (inducedRepFin ρ hT hρ e c).val * (inducedRepFin ρ hT hρ e c).val = 1 := by
      rw [← Units.val_mul, ← hρ0.1 c hc c hc, c_sq hj, rho_one hρ0, Units.val_one]
    show θ.re w hw = (inducedRepFin ρ hT hρ e c).val.charpoly.roots.map fz
    refine eq_of_card_eq_of_signature_eq _ _ hpm (fun x hx => by obtain ⟨z, _, rfl⟩ := Multiset.mem_map.1 hx; exact fz_eq_ap_or_am z) ?_ ?_
    · rw [Multiset.card_map, card_roots, Fintype.card_fin]
      have hd := θ.dimR w hw
      rw [Multiset.map_congr rfl (fun x hx => (show SymmetricPowerDeduction.RI.dim x.1 = 1 by rcases hpm x hx with rfl | rfl <;> rfl))] at hd
      simpa using hd
    · rw [hSg, Sg_charpoly_roots_eq_trace _ hsq, trace_inducedRepFin hT hρ e hc]
  · rw [trace_inducedRepFin hT hρ e hg]
    exact (sum_indep (ρ := fun g => (ρ g).val) hT ⟨hs1, hs2⟩ hm h1 g).symm
