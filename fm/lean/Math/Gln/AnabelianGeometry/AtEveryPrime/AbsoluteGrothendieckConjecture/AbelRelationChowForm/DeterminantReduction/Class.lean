import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.DeterminantReduction.Class
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AbelRelationChowForm.Statement
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.AbelRelationChowForm.EigensectionDeterminant.Statement


namespace AbsoluteGrothendieck.PointsSpecialisationsForms.Dx
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.PointsSpecialisationsForms.EigensectionDeterminant AbsoluteGrothendieck.PointsSpecialisationsForms.Hv Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

open Classical in
theorem multiplicity_eq_card_filter_eqv_atEveryPrime (hC : InCAtEveryPrime p) {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) {x : Fin M.R → z.G.CC}
    {w : Fin M.R → Fin M.R → PowerSeries z.G.CC} {i0 : Fin M.R} (hE : EigBasis p z.β z.T x w) (h0 : x i0 = 0)
    (y : z.G.CC) : z.m y = ((Finset.univ.erase i0).filter fun i => Eqv z.β (x i) y).card := by
  have h1 := ((hC.cl1 X M z).2.2.2.2.2.2.1 y).2.2.1
  rw [(hE.2.2.2.2 y).2.2.2, Finset.card_filter, ← Finset.sum_erase_add _ _ (Finset.mem_univ i0), h0] at h1
  rw [Finset.card_filter]
  exact (add_right_cancel h1).symm

theorem cl_eigenvalue_of_eigBasis_atEveryPrime (hC : InCAtEveryPrime p) {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) {x : Fin M.R → z.G.CC}
    {w : Fin M.R → Fin M.R → PowerSeries z.G.CC} {i0 : Fin M.R} (hE : EigBasis p z.β z.T x w) (h0 : x i0 = 0)
    {i : Fin M.R} (hi : i ∈ Finset.univ.erase i0) : z.Cl (x i) := by
  classical
  have hb0 : z.β 0 = 0 := by rw [(hC.cl1 X M z).2.2.1]; simp
  rw [PtAtEveryPrime.Cl, multiplicity_eq_card_filter_eqv_atEveryPrime hC z hE h0]
  exact Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨hi, 0, by rw [hb0, add_zero]⟩⟩

theorem etaClassSum_holds_atEveryPrime (hC : InCAtEveryPrime p) : etaClassSumAtEveryPrime p := by
  classical
  intro X M z x w i0 hE h0 XX hXX
  obtain ⟨-, -, hβ, -, -, -, hcl, -, hP⟩ := hC.cl1 X M z
  have h1 := gHom_sum_and_hy_sum hC.hy z.G (Finset.univ.erase i0) (fun i => z.P (x i)) fun i hi => (hP _ (cl_eigenvalue_of_eigBasis_atEveryPrime hC z hE h0 hi)).1
  have e : classCocycleSumEraseAtEveryPrime z x i0 = ∑ i ∈ Finset.univ.erase i0, z.P (x i) := funext fun σ => by
    rw [Finset.sum_apply]; rfl
  rw [e]
  refine ⟨h1.1, fun i k => ?_⟩
  choose! ρ hρ hρ' using fun (j : Fin M.R) (hj : j ∈ Finset.univ.erase i0) => hXX.2.2 _ (cl_eigenvalue_of_eigBasis_atEveryPrime hC z hE h0 hj)
  rw [h1.2, Finset.sum_apply, Finset.sum_apply, ← Finset.sum_fiberwise_of_maps_to hρ]
  refine Finset.sum_congr rfl fun y hy => ?_
  have e2 : (Finset.univ.erase i0).filter (fun j => ρ j = y) =
      (Finset.univ.erase i0).filter fun j => Eqv z.β (x j) y := Finset.filter_congr fun j hj =>
    ⟨fun h => h ▸ eqv_symm_of_linear hβ (hρ' j hj), fun h => hXX.2.1 _ (hρ j hj) _ hy (eqv_trans_of_linear hβ (hρ' j hj) h)⟩
  rw [e2, multiplicity_eq_card_filter_eqv_atEveryPrime hC z hE h0, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [((hcl (x j)).2.2.2.1 y (Finset.mem_filter.1 hj).2).2]
  rfl

end

end AbsoluteGrothendieck.PointsSpecialisationsForms.Dx
