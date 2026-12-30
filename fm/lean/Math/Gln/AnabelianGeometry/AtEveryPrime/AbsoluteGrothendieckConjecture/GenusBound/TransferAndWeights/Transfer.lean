import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.TransferAndWeights.Transfer
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.GaloisTheoryOfTower.GaloisExtension
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.TransferAndWeights.DerivativeFormula


namespace AbsoluteGrothendieck.W83.TransferAndWeights
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter
  Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem genusBound_transfer_holds_atEveryPrime (h : InAtEveryPrime p) : Trf_Cut_atEveryPrime p := by
  classical
  intro X A T M z g B U io io' x x' q q' XX w hNS hN3 hLv hDat hZ hZ' hCx hCx' hXX hw hE
  obtain ⟨hFull, hAlg, hOm, hg0, -, -⟩ := hDat
  obtain ⟨hOv, hxC, hAl, -⟩ := hCx.2.1
  obtain ⟨hOv', hxC', hAl', -⟩ := hCx'.2.1
  obtain ⟨j1, hj1⟩ := Function.ne_iff.mp hg0
  set y : Fin (M.d + 1) → z.G.CC := fun j => io (g j) with hy
  set y' : Fin (M.d + 1) → z.G.CC := fun j => io' (g j) with hy'
  have hyne : y ≠ 0 := fun e => hj1 ((map_eq_zero io).mp (congrFun e j1))
  have hyne' : y' ≠ 0 := fun e => hj1 ((map_eq_zero io').mp (congrFun e j1))
  have hwC : (w : z.G.CC) ≠ 0 := Nat.cast_ne_zero.mpr hw
  have hVis : z.IsVisible₂ y := by
    refine ⟨hyne, XX, hXX, fun e => hLv x hCx.1 ?_⟩
    funext i k
    have h1 := congrFun (congrFun e i) k
    rw [hE i k] at h1
    exact (mul_eq_zero.mp h1).resolve_left hwC
  obtain ⟨-, hAB⟩ := h.abelRelationAnyGenus₂ X hNS M z hFull hN3
  obtain ⟨htr, -, hLast⟩ := hAB hLv y hVis
  obtain ⟨j0, k0, hu⟩ := TowerFormsPoints.ComponentSums.exists_ratio_notMem_constants_of_trdeg_eq_one z.G y htr
  have humem : y j0 / y k0 ∈ L0.Rat p y := IntermediateField.subset_adjoin _ _ ⟨j0, k0, rfl⟩
  obtain ⟨f, hf⟩ := hLast XX hXX ⟨y j0 / y k0, humem⟩ hu
  have hP := (h.w.pnt X A T.toPre0AtEveryPrime).2 (M.d + 1) z.G io hOv hxC
  have hP' := (h.w.pnt X A T.toPre0AtEveryPrime).2 (M.d + 1) z.G io' hOv' hxC'
  have := (h.w.gal X A T.toPre0AtEveryPrime M.V M.ex.1).1
  obtain ⟨Dx, hDx, -⟩ := (h.w.om X A T M.V M.ex.1).2
  have hz0 : io (g j0 / g k0) = y j0 / y k0 := map_div₀ io _ _
  have hz0' : io' (g j0 / g k0) = y' j0 / y' k0 := map_div₀ io' _ _
  obtain ⟨L1, x1, F1, hL1, D1, hD1, hC1, hx1, hB1, ⟨k1, hk1⟩, hch1⟩ :=
    exists_log_derivation_chain_rule_atEveryPrime h T.toPre0AtEveryPrime z.G io hOv hxC hAl (insert (g j0 / g k0) (Finset.univ.image g))
  have hg1 : ∀ j, io (g j) ∈ L1 := fun j =>
    hB1 _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem g (Finset.mem_univ j)))
  have hz1 : io (g j0 / g k0) ∈ L1 := hB1 _ (Finset.mem_insert_self _ _)
  have hRat1 : ∀ r : L0.Rat p y, (L0.Rat p y).val r ∈ L1 :=
    ratioField_hom_mem_subfield z.G y (L0.Rat p y).val L1 hC1 fun j k r hr => by
      show (r : z.G.CC) ∈ L1
      rw [hr]; exact L1.div_mem (hg1 j) (hg1 k)
  have hrel1 := hf (L0.Rat p y).val y hyne (fun j k r hr => hr) hZ.2 L1 x1 F1 hL1 D1 hD1 hRat1
  have hfrm : ∀ j k, z.G.frm (z.c j) (fun i => z.etaAt XX y i k) = (w : z.G.CC) * z.E x j k := by
    intro j k
    simp only [GaussField₂.frm, PtAtEveryPrime.E, hE, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hvu : (L0.Rat p y).val ⟨y j0 / y k0, humem⟩ = io (g j0 / g k0) := hz0.symm
  have hstar : ∀ j, (f j : z.G.CC) * io (Dx (g j0 / g k0)) = -((w : z.G.CC) * io (g j)) := by
    intro j
    have a1 := hrel1 j k1
    rw [hfrm, hvu, hch1 Dx hDx _ hz1 k1, mul_assoc,
      matrix_entry_mul_theta_eq_neg_mul_deriv_atEveryPrime h T z g B U io x q hAlg hOm hCx hL1 hD1 hx1 j k1] at a1
    apply mul_right_cancel₀ hk1
    have a2 : (L0.Rat p y).val (f j) = (f j : z.G.CC) := rfl
    rw [a2] at a1
    linear_combination -a1
  have hDz : io (Dx (g j0 / g k0)) ≠ 0 := by
    intro e
    have h1 := hstar j1
    rw [e, mul_zero, eq_comm, neg_eq_zero] at h1
    exact (mul_ne_zero hwC ((map_ne_zero io).mpr hj1)) h1
  have hDz' : Dx (g j0 / g k0) ≠ 0 := fun e => hDz (by rw [e, map_zero])
  have hfj : ∀ j, (f j : z.G.CC) = io (-((w : T.KK) * g j) / Dx (g j0 / g k0)) := by
    intro j
    rw [map_div₀, map_neg, map_mul, map_natCast, eq_div_iff hDz]
    exact hstar j
  have hS := specialisation_of_linearIndependent_transfer z.G io io' hOv hOv' hP.1 g
  have hS' := specialisation_of_linearIndependent_transfer z.G io' io hOv' hOv hP'.1 g
  obtain ⟨φ, hφ⟩ := KY.exists_algHom_ratios_of_spec_of_spec z.G.CC (M.d + 1) y y' hyne hyne' hS hS'
  have hφf : ∀ j, φ (f j) = io' (-((w : T.KK) * g j) / Dx (g j0 / g k0)) := fun j =>
    ratioMap_apply_eq z.G io io' hOv hOv' hP.1 g φ hφ (f j) _ (hfj j)
  have hφu : φ ⟨y j0 / y k0, humem⟩ = io' (g j0 / g k0) := by rw [hφ j0 k0 _ rfl, hz0']
  obtain ⟨L2, x2, F2, hL2, D2, hD2, hC2, hx2, hB2, -, hch2⟩ :=
    exists_log_derivation_chain_rule_atEveryPrime h T.toPre0AtEveryPrime z.G io' hOv' hxC' hAl' (insert (g j0 / g k0) (Finset.univ.image g))
  have hg2 : ∀ j, io' (g j) ∈ L2 := fun j =>
    hB2 _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem g (Finset.mem_univ j)))
  have hz2 : io' (g j0 / g k0) ∈ L2 := hB2 _ (Finset.mem_insert_self _ _)
  have hQuotientLaurentOnBothSides : ∀ r, φ r ∈ L2 := ratioField_hom_mem_subfield z.G y φ L2 hC2 fun j k r hr => by
    rw [hφ j k r hr]; exact L2.div_mem (hg2 j) (hg2 k)
  have hrel2 := hf φ y' hyne' hφ hZ'.2 L2 x2 F2 hL2 D2 hD2 hQuotientLaurentOnBothSides
  have hfrm' : ∀ j k, z.G.frm (z.c j) (fun i => z.etaAt XX y' i k) = (w : z.G.CC) * z.E x' j k := by
    intro j k
    have a1 := hrel2 j k
    rw [hφf, hφu, hch2 Dx hDx _ hz2 k] at a1
    have a2 := matrix_entry_mul_theta_eq_neg_mul_deriv_atEveryPrime h T z g B U io' x' q' hAlg hOm hCx' hL2 hD2 hx2 j k
    have a3 : io' (-((w : T.KK) * g j) / Dx (g j0 / g k0)) * io' (Dx (g j0 / g k0)) =
        -((w : z.G.CC) * io' (g j)) := by
      rw [← map_mul, div_mul_cancel₀ _ hDz', map_neg, map_mul, map_natCast]
    apply mul_right_cancel₀ (CuspMultiplicityOne.gaussField_theta_ne_zero₄ z.G k)
    linear_combination a1 + D2 k (io' T.x) * a3 - (w : z.G.CC) * a2
  intro i k
  have hv := (h.clo X M z).1 (fun i => z.etaAt XX y' i k - (w : z.G.CC) * z.eta x' i k) (fun j => by
      have e2 : z.G.frm (z.c j) (fun i => z.etaAt XX y' i k - (w : z.G.CC) * z.eta x' i k) =
          z.G.frm (z.c j) (fun i => z.etaAt XX y' i k) - (w : z.G.CC) * z.E x' j k := by
        simp only [GaussField₂.frm, PtAtEveryPrime.E, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [e2, hfrm' j k, sub_self]) fun c hc => by
    have h0 : ∀ x0, z.Cl x0 → z.G.frm c (fun i => z.eta x0 i k) = 0 := fun x0 hx0 =>
      ((h.w.cl X M z).2.2.2.2.2.2.2.2 x0 hx0).2.2.1 c hc k
    have e1 : z.G.frm c (fun i => z.etaAt XX y' i k) = ∑ x0 ∈ XX.filter (fun x0 => z.HasBlockPointAt x0 y'),
        (z.m x0 : z.G.CC) * z.G.frm c (fun i => z.eta x0 i k) := by
      simp only [GaussField₂.frm, PtAtEveryPrime.etaAt, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have e2 : z.G.frm c (fun i => z.etaAt XX y' i k - (w : z.G.CC) * z.eta x' i k) =
        z.G.frm c (fun i => z.etaAt XX y' i k) - (w : z.G.CC) * z.G.frm c (fun i => z.eta x' i k) := by
      simp only [GaussField₂.frm, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e2, e1, h0 x' hCx'.1, mul_zero, sub_zero]
    exact Finset.sum_eq_zero fun x0 hx0 => by rw [h0 x0 (hXX.1 x0 (Finset.mem_filter.mp hx0).1), mul_zero]
  exact sub_eq_zero.mp (congrFun hv i)

end

end AbsoluteGrothendieck.W83.TransferAndWeights
