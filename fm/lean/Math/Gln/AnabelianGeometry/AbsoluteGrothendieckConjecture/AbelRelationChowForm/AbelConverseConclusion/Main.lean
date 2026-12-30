import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.AbelConverseConclusion.ProductDegreeForms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.AbelConverseData.AlgebraicIndependence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussCompletionMoments.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveAndResidues.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.AbelConverseData.AlgebraicIndependence

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.Lr
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂ AbsoluteGrothendieck.ResiduesAndForms.P.LocalResidues AbsoluteGrothendieck.PointsSpecialisationsForms.Lv Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem abelConverse_conclusion_of_abelConverseData {X : Ctx p} {M : Mod X} (z : Pt M) (XX : Finset z.G.CC) (hXX : z.Reps XX)
    (hab : abelConverseData₂ z XX) : lr_Pack z XX := by
  classical
  obtain ⟨K, _, _, _, _, iK, hdisc, hnorm, HH, _, _, _, _, D', jH, E, yv, ρ, N, x, hEmb, hjE, hdat⟩ := hab
  obtain ⟨-, h, hh, φ, hφc, hφκ, hφθ, hφD, HH', _, _, _, _, ψ, hψ, D'', hD'', Y, _, u, Mm, hyp, hg1, hg2,
    hpost⟩ := abAB_whole_thm K hdisc M.d HH D' XX (fun i => ((z.m i : ℕ) : K)) E yv ρ (Fin N) x hdat
  obtain ⟨hκ, hθ, -, hD⟩ := hEmb
  have hyp0 := hyp
  obtain ⟨hD1, hinj, hu0, hune, hMne, -, -, -, -, -, hθu⟩ := id hyp
  set j' : HH' →+* z.G.CC := jH.comp ψ.symm.toRingHom with hj'
  have hj'ψ : ∀ b, j' (ψ b) = jH b := fun b => by simp [j']
  have hdet : IsUnit h.det := (inverseCongruentOne_thm K (M.d + 1) h hh).1
  have hhinv : h * h⁻¹ = 1 := Matrix.mul_nonsing_inv h hdet
  have hinvh : h⁻¹ * h = 1 := Matrix.nonsing_inv_mul h hdet
  have hκ' : ∀ c, j' (extensionConstHom K M.d HH' c) = z.G.io (iK c) := by
    intro c
    have h1 : φ.symm (gaussCompletionConst K M.d c) = gaussCompletionConst K M.d c := by rw [RingEquiv.symm_apply_eq, hφκ]
    calc j' (extensionConstHom K M.d HH' c) = j' (algebraMap _ HH' (φ.symm (gaussCompletionConst K M.d c))) := by rw [h1]; rfl
      _ = jH (algebraMap _ HH (gaussCompletionConst K M.d c)) := by rw [← hψ, hj'ψ]
      _ = z.G.io (iK c) := hκ c
  have hθ' : ∀ a, j' (extensionVar K M.d HH' a) = ∑ l, z.G.io (iK (h⁻¹ l a)) * z.G.θ l := by
    intro a
    calc j' (extensionVar K M.d HH' a) = j' (algebraMap _ HH' (φ.symm (φ (gaussCompletionVar K M.d a)))) := by
          rw [RingEquiv.symm_apply_apply]; rfl
      _ = jH (algebraMap _ HH (φ (gaussCompletionVar K M.d a))) := by rw [← hψ, hj'ψ]
      _ = ∑ l, z.G.io (iK (h⁻¹ l a)) * z.G.θ l := by
          rw [hφθ, map_sum, map_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [map_mul, map_mul]
          exact congrArg₂ (· * ·) (hκ _) (hθ l)
  let A' : Matrix (Fin (M.d + 1)) (Fin (M.d + 1)) z.G.CC := (h.map iK).map z.G.io
  let B' : Matrix (Fin (M.d + 1)) (Fin (M.d + 1)) z.G.CC := (h⁻¹.map iK).map z.G.io
  have hAB : A' * B' = 1 := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, hhinv, Matrix.map_one _ (map_zero iK) (map_one iK),
      Matrix.map_one _ (map_zero _) (map_one _)]
  have hBA : B' * A' = 1 := mul_eq_one_comm.1 hAB
  let w : z.G.CC → Fin (M.d + 1) → z.G.CC := fun x => if hx : x ∈ XX then (fun l => jH (yv ⟨x, hx⟩ l)) else 0
  have hw : ∀ i : XX, (fun a => j' (ψ (∑ l, extensionConstHom K M.d HH (h a l) * yv i l))) = A'.mulVec (w i) := fun i => by
    funext a
    simp only [hj'ψ, map_sum jH, map_mul, hκ, w, dif_pos i.2]
    rfl
  have hE : ∀ i : XX, (∃ a k, E i a k ≠ 0) ↔ z.E i ≠ 0 := fun i => by
    simp only [ne_eq, funext_iff, not_forall, ← hjE, Pi.zero_apply, map_eq_zero]
  have hw0 : ∀ i : XX, z.E i ≠ 0 → w i ≠ 0 := fun i hi h0 => by
    obtain ⟨a, k, h1⟩ := (hE i).2 hi
    refine ((hdat.2.1 i).resolve_left fun h2 => h1 (h2 a k)).2.2.1 (funext fun l => jH.injective ?_)
    simpa [w] using congrFun h0 l
  have hv0 : ∀ i : XX, z.E i ≠ 0 → (fun a => ψ (∑ l, extensionConstHom K M.d HH (h a l) * yv i l)) ≠ 0 := fun i hi h0 =>
    hw0 i hi (by
      rw [← Matrix.one_mulVec (w i), ← hBA, ← Matrix.mulVec_mulVec, ← hw]
      exact (congrArg B'.mulVec (funext fun a => by rw [congrFun h0 a]; exact map_zero _)).trans
        (Matrix.mulVec_zero _))
  have hT : ∀ v : Fin (M.d + 1) → HH', v ≠ 0 → ∀ a k, j' (∑ i, (if (∃ a k, E i a k ≠ 0) ∧
      areProportional (fun a => ψ (∑ l, extensionConstHom K M.d HH (h a l) * yv i l)) v
      then extensionConstHom K M.d HH' ((z.m i : ℕ) : K) * ψ (∑ a', ∑ k', extensionConstHom K M.d HH (h a a') *
        extensionConstHom K M.d HH (h k k') * E i a' k') else 0)) = ∑ a', ∑ k', A' a a' * A' k k' *
      lr_S XX (fun x => (z.m x : z.G.CC)) z.E w (B'.mulVec fun l => j' (v l)) a' k' := fun v hv a k => by
    rw [← lr_abs_T _ _ _ _ A' B' hBA hAB, lr_T, ← Finset.sum_coe_sort XX, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [apply_ite j', map_zero]
    refine if_congr ?_ ?_ rfl
    · rw [hE]
      exact and_congr_right fun hi => by rw [lr_prop_map j' _ _ (hv0 i hi) hv, hw]
    · simp only [map_mul, hj'ψ, map_sum jH, hκ, hjE, map_natCast]
      rfl
  have hwi : ∀ i : XX, w ↑i = fun l => jH (yv i l) := fun i => by simp [w, i.2]
  let e := Fintype.equivFin Y
  refine ⟨Fintype.card Y, fun a l => j' (u (e.symm a) l), fun a => j' (Mm (e.symm a)), h.map iK, h⁻¹.map iK,
    w, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Matrix.map_mul, hhinv, Matrix.map_one _ (map_zero iK) (map_one iK)]
  · rw [← Matrix.map_mul, hinvh, Matrix.map_one _ (map_zero iK) (map_one iK)]
  · intro a
    simp only [hu0, map_one]
  · intro a a' hE
    have h2 : u (e.symm a) = u (e.symm a') := funext fun l => j'.injective (congrFun hE l)
    exact e.symm.injective (hinj h2)
  · intro a
    exact (map_ne_zero j').2 (hMne _)
  · intro a
    have h3 := congrArg j' (hθu (e.symm a))
    rw [map_sum, map_zero] at h3
    simp only [map_mul, hθ', lr_mv, Matrix.map_apply, Finset.mul_sum, Finset.sum_mul] at h3 ⊢
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => by ring).trans h3
  · intro x hx
    rcases hdat.2.1 ⟨x, hx⟩ with h0 | ⟨hρ, hEρ, hyv, -⟩
    · left
      funext a k
      rw [← hjE ⟨x, hx⟩ a k, h0, map_zero]
      rfl
    · right
      refine ⟨?_, jH (ρ ⟨x, hx⟩), (map_ne_zero jH).2 hρ, fun a k => ?_⟩
      · have hw1 := hwi ⟨x, hx⟩
        dsimp only at hw1
        rw [hw1]
        intro h0
        apply hyv
        funext l
        exact jH.injective (by simpa using congrFun h0 l)
      · have hw1 := hwi ⟨x, hx⟩
        dsimp only at hw1
        rw [← hjE ⟨x, hx⟩ a k, hEρ, hw1, map_mul, map_mul]
  · intro a j k
    refine (abs_unmat A' B' hBA _ (fun j k => j' (Mm (e.symm a)) * j' (u (e.symm a) j) * j' (u (e.symm a) k))
      (fun j k => (hT (u (e.symm a)) (fun h0 => hune _ 0 (congrFun h0 0)) j k).symm.trans
        (by rw [hg1, map_mul, map_mul])) j k).trans ?_
    simp only [lr_mv, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
      simp only [B', Matrix.map_apply]; ring
  · intro v hv hn
    by_contra h0
    obtain ⟨a, ha⟩ := Function.ne_iff.1 h0
    obtain ⟨k, hk⟩ := Function.ne_iff.1 ha
    obtain ⟨i, hi, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    obtain ⟨h2, c, hc⟩ : z.E i ≠ 0 ∧ ∃ c : z.G.CC, w i = c • v := by_contra fun h => h1 (if_neg h)
    have hc0 : c ≠ 0 := fun h => hw0 ⟨i, hi⟩ h2 (by rw [hc, h, zero_smul])
    have hb : B'.mulVec (A'.mulVec (w i)) = w i := by rw [Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec]
    refine hk (((abs_unmat A' B' hBA _ (fun _ _ => 0) (fun a k => ?_) a k)).trans (by simp))
    rw [← lr_S_smul _ _ _ _ _ c hc0, ← hc, ← hb, ← hw ⟨i, hi⟩, ← hT _ (hv0 ⟨i, hi⟩ h2), hg2 _ (hv0 ⟨i, hi⟩ h2), map_zero]
    intro y hy
    obtain ⟨c', hc'⟩ := (lr_prop_map j' _ _ (hv0 ⟨i, hi⟩ h2) fun h0 => hune _ 0 (congrFun h0 0)).1 hy
    refine hn (e y) (c⁻¹ * c') ?_
    rw [hw] at hc'
    simp only [e.symm_apply_apply]
    rw [mul_smul, eq_inv_smul_iff₀ hc0, ← hc, ← hb, hc', Matrix.mulVec_smul]
    rfl
  · exact fun mm => coeff_prod_linearForms_mem hdisc hyp iK j' hκ' _ (fun a => by
      rw [hθ']
      exact sum_mem fun l _ => mul_mem (IntermediateField.algebraMap_mem _ _)
        (IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩)) e mm
  · exact fun a => lr_p11 hdisc hyp iK j' hκ' _
  · intro a
    obtain ⟨H, G, V, W, h12⟩ := aeval_relations_map_to_gaussField hdisc hyp iK j' hκ' (e.symm a)
    refine ⟨H, G, V, W, fun a' hs L x0 F hL D hDD hm i => ?_⟩
    obtain ⟨v, hv, h13⟩ := h12 (e.symm a') hs
    rw [h13, ← hv]
    congr 1
    refine (derivation_eq_sum_after_change_of_basis ψ jH D' (fun i l => extensionConstHom K M.d HH (h i l)) hD'' z.G.θ
      (gaussField_theta_algebraicIndependent z.G).linearIndependent.ne_zero D v (fun k => hD L x0 F hL D hDD k _ (by rw [← hv] at hm; exact hm)) i).trans ?_
    exact Finset.sum_congr rfl fun l _ => by rw [hκ]; rfl

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.Lr
