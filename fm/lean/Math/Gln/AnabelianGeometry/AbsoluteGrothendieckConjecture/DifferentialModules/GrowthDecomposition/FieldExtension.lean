import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.GrowthDecomposition.LinearIndependence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.GrowthDecomposition.Main

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open Polynomial
noncomputable section

theorem dec_ext (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
    [IsAlgClosed CC] (μ0 : ℝ) (r : ℕ) (hG : GradedOrGrowthStatement CC μ0 r) (hL : LinkStatement CC μ0 r)
    (hD : WeightZeroOneDecomposition CC μ0 r) : ExtensionStatement CC μ0 r := by
  classical
  intro y y' t Γ lam hl hμ
  obtain ⟨B, hB⟩ := t.gauge
  have L1 := hL y y' y.Ψ (RingHom.id _) t.j (algebraMap CC y.Ψ) y.D y.A 1 B
    (fun f => (t.j_norm f).le) (fun _ => rfl) t.j_algebraMap (fun _ => rfl) t.j_D (dec_gauge_one y) hB
  have L2 := hL y' y y.Ψ t.j (RingHom.id _) (algebraMap CC y.Ψ) y.D y.A B 1
    (fun f => (t.j_norm f).ge) t.j_algebraMap (fun _ => rfl) t.j_D (fun _ => rfl) hB (dec_gauge_one y)
  have hup : ∀ x (w : Fin r → y.Ψ), w ∈ y.GrowthSpace₂ x lam → (B.mulVec fun i => t.j (w i)) ∈ y'.GrowthSpace₂ x lam :=
    fun x w hw => L1.2 x lam w (by rw [Matrix.one_mulVec]; exact hw)
  refine ⟨⟨L1.1 Γ lam hl hμ, L2.1 Γ lam hl hμ⟩, ?_⟩
  rintro x l hsep hx hact P ⟨m, b, U, hind, hspan, hsh, hU, rfl⟩
  obtain ⟨e, hesum, he⟩ := hD y Γ lam hl hμ hsep hact
  obtain ⟨e', -, he'⟩ := hD y' Γ lam hl hμ hsep (L1.1 Γ lam hl hμ hact)
  obtain ⟨W', hW'⟩ := (hG y').2.1 x lam hμ
  refine ⟨m, fun k => B.mulVec fun i => t.j (b k i), U.map t.j, ?_, ?_, fun k => ?_, fun i k => ?_, ?_⟩
  · refine (dec_indep t.j b hind).map' B.mulVecLin (LinearMap.ker_eq_bot.2 ?_)
    exact Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det B).2 hB.1)
  · refine Set.Subset.antisymm ?_ fun w hw => ?_
    · rw [← hW']
      refine Submodule.span_le.2 ?_
      rintro _ ⟨k, rfl⟩
      rw [hW']
      exact hup x _ (by rw [← hspan]; exact Submodule.subset_span ⟨k, rfl⟩)
    · obtain ⟨g, hg⟩ : ∃ g, B.mulVec g = w :=
        ⟨B⁻¹.mulVec w, by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hB.1, Matrix.one_mulVec]⟩
      have h1 : g = ∑ a, g a • ∑ x' ∈ Γ, fun i => t.j (e x' (Pi.single a 1) i) := by
        have h2 : ∀ a, (∑ x' ∈ Γ, fun i => t.j (e x' (Pi.single a 1) i)) = Pi.single a (1 : y'.Ψ) := by
          intro a
          funext i
          rw [Finset.sum_apply, ← map_sum, ← Finset.sum_apply, hesum, Pi.single_apply, Pi.single_apply]
          split_ifs <;> simp
        simp only [h2]
        funext i
        simp [Finset.sum_apply, Pi.single_apply]
      have h3 : w = ∑ a, g a • e' x (∑ x' ∈ Γ, B.mulVec fun i => t.j (e x' (Pi.single a 1) i)) := by
        rw [← (he' x hx).2.1 w hw, ← hg]
        conv_lhs => rw [h1]
        simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, map_sum, map_smul]
      rw [h3]
      refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ ?_
      rw [map_sum, Finset.sum_eq_single_of_mem x hx fun x' hx' hne =>
        (he' x hx).2.2.2.1 x' lam le_rfl (hsep x hx x' hx' hne.symm) _ (hup x' _ ((he x' hx').1 _)),
        (he' x hx).2.1 _ (hup x _ ((he x hx).1 _))]
      exact dec_span t.j b B _ (by rw [← SetLike.mem_coe, hspan]; exact (he x hx).1 _)
  · rw [dec_sh_ext t hB, hsh, dec_j_smul, Matrix.mulVec_smul]
    congr 1
    have : (fun i => t.j ((∑ a, U a k • b a) i)) = ∑ a, t.j (U a k) • fun i => t.j (b a i) := by
      funext i; simp [Finset.sum_apply]
    rw [this, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul, Matrix.map_apply]
  · rw [Matrix.map_apply, t.j_norm]; exact hU i k
  · exact (Matrix.charpoly_map U t.j).symm

end
end AbsoluteGrothendieck.DifferentialModuleFamily
