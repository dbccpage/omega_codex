import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Multiplicities.LeafColumns
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.CosetComponents.Restriction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Relations.PadicPowers

set_option autoImplicit false

namespace AbsoluteGrothendieck.TM.OpenSubgroupModule.Multiplicities₂
open AbsoluteGrothendieck.OpenSubgroupModule
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.TM.OpenSubgroupModule.TwistedConjugation₃ AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC]
  [CompleteSpace CC] {X : Ctx p}

theorem sh_mod (hFun : Fun_Cut p) (hRel : Rel_Cut p) (M M' : Mod X) (hV : M'.V ≤ M.V) {io : ℂ_[p] →+* CC}
    {β : Fin 1 → (Fin M.h → ℤ_[p]) → CC} {β' : Fin 1 → (Fin M'.h → ℤ_[p]) → CC} {w : Fin 1 → ℤ}
    (hT : M.Tan io β w) (hT' : M'.Tan io β' w) (hc : ∀ i, ∀ v ∈ M'.V, β' i (M'.ab v) = β i (M.ab v))
    (hn : ∀ v ∈ M.V, M.ab v = 0 → v ∈ M'.V) {r : Fin 1 → ℝ} (hr : ∀ i, 0 < r i)
    {Q : Finset (Fin M.h → ℤ_[p])} (hC : localisationDirectSumComponents β β' r Q) {μ : ℝ} (hμ : 0 ≤ μ) {Γ : Finset CC}
    (hA : (M'.lf io β' w).Acts r Γ μ) {q0 : Fin M.h → ℤ_[p]} (hq0 : q0 ∈ Q) (x : CC) :
    Module.finrank (LeafSeriesFractionField 0 CC) ((M.lf io β w).GrowthClassSpan r μ x) - 1 ≤
      Module.finrank (LeafSeriesFractionField 0 CC) ((M'.lf io β' w).GrowthClassSpan r μ (x - β 0 q0)) - 1 := by
  obtain ⟨R1, R2⟩ := Comp.inclusionMatrix_mul_senMatrix_onLeaf hFun X M M' hV io β β' w hT hc
  let A : Matrix (Fin M'.R) (Fin M.R) (LeafSeriesFractionField 0 CC) := of fun l i => ik (onL io β (zA p (M.D (M'.b l : X.Ph) i)))
  have hAD : ∀ l, A l = sh_D M io β (M'.b l) := fun l => funext fun i => (sh_F_apply io β _).symm
  have hAv : ∀ ψ l, (A *ᵥ ψ) l = ψ ⬝ᵥ sh_D M io β (M'.b l) := fun ψ l => by
    rw [← hAD, dotProduct_comm]; rfl
  have hb : ∀ l, (M'.b l : X.Ph) ∈ M.V.comap X.pr := fun l => hV (M'.b l).2
  have he : ∀ y ∈ M'.V.comap X.pr, sh_e β' (M'.ab (X.pr y)) = sh_e β (M.ab (X.pr y)) := fun y hy => by
    simp only [sh_e, hc _ _ hy]
  have hd' : ∀ l, (M'.lf io β' w).dK l = sh_e β (M.ab (X.pr (M'.b l))) - 1 := fun l => by
    rw [leaf_differential_eq_exp_sub_one M' hT', he _ (M'.b l).2]
  have F1 : ∀ y ∈ M'.V.comap X.pr, ∀ ψ, sh_D M' io β' y ⬝ᵥ (A *ᵥ ψ) = ψ ⬝ᵥ sh_D M io β y := fun y hy ψ => by
    rw [dotProduct_mulVec, dotProduct_comm]
    congr 1
    funext i
    simp only [vecMul, dotProduct, sh_D, sh_F_apply, R1 y hy i, map_sum, map_mul, A, of_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have a2 : A *ᵥ (M.lf io β w).dK = (M'.lf io β' w).dK := funext fun l => by
    rw [hAv, dotProduct_comm, sh_D_d M hRel hT (hb l), hd']
  have cj : ∀ g ∈ M.V.comap X.pr, leafConjugationMatrix (M'.lf io β' w) β r A (M.ab (X.pr g)) (sh_D M io β g) := fun g hg => by
    have hm : ∀ l, g * M'.b l * g⁻¹ ∈ M'.V.comap X.pr := fun l => by
      have h1 : g * M'.b l * g⁻¹ ∈ M.V.comap X.pr :=
        Subgroup.mul_mem _ (Subgroup.mul_mem _ hg (hb l)) (Subgroup.inv_mem _ hg)
      have h2 : g * M'.b l * g⁻¹ * (M'.b l : X.Ph)⁻¹ ∈ M'.V.comap X.pr :=
        hn _ (Subgroup.mul_mem _ h1 (Subgroup.inv_mem _ (hb l)) :
          g * M'.b l * g⁻¹ * (M'.b l : X.Ph)⁻¹ ∈ M.V.comap X.pr) (by
          have e := sh_ab_div (isHom_module_ab_comp_pr M) h1 (hb l)
          rw [sh_ab_conj M hg (hb l), sub_self] at e
          exact e)
      simpa using Subgroup.mul_mem _ h2 (M'.b l).2
    refine ⟨of fun l => sh_D M' io β' (g * M'.b l * g⁻¹), fun i j => sh_F_le M' hT' hr _, funext fun l => ?_,
      fun ψ => funext fun l => ?_⟩
    · change sh_D M' io β' (g * M'.b l * g⁻¹) ⬝ᵥ _ = _
      rw [sh_D_d M' hRel hT' (hm l), he _ (hm l), sh_ab_conj M hg (hb l), hd']
    · change sh_D M' io β' (g * M'.b l * g⁻¹) ⬝ᵥ _ = _
      rw [F1 _ (hm l), sh_D_conj M hT hg (hb l), dotProduct_sub, dotProduct_smul, dotProduct_smul, ← hAv, ← hd']
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
  have hr' : ∀ i, 0 ≤ r i := fun i => (hr i).le
  refine sh_leaf (M.lf io β w) (M'.lf io β' w) (leafCompatibility_leafModule M'.toDat hT') hC hr' (tangentForm_add M.toDat hT)
    (tangentForm_add M'.toDat hT') (fun i => ⟨1, ?_⟩) (fun k i => ⟨1, ?_⟩) hμ hA A (fun l i => ?_) a2
    (fun ψ hψ => (mem_W1 _ _).2 fun k => ?_) (sh_res_Th (M.lf io β w) (M'.lf io β' w) rfl _ R2)
    (fun z => ?_) (fun i => ⟨_, sh_D_b M (io := io) (β := β) i ▸ cj _ (M.b i).2⟩) hq0 x
  · have := sh_F_le M' hT' hr (th p (M'.δ i) - 1)
    rwa [sh_F_apply] at this
  · have := sh_F_le M' hT' hr (M'.ρ k i)
    rwa [sh_F_apply] at this
  · rw [hAD]; exact sh_F_le M hT hr _
  · have h1 : X.pr (M'.q k * SenOperatorDepthTwo.w21_x X.gen * (M'.q k)⁻¹) = 1 := by simp [Rel.pr_surfaceRelator_eq_one X.toSurfaceGroupLiftData]
    have h2 : M'.q k * SenOperatorDepthTwo.w21_x X.gen * (M'.q k)⁻¹ ∈ M'.V.comap X.pr := by
      rw [Subgroup.mem_comap, h1]; exact M'.V.one_mem
    have e := F1 _ h2 ψ
    rw [sh_D_rel M hRel hψ h1, dotProduct_comm] at e
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) e
    rw [sh_D, ← M'.ρ_eq k, sh_F_apply]; rfl
  · obtain ⟨v, hv, rfl⟩ := M.pair.2.2.2.1 z
    obtain ⟨g, rfl⟩ := X.lift.2.2.2.1 v
    exact ⟨_, cj g hv⟩

end
end AbsoluteGrothendieck.TM.OpenSubgroupModule.Multiplicities₂
