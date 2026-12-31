import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.ChainLimit.LimitGroups

namespace AbsoluteGrothendieck.ProfiniteNodalTheorem.ChainLimit
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ inc prj)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll FreeAll InAll IsCompatiblePrimitiveRootSystem₃ NuA IsGaloisTowerRamifiedAtCusps Mal IsOpenNormalInExtension Quo MkAll IsQuotE)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality (self_mem_procyclic procyclic_le_of_isClosed₄ procyclic_map_of_continuous mem_sup_iff_mulAut_mem_sup)

variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {k n : ℕ} {S : Sk k n}
  {x : Fin n → π.ker} {L : ℕ → Lev π S}

theorem noInclusions_of_chainLimit (hπ : Continuous π) (hG : ∀ i : ℕ, (L i).IsGroupData x) (hL : ∀ i : ℕ, (L i).IsQuotientLevel (L (i + 1)))
    (h3 : ∀ f : π.ker, (∀ i : ℕ, f ∈ (L i).R) → f = 1) {D : Fin (S.r + 1) → Subgroup π.ker} {y : GraphFlag k n → π.ker}
    {t : Fin k → π.ker} (h : lm_Lim L D y t) : NoInclusionsBetweenVertexGroups D := by
  have := ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p hπ
  have hn : ∀ i : ℕ, (L i).R.Normal := fun i => normal_of_conjNormal_mem (hG i).2.1
  refine lm_rig (fun i => (L i).R) (fun i => (hG i).1) (fun i => (hL i).1) h3 h.1 fun i => ?_
  rw [funext (h.2.1 i)]
  exact (hG i).2.2.2.2.2.2.1

theorem isGraphOfGroups_of_chainLimit (hπ : Continuous π) (hG : ∀ i : ℕ, (L i).IsGroupData x) (hL : ∀ i : ℕ, (L i).IsQuotientLevel (L (i + 1)))
    (h3 : ∀ f : π.ker, (∀ i : ℕ, f ∈ (L i).R) → f = 1) (L1 : Lev π S) (hR : L1.R = ⊥)
    (h : lm_Lim L L1.D L1.y L1.t) : L1.IsGroupData x := by
  have := ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p hπ
  have hn : ∀ i : ℕ, (L i).R.Normal := fun i => normal_of_conjNormal_mem (hG i).2.1
  have h1 : ∀ i : ℕ, IsClosed ((L i).R : Set π.ker) := fun i => (hG i).1
  have h2 : ∀ i : ℕ, (L (i + 1)).R ≤ (L i).R := fun i => (hL i).1
  have hc : ∀ y : π.ker, IsClosed (Cyc y : Set π.ker) := fun y => Subgroup.isClosed_topologicalClosure _
  have hr := noInclusions_of_chainLimit hπ hG hL h3 h
  obtain ⟨c1, c2, c3, c4⟩ := h
  have hJ : ∀ b : GraphFlag k n, L1.J b = Cyc (L1.y b) := fun b => by rw [Lev.J, hR, sup_bot_eq]
  refine ⟨by rw [hR]; exact isClosed_singleton, fun e u hu => ?_, fun v => ⟨c1 v, by rw [hR]; exact bot_le⟩,
    fun e => ?_, fun j => ?_, fun b b1 b2 b3 => ?_, hr, fun e b => ?_⟩
  · rw [hR, Subgroup.mem_bot] at hu ⊢
    rw [hu, map_one]
  · rw [hJ, hJ]
    refine lm_onto_lim (fun i => (L i).R) h1 h2 h3 (hc _) (hc _) fun i d => ?_
    rw [c3, c3]
    have a := c4 i e
    have b := (hG i).2.2.2.1 e ((L1.t e * ((L i).t e)⁻¹)⁻¹ * d * (L1.t e * ((L i).t e)⁻¹))
    rw [mul_mem_cancel_right a, mul_mem_cancel_left (inv_mem a)] at b
    simpa [mul_assoc] using b
  · rw [hJ, hR, sup_bot_eq]
    obtain ⟨_, f, hf, -⟩ := lm_two (fun i => (L i).R) h1 h2 h3 (ι := Unit) (ψ := 1) continuous_id (fun _ _ => Iff.rfl)
      (hc (L1.y (Sum.inr j))) (hc (L1.y (Sum.inr j))) (fun _ => hc (x j)) (fun _ => hc (x j)) fun i => by
        obtain ⟨f, hf⟩ := (hG i).2.2.2.2.1 j
        rw [← c3] at hf
        exact ⟨(), f, hf, hf⟩
    exact ⟨f, hf⟩
  · obtain ⟨i, hi⟩ := lm_lc (fun i => (L i).R) h1 h2 h3 b b1
    have b4 : ∀ (v : Fin (S.r + 1)) (f : π.ker), ∀ d ∈ (L i).D v, b v (f * d) = b v f := fun v f d hd => by
      rw [← c2] at hd
      obtain ⟨a, ha, m, hm, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hd
      rw [← mul_assoc, hi v _ m hm, b2 v f a ha]
    refine (hG i).2.2.2.2.2.1 b b1 b4 fun e f => ?_
    rw [← b4 _ f _ (inv_mem (flagGroup_le_vertexGroup_of_level (hG i) _ (c4 i e))), ← b3]
    congr 1
    group
  · simp only [hJ]
    refine lm_two (fun i => (L i).R) h1 h2 h3 (ι := GraphFlag k n) (B := fun b' => L1.D (S.vx b'))
      (B' := fun b' => Cyc (L1.y b')) ?_ (fun i z => ⟨(hG i).2.1 e z, fun hz => by simpa using (hG i).2.1 e⁻¹ _ hz⟩)
      (c1 _) (hc _) (fun _ => c1 _) (fun _ => hc _) fun i => ?_
    · rw [← map_inv]
      exact ProfiniteSurfaceGroupLocal.TowerChain.as_cont p π e⁻¹
    · simp only [c2, c3]
      exact (hG i).2.2.2.2.2.2.2 e b

end
end AbsoluteGrothendieck.ProfiniteNodalTheorem.ChainLimit
