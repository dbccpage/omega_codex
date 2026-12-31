import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.FreeProduct.FreeProPGroup

namespace AbsoluteGrothendieck.ClosedSurfaceGroups.FreeProPProduct
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.MagnusFoxCusps.Top Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {D1 D2 G : Type} [Group D1] [TopologicalSpace D1] [Group D2] [TopologicalSpace D2]
  [Group G] [TopologicalSpace G] {R1 R2 : ℕ} {b1 : Fin R1 → (⊤ : Subgroup D1)}
  {b2 : Fin R2 → (⊤ : Subgroup D2)} {x : Fin (R1 + R2 + 1) → (⊤ : Subgroup G)} {j1 : D1 →* G}
  {j2 : D2 →* G}

theorem freeProduct_existsUnique_continuous_lift (h1 : IsFreeProPBasis p ⊤ R1 b1) (h2 : IsFreeProPBasis p ⊤ R2 b2)
    (hx : IsFreeProPBasis p ⊤ (R1 + R2 + 1) x) (hc1 : Continuous j1) (hc2 : Continuous j2)
    (hj1 : ∀ i, j1 (b1 i) = x (Fin.castSucc (Fin.castAdd R2 i)))
    (hj2 : ∀ i, j2 (b2 i) = x (Fin.castSucc (Fin.natAdd R1 i)))
    (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (hF : ProP p F) (i1 : D1 →* F) (i2 : D2 →* F) (τ : F)
    (hi1 : Continuous i1) (hi2 : Continuous i2) :
    ∃! q : G →* F, Continuous q ∧ (∀ d, q (j1 d) = i1 d) ∧ (∀ d, q (j2 d) = i2 d) ∧
      q (x (Fin.last _)) = τ := by
  obtain ⟨q, hq, hqx⟩ := freeProP_exists_hom_of_basis p hx F hF
    (Fin.lastCases τ (Fin.addCases (fun i => i1 (b1 i)) (fun i => i2 (b2 i))))
  have e1 : q.comp j1 = i1 := freeProP_hom_ext_of_basis p h1 F hF _ _ (hq.comp hc1) hi1 fun i => by
    rw [MonoidHom.comp_apply, hj1, hqx, Fin.lastCases_castSucc, Fin.addCases_left]
  have e2 : q.comp j2 = i2 := freeProP_hom_ext_of_basis p h2 F hF _ _ (hq.comp hc2) hi2 fun i => by
    rw [MonoidHom.comp_apply, hj2, hqx, Fin.lastCases_castSucc, Fin.addCases_right]
  have e3 : q (x (Fin.last _)) = τ := by rw [hqx, Fin.lastCases_last]
  refine ⟨q, ⟨hq, DFunLike.congr_fun e1, DFunLike.congr_fun e2, e3⟩, fun q' h => ?_⟩
  refine freeProP_hom_ext_of_basis p hx F hF _ _ h.1 hq fun k => ?_
  rcases fin_add_succ_castAdd_or_natAdd_or_last k with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
  · rw [← hj1, h.2.1, ← e1]; rfl
  · rw [← hj2, h.2.2.1, ← e2]; rfl
  · rw [h.2.2.2, e3]
end

theorem freeProduct_two_free_one_letter_holds : FreeProductExistsUniversal p := by
  intro H D1 D2 _ _ _ _ _ _ _ _ _ _ _ _ ρ1 ρ2 f R1 R2 b1 b2 hB1 hB2 hf hcoc
  obtain ⟨G, _, _, _, _, _, _, x, hG, hx⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.ProPCompletion₂.freeProPGroupExists_holds p (R1 + R2 + 1)
  obtain ⟨j1, hc1, hj1⟩ := freeProP_exists_hom_of_basis p hB1.2.2.2.1 G hG
    (fun i => (x (Fin.castSucc (Fin.castAdd R2 i)) : G))
  obtain ⟨j2, hc2, hj2⟩ := freeProP_exists_hom_of_basis p hB2.2.2.2.1 G hG
    (fun i => (x (Fin.castSucc (Fin.natAdd R1 i)) : G))
  have hUP := fun (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] =>
      freeProduct_existsUnique_continuous_lift p hB1.2.2.2.1 hB2.2.2.2.1 hx hc1 hc2 hj1 hj2 F
  have hA1 : ∀ σ, Continuous (ρ1 σ) := fun σ =>
    hB1.2.2.2.2.comp (continuous_const.prodMk continuous_id)
  have hA2 : ∀ σ, Continuous (ρ2 σ) := fun σ =>
    hB2.2.2.2.2.comp (continuous_const.prodMk continuous_id)
  choose E hEc hE1 hE2 hEt using fun σ : H => (hUP G hG (j1.comp (ρ1 σ).toMonoidHom)
    (j2.comp (ρ2 σ).toMonoidHom) (x (Fin.last _) * j1 (f σ)) (hc1.comp (hA1 σ))
    (hc2.comp (hA2 σ))).exists
  replace hE1 : ∀ σ d, E σ (j1 d) = j1 (ρ1 σ d) := hE1
  replace hE2 : ∀ σ d, E σ (j2 d) = j2 (ρ2 σ d) := hE2
  have hU : ∀ q q' : G →* G, Continuous q → Continuous q' → (∀ d, q (j1 d) = q' (j1 d)) →
      (∀ d, q (j2 d) = q' (j2 d)) → q (x (Fin.last _)) = q' (x (Fin.last _)) → q = q' :=
    fun q q' hq hq' a1 a2 a3 => (hUP G hG (q'.comp j1) (q'.comp j2) (q' (x (Fin.last _)))
      (hq'.comp hc1) (hq'.comp hc2)).unique ⟨hq, a1, a2, a3⟩
      ⟨hq', fun _ => rfl, fun _ => rfl, rfl⟩
  have hf1 : f 1 = 1 := by
    have h := hcoc 1 1
    rw [mul_one, map_one, MulAut.one_apply] at h
    exact mul_left_cancel (a := f 1) (by rw [mul_one]; exact h.symm)
  have hone : E 1 = MonoidHom.id G := hU _ _ (hEc 1) continuous_id
    (fun d => by rw [hE1]; simp) (fun d => by rw [hE2]; simp) (by rw [hEt, hf1]; simp)
  have hmul : ∀ σ τ, E (σ * τ) = (E σ).comp (E τ) := fun σ τ =>
    hU _ _ (hEc _) ((hEc σ).comp (hEc τ))
      (fun d => by rw [MonoidHom.comp_apply, hE1, hE1, hE1]; simp)
      (fun d => by rw [MonoidHom.comp_apply, hE2, hE2, hE2]; simp)
      (by rw [MonoidHom.comp_apply, hEt, hEt, map_mul, hEt, hE1, hcoc, map_mul, mul_assoc])
  have hact : isJointlyContinuousAction p H G (mulAutHomOfEndFamily E hone hmul) := by
    refine freeProP_continuous_uncurry_of_basis p hx hG E hEc fun k => ?_
    rcases fin_add_succ_castAdd_or_natAdd_or_last k with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
    · simp only [← hj1, hE1]
      exact hc1.comp (hB1.2.2.2.2.comp (continuous_id.prodMk continuous_const))
    · simp only [← hj2, hE2]
      exact hc2.comp (hB2.2.2.2.2.comp (continuous_id.prodMk continuous_const))
    · simp only [hEt]
      exact continuous_const.mul (hc1.comp hf)
  refine ⟨G, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, R1 + R2 + 1, mulAutHomOfEndFamily E hone hmul, x, j1, j2, x (Fin.last _),
    ⟨⟨hB1.1, hB1.2.1, hG, hx, hact⟩, hc1, hc2, hE1, hE2, hEt, fun k => ?_⟩,
    fun F _ _ _ _ _ _ => hUP F⟩
  rcases fin_add_succ_castAdd_or_natAdd_or_last k with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
  · exact Or.inl ⟨i, (hj1 i).symm⟩
  · exact Or.inr (Or.inl ⟨i, (hj2 i).symm⟩)
  · exact Or.inr (Or.inr rfl)

end
end AbsoluteGrothendieck.ClosedSurfaceGroups.FreeProPProduct
