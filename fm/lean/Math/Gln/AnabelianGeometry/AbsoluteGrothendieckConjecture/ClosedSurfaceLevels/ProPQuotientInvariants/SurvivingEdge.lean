import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.ProPQuotientInvariants.ProcyclicSubgroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.SufficientConditions.OpenSubgroup

namespace AbsoluteGrothendieck.ClosedGroupLevels.ProPQuotientInvariants
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.LevelTreeComparison.Ba
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (Up largest_proL_quotient_holds)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.TowerChain (as_cpt)
noncomputable section
variable (p : ℕ) [Fact p.Prime]
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.SufficientConditions AbsoluteGrothendieck.CrossedProductTowers.CP

theorem node_of_alive_edge_of_levelTrees (hNum : QuotientGenusAndHomologyAction p) (hQ : Quo_Cut p) (hL : LevelTrees p) (hO : OneCaseStatement p) : AliveEdgeGivesNode p := by
  classical
  intro hp Γ E _ _ _ _ _ _ π g n α β x hA N N' C _ hN' hle hC hno
  have := as_cpt p hA.2.1
  have hN := Subgroup.isOpen_mono hle hN'
  have hNc := N.isClosed_of_isOpen hN
  obtain ⟨⟨F1, _, _, _, _, _, _, q, hq⟩, u2⟩ := largest_proL_quotient_holds p π.ker N hN
  obtain ⟨hP, -, -, u4, -⟩ := u2 F1 q hq
  obtain ⟨g1, α1, β1, -, hS⟩ := (hNum π.ker g n α β x N F1 q hA.2.2.2.1 hA.2.2.2.2.1 hA.2.2.2.2.2.1 hN hq).1
  obtain ⟨o1, -, -, -, -, -, -, -, o9, ⟨k, Cs, -, r2⟩, -⟩ := hO hp Γ E π g n α β x hA N' hN'
  obtain ⟨z, hz⟩ := o9 C (Or.inl hC)
  have hCN : C ≤ N := (o1 C (Or.inr (Or.inl hC))).2.2.1.trans hle
  have hzC : z ∈ C := hz.ge (Subgroup.mem_sup_left (self_mem_procyclic z))
  have hm : Op p N' ≤ Op p N := nu_mono hN' hle
  have hz1 : q ⟨z, hCN hzC⟩ ≠ 1 := fun h =>
    hno (hz.le.trans (sup_le (procyclic_le_of_isClosed₄ (isClosed_proPResidual₂ hNc) ((mem_proPResidual_iff_map_eq_one hq ⟨z, hCN hzC⟩).2 h)) hm))
  obtain ⟨c, hc, hzc⟩ := (NodalSurfaceGroup.nodal_malnormality p F1 _ _ _ hP hS).1 _ hz1
  have h0 : C ≤ ((Cyc c).comap q).map N.subtype := hz.le.trans (sup_le
    (procyclic_le_of_isClosed₄ (hNc.isClosedEmbedding_subtypeVal.isClosedMap _ ((Subgroup.isClosed_topologicalClosure _).preimage hq.1))
      ⟨⟨z, hCN hzC⟩, hzc, rfl⟩) fun o ho => ⟨⟨o, proPResidual_le₂ N (hm ho)⟩, by
        change q _ ∈ Cyc c
        rw [(mem_proPResidual_iff_map_eq_one hq ⟨o, proPResidual_le₂ N (hm ho)⟩).1 (hm ho)]; exact one_mem _, rfl⟩)
  have hk : ∀ e ∈ ExtensionNormaliser π N, ∀ f : π.ker, MulAut.conjNormal e f ∈ N ↔ f ∈ N := fun e he f => by
    rw [← conjNormal_mem_cE_iff π e (X := N) (a := f), (mem_extNormaliser_iff_conj_eq π).1 he]
  let P : Subgroup π.ker → F1 → Prop := fun Y s => MaxCyc s ∧ (∃ y : N, (y : π.ker) ∈ Y ∧ q y ≠ 1) ∧
    ∀ y : N, (y : π.ker) ∈ Y → q y ∈ Cyc s
  have hT : ∀ e ∈ ExtensionNormaliser π N, ∀ u u' : N, q u = c → (u' : π.ker) = MulAut.conjNormal e (u : π.ker) →
      P (cE π e C) (q u') := fun e he u u' h1 h2 => by
    obtain ⟨κ, k1, k2⟩ := u4 (MulAut.conjNormal e) (continuous_conjNormal_ker₂ π e) (hk e he)
    rw [k2 u u' h2, h1]
    refine ⟨⟨fun h => hc.1 (κ.injective (h.trans (map_one _).symm)), fun c' h => ?_⟩,
      ⟨⟨_, (hk e he z).2 (hCN hzC)⟩, (conjNormal_mem_cE_iff π e).2 hzC, fun h => hz1 (κ.injective ?_)⟩, ?_⟩
    · obtain ⟨d, rfl⟩ := κ.surjective c'
      exact (procyclic_mulEquiv_le_iff κ k1 _ _).2 (hc.2 d ((procyclic_mulEquiv_le_iff κ k1 _ _).1 h))
    · rw [map_one, ← h]; exact (k2 _ _ rfl).symm
    · rintro y ⟨y0, h3, h4⟩
      obtain ⟨y1, h5, rfl⟩ := h0 h3
      rw [k2 y1 y h4.symm]
      exact (mulEquiv_mem_procyclic_iff κ k1 _ _).2 h5
  have hex : ∀ Y : Subgroup π.ker, ∃ s : F1, ∀ s' : F1, P Y s' → Cyc s = Cyc s' := fun Y => by
    by_cases h : ∃ s : F1, P Y s
    · obtain ⟨s, s1, ⟨y, y1, y2⟩, s3⟩ := h
      exact ⟨s, fun s' h' => nu_uniq hP hS s1 h'.1 y2 (s3 y y1) (h'.2.2 y y1)⟩
    · exact ⟨1, fun s' h' => absurd ⟨s', h'⟩ h⟩
  choose s hs using hex
  let D : Subgroup E := ExtensionNormaliser π N ⊓ ExtensionNormaliser π N'
  have : Finite (E ⧸ D) := D.quotient_finite_of_isOpen
    ((hQ hp Γ E π g n α β x hA N hN).1.inter (hQ hp Γ E π g n α β x hA N' hN').1)
  have := Fintype.ofFinite (E ⧸ D)
  refine ⟨F1, _, _, inferInstance, inferInstance, inferInstance, inferInstance, q, c, hq, hc,
    Finset.univ.image fun a : (E ⧸ D) × Fin k => s (cE π a.1.out (Cs a.2)), fun e he u u' h1 h2 => ?_⟩
  obtain ⟨w, hw⟩ := QuotientGroup.mk_out_eq_mul D e
  have h3 := ((hL hp Γ E π g n α β x hA N' hN').2.2.2 (w : E)⁻¹ C).2.1 hC
  rw [(mem_extNormaliser_iff_conj_eq π).1 (inv_mem w.2.2)] at h3
  obtain ⟨i, ⟨a, ha, ea⟩, -⟩ := r2 _ h3
  have hew : e * w ∈ ExtensionNormaliser π N := mul_mem he w.2.1
  have h4 : e * w * ((a⁻¹ : π.ker) : E) * (w : E)⁻¹ ∈ ExtensionNormaliser π N :=
    mul_mem (mul_mem hew ((coe_NE π).2 (Subgroup.le_normalizer (inv_mem (hle ha))))) (inv_mem w.2.1)
  have h5 := hT _ h4 u ⟨_, (hk _ h4 u).2 u.2⟩ h1 rfl
  rw [cE_mul_left, cE_mul_left, ea, cE_coe_eq_cj, cj_inv_cj₂] at h5
  let b : N := ⟨_, (hk _ hew a).2 (hle ha)⟩
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ((e : E ⧸ D), i)), q b, ?_⟩
  rw [show u' = b * ⟨_, (hk _ h4 u).2 u.2⟩ * b⁻¹ from Subtype.ext (h2.trans (Subtype.ext (by simp [b, mul_assoc]))),
    map_mul, map_mul, map_inv]
  ext t
  rw [mem_cyc_conj_iff_conj_mem_cyc, mem_cyc_conj_iff_conj_mem_cyc, hw, hs _ _ h5]

end
end AbsoluteGrothendieck.ClosedGroupLevels.ProPQuotientInvariants
