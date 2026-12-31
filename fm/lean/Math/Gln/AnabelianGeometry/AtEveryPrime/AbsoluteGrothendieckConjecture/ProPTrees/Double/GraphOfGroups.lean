import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.Double.GraphOfGroups
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPTrees.ClassPreservationStatements

namespace AbsoluteGrothendieck.ProPTreeDecomposition.DoubleActionExtension
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
open AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ MulAction AbsoluteGrothendieck.ProPTreeDecomposition.Top

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem graphOfGroupsFromNodes_of_actionExtendsToDouble_atEveryPrime (hFAM : FamilyHypothesesAtEveryPrime p) (hO1 : OrthogonalityOneCusp p) (hTD : ExistsTreeNoPartCoboundary p) (hRE : ExistsRepresentatives p)
    (hV : VertexGroupsMarkedByEdgesAtEveryPrime p) (hSI : StabiliserOnOneSide p) (hCOB : CoboundaryOnStabilisers p) (hCO : ConnectednessViaSurjection p) (hPE : FixesEdgeAtVertex p)
    (hST : FixesTwoVerticesFixesEdge p) (hNE : NearOneKeepsStabilisers p) (hAU : ActionExtendsToDoubleNearOneAtEveryPrime p) : GraphOfGroupsFromNodesAtEveryPrime p := by
  intro H0 F _ _ _ _ _ _ ρ g n α β x hM m c w hc hpw hw
  have hPF : ProP p F := hM.1.2.2.1
  obtain ⟨D, _, _, _, _, _, _, A, B, i, i', r, t, c0, hD, h1⟩ := SurfaceGroupDouble.dbl_main p F g n α β x hPF hM.2.1
  have hi : Continuous i := hD.2.2.1
  have hi' : Continuous i' := hD.2.2.2.1
  have hr : Continuous r := hD.2.2.2.2.1
  have hri : ∀ z, r (i z) = z := hD.2.2.2.2.2.1
  have hri' : ∀ z, r (i' z) = z := hD.2.2.2.2.2.2.1
  have hrel := hD.2.2.2.2.2.2.2.2.1
  have hK := hFAM hO1 H0 F ρ g n α β x hM D _ A B i i' r t c0 hD h1 m c w
    (fun j => ⟨(hc j).1, (hc j).2.1, (hc j).2.2.1⟩) hpw hw
  have e1 : ∀ b, Fam i i' x c (Fin.castAdd _ b) = i (x b) := fun b => by simp only [Fam, Fin.append_left]
  have e2 : ∀ j, Fam i i' x c (Fin.natAdd _ (Fin.castAdd _ j)) = i (c j) := fun b => by
    simp only [Fam, Fin.append_left, Fin.append_right]
  have e3 : ∀ j, Fam i i' x c (Fin.natAdd _ (Fin.natAdd _ j)) = i' (c j) := fun b => by
    simp only [Fam, Fin.append_right]
  have hcase : ∀ s, (∃ b, Fam i i' x c s = i (x b)) ∨ (∃ j, Fam i i' x c s = i (c j)) ∨
      ∃ j, Fam i i' x c s = i' (c j) := by
    intro s
    induction s using Fin.addCases with
    | left b => exact Or.inl ⟨b, e1 b⟩
    | right s =>
      induction s using Fin.addCases with
      | left j => exact Or.inr (Or.inl ⟨j, e2 j⟩)
      | right j => exact Or.inr (Or.inr ⟨j, e3 j⟩)
  generalize Fam i i' x c = z0 at hK e1 e2 e3 hcase
  have hk : 0 < n + (m + m) := by have := hM.2.1.1; omega
  obtain ⟨V, _, _, _, _, _, _, o, t', hT, hRd, hN⟩ := hTD D _ A B _ z0 hK
  obtain ⟨R, rr, ωs, xs, hRe⟩ := hRE D _ z0 V o t' hT
  obtain ⟨gv, nv, α', β', y, hVM, -⟩ := hV hM.1.1 D _ A B _ z0 V o t' hK hk hT hRd hN R rr ωs xs hRe
  have hside : ∀ v : V, ∃ (j : F →* D) (s : D), (j = i ∨ j = i') ∧
      ∀ z ∈ stabilizer D v, ∃ u, z = s * j u * s⁻¹ := by
    intro v
    obtain ⟨s, h | h⟩ := hSI hCOB F g n α β x hPF hM.2.1 D _ A B i i' r t c0 hD _ z0 (Fin.castAdd _) V o t'
      e1 (Fin.castAdd_injective _ _) hK.2.2.1 hT hN v
    · exact ⟨i, s, Or.inl rfl, h⟩
    · exact ⟨i', s, Or.inr rfl, h⟩
  have hj : ∀ j : F →* D, (j = i ∨ j = i') → Continuous j ∧ (∀ u, r (j u) = u) ∧
      ∀ s, ∃ s', ConjCyc (z0 s') (j (r (z0 s))) := by
    rintro j (rfl | rfl)
    · refine ⟨hi, hri, fun s => ?_⟩
      rcases hcase s with ⟨b, h⟩ | ⟨l, h⟩ | ⟨l, h⟩
      · exact ⟨s, by rw [h, hri]; exact conjCyc_refl₂ _⟩
      · exact ⟨s, by rw [h, hri]; exact conjCyc_refl₂ _⟩
      · exact ⟨Fin.natAdd _ (Fin.castAdd _ l), by rw [h, hri', e2 l]; exact conjCyc_refl₂ _⟩
    · refine ⟨hi', hri', fun s => ?_⟩
      rcases hcase s with ⟨b, h⟩ | ⟨l, h⟩ | ⟨l, h⟩
      · exact ⟨s, by rw [h, hri]; exact conjCyc_symm₂ ⟨t b, by rw [hrel b]⟩⟩
      · exact ⟨Fin.natAdd _ (Fin.natAdd _ l), by rw [h, hri, e3 l]; exact conjCyc_refl₂ _⟩
      · exact ⟨s, by rw [h, hri']; exact conjCyc_refl₂ _⟩
  have hcl : ∀ v : V, IsClosed (stabilizer D v : Set D) := fun v =>
    isClosed_eq (continuous_id.smul continuous_const) continuous_const
  have hbij : ∀ v : V, Function.Bijective (r.subgroupMap (stabilizer D v)) := fun v => by
    obtain ⟨j, s, hjj, h⟩ := hside v
    exact subgroupMap_bijective_of_le_conj_section j r (hj j hjj).2.1 _ s h
  have hmk := fun ω => markSys_subgroupMap p r hr _ (hcl (rr ω)) (hbij _) (hVM ω).1
  have hP : Paired (fun s => r (z0 s)) (fun ω => (stabilizer D (rr ω)).map r) (fun s => ωs (s, false))
      (fun s => ωs (s, true)) (fun s => r (xs (s, false))) (fun s => r (xs (s, true))) nv
      (fun ω e => r.subgroupMap _ (y ω e)) := by
    intro v
    obtain ⟨φ, hφ⟩ := (hVM v).2
    refine ⟨φ.trans (Equiv.subtypeEquivRight fun f => by rw [cond_flag_snd_eq]), fun e => ?_⟩
    obtain ⟨u, hu, he⟩ := hφ e
    refine ⟨r u, ⟨u, hu, rfl⟩, ?_⟩
    rw [cond_flag_snd_eq fun f => r (xs f)]
    change Cyc (r (y v e)) = Cyc (r u * ((r (xs (φ e)))⁻¹ * r (z0 (φ e).1.1) * r (xs (φ e))) * (r u)⁻¹)
    rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul, ← map_mul, grp_cyc_map r hr,
      grp_cyc_map r hr, he]
  have hzk : ∀ s, OpenKeepsCyclicClass p ρ (r (z0 s)) := by
    intro s
    rcases hcase s with ⟨b, h⟩ | ⟨l, h⟩ | ⟨l, h⟩
    · rw [h, hri]
      obtain ⟨e, he, he1, h⟩ := hM.2.2 b
      exact openKeepsCyclicClass_of_openActsByCyclotomicOnClass p ⟨e, he, he1, H0, hM.1.2.1, le_rfl, fun σ _ => h σ⟩
    · rw [h, hri]; exact (hc l).2.2.2
    · rw [h, hri']; exact (hc l).2.2.2
  refine ⟨_, R, _, _, _, _, _, _, gv, nv, _, _, _, graphOf_of_paired p hP hmk (fun b => ⟨Fin.castAdd _ b, by rw [e1 b, hri]⟩) ?_,
    hP, fun s => ?_, fun l => ⟨Fin.natAdd _ (Fin.castAdd _ l), by rw [e2 l, hri]⟩, fun v => ⟨?_, ?_⟩⟩
  · intro bb h2 h3 h4
    exact hCO D _ z0 V o t' hT R rr ωs xs hRe F r hr (fun u => ⟨i u, hri u⟩) bb h2
      (fun ω u d hd => h3 ω u _ ⟨d, hd, rfl⟩) h4
  · rcases hcase s with ⟨b, h⟩ | ⟨l, h⟩ | ⟨l, h⟩
    · exact Or.inl ⟨b, by rw [h, hri]⟩
    · exact Or.inr ⟨l, by rw [h, hri]⟩
    · exact Or.inr ⟨l, by rw [h, hri']⟩
  · obtain ⟨W, hWn, hWo, hW⟩ := hNE D _ A B _ z0 V o t' hK hT hRd hN
    obtain ⟨H, hHo, hH0, hH⟩ := hAU H0 F ρ g n α β x hM D _ A B i i' r t c0 hD h1 W hWn hWo
    choose Hs hHs hHs0 hHk using hzk
    refine ⟨H ⊓ ⨅ s, Hs s, ?_, inf_le_left.trans hH0, fun σ hσ => ?_⟩
    · rw [Subgroup.coe_inf, Subgroup.coe_iInf]
      exact hHo.inter (isOpen_iInter_of_finite hHs)
    · obtain ⟨φ, hφ, hφi, ⟨s0, hφi'⟩, hφW⟩ := hH σ hσ.1
      have hks := fun s => hHk s σ (Subgroup.mem_iInf.1 hσ.2 s)
      obtain ⟨γ, hγ⟩ := hW φ hφ (fun s => by
        have h0 := hks s
        rcases hcase s with ⟨b, h⟩ | ⟨l, h⟩ | ⟨l, h⟩
        · rw [h, hri] at h0; rw [h, hφi]; exact conjCyc_map₂ i hi h0
        · rw [h, hri] at h0; rw [h, hφi]; exact conjCyc_map₂ i hi h0
        · rw [h, hri'] at h0
          rw [h, hφi']
          exact conjCyc_trans (conjCyc_map₂ i' hi' h0) ⟨s0, rfl⟩) hφW (rr v)
      obtain ⟨j, s, hjj, h⟩ := hside (rr v)
      rcases hjj with rfl | rfl
      · exact exists_conj_mem_map_retraction_iff j r hri _ s h (ρ σ) φ 1 γ (fun u => by simp [hφi]) hγ
      · exact exists_conj_mem_map_retraction_iff j r hri' _ s h (ρ σ) φ s0 γ hφi' hγ
  · rintro ⟨_, d, hd, rfl⟩ ⟨s1, τ, hτ⟩
    obtain ⟨j, s, hjj, h⟩ := hside (rr v)
    obtain ⟨hjc, hrj, hjs⟩ := hj j hjj
    obtain ⟨u, hu⟩ := h d hd
    obtain ⟨s', hs'⟩ := hjs s1
    have hdc : d ∈ Cusp z0 := by
      refine mem_cusp_of_conjCyc (s := s * j ((r s)⁻¹ * τ)) s' hs' ?_
      have h5 := conj_mem_cyc_conj_of_mem₂ s (grp_map_mem j hjc (conj_mem_cyc_conj_of_mem₂ (r s)⁻¹ hτ))
      have h6 : (r s)⁻¹ * r d * (r s)⁻¹⁻¹ = u := by
        rw [hu, map_mul, map_mul, hrj, map_inv]; group
      change s * j ((r s)⁻¹ * r d * (r s)⁻¹⁻¹) * s⁻¹ ∈ _ at h5
      rw [h6, ← hu] at h5
      convert h5 using 2
      simp only [map_mul, map_inv]
      group
    obtain ⟨f, hf, v1, hv1, hdv⟩ := hPE hST D _ z0 V o t' hD.1 hT R rr ωs xs hRe v d hd hdc
    obtain ⟨φ, hφ⟩ := (hVM v).2
    obtain ⟨v2, hv2, he⟩ := hφ (φ.symm ⟨f, hf⟩)
    rw [Equiv.apply_symm_apply] at he
    refine ⟨φ.symm ⟨f, hf⟩, ⟨r (v1 * v2⁻¹), _, mul_mem hv1 (inv_mem hv2), rfl⟩,
      mem_cyc_of_coe_mem_cyc₂ _ (hmk v).1 ?_⟩
    have h7 := cyc_conj_eq_cyc_conj (v1 * v2⁻¹) he
    rw [show v1 * v2⁻¹ * (v2 * ((xs f)⁻¹ * z0 f.1 * xs f) * v2⁻¹) * (v1 * v2⁻¹)⁻¹ =
      v1 * ((xs f)⁻¹ * z0 f.1 * xs f) * v1⁻¹ by group] at h7
    rw [← h7] at hdv
    have h8 := grp_map_mem r hr hdv
    rw [map_mul, map_mul, map_inv] at h8
    exact h8

end

end AbsoluteGrothendieck.ProPTreeDecomposition.DoubleActionExtension
