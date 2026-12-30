import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.WeightOneMultiplicity.LowerBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.NonzeroUniformWeights.CharacterTwist
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.SenMatrix.WeightsExistence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.SenOperatorExistence.Main

namespace AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.WeightOneMultiplicity₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.CrossedHomWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem link_eig_span {K M : Type} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] {ι : Type} [Fintype ι] (Th : Module.End K M) (f : ι → M) (ks : ι → ℤ)
    (hf : ∀ i, Th (f i) = (ks i : K) • f i) (li : LinearIndependent K f) (S : Submodule K M)
    (hS : S ≤ Submodule.span K (Set.range f)) (k : ℤ) :
    Module.finrank K (Module.End.eigenspace Th (k : K) ⊓ S : Submodule K M) ≤
      Fintype.card {i // ks i = k} := by
  classical
  have li' : LinearIndependent K (fun i : {i // ks i = k} => f i) :=
    li.comp _ Subtype.val_injective
  rw [← finrank_span_eq_card li']
  refine Submodule.finrank_mono ?_
  rintro y ⟨hy1, hy2⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (hS hy2)
  rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, map_sum, Finset.smul_sum] at hy1
  have h0 : ∑ i, (c i * ((ks i : K) - k)) • f i = 0 := by
    have : ∑ i, (c i * ((ks i : K) - k)) • f i =
        ∑ i, Th (c i • f i) - ∑ i, (k : K) • c i • f i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hf, smul_smul, smul_smul, ← sub_smul]
      congr 1
      ring
    rw [this, hy1, sub_self]
  have hc := Fintype.linearIndependent_iff.1 li _ h0
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hi : ks i = k
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
  · have : c i = 0 := by
      rcases mul_eq_zero.1 (hc i) with h | h
      · exact h
      · exact absurd (by exact_mod_cast sub_eq_zero.1 h) hi
    rw [this, zero_smul]
    exact Submodule.zero_mem _

section
variable {F : Type} [Group F] [TopologicalSpace F]

def link_res (U : Subgroup F) : ContinuousPadicComplexHoms p (⊤ : Subgroup F) →ₗ[ℂ_[p]] ContinuousPadicComplexHoms p U where
  toFun φ := ⟨fun u => (φ : (⊤ : Subgroup F) → ℂ_[p]) (iso0_t (u : F)),
    φ.2.1.comp (Continuous.subtype_mk continuous_subtype_val _), fun u v => φ.2.2 (iso0_t (u : F)) (iso0_t (v : F))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem link_res_inj [IsTopologicalGroup F] [CompactSpace F] (U : Subgroup F) [U.Normal]
    (hU : IsOpen (U : Set F)) : LinearMap.ker (link_res p U) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro φ hφ
  apply Subtype.ext
  funext v
  have : Finite (F ⧸ U) := Subgroup.quotient_finite_of_isOpen U hU
  have hi : U.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hm : (v : F) ^ U.index ∈ U := Subgroup.pow_index_mem U _
  have h1 : (φ : (⊤ : Subgroup F) → ℂ_[p]) (v ^ U.index) = 0 :=
    congrFun (congrArg Subtype.val hφ) ⟨_, hm⟩
  rw [AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_hom_pow φ.2.2] at h1
  rcases mul_eq_zero.1 h1 with h | h
  · exact absurd (by exact_mod_cast h) hi
  · exact h
end

theorem homSpannedByWeightsZeroOne_of_W01 : ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    (ρ : H0 →* MulAut F), openSubgroupHomologyHodgeTate p H0 F ρ → OnlyWeightsZeroOne p ρ → AbsoluteGrothendieck.SenOperatorDepthTwo.homSpannedByWeightsZeroOne p H0 F ρ := by
  classical
  intro H0 F _ _ ρ hG1 hW
  obtain ⟨H, hH, hHH0, -, hsp⟩ := hG1 ⊤ isOpen_univ
  refine ⟨H, hH, hHH0, fun φ hφ => ?_⟩
  obtain ⟨n, c, ψ, k, hψ, hφe⟩ := hsp φ hφ
  refine ⟨n, c, ψ, fun i => if ψ i = 0 then 0 else k i, fun i => ?_, hφe⟩
  dsimp only
  by_cases h : ψ i = 0
  · rw [if_pos h, h]
    refine ⟨Or.inl rfl, ⟨continuous_const, fun u v => by simp⟩, fun σ _ u _ => ?_⟩
    have hs : (σ : padicInertiaSubgroup p) • (0 : ℂ_[p]) = 0 :=
      (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] (σ : padicInertiaSubgroup p)).map_zero
    simp only [Pi.zero_apply, hs, mul_zero]
  · rw [if_neg h]
    exact ⟨hW ⊤ H (k i) (ψ i) isOpen_univ hH hHH0 h (hψ i), hψ i⟩

theorem link_twist (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (ρ : H0 →* MulAut F) (g n : ℕ) (α β : Fin g → F) (x : Fin n → F)
    (hyp : MarkedGaloisHypotheses p H0 F ρ α β x) (hZ : GaloisEigenclassElements p ρ ⊆ Cusp x) (hW : OnlyWeightsZeroOne p ρ) :
    TwistN p H0 F ρ x (g + n - 1) := by
  classical
  intro ψ hψ _ hψx
  obtain ⟨hlc, n0, hn0⟩ := hψ
  have hG1 := hyp.1.2.2.2.2.2
  set U := characterKerInAmbient ⊤ ψ with hU_def
  have hUV : U ≤ ⊤ := le_top
  have hUo : IsOpen (U : Set F) := characterKerInAmbient_open isOpen_univ hlc
  have hNU := characterKerInAmbient_normal ⊤ ψ
  have hUn : U.Normal := ⟨fun u hu v => hNU v (Subgroup.mem_top v) u hu⟩
  have hψU : ∀ u : U, ψ ⟨u, hUV u.2⟩ = 1 := fun u => (characterKerInAmbient_mem ⊤ ψ _).1 u.2
  have hψN : ∀ m ∈ U.subgroupOf ⊤, ψ m = 1 :=
    fun m hm => (characterKerInAmbient_mem ⊤ ψ m).1 (Subgroup.mem_subgroupOf.mp hm)
  have : CompactSpace (⊤ : Subgroup F) :=
    isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen ⊤ isOpen_univ).isCompact
  have hNo : IsOpen ((U.subgroupOf ⊤ : Subgroup (⊤ : Subgroup F)) : Set (⊤ : Subgroup F)) :=
    hUo.preimage continuous_subtype_val
  have : Finite ((⊤ : Subgroup F) ⧸ U.subgroupOf ⊤) := Subgroup.quotient_finite_of_isOpen _ hNo
  let _ : Fintype ((⊤ : Subgroup F) ⧸ U.subgroupOf ⊤) := Fintype.ofFinite _
  have hfdU : FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p U) := AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_fd (p := p) ρ hyp.1 U hUo
  have hfdT : FiniteDimensional ℂ_[p] (ContinuousPadicComplexHoms p (⊤ : Subgroup F)) :=
    AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_fd (p := p) ρ hyp.1 ⊤ isOpen_univ
  have : FiniteDimensional ℂ_[p] (continuousHomSubmodule p U) :=
    (show continuousHomSubmodule p U = ContinuousPadicComplexHoms p U from Submodule.ext fun _ => Iff.rfl) ▸ hfdU
  have hLOC : AbsoluteGrothendieck.CuspedSurfaceGroupWeights.LocalProperty p := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.loc_main_of p (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SurfaceGroupDouble.dbl_main p)
  choose e he he1 _ using hyp.2.2
  obtain ⟨HL, hHLo, hHL0, hL⟩ := hLOC H0 F ρ g n α β x hyp e he he1 U hUn hUo
  obtain ⟨H1, hH1o, _, hH1K, hdec⟩ := hG1 U hUo
  set H2 := HL ⊓ H1 ⊓ cyclotomicCongruenceSubgroupSucc p n0 with hH2
  have hm : ∀ σ : padicInertiaSubgroup p, σ ∈ H2 → σ ∈ HL ∧ σ ∈ H1 ∧ σ ∈ cyclotomicCongruenceSubgroupSucc p n0 := by
    intro σ hσ
    simp only [hH2, Subgroup.mem_inf] at hσ
    exact ⟨hσ.1.1, hσ.1.2, hσ.2⟩
  have hH2o : IsOpen (H2 : Set (padicInertiaSubgroup p)) := by
    simp only [hH2, Subgroup.coe_inf]
    exact (hHLo.inter hH1o).inter (cyclotomicCongruenceSubgroupSucc_open p n0)
  have hH2H0 : H2 ≤ H0 := fun σ hσ => hHL0 (hm σ hσ).1
  have hfix : ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H2 → ∀ v : (⊤ : Subgroup F),
      (σ : padicInertiaSubgroup p) • (ψ v : ℂ_[p]) = ψ v := fun σ hσ v =>
    cyclotomicCongruenceSubgroupSucc_fix p n0 _ (hm _ hσ).2.2 _ (by rw [← Units.val_pow_eq_pow_val, hn0 v, Units.val_one])
  have hKT : ∀ σ : H0, ∀ u : F, ρ σ u ∈ (⊤ : Subgroup F) ↔ u ∈ (⊤ : Subgroup F) := fun σ u =>
    ⟨fun _ => Subgroup.mem_top _, fun _ => Subgroup.mem_top _⟩
  have hKψ : ∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H2 → ∀ v : (⊤ : Subgroup F),
      ∀ h : ρ σ (v : F) ∈ (⊤ : Subgroup F),
      (ψ ⟨ρ σ (v : F), h⟩ : ℂ_[p]) = (σ : padicInertiaSubgroup p) • (ψ v : ℂ_[p]) := by
    intro σ hσ v h
    rw [hfix σ hσ v]
    have h1 := (hL σ (hm _ hσ).1).1 (v : F)
    have h2 : ψ ⟨(v : F)⁻¹ * ρ σ (v : F), Subgroup.mem_top _⟩ = 1 := (characterKerInAmbient_mem ⊤ ψ _).1 h1
    have h3 : (⟨ρ σ (v : F), h⟩ : (⊤ : Subgroup F)) =
        v * ⟨(v : F)⁻¹ * ρ σ (v : F), Subgroup.mem_top _⟩ := Subtype.ext (by simp)
    rw [h3, map_mul, h2, mul_one]
  have hK2 : PreservesSubgroupChar p ρ H2 ⊤ ψ := ⟨fun σ _ => hKT σ, hKψ⟩
  have hK2U : actionPreservesSubgroup p ρ H2 U := fun σ hσ => hH1K σ (hm _ hσ).2.1
  obtain ⟨d, fi, ks, hfW, hfE, hfli, hfspan⟩ := exists_eigenvector_basis_homPsiPart hNU ψ hψN ρ H1 H2 hdec
    (fun σ hσ => (hm _ hσ).2.1) (fun σ _ => hKT σ) hK2U hKψ
  have hres := crossedHom_restriction_iso_psiPart p F ⊤ U hUV isOpen_univ hUo hNU ψ ⟨hlc, n0, hn0⟩ hψU
  choose φs hφZ hφU using fun i => hres.2 (fi i) (hfW i).1 (hfW i).2
  obtain ⟨ThU, hThU⟩ := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.OpenSubgroupSenOperator.th_exists p H0 F ρ hyp.1 U hUo
  obtain ⟨ThT, hThT⟩ := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.OpenSubgroupSenOperator.th_exists p H0 F ρ hyp.1 ⊤ isOpen_univ
  obtain ⟨H, ι, _, bs, w, hH, hHH0, hK, hw⟩ := AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_basis ρ hG1 ⊤ isOpen_univ
  have cA : g + n - 1 ≤ Fintype.card {i // w i = 1} := by
    refine (weightOneMultiplicity_holds p H0 F ρ g n α β x hyp hW ThT hThT).trans ?_
    have := link_eig_span ThT bs w (fun i => hThT H (w i) (bs i) hH hHH0 hK (hw i))
      bs.linearIndependent ⊤ (by rw [bs.span_eq]) 1
    rwa [inf_top_eq] at this
  have cB : Fintype.card {i // w i = 1} ≤ Module.finrank ℂ_[p]
      (Module.End.eigenspace ThU ((1 : ℤ) : ℂ_[p]) ⊓ Iso p U ⊤ 1 : Submodule ℂ_[p] (ContinuousPadicComplexHoms p U)) := by
    have li : LinearIndependent ℂ_[p] (fun i : {i // w i = 1} => bs i) :=
      bs.linearIndependent.comp _ Subtype.val_injective
    have li2 := li.map' (link_res p U) (link_res_inj p U hUo)
    rw [← finrank_span_eq_card li2]
    refine Submodule.finrank_mono ?_
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff]
      refine hThU (H ⊓ H1) 1 _ (by rw [Subgroup.coe_inf]; exact hH.inter hH1o)
        (fun σ hσ => hHH0 hσ.1) (fun σ hσ => hH1K σ hσ.2) ⟨(link_res p U (bs i)).2, ?_⟩
      intro σ hσ u h
      have := (hw i).2 σ hσ.1 (iso0_t (u : F)) (Subgroup.mem_top _)
      rw [i.2] at this
      exact this
    · intro v a b hab
      show ((bs i : ContinuousPadicComplexHoms p (⊤ : Subgroup F)) : (⊤ : Subgroup F) → ℂ_[p]) (iso0_t (b : F)) =
        ((1 : (⊤ : Subgroup F) →* ℂ_[p]ˣ) v : ℂ_[p]) *
          ((bs i : ContinuousPadicComplexHoms p (⊤ : Subgroup F)) : (⊤ : Subgroup F) → ℂ_[p]) (iso0_t (a : F))
      have h3 : iso0_t (b : F) = v * iso0_t (a : F) * v⁻¹ := Subtype.ext hab
      rw [h3, AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_hom_conj (bs i).2.2]
      simp
  have hUc : IsClosed (U : Set F) := Subgroup.isClosed_of_isOpen U hUo
  have hZψ : ∀ d : (⊤ : Subgroup F), (d : F) ∈ GaloisEigenclassElements p ρ → ψ d = 1 := by
    intro d hd
    obtain ⟨c, t, hc⟩ := hZ hd
    have hx : x c ∈ U := (characterKerInAmbient_mem ⊤ ψ ⟨x c, Subgroup.mem_top _⟩).2 (hψx c)
    have hle : Cyc (t * x c * t⁻¹) ≤ U :=
      Subgroup.topologicalClosure_minimal _ ((Subgroup.zpowers_le).2 (hUn.conj_mem _ hx t)) hUc
    exact (characterKerInAmbient_mem ⊤ ψ d).1 (hle hc)
  have cC := AbsoluteGrothendieck.ProcyclicUniformWeights.U1.twist_keeps_weight_multiplicity p H0 F ρ hyp.1 ⊤ U isOpen_univ hUo hUn le_top 1 ψ
    (fun _ _ => rfl) (fun m hm => (characterKerInAmbient_mem ⊤ ψ m).1 hm) hZψ ThU hThU 1 one_ne_zero
  rw [one_mul] at cC
  let f : Fin d → ContinuousPadicComplexHoms p U := fun i => ⟨fi i, (hfW i).1⟩
  have lif : LinearIndependent ℂ_[p] f := LinearIndependent.of_comp (ContinuousPadicComplexHoms p U).subtype hfli
  have cD := link_eig_span ThU f ks (fun i => hThU H2 (ks i) (f i) hH2o hH2H0 hK2U (hfE i)) lif
    (Iso p U ⊤ ψ) (by
      intro y hy
      obtain ⟨c, hc⟩ := hfspan (y : U → ℂ_[p]) ⟨y.2, fun v u => hy v u _ rfl⟩
      refine (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).2 ⟨c, Subtype.ext ?_⟩
      rw [← hc]
      simp only [Submodule.coe_sum, Submodule.coe_smul, f]) 1
  have hR : g + n - 1 ≤ Fintype.card {i // ks i = 1} := by
    rw [cC] at cD
    exact cA.trans (cB.trans cD)
  obtain ⟨em⟩ : Nonempty (Fin (g + n - 1) ↪ {i // ks i = 1}) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hR)
  refine ⟨H2, hH2o, hH2H0, hK2, fun j => φs (em j), fun j => hφZ _, fun c hc => ?_,
    fun σ hσ j => ?_⟩
  · have hZ' : (∑ j, c j • φs (em j)) ∈ crossedHomSubmodule p ⊤ ψ :=
      Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (hφZ _))
    have h0 := (hres.1 _ hZ').2 hc
    have hsum : ∑ j, c j • fi (em j) = 0 := by
      funext u
      have := h0 u
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hφU] at this
      simpa [Finset.sum_apply] using this
    have li3 : LinearIndependent ℂ_[p] (fun j => fi (em j)) :=
      hfli.comp (fun j => ((em j : {i // ks i = 1}) : Fin d))
        (Subtype.val_injective.comp em.injective)
    funext j
    exact Fintype.linearIndependent_iff.mp li3 c hsum j
  · have := tw_B hUV isOpen_univ hUo ψ ρ σ (ks (em j)) (hKT σ) (hK2U σ hσ)
      (hKψ σ hσ) (hfix σ hσ) (hφZ (em j)) (fun u h => by
        rw [hφU (em j) ⟨_, h⟩, hφU (em j) u]
        exact (hfE (em j)).2 σ hσ u h)
    rwa [(em j).2] at this

theorem link_main : LinkStatement p := by
  intro H0 F _ _ _ _ _ _ ρ g n α β x hyp hZ hW
  exact ⟨homSpannedByWeightsZeroOne_of_W01 p H0 F ρ hyp.1.2.2.2.2.2 hW, link_twist p H0 F ρ g n α β x hyp hZ hW⟩
end
end AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.WeightOneMultiplicity₂
