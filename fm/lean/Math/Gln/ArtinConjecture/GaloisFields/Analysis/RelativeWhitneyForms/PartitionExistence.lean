import Gln.ArtinConjecture.GaloisFields.Analysis.RelativeWhitneyForms.FinePartition
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Matrix Topology Metric Function
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.RelativeWhitneyForms
open ArtinGalois.Z
open ArtinGaloisProofs.EquivariantPartitionOfUnity (Gam rho rep rep_spec)
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

theorem part_ex (hS : X.Std) {ε t : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 3) (ht : 0 ≤ t) :
    ∃ φ p, Part X ε t φ p := by
  choose c P hc hPd hPl hPs hPC using pieces X hε
  choose C hCc hCs hCn using hPC
  choose l hl hlk using fun (b : FiniteAdelicGeneralLinear₂ K N) (k : ℕ) => kill X hS (hc b k) b
  refine ⟨fun i x a => if Act X i.1 a then P (rep X a) i.2 (rho X (X.act i.1⁻¹ x)) else 0,
    fun i a => push X t (X.act i.1 (c (rep X a) i.2)) (l (rep X a) i.2 ᵥ* (i.1⁻¹).val), ?_⟩
  have hl' : ∀ (i : PartitionOfUnityIndex K N) b, l b i.2 ᵥ* (i.1⁻¹).val ≠ 0 := fun i b e => hl b i.2 <| by
    have := congrArg (fun r => r ᵥ* i.1.val) e
    simpa [vecMul_vecMul, ← Units.val_mul] using this
  constructor
  · intro i a
    split_ifs
    · exact (hPd _ _).comp ((ArtinGaloisProofs.EquivariantPartitionOfUnity.contDiffOn_radialRetraction X).comp (ArtinGaloisProofs.EquivariantPartitionOfUnity.act_contDiff X _).contDiffOn
        fun x hx => StabilizerFiniteness.act_cone X _ hx) fun x hx => ArtinGaloisProofs.EquivariantPartitionOfUnity.rho_cone X (StabilizerFiniteness.act_cone X _ hx)
    · exact contDiffOn_const
  · intro x hx a
    obtain ⟨γ₁, u₁, hu₁, h₁⟩ := rep_spec X a
    set b := rep X a
    have hx1 : X.act γ₁⁻¹ x ∈ X.cone := StabilizerFiniteness.act_cone X _ hx
    obtain ⟨W, hW, hfin⟩ := hPl b (rho X (X.act γ₁⁻¹ x)) (ArtinGaloisProofs.EquivariantPartitionOfUnity.rho_cone X hx1)
    have hcont : ContinuousAt (fun y => rho X (X.act γ₁⁻¹ y)) x :=
      (ArtinGaloisProofs.EquivariantPartitionOfUnity.rho_cont X hx1).comp (StabilizerFiniteness.act_cont X _).continuousAt
    refine ⟨_, hcont.preimage_mem_nhds hW, (hfin.image (sh γ₁)).subset ?_⟩
    rintro i ⟨y, hy, hne⟩
    split_ifs at hne with hg
    · rw [act_gam X hu₁ h₁] at hg
      refine ⟨(γ₁⁻¹ * i.1, i.2), ⟨hg, rho X (X.act γ₁⁻¹ y), hy, ?_⟩, by
        simp [sh, Prod.map, mul_inv_cancel_left]⟩
      rw [← ArtinGaloisProofs.EquivariantPartitionOfUnity.rho_act X (ArtinGaloisProofs.EquivariantPartitionOfUnity.inv_mem X hg), ← StabilizerFiniteness.act_mul, show (γ₁⁻¹ * i.1)⁻¹ * γ₁⁻¹ = i.1⁻¹ by group]
      exact hne
    · exact absurd rfl hne
  · intro x hx a
    obtain ⟨γ₁, u₁, hu₁, h₁⟩ := rep_spec X a
    have hx1 : X.act γ₁⁻¹ x ∈ X.cone := StabilizerFiniteness.act_cone X _ hx
    rw [← finsum_comp_equiv (sh γ₁), ← hPs (rep X a) _ (ArtinGaloisProofs.EquivariantPartitionOfUnity.rho_cone X hx1)]
    refine finsum_congr fun i => ?_
    simp only [sh, Equiv.prodCongr_apply, Prod.map, Equiv.coe_mulLeft, Equiv.refl_apply]
    simp only [act_gam X hu₁ h₁, inv_mul_cancel_left]
    split_ifs with hg
    · rw [← ArtinGaloisProofs.EquivariantPartitionOfUnity.rho_act X (ArtinGaloisProofs.EquivariantPartitionOfUnity.inv_mem X hg), ← StabilizerFiniteness.act_mul, _root_.mul_inv_rev]
    · rfl
  · intro γ a u hu i x
    simp only [sh, Equiv.prodCongr_apply, Prod.map, Equiv.coe_mulLeft, Equiv.refl_apply]
    simp only [act_iff X γ i.1 a hu, ArtinGaloisProofs.EquivariantPartitionOfUnity.rep_eq X (a := a) (a' := iK K N γ * a * u) ⟨γ, u, hu, rfl⟩,
      ← StabilizerFiniteness.act_mul, show (γ * i.1)⁻¹ * γ = i.1⁻¹ by group]
  · intro i a r hr x hx
    simp only [ArtinGaloisProofs.EquivariantPartitionOfUnity.act_smul, ArtinGaloisProofs.EquivariantPartitionOfUnity.rho_smul X hr (StabilizerFiniteness.act_cone X _ hx)]
  · exact fun i a => push_cone X ht (StabilizerFiniteness.act_cone X _ (hc _ _)) (hl' i _)
  · intro γ a u hu i
    simp only [sh, Equiv.prodCongr_apply, Prod.map, Equiv.coe_mulLeft, Equiv.refl_apply]
    rw [ArtinGaloisProofs.EquivariantPartitionOfUnity.rep_eq X (a := a) (a' := iK K N γ * a * u) ⟨γ, u, hu, rfl⟩,
      push_act X γ t (StabilizerFiniteness.act_cone X _ (hc _ _)) (hl' i _), vecMul_vecMul, ← Units.val_mul, ← _root_.mul_inv_rev,
      StabilizerFiniteness.act_mul]
  · intro i a x hx hcl
    set b := rep X a with hb
    set g := i.1
    have hA : Act X g a := by
      obtain ⟨y, -, hy⟩ := hcl Set.univ Filter.univ_mem
      split_ifs at hy with h
      · exact h
      · exact absurd rfl hy
    have hx1 : X.act g⁻¹ x ∈ X.cone := StabilizerFiniteness.act_cone X _ hx
    have hmem : rho X (X.act g⁻¹ x) ∈ C b i.2 := by
      by_contra hn
      have hcont : ContinuousAt (fun y => rho X (X.act g⁻¹ y)) x :=
        (ArtinGaloisProofs.EquivariantPartitionOfUnity.rho_cont X hx1).comp (StabilizerFiniteness.act_cont X _).continuousAt
      obtain ⟨y, hy, hne⟩ := hcl _ (hcont.preimage_mem_nhds ((hCc b i.2).isOpen_compl.mem_nhds hn))
      simp only [if_pos hA] at hne
      exact hy (hCs b i.2 hne)
    have hn : ArtinGalois.LoewnerFineOrderedFan.Near X ε x (X.act g (c b i.2)) := by
      have h0 := hCn b i.2 _ hmem
      unfold ArtinGaloisProofs.EquivariantPartitionOfUnity.rho at h0
      have := near_act X g (near_smul X (Real.rpow_pos_of_pos (ArtinGaloisProofs.FineTriangulationFan.detProduct_pos_of_mem_cone X hx1) _) h0)
      rwa [← StabilizerFiniteness.act_mul, mul_inv_cancel, StabilizerFiniteness.act_one] at this
    refine ⟨nr_push X hε ht (StabilizerFiniteness.act_cone X _ (hc _ _)) (hl' i _) hn, fun v hv hlt => ?_⟩
    refine push_sh X hε (by linarith) ht hx (StabilizerFiniteness.act_cone X _ (hc _ _)) hn (hl' i _) ?_
    obtain ⟨w, hw, e⟩ := hA
    rw [← dotProduct_mulVec]
    refine hlk b i.2 _ ?_ ?_
    · have h2 := ArtinGaloisProofs.z4trunc.inLat_mul hS (X.U.inv_mem hw) (ArtinGaloisProofs.z4trunc.inLattice_global_mul_mulVec g⁻¹ hv)
      rwa [show iK K N g⁻¹ * a * w⁻¹ = b by
        conv_lhs => rw [e, map_inv]
        rw [hb]; group] at h2
    · have e2 : (QuotientGroup.mk (iK K N g * b) : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) = QuotientGroup.mk a := by
        rw [QuotientGroup.eq, e, hb, show (iK K N g * rep X a)⁻¹ * (iK K N g * rep X a * w) = w by group]
        exact hw
      rw [← ArtinGaloisProofs.ShortLatticeVectorLengths.scaleFreeLength_act X g (c b i.2) b, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        one_mulVec, e2]
      have h3 := scaleFreeLength_nr X (lo := 1 - ε) (hi := 1 + ε) (by linarith) (by linarith) hx hn (QuotientGroup.mk a) v
      have h4 : (1 + ε) / (1 - ε) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
      have h5 := ArtinGaloisProofs.FineTriangulationFan.scaleFreeLength_nonneg X (z := (x, QuotientGroup.mk a)) hx v
      nlinarith [mul_le_mul_of_nonneg_right h4 h5]

end ArtinGaloisProofs.RelativeWhitneyForms
