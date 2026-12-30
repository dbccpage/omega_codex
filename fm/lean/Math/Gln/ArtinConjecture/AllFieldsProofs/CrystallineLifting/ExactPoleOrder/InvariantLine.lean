import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.ExactPoleOrder.CrystallineCharacterPeriod
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
open scoped TensorProduct Matrix
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L PadicHodge
open ArtinAllFieldsProofs.CrystallinePath
namespace ArtinAllFieldsProofs.ExactPoleOrder
variable {p : ℕ} [Fact p.Prime]

theorem line (C : Const p) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (h𝒦 : Big C 𝒦) {w₀ : ℕ} {V : LRep p C.N}
    (hV : BaseRep C 𝒦 w₀ V) {χ : Γ p → (Qp p)ˣ} (hχ : IsChi χ) {u : Fin C.N → Γ p → (Qp p)ˣ}
    (hu : ∀ j, IsUnr (u j) ((1 + (p : Qp p)) ^ 2 ^ (j.val + 1))) {i : ℕ} {v v0 : PeriodModule.Sub C.N i → ArtinSoluble.P.BdRScalarExtension p}
    (hv : WedgeTwistInvariantVector₂ C 𝒦 V χ u w₀ i v) (hv0 : WedgeTwistInvariantVector₂ C 𝒦 V χ u w₀ i v0) (h0 : v0 ≠ 0) :
    ∃ a : Qp p, v = fun s => algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p) a * v0 s := by
  classical
  set H : Subgroup (Γ p) := 𝒦.fixingSubgroup with hHdef
  have hH : IsOpen (H : Set (Γ p)) := IntermediateField.fixingSubgroup_isOpen 𝒦
  set f := resDeg 𝒦 with hfdef
  have hRD : EichlerShimuraIwahori.ResidueFieldDegreeDivides H f := LineA.rd 𝒦
  have hf2 : 2 ≤ f := LineA.two_le C 𝒦 h𝒦.1
  set α := psiRoots C 𝒦 w₀ (basePointMarks C 𝒦) with hα
  obtain ⟨A, hF, hcp⟩ := hV.roots
  obtain ⟨X, hX⟩ := PeriodModule.FrobeniusDiagonalization.diagonalisable_of_distinct_roots A α hcp (LineA.alpha_inj C 𝒦 w₀ hf2)
  have hF2 : EichlerShimuraIwahori.HasFrobeniusMatrix H V f (Matrix.diagonal α) :=
    PeriodModule.PeriodDataCongruence.frobeniusMatrix_of_eqOn H _ V f _ (fun g hg => (LineC.toL_base_val_of_mem_fixingSubgroup V hg).symm) (PeriodModule.FrobeniusDiagonalization.frobeniusMatrix_change_basis X hX hF)
  obtain ⟨W, hW, hφ⟩ := hF2
  have hcη : Crys H (SemistableCompatibility.ch1 (partialCharacterProduct C χ u w₀ i)) :=
    PeriodModule.CharacterProductWeights.crys_res hH (ArtinAllFieldsProofs.BaseRepresentationDeRham.Soft.le_h0 h𝒦.1) _ (LineC.crys_eta hχ hu w₀ i)
  obtain ⟨e, e', cη, he, heg, heφ⟩ := LineC.exists_crystalline_char_period H f hRD _ hcη
  set Φ : EichlerShimuraIwahori.BQ p →+* EichlerShimuraIwahori.BQ p := (PeriodModule.InitialSegmentCompound.frobeniusPowAlgHom (p := p) f).toRingHom with hΦ
  have hΦapp : ∀ y, Φ y = (⇑(coeffTensorMap (Qp p) (φB (p := p))))^[f] y := fun y => by
    show PeriodModule.InitialSegmentCompound.frobeniusPowAlgHom f y = _
    rw [PeriodModule.InitialSegmentCompound.coe_frobeniusPowAlgHom]
  set γ := algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) cη with hγ
  have hΦe' : Φ e' * γ = e' := by
    have h1 : Φ e * Φ e' = 1 := by rw [← map_mul, he, map_one]
    have h2 : Φ e = e * γ := heφ
    rw [h2] at h1
    calc Φ e' * γ = Φ e' * γ * (e * e') := by rw [he, mul_one]
      _ = (e * γ * Φ e') * e' := by ring
      _ = e' := by rw [h1, one_mul]
  set Cm := PeriodModule.cmp i W.val with hCmdef
  set Ci := PeriodModule.cmp i W⁻¹.val with hCidef
  have hCi : Ci * Cm = 1 := PeriodModule.InitialSegmentCompound.cmp_inv PeriodModule.compound_laws i W
  have hCm : Cm * Ci = 1 := by
    have := PeriodModule.InitialSegmentCompound.cmp_inv PeriodModule.compound_laws i W⁻¹
    rwa [inv_inv] at this
  set d : PeriodModule.Sub C.N i → EichlerShimuraIwahori.BQ p := fun s => algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) (∏ a ∈ s.1, α a) with hd
  have hFd : Cm.map Φ = Cm * Matrix.diagonal d := by
    have h1 : W.val.map Φ = W.val * (Matrix.diagonal α).map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)) := by
      rw [← hφ]; ext a b; simp only [Matrix.map_apply, hΦapp]
    have h2 : Cm.map Φ = PeriodModule.cmp i (W.val.map Φ) := (PeriodModule.compound_laws.map _ _ Φ _ i W.val).symm
    rw [h2, h1, PeriodModule.compound_laws.mul, PeriodModule.compound_laws.map, PeriodModule.compound_laws.diag, Matrix.diagonal_map (map_zero _)]
  have proc : ∀ x : PeriodModule.Sub C.N i → ArtinSoluble.P.BdRScalarExtension p, WedgeTwistInvariantVector₂ C 𝒦 V χ u w₀ i x →
      ∃ c : PeriodModule.Sub C.N i → EichlerShimuraIwahori.BQ p, (∀ g ∈ H, ∀ s, algClosureTensorMap (σB g) (c s) = c s) ∧ (∀ s, γ * c s = d s * c s) ∧
        ∀ t, x t = coeffTensorMap (Qp p) (ArtinSoluble.P.Cris.incl p) (e' * (Cm *ᵥ c) t) := by
    intro x hx
    choose y hy using fun t => LineB.lift (hx.ee t)
    have hyinv : ∀ g ∈ H, (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) (((partialCharacterProduct C χ u w₀ i g)⁻¹ : (Qp p)ˣ) : Qp p)) •
        ((PeriodModule.cmp i (V g).val).map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)) *ᵥ (algClosureTensorMap (σB g) ∘ y)) = y := by
      intro g hg
      funext t
      apply LineB.incl_inj
      rw [(hy t).2]
      conv_rhs => rw [← congrFun (hx.inv g hg) t]
      simp only [Pi.smul_apply, smul_eq_mul, map_mul, LineB.incl_alg, Matrix.mulVec, dotProduct, map_sum,
        Function.comp, LineB.inclusion_cris_galois_equivariant, (hy _).2, PeriodModule.twistedExteriorPower₂, Matrix.map_apply, Matrix.smul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      ring
    have hc_inv : ∀ g ∈ H, algClosureTensorMap (σB g) ∘ (e • (Ci *ᵥ y)) = e • (Ci *ᵥ y) := by
      intro g hg
      have hVm : (PeriodModule.cmp i (V g).val).map (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p)) * Cm.map (algClosureTensorMap (σB g)) = Cm := by
        have := congrArg (PeriodModule.cmp i) (hW g hg)
        unfold act at this
        rw [PeriodModule.compound_laws.mul, PeriodModule.compound_laws.map, PeriodModule.InitialSegmentCompound.cmp_mapA PeriodModule.compound_laws] at this
        exact this
      exact LineB.inv_lemma (algClosureTensorMap (σB g)).toRingHom Cm Ci _ e
        (algebraMap _ _ ((partialCharacterProduct C χ u w₀ i g : (Qp p)ˣ) : Qp p))
        (algebraMap _ _ (((partialCharacterProduct C χ u w₀ i g)⁻¹ : (Qp p)ˣ) : Qp p)) y hCi hCm hVm (heg g hg)
        (by rw [← map_mul, Units.inv_mul, map_one]) (hyinv g hg)
    have hcφ : Φ ∘ (e • (Ci *ᵥ y)) = e • (Ci *ᵥ y) := by
      funext s
      rw [Function.comp_apply, hΦapp]
      exact (EichlerShimuraIwahori.fixPhi p H f hH hRD).1 _ fun g hg => congrFun (hc_inv g hg) s
    have hyφ : Φ ∘ y = y := funext fun t => by
      rw [Function.comp_apply, hΦapp]
      exact Function.iterate_fixed (hy t).1 f
    refine ⟨e • (Ci *ᵥ y), fun g hg s => congrFun (hc_inv g hg) s,
      fun s => LineB.phi_lemma Φ Cm Ci d e e' γ y hCi hCm he hΦe' hyφ hcφ hFd s, fun t => ?_⟩
    have hback : e' • (Cm *ᵥ (e • (Ci *ᵥ y))) = y := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hCm, Matrix.one_mulVec, smul_smul, mul_comm, he, one_smul]
    rw [← (hy t).2, ← congrFun hback t]
    rfl
  obtain ⟨c, hcg, hcd, hvx⟩ := proc v hv
  obtain ⟨c0, hcg0, hcd0, hvx0⟩ := proc v0 hv0
  have hzero : ∀ (c : PeriodModule.Sub C.N i → EichlerShimuraIwahori.BQ p), (∀ s, γ * c s = d s * c s) → ∀ s, (∏ a ∈ s.1, α a) ≠ cη → c s = 0 := by
    intro c hcd s hs
    have h1 : algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) (cη - ∏ a ∈ s.1, α a) * c s = 0 := by
      rw [map_sub, sub_mul]; exact sub_eq_zero.2 (hcd s)
    have hu : IsUnit (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) (cη - ∏ a ∈ s.1, α a)) :=
      (Ne.isUnit (sub_ne_zero.2 (Ne.symm hs))).map _
    exact hu.mul_right_eq_zero.1 h1
  by_cases hex : ∃ s0 : PeriodModule.Sub C.N i, (∏ a ∈ s0.1, α a) = cη
  swap
  · exfalso
    apply h0
    funext t
    have : c0 = 0 := funext fun s => hzero c0 hcd0 s fun h => hex ⟨s, h⟩
    rw [hvx0 t, this]
    simp
  obtain ⟨s0, hs0⟩ := hex
  have hsupp : ∀ (c : PeriodModule.Sub C.N i → EichlerShimuraIwahori.BQ p), (∀ s, γ * c s = d s * c s) → ∀ t, (Cm *ᵥ c) t = Cm t s0 * c s0 := by
    intro c hcd t
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single s0]
    · intro s _ hs
      rw [hzero c hcd s (fun h => hs (Subtype.ext (LineA.prod_inj C 𝒦 w₀ hf2 (h.trans hs0.symm)))), mul_zero]
    · simp
  set κ : EichlerShimuraIwahori.BQ p →+* BdR p := (ArtinSoluble.P.DeRhamPeriods₂.cp 1).comp (coeffTensorMap (Qp p) (ArtinSoluble.P.Cris.incl p)).toRingHom with hκ
  obtain ⟨aβ, haβ⟩ := LineC.inv_alg hH (c s0) fun g hg => hcg g hg s0
  obtain ⟨a0, ha0⟩ := LineC.inv_alg hH (c0 s0) fun g hg => hcg0 g hg s0
  have hcpv : ∀ t, ArtinSoluble.P.DeRhamPeriods₂.cp 1 (v t) = κ (e' * Cm t s0) * ArtinSoluble.P.DeRhamPeriods₂.al aβ := fun t => by
    rw [hvx t, hsupp c hcd t, ← mul_assoc, ← haβ]
    exact map_mul κ _ _
  have hcpv0 : ∀ t, ArtinSoluble.P.DeRhamPeriods₂.cp 1 (v0 t) = κ (e' * Cm t s0) * ArtinSoluble.P.DeRhamPeriods₂.al a0 := fun t => by
    rw [hvx0 t, hsupp c0 hcd0 t, ← mul_assoc, ← ha0]
    exact map_mul κ _ _
  by_cases ha0z : a0 = 0
  · exfalso
    apply h0
    funext t
    apply ArtinSoluble.P.DeRhamPeriods₂.eq_zero_of_mem_ee_of_component_eq_zero (s := 1) (hv0.ee t)
    rw [hcpv0 t, ha0z, map_zero, mul_zero]
  refine ⟨aβ / a0, funext fun t => ?_⟩
  have hz : v t - algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p) (aβ / a0) * v0 t = 0 := by
    apply ArtinSoluble.P.DeRhamPeriods₂.eq_zero_of_mem_ee_of_component_eq_zero (s := 1)
    · exact sub_mem (hv.ee t) (Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (hv0.ee t))
    · have hal : ArtinSoluble.P.DeRhamPeriods₂.al (aβ / a0) * ArtinSoluble.P.DeRhamPeriods₂.al a0 = ArtinSoluble.P.DeRhamPeriods₂.al aβ := by
        rw [← map_mul, div_mul_cancel₀ _ ha0z]
      rw [map_sub, map_mul, ArtinSoluble.P.DeRhamPeriods₂.component_algebraMap, hcpv, hcpv0, mul_left_comm, hal, sub_self]
  exact sub_eq_zero.1 hz

end ArtinAllFieldsProofs.ExactPoleOrder
