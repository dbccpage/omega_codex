import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.ExactPoleOrder.LiftingPeriods
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
open scoped TensorProduct Matrix
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L PadicHodge
open ArtinAllFieldsProofs.CrystallinePath
open Filter Topology
namespace ArtinAllFieldsProofs.ExactPoleOrder.LineC
variable {p : ℕ} [Fact p.Prime]

theorem ch1_congr {ψ ψ' : Γ p → (Qp p)ˣ} {g : Γ p} (h : ψ' g = ψ g) : SemistableCompatibility.ch1 ψ' g = SemistableCompatibility.ch1 ψ g := by
  apply Units.ext
  simp only [SemistableCompatibility.ch1, dgL, h]

theorem crys_pow (H : Subgroup (Γ p)) (hH : IsOpen (H : Set (Γ p))) (ψ : Γ p → (Qp p)ˣ) (h : Crys H (SemistableCompatibility.ch1 ψ))
    (n : ℕ) : Crys H (SemistableCompatibility.ch1 (fun g => ψ g ^ n)) := by
  have := PeriodModule.CharacterProductWeights.crys_prod (fun _ : ℕ => ψ) H hH (fun _ => h) (Finset.range n)
  refine PeriodModule.PeriodDataCongruence.crys_congr H hH _ _ (fun g _ => ch1_congr ?_) this
  rw [Finset.prod_apply, Finset.prod_const, Finset.card_range]

theorem crys_zpow (H : Subgroup (Γ p)) (hH : IsOpen (H : Set (Γ p))) (ψ : Γ p → (Qp p)ˣ) (h : Crys H (SemistableCompatibility.ch1 ψ))
    (k : ℤ) : Crys H (SemistableCompatibility.ch1 (fun g => ψ g ^ k)) := by
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · exact PeriodModule.PeriodDataCongruence.crys_congr H hH _ _ (fun g _ => ch1_congr (by simp)) (crys_pow H hH ψ h n)
  · exact PeriodModule.PeriodDataCongruence.crys_congr H hH _ _ (fun g _ => ch1_congr (by simp [zpow_neg]))
      (PeriodModule.PeriodDataCongruence.crys_inv H _ (crys_pow H hH ψ h n))

variable {C : Const p} {χ : Γ p → (Qp p)ˣ} {u : Fin C.N → Γ p → (Qp p)ˣ}

theorem crys_psi (hχ : IsChi χ) (hu : ∀ j, IsUnr (u j) ((1 + (p : Qp p)) ^ 2 ^ (j.val + 1))) (w : ℕ) (j : Fin C.N) :
    Crys (H0 p) (SemistableCompatibility.ch1 (twistedOrdinaryCharacter C χ u w j)) := by
  have hH := ArtinAllFieldsProofs.BaseRepresentationDeRham.Soft.h0_open C
  have he : Crys (H0 p) (SemistableCompatibility.ch1 PadicHodge.epsL) :=
    PeriodModule.CharacterProductWeights.crys_res hH le_top _ (PadicHodge.V.eps_crys (PadicHodge.local_admissibility_laws p)).1
  have h1 := crys_zpow _ hH _ he (C.h j)
  have h2 : Crys (H0 p) (SemistableCompatibility.ch1 (u j)) := (PadicHodge.crystalline_weight_zero_of_unramified p 1 (H0 p) _ (hu j).rep fun g hg hd => by
    apply Units.ext
    ext a b
    simp [dgL, (hu j).inert g hg hd, Subsingleton.elim a b]).1
  have h3 : Crys (H0 p) (SemistableCompatibility.ch1 (fun g => χ g ^ w)) := crys_pow _ hH _ hχ.crys w
  have h12 := PeriodModule.PeriodDataCongruence.crys_mul _ _ _ h1 h2
  by_cases hj : j = Fin.last _
  · refine PeriodModule.PeriodDataCongruence.crys_congr _ hH _ _ (fun g _ => ch1_congr ?_) (PeriodModule.PeriodDataCongruence.crys_mul _ _ _ h12 h3)
    simp only [twistedOrdinaryCharacter, if_pos hj, Pi.mul_apply]; rfl
  · refine PeriodModule.PeriodDataCongruence.crys_congr _ hH _ _ (fun g _ => ch1_congr ?_) h12
    simp only [twistedOrdinaryCharacter, if_neg hj, Pi.mul_apply, mul_one]; rfl

theorem crys_eta (hχ : IsChi χ) (hu : ∀ j, IsUnr (u j) ((1 + (p : Qp p)) ^ 2 ^ (j.val + 1))) (w i : ℕ) :
    Crys (H0 p) (SemistableCompatibility.ch1 (partialCharacterProduct C χ u w i)) := by
  classical
  have hH := ArtinAllFieldsProofs.BaseRepresentationDeRham.Soft.h0_open C
  let ψs : Fin C.N → Γ p → (Qp p)ˣ := fun l => if l.val < i then twistedOrdinaryCharacter C χ u w (Equiv.swap 0 (Fin.last _) l) else 1
  have hψ : ∀ l, Crys (H0 p) (SemistableCompatibility.ch1 (ψs l)) := fun l => by
    by_cases h : l.val < i
    · simp only [ψs, if_pos h]; exact crys_psi hχ hu w _
    · simp only [ψs, if_neg h]
      have := PeriodModule.CharacterProductWeights.crys_prod (fun a : Empty => a.elim) (H0 p) hH (fun a => a.elim) ∅
      simpa using this
  refine PeriodModule.PeriodDataCongruence.crys_congr _ hH _ _ (fun g _ => ch1_congr ?_) (PeriodModule.CharacterProductWeights.crys_prod ψs _ hH hψ Finset.univ)
  rw [Finset.prod_apply]
  unfold partialCharacterProduct
  refine Finset.prod_congr rfl fun l _ => ?_
  simp only [ψs]
  split_ifs <;> rfl

theorem exists_crystalline_char_period (H : Subgroup (Γ p)) (f : ℕ) (hf : EichlerShimuraIwahori.ResidueFieldDegreeDivides H f) (η : Γ p → (Qp p)ˣ) (hc : Crys H (SemistableCompatibility.ch1 η)) :
    ∃ (e e' : EichlerShimuraIwahori.BQ p) (c : Qp p), e * e' = 1 ∧
      (∀ g ∈ H, algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) (η g : Qp p) * algClosureTensorMap (σB g) e = e) ∧
      PeriodModule.InitialSegmentCompound.frobeniusPowAlgHom f e = e * algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) c := by
  obtain ⟨A, W, hW, hφ⟩ := (EichlerShimuraIwahori.laws_holds p).ex 1 H _ f hf hc
  refine ⟨W.val 0 0, W⁻¹.val 0 0, A 0 0, ?_, fun g hg => ?_, ?_⟩
  · have := congrFun (congrFun W.mul_inv 0) 0
    simpa [Matrix.mul_apply] using this
  · have := congrFun (congrFun (hW g hg) 0) 0
    simpa [act, SemistableCompatibility.ch1, dgL, Matrix.mul_apply] using this
  · have := congrFun (congrFun hφ 0) 0
    rw [PeriodModule.InitialSegmentCompound.coe_frobeniusPowAlgHom]
    simpa [Matrix.mul_apply] using this

theorem inv_alg {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) (y : EichlerShimuraIwahori.BQ p)
    (hy : ∀ g ∈ H, algClosureTensorMap (σB g) y = y) : ∃ a : Qp p, ArtinSoluble.P.DeRhamPeriods₂.cp 1 (coeffTensorMap (Qp p) (ArtinSoluble.P.Cris.incl p) y) = ArtinSoluble.P.DeRhamPeriods₂.al a := by
  set x := coeffTensorMap (Qp p) (ArtinSoluble.P.Cris.incl p) y
  have hx : ∀ g ∈ H, ArtinSoluble.P.DeRhamPeriods₂.ga g x = x := fun g hg => by
    rw [← LineB.inclusion_cris_galois_equivariant, hy g hg]
  have ev : ∀ᶠ u in 𝓝 (1 : Γ p), u ∈ H ∧ ∀ s, ArtinSoluble.P.DeRhamPeriods₂.cp (u * s) x = σD u (ArtinSoluble.P.DeRhamPeriods₂.cp s x) :=
    Filter.Eventually.and (show ∀ᶠ u in 𝓝 (1 : Γ p), u ∈ H from hH.mem_nhds H.one_mem) (ArtinSoluble.P.DeRhamPeriods₂.eventually_component_mul x)
  obtain ⟨E, hE, hs⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 ev
  have hEo : IsOpen ((E.fixingSubgroup : Subgroup (Γ p)) : Set (Γ p)) := E.fixingSubgroup_isOpen
  obtain ⟨a, ha⟩ := PadicHodge.W.D_inv hEo (ArtinSoluble.P.DeRhamPeriods₂.cp 1 x) fun g hg => by
    obtain ⟨h1, h2⟩ := hs hg
    rw [← h2 1, mul_one, ← one_mul g, ← ArtinSoluble.P.DeRhamPeriods₂.component_galoisAction, hx g h1]
  exact ⟨a, ha⟩

theorem toL_base_val_of_mem_fixingSubgroup {𝒦 : PField p} (V : LRep p C.N) {g : Γ p} (hg : g ∈ 𝒦.fixingSubgroup) :
    ArtinAllFieldsProofs.CrystallinePath.toL (𝒦 := 𝒦) (fun s : 𝒦.fixingSubgroup => (V s.1).val) g = V g := by
  unfold ArtinAllFieldsProofs.CrystallinePath.toL
  have hu : IsUnit (V g).val.det := (Matrix.isUnit_iff_isUnit_det _).1 (V g).isUnit
  rw [dif_pos hg, dif_pos hu]
  exact Units.ext rfl

end ArtinAllFieldsProofs.ExactPoleOrder.LineC
