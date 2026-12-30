import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.ExactPoleOrder.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
open scoped TensorProduct Matrix
open Filter Topology
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L PadicHodge
open ArtinAllFieldsProofs.CrystallinePath ArtinAllFieldsProofs.BaseRepresentationDeRham
namespace ArtinAllFieldsProofs.ExactPoleOrder
variable {p : ℕ} [Fact p.Prime]

theorem char_per (θ : PadicHodge.Γ p → (Qp p)ˣ) (m : ℤ) (hd : PhiModuleTheory.T.DBs (SemistableCompatibility.ch1 θ) 1 ![m]) {H : Subgroup (PadicHodge.Γ p)}
    (ho : IsOpen (H : Set (PadicHodge.Γ p))) {x : ArtinSoluble.P.BdRScalarExtension p}
    (hi : ∀ g ∈ H, algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p) (θ g : Qp p) * ArtinSoluble.P.DeRhamPeriods₂.ga g x = x) :
    ArtinSoluble.P.DeRhamPeriods₂.cp 1 x ∈ ArtinSoluble.P.DeRhamPeriods₂.Fil p m ∧
      (ArtinSoluble.P.DeRhamPeriods₂.cp 1 x ∈ ArtinSoluble.P.DeRhamPeriods₂.Fil p (m + 1) → ArtinSoluble.P.DeRhamPeriods₂.cp 1 x = 0) := by
  obtain ⟨U, M, hU, hM⟩ := (PeriodModule.PeriodDataCongruence.dbs_rank_one_iff_exists_period _ 1 m).1 hd
  obtain ⟨S, hS, hSo, hS1⟩ := eventually_nhds_iff.1 ((ArtinSoluble.P.DeRhamPeriods₂.eventually_component_mul x).and ((ho.inter hU).mem_nhds ⟨H.one_mem, U.one_mem⟩))
  set y := ArtinSoluble.P.DeRhamPeriods₂.cp 1 x
  let dm : BdR p := W.dD p (M : BdRPlus p)
  let di : BdR p := W.dD p ((M⁻¹ : (BdRPlus p)ˣ) : BdRPlus p)
  have hmi : dm * di = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  let z : BdR p := ArtinSoluble.P.DeRhamPeriods₂.tt p (-m) * (di * y)
  have key : ∀ g ∈ S, σD g z = z := fun g hg => by
    obtain ⟨h1, h2, h3⟩ := hS g hg
    have a : ArtinSoluble.P.DeRhamPeriods₂.al (θ g : Qp p) * σD g y = y := by
      have := congrArg (ArtinSoluble.P.DeRhamPeriods₂.cp 1) (hi g h2)
      rw [map_mul, ArtinSoluble.P.DeRhamPeriods₂.component_algebraMap, ArtinSoluble.P.DeRhamPeriods₂.component_galoisAction, one_mul] at this
      have e := h1 1
      rw [mul_one] at e
      rwa [e] at this
    have e := congrArg (W.dD p) (hM g h3)
    rw [PeriodModule.PeriodDataCongruence.ch1_val, map_mul, map_mul, ArtinSoluble.P.DeRhamPeriods₂.dD_fD_eq_al, ArtinSoluble.P.DeRhamPeriods₂.dD_fD_eq_al, ← W.sD_d,
      inv_one, show ((1 : PadicHodge.Γ p) (θ g : Qp p)) = (θ g : Qp p) from rfl, Units.val_zpow_eq_zpow_val] at e
    have hu : σD g dm * σD g di = 1 := by rw [← map_mul, hmi, map_one]
    have he : ArtinSoluble.P.DeRhamPeriods₂.al ((PadicHodge.epsL g : Qp p) ^ (-m)) * ArtinSoluble.P.DeRhamPeriods₂.al ((PadicHodge.epsL g : Qp p) ^ m) = 1 := by
      rw [← map_mul, zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ (Units.ne_zero _)), map_one]
    simp only [z, map_mul, ArtinSoluble.P.DeRhamPeriods₂.σ_tt]
    linear_combination (ArtinSoluble.P.DeRhamPeriods₂.tt p (-m)) * (-(ArtinSoluble.P.DeRhamPeriods₂.al ((PadicHodge.epsL g : Qp p) ^ (-m)) * σD g di * σD g y) * hmi
      - (ArtinSoluble.P.DeRhamPeriods₂.al ((PadicHodge.epsL g : Qp p) ^ (-m)) * σD g di * σD g y * di) * e
      + (di * ArtinSoluble.P.DeRhamPeriods₂.al (θ g : Qp p) * σD g y * σD g dm * σD g di) * he
      + (di * ArtinSoluble.P.DeRhamPeriods₂.al (θ g : Qp p) * σD g y) * hu + di * a)
  obtain ⟨a, ha⟩ : ∃ a, z = ArtinSoluble.P.DeRhamPeriods₂.al a := by
    obtain ⟨V, hV, hVS⟩ : ∃ V : Subgroup (PadicHodge.Γ p), IsOpen (V : Set (PadicHodge.Γ p)) ∧ (V : Set (PadicHodge.Γ p)) ⊆ S := by
      obtain ⟨L, hL, hLS⟩ := (krullTopology_mem_nhds_one_iff ℚ_[p] (PadicAlgCl p) S).1 (hSo.mem_nhds hS1)
      have := hL
      exact ⟨L.fixingSubgroup, L.fixingSubgroup_isOpen, hLS⟩
    exact W.D_inv hV z fun g hg => key g (hVS hg)
  have hy : y = ArtinSoluble.P.DeRhamPeriods₂.al a * (ArtinSoluble.P.DeRhamPeriods₂.tt p m * dm) := by
    rw [← ha]; simp only [z]
    linear_combination (-(y * (dm * di))) * ArtinSoluble.P.DeRhamPeriods₂.tt_neg (p := p) m - y * hmi
  have hl : ArtinSoluble.P.DeRhamPeriods₂.HasLeadingTerm₂ m (ArtinSoluble.P.DeRhamPeriods₂.tt p m * dm) (thD p (M : BdRPlus p)) := ⟨_, rfl, rfl⟩
  refine ⟨hy ▸ ArtinSoluble.P.DeRhamPeriods₂.fil_smul a hl.mem, fun h => ?_⟩
  rw [hy] at h ⊢
  by_cases h0 : a = 0
  · rw [h0, map_zero, zero_mul]
  · exact absurd (hl.le ((G.D_unit _).1 M.isUnit) ((ArtinSoluble.P.DeRhamPeriods₂.fil_smul_iff h0).1 h)) (by omega)

theorem det_crystalline_weight_eq_sum {n : ℕ} {ρ : LRep p n} {w : Fin n → ℤ} (h : PhiModuleTheory.T.DBs ρ 1 w) :
    PhiModuleTheory.T.DBs (SemistableCompatibility.ch1 fun g => Matrix.GeneralLinearGroup.det (ρ g)) 1 ![∑ l, w l] := by
  obtain ⟨U, M, hU, hM⟩ := h
  refine (PeriodModule.PeriodDataCongruence.dbs_rank_one_iff_exists_period _ 1 _).2 ⟨U, Matrix.GeneralLinearGroup.det M, hU, fun g hg => ?_⟩
  have e := congrArg Matrix.det (hM g hg)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at e
  rw [PeriodModule.PeriodDataCongruence.ch1_val, Matrix.GeneralLinearGroup.val_det_apply, Matrix.GeneralLinearGroup.val_det_apply]
  rw [show (ρ g).val.map (fun x => G.fD p ((1 : PadicHodge.Γ p)⁻¹ x)) = (ρ g).val.map (G.fD p) from by
      ext a b; simp, ← RingHom.mapMatrix_apply, ← RingHom.map_det, show (M.val.map (σDp g)).det = σDp g M.val.det from
      (RingHom.map_det (σDp g) _).symm, ← map_prod, ← Units.coe_prod] at e
  have hz : ∀ S : Finset (Fin n), PadicHodge.epsL g ^ (∑ l ∈ S, w l) = ∏ l ∈ S, PadicHodge.epsL g ^ w l := fun S => by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add, ih]
  rw [hz Finset.univ]
  simpa using e

theorem top (C : Const p) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] {w₀ : ℕ} {V : LRep p C.N}
    (hV : BaseRep C 𝒦 w₀ V) {χ : PadicHodge.Γ p → (Qp p)ˣ} (hχ : IsChi χ) {u : Fin C.N → PadicHodge.Γ p → (Qp p)ˣ}
    (hu : ∀ j, IsUnr (u j) ((1 + (p : Qp p)) ^ 2 ^ (j.val + 1))) {v : PeriodModule.Sub C.N C.N → ArtinSoluble.P.BdRScalarExtension p}
    (hv : WedgeTwistInvariantVector₂ C 𝒦 V χ u w₀ C.N v) (hf : ∀ s, ArtinSoluble.P.DeRhamPeriods₂.cp 1 (v s) ∈ ArtinSoluble.P.DeRhamPeriods₂.Fil p 1) : v = 0 := by
  classical
  have hT := det_crystalline_weight_eq_sum (Soft.deRhamType_of_hasHT hV.crys.1 1 (hodge C w₀ 1) (hV.crys.2 1))
  have hP : PhiModuleTheory.T.DBs (SemistableCompatibility.ch1 (∏ j : Fin C.N, twistedOrdinaryCharacter C χ u w₀ j)) 1 ![∑ j, Soft.htP C w₀ j 1] :=
    PeriodModule.CharacterProductWeights.dbs_prod_characters _ 1 _ (fun j => Soft.deRhamType_psi_character hχ hu w₀ j 1) Finset.univ
  have hθ := PeriodModule.PeriodDataCongruence.deRhamBasis_character_mul _ _ 1 _ _ (PeriodModule.PeriodDataCongruence.deRhamBasis_character_inv _ 1 _ hP) hT
  have hw : -(∑ j, Soft.htP C w₀ j 1) + ∑ l, hodge C w₀ 1 l = 0 := by
    simp [Soft.htP, hodge, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_add_distrib]
    ring
  rw [hw] at hθ
  funext s
  have hs : ∀ a b : PeriodModule.Sub C.N C.N, a = b := fun a b => Subtype.ext (by
    rw [Finset.eq_univ_of_card a.1 (by simp [a.2]), Finset.eq_univ_of_card b.1 (by simp [b.2])])
  refine ArtinSoluble.P.DeRhamPeriods₂.eq_zero_of_mem_ee_of_component_eq_zero (hv.ee s) ((char_per _ 0 hθ 𝒦.fixingSubgroup_isOpen (fun g hg => ?_)).2 (by simpa using hf s))
  have e := congrFun (hv.inv g hg) s
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, PeriodModule.twistedExteriorPower₂, Matrix.smul_apply, smul_eq_mul] at e
  rw [Fintype.sum_eq_single s (fun b hb => absurd (hs b s) hb)] at e
  rw [Pi.mul_apply, Pi.inv_apply, Finset.prod_apply, Units.val_mul, Matrix.GeneralLinearGroup.val_det_apply]
  convert e using 6
  · simp only [partialCharacterProduct, Fin.is_lt, if_true]
    exact (Equiv.prod_comp _ (fun j => twistedOrdinaryCharacter C χ u w₀ j g)).symm
  · exact (PeriodModule.CompoundMinorVanishing.cmp_top _ _ _).symm

end ArtinAllFieldsProofs.ExactPoleOrder
