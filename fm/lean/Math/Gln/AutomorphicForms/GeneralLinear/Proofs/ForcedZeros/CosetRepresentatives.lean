import Gln.AutomorphicForms.GeneralLinear.ForcedZeros.CompactMean

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CompactCosetRepresentatives
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.WhittakerRays GeneralLinearForms.ForcedZeros GeneralLinearForms.ConverseTheoremPreliminaries

variable {k : Type} [Field k] [NumberField k]

theorem exists_cosetRepresentatives_of_finite_quotient (v : Pl k) (m : ℕ) (M : (Ad k)ˣ) (H : Subgroup (GL (Fin m) (v.adicCompletion k))) (hH : ∀ x, x ∈ H ↔ InPrincipalCongruenceSubgroup₂ v M x)
    (hfin : Finite (KO v m ⧸ H.subgroupOf (KO v m))) : ∃ (J : Type) (_ : Fintype J) (κ : J → GL (Fin m) (v.adicCompletion k)), IsPermutedCompactFamily v M κ := by
  refine ⟨KO v m ⧸ H.subgroupOf (KO v m), Fintype.ofFinite _, fun j => (Quotient.out j : KO v m).val, ⟨QuotientGroup.mk 1⟩, fun j => (Quotient.out j : KO v m).2, fun x hx => ?_⟩
  refine ⟨MulAction.toPerm (⟨x, hx⟩ : KO v m), fun j => ?_⟩
  rw [← hH]
  set a : KO v m := ⟨x, hx⟩ * Quotient.out j with ha
  have e : (MulAction.toPerm (⟨x, hx⟩ : KO v m)) j = QuotientGroup.mk a := by
    show (⟨x, hx⟩ : KO v m) • j = _
    conv_lhs => rw [← QuotientGroup.out_eq' j]
    rfl
  rw [e]
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (H.subgroupOf (KO v m)) a
  have e2 : ((Quotient.out (QuotientGroup.mk a : KO v m ⧸ H.subgroupOf (KO v m)) : KO v m).val)⁻¹ * (x * (Quotient.out j : KO v m).val) = ((h⁻¹ : H.subgroupOf (KO v m)) : KO v m).val := by
    have : (Quotient.out (QuotientGroup.mk a : KO v m ⧸ H.subgroupOf (KO v m)) : KO v m) = a * h := hh
    rw [this]
    show ((a * (h : KO v m) : KO v m).val)⁻¹ * a.val = _
    simp [_root_.mul_inv_rev, mul_assoc]
  rw [e2]
  exact Subgroup.mem_subgroupOf.1 (h⁻¹).2

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ConverseTheoremPreliminaries.St_f1 → ForcedZeros.ExistsRepresentativeFamily := by
  intro hb hc hf k _ _ v m M
  obtain ⟨_, hcpt, hJ⟩ := hf k v m
  have hρ : 0 < ‖pv v M.val‖ := by
    have h2 : ‖pv v M.val‖ * ‖pv v (M⁻¹).val‖ = 1 := by rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
    rcases (norm_nonneg (pv v M.val)).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at h2; exact absurd h2 zero_ne_one
  by_cases h1 : ‖pv v M.val‖ < 1
  · obtain ⟨H, hH, hopen, hle, _⟩ := hJ _ hρ h1
    refine exists_cosetRepresentatives_of_finite_quotient v m M H (fun x => ⟨fun hx => ⟨hle hx, (hH x).1 hx⟩, fun hx => (hH x).2 hx.2⟩) ?_
    haveI : CompactSpace (KO v m) := isCompact_iff_compactSpace.1 hcpt
    exact Subgroup.quotient_finite_of_isOpen _ (hopen.preimage continuous_subtype_val)
  · refine exists_cosetRepresentatives_of_finite_quotient v m M (KO v m) (fun x => ⟨fun hx => ⟨hx, fun a b => ?_⟩, fun hx => hx.1⟩) ?_
    · refine le_trans ?_ (not_lt.1 h1)
      rw [Matrix.sub_apply, sub_eq_add_neg]
      refine (((hb k).nrm v _).2.2 _).2.trans (max_le (((hc k m).ko v x).1 hx a b).1 ?_)
      rw [norm_neg, Matrix.one_apply]; split_ifs <;> simp
    · have : (KO v m).subgroupOf (KO v m) = ⊤ := Subgroup.subgroupOf_self _
      rw [this]
      infer_instance

end GeneralLinearForms.Proofs₂.CompactCosetRepresentatives
