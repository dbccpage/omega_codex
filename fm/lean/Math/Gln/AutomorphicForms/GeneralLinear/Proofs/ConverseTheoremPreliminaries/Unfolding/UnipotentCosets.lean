import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.UnfoldingMellinInversion
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Matrices.SubgroupClosure

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnipotentCosetUnfolding
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries

theorem mem_closure_unipotent_iff {k : Type} [Field k] {m : ℕ} (y : GL (Fin m) k) :
    y ∈ Subgroup.closure {y : GL (Fin m) k | Uni y} ↔ IsUnipotentFromRow 0 y := by
  constructor
  · intro hy
    induction hy using Subgroup.closure_induction with
    | mem x hx => exact (GeneralLinearForms.Proofs₂.ReductionMatrixSubgroups.unipotent_iff_mirabolic_zero x).1 hx
    | one => exact GeneralLinearForms.Proofs₂.ReductionMatrixSubgroups.mirabolic_one₂ 0
    | mul x y _ _ hx hy => exact GeneralLinearForms.Proofs₂.ReductionMatrixSubgroups.mirabolic_mul₂ hx hy
    | inv x _ hx => exact GeneralLinearForms.Proofs₂.ReductionMatrixSubgroups.mirabolicChain_inv hx
  · intro h
    exact Subgroup.subset_closure ((GeneralLinearForms.Proofs₂.ReductionMatrixSubgroups.unipotent_iff_mirabolic_zero y).2 h)

theorem fiber (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (f : G k m → ℝ≥0∞) (hf : IsInvariantRationalUnipotentFromRow 0 f)
    (D : Set (G k m)) (hD : ∀ g, ∃! γ : {γ : GL (Fin m) k // IsUnipotentFromRow 0 γ}, rat γ.1 * g ∈ D) (c : RationalUnipotentCosets k m) (h : G k m) :
    ∑' x : {x : GL (Fin m) k // (⟦x⟧ : RationalUnipotentCosets k m) = c}, D.indicator f (rat x.1 * h) = f (rat c.out * h) := by
  obtain ⟨n, hn, hu⟩ := hD (rat c.out * h)
  have hx0 : (⟦n.1 * c.out⟧ : RationalUnipotentCosets k m) = c := by
    refine Eq.trans (Quotient.sound (QuotientGroup.rightRel_apply.2 ?_)) (Quotient.out_eq c)
    show c.out * (n.1 * c.out)⁻¹ ∈ Subgroup.closure {y : GL (Fin m) k | Uni y}
    rw [_root_.mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
    exact (mem_closure_unipotent_iff _).2 (GeneralLinearForms.Proofs₂.ReductionMatrixSubgroups.mirabolicChain_inv n.2)
  rw [tsum_eq_single ⟨n.1 * c.out, hx0⟩]
  · have e : rat (n.1 * c.out) * h = rat n.1 * (rat c.out * h) := by rw [map_mul, mul_assoc]
    simp only
    rw [e, Set.indicator_of_mem hn, hf _ _ n.2]
  · intro x hx
    apply Set.indicator_of_notMem
    intro hxD
    apply hx
    have hr : (⟦x.1⟧ : RationalUnipotentCosets k m) = ⟦c.out⟧ := by rw [x.2, Quotient.out_eq]
    have hN : c.out * x.1⁻¹ ∈ Subgroup.closure {y : GL (Fin m) k | Uni y} :=
      QuotientGroup.rightRel_apply.1 (Quotient.exact hr)
    have hq : IsUnipotentFromRow 0 (x.1 * c.out⁻¹) := by
      have := (mem_closure_unipotent_iff _).1 (Subgroup.inv_mem _ hN)
      rwa [_root_.mul_inv_rev, inv_inv] at this
    have hmem : rat (x.1 * c.out⁻¹) * (rat c.out * h) ∈ D := by
      rw [map_mul, mul_assoc, ← mul_assoc (rat c.out⁻¹), ← map_mul, inv_mul_cancel, map_one, one_mul]
      exact hxD
    have := hu ⟨_, hq⟩ hmem
    apply Subtype.ext
    show x.1 = n.1 * c.out
    rw [← congrArg Subtype.val this, inv_mul_cancel_right]

theorem main : St_base → UnfoldingNonnegative := by
  intro hb k _ _ _ m
  obtain ⟨-, -, -, D, mD, eD, hD⟩ := hb.qm k m 0
  obtain ⟨cM, -, hM, -⟩ := hb.qm k m m
  have all : ∀ γ : GL (Fin m) k, IsUnipotentFromRow m γ := fun γ a b ha _ => absurd a.2 (not_lt.2 ha)
  have cG : Countable (GL (Fin m) k) := (Equiv.subtypeUnivEquiv all).symm.injective.countable
  refine ⟨Function.Surjective.countable (f := fun x : GL (Fin m) k => (⟦x⟧ : RationalUnipotentCosets k m))
    (fun c => ⟨c.out, Quotient.out_eq c⟩), ?_⟩
  intro f hf iQ
  rw [eD, ← lintegral_indicator mD, hM _ (hf.indicator mD)]
  apply lintegral_congr
  intro g
  rw [show (∑' γ : {γ : GL (Fin m) k // IsUnipotentFromRow m γ}, D.indicator f (rat γ.1 * g)) = ∑' x : GL (Fin m) k, D.indicator f (rat x * g)
      from (Equiv.subtypeUnivEquiv all).tsum_eq (fun x => D.indicator f (rat x * g)),
    show (∑' x : GL (Fin m) k, D.indicator f (rat x * g)) =
      ∑' s : (Σ c : RationalUnipotentCosets k m, {x : GL (Fin m) k // (⟦x⟧ : RationalUnipotentCosets k m) = c}), D.indicator f (rat s.2.1 * g)
      from ((Equiv.sigmaFiberEquiv (fun x : GL (Fin m) k => (⟦x⟧ : RationalUnipotentCosets k m))).tsum_eq
        (fun x => D.indicator f (rat x * g))).symm, ENNReal.tsum_sigma']
  exact tsum_congr fun c => fiber k m f iQ D hD c g

end GeneralLinearForms.Proofs₂.UnipotentCosetUnfolding
