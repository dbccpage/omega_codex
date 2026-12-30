import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Classes.AlgebraicPointsKey
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Classes.Defs
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Classes.WeightOneFormsKey
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneOccurrence.TateVanishing
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataSplitting.PointExistence.WeightsOnInertia

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.WeightOneForms₂
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.L0
open AbsoluteGrothendieck.L0 (form chi GaussField₂ eps)

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X.toBaseAtEveryPrime)

theorem inertiaPartInf_mono_atEveryPrime {H H' : Subgroup (padicAbsGaloisGroup p)} (h : H ≤ H') : inertiaPartInfAtEveryPrime A H ≤ inertiaPartInfAtEveryPrime A H' :=
  Subgroup.comap_mono (inf_le_inf_right _ h)

theorem mem_span_openWeightOneForms_atEveryPrime (M : ModAtEveryPrime X) (hF : M.IsFull) (c0 : Fin M.h → ℂ_[p]) (hc0 : M.ClosedFormHasWeight 1 c0) :
    c0 ∈ Submodule.span ℂ_[p] (openWeightOneFormsAtEveryPrime A M) := by
  have hp : 2 ≤ p := X.hyp.1.1
  obtain ⟨hV, act, hP⟩ := isOpen_and_exists_pair₂_atEveryPrime M
  obtain ⟨Hφ, hHφo, -, hφh, hφe⟩ := hc0
  have hφT := A.ht M.V hV _ hφh
  obtain ⟨T', hT'sub, hT'φ⟩ := Submodule.mem_span_finite_of_mem_span hφT
  obtain ⟨b, hbsub, hbspan, hbli⟩ := exists_linearIndependent ℂ_[p] (T' : Set (M.V → ℂ_[p]))
  have : Finite b := (T'.finite_toSet.subset hbsub).to_subtype
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin b
  set x : Fin m → M.V → ℂ_[p] := fun i => (e.symm i : M.V → ℂ_[p]) with hxdef
  have hli : LinearIndependent ℂ_[p] x := hbli.comp _ e.symm.injective
  have hrx : Set.range x = b := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact (e.symm i).2
    · intro hy
      exact ⟨e ⟨y, hy⟩, by simp [hxdef]⟩
  have hφx : (fun v : M.V => form c0 (M.ab v)) ∈ Submodule.span ℂ_[p] (Set.range x) := by
    rw [hrx, hbspan]
    exact hT'φ
  obtain ⟨cc, hcc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).1 hφx
  have hxT := fun i => hT'sub (hbsub (e.symm i).2)
  choose hxh k H hHo hHe using hxT
  let Hc : Subgroup (padicInertiaSubgroup p) := Hφ ⊓ act.G ⊓ inertiaPartInfAtEveryPrime A (⨅ i, H i)
  have hHc : IsOpen (Hc : Set (padicInertiaSubgroup p)) := by
    rw [Subgroup.coe_inf, Subgroup.coe_inf]
    exact (hHφo.inter act.G_open).inter (inertiaPartInf_open_atEveryPrime A (AbsoluteGrothendieck.W71.Ex.isOpen_subgroup_iInf_fin H hHo))
  have hle : ∀ i, Hc ≤ inertiaPartInfAtEveryPrime A (H i) := fun i => le_trans inf_le_right (inertiaPartInf_mono_atEveryPrime A (iInf_le H i))
  have hxw : ∀ i, AbsoluteGrothendieck.SenOperatorOnFunctions.WtA p (acW p X.ρ M.V) Hc (k i) (x i) := fun i => hasWeight_of_isWeightEigenfunctionOn_atEveryPrime A (hle i) (hHe i)
  have hφw : AbsoluteGrothendieck.SenOperatorOnFunctions.WtA p (acW p X.ρ M.V) Hc 1 (∑ i, cc i • x i) := by
    rw [hcc]
    intro σ hσ y
    have hσG : σ ∈ act.G := (Subgroup.mem_inf.1 (Subgroup.mem_inf.1 hσ).1).2
    have hσφ : σ ∈ Hφ := (Subgroup.mem_inf.1 (Subgroup.mem_inf.1 hσ).1).1
    have h0 : σ ∈ X.H0 := hP.1 hσG
    have hk : X.ρ ⟨σ, h0⟩ (y : X.F) ∈ M.V := (hP.2.1 ⟨σ, h0⟩ hσG y).2 y.2
    have hc : ∃ h0 : σ ∈ X.H0, X.ρ ⟨σ, h0⟩ (y : X.F) ∈ M.V := ⟨h0, hk⟩
    unfold acW
    rw [dif_pos hc]
    exact hφe ⟨σ, h0⟩ hσφ y hk
  have hz : ∀ i, k i ≠ 1 → cc i = 0 := fun i hi =>
    AbsoluteGrothendieck.W71.Ex.coeff_eq_zero_of_weight_ne_one_atEveryPrime p (WeightOneOccurrence.tateTwistNoInvariants_holds_atEveryPrime (p := p)) hp _ hHc x k hxw hli cc hφw i hi
  have hc' : ∀ i, ∃ c' : Fin M.h → ℂ_[p], cc i • c' ∈ Submodule.span ℂ_[p] (openWeightOneFormsAtEveryPrime A M) ∧
      ∀ v : M.V, cc i * x i v = cc i * form c' (M.ab v) := by
    intro i
    by_cases hi : k i = 1
    · have hE : isWeightEigenfunctionOnAtEveryPrime A M.V (x i) 1 (H i) := by rw [← hi]; exact hHe i
      obtain ⟨c', hc'S, hc'v⟩ := exists_mem_openWeightOneForms_atEveryPrime A M hF (hxh i) (hHo i) hE
      exact ⟨c', Submodule.smul_mem _ _ (Submodule.subset_span hc'S), fun v => congrArg (cc i * ·) (hc'v v)⟩
    · refine ⟨0, ?_, fun v => by rw [hz i hi, zero_mul, zero_mul]⟩
      rw [hz i hi, zero_smul]
      exact Submodule.zero_mem _
  choose c' hc'S hc'v using hc'
  have heq : c0 = ∑ i, cc i • c' i := eq_of_form_ab_eq₃_atEveryPrime M fun v => by
    rw [AbsoluteGrothendieck.W71.Ex.form_sum_smul₂]
    have := congrFun hcc v
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => hc'v i v
  rw [heq]
  exact Submodule.sum_mem _ fun i _ => hc'S i

theorem exists_algebraic_point₂_atEveryPrime (hG : ∀ g : ℕ, Nonempty (GaussField₂ p g)) (M : ModAtEveryPrime X) (hP : Nonempty (PtAtEveryPrime M)) (hF : M.IsFull) :
    ∃ z : PtAtEveryPrime M, (ClosedSurfaceGroupGalois.L0.PtAtEveryPrime.AlgAtEveryPrime z) A := by
  obtain ⟨c, hc1, hc2, -⟩ := hP
  have hsp : Submodule.span ℂ_[p] (Set.range c) ≤ Submodule.span ℂ_[p] (openWeightOneFormsAtEveryPrime A M) :=
    Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact mem_span_openWeightOneForms_atEveryPrime A M hF (c j) (hc1 j))
  obtain ⟨b, hbS, hbspan, hbli⟩ := exists_linearIndependent ℂ_[p] (openWeightOneFormsAtEveryPrime A M)
  have : Finite b := hbli.finite_of_isNoetherian
  letI : Fintype b := Fintype.ofFinite b
  have hcard : M.d + 1 ≤ Fintype.card b := by
    have h1 := Submodule.finrank_mono hsp
    rw [finrank_span_eq_card hc2, Fintype.card_fin, ← hbspan, finrank_span_set_eq_card hbli,
      Set.toFinset_card] at h1
    exact h1
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (M.d + 1)) (β := b)
    (by rwa [Fintype.card_fin])
  have hS : ∀ j, (f j : Fin M.h → ℂ_[p]) ∈ openWeightOneFormsAtEveryPrime A M := fun j => hbS (f j).2
  choose hw U hUo hU using hS
  refine ⟨⟨fun j => (f j : Fin M.h → ℂ_[p]), hw, hbli.comp f f.injective, (hG _).some⟩, ?_⟩
  refine ⟨⨅ j, U j, AbsoluteGrothendieck.W71.Ex.isOpen_subgroup_iInf_fin U hUo, fun u hu v hv => ⟨?_, fun j => ?_⟩⟩
  · exact (hU 0 u (Subgroup.mem_iInf.1 hu 0) v hv).1
  · exact (hU j u (Subgroup.mem_iInf.1 hu j) v hv).2

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.WeightOneForms₂
