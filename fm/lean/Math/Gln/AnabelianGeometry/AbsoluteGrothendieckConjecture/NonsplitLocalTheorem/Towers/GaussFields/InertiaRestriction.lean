import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Notation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.GaussFields.GaussPointClasses

section

namespace AbsoluteGrothendieck.CrossedProductExtension.W71.Ex
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.L0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

variable {p} {X : Ctx p} (A : Arith X)

def inertiaPartOfInf₂ (H : Subgroup (padicAbsGaloisGroup p)) : Subgroup (padicInertiaSubgroup p) := (H ⊓ A.G1).comap (padicInertiaSubgroup p).subtype

theorem inertiaPartOfInf₂_open {H : Subgroup (padicAbsGaloisGroup p)} (hH : IsOpen (H : Set (padicAbsGaloisGroup p))) :
    IsOpen (inertiaPartOfInf₂ A H : Set (padicInertiaSubgroup p)) :=
  continuous_subtype_val.isOpen_preimage _ (hH.inter A.G1_open)

theorem inertiaPartOfInf₂_le (H : Subgroup (padicAbsGaloisGroup p)) : inertiaPartOfInf₂ A H ≤ X.H0 :=
  fun σ hσ => (A.mem σ).2 (Subgroup.mem_inf.1 hσ).2

def eigenConditionOn (V : Subgroup X.F) (ψ : V → ℂ_[p]) (k : ℤ) (H : Subgroup (padicAbsGaloisGroup p)) : Prop :=
  ∀ σ : A.G1, (σ : padicAbsGaloisGroup p) ∈ H → ∀ u : V, ∃ hu : A.ρ1 σ (u : X.F) ∈ V,
    ψ ⟨A.ρ1 σ (u : X.F), hu⟩ = chi p σ ^ k * (σ : padicAbsGaloisGroup p) • ψ u

theorem apply_inertia_action_eq_cyclotomicCharPow_mul {V : Subgroup X.F} {ψ : V → ℂ_[p]} {k : ℤ} {H : Subgroup (padicAbsGaloisGroup p)}
    (hψ : eigenConditionOn A V ψ k H) (τ : X.H0) (hτ : (τ : padicInertiaSubgroup p) ∈ inertiaPartOfInf₂ A H) (u : V) :
    ∃ hu : X.ρ τ (u : X.F) ∈ V, ψ ⟨X.ρ τ u, hu⟩ = cyclotomicCharPow p τ k * ((τ : padicInertiaSubgroup p) • ψ u) := by
  have hτ' := Subgroup.mem_inf.1 hτ
  have hr : A.ρ1 ⟨_, hτ'.2⟩ = X.ρ τ := A.res τ ⟨_, hτ'.2⟩ rfl
  obtain ⟨hu, he⟩ := hψ ⟨_, hτ'.2⟩ hτ'.1 u
  revert hu he
  rw [hr]
  intro hu he
  refine ⟨hu, ?_⟩
  rw [he, cyclotomicCharPow_eq_chi_zpow]
  rfl

theorem mem_weightHoms_of_eigenConditionOn {V : Subgroup X.F} {ψ : V → ℂ_[p]} {k : ℤ} {H : Subgroup (padicAbsGaloisGroup p)}
    (hH : IsOpen (H : Set (padicAbsGaloisGroup p))) (hψh : isContinuousHomToCp p V ψ) (hψ : eigenConditionOn A V ψ k H) :
    ψ ∈ HomsOfWeight₂ p X.ρ V k := by
  refine ⟨inertiaPartOfInf₂ A H, inertiaPartOfInf₂_open A hH, inertiaPartOfInf₂_le A H, hψh, fun σ hσ u h => ?_⟩
  obtain ⟨hu, he⟩ := apply_inertia_action_eq_cyclotomicCharPow_mul A hψ σ hσ u
  exact he

theorem hasWeight_of_eigenConditionOn {V : Subgroup X.F} {ψ : V → ℂ_[p]} {k : ℤ} {H : Subgroup (padicAbsGaloisGroup p)}
    {H' : Subgroup (padicInertiaSubgroup p)} (hle : H' ≤ inertiaPartOfInf₂ A H) (hψ : eigenConditionOn A V ψ k H) :
    AbsoluteGrothendieck.SenOperatorOnFunctions.WtA p (acW p X.ρ V) H' k ψ := by
  intro σ hσ y
  have hσ0 : σ ∈ X.H0 := inertiaPartOfInf₂_le A H (hle hσ)
  obtain ⟨hu, he⟩ := apply_inertia_action_eq_cyclotomicCharPow_mul A hψ ⟨σ, hσ0⟩ (hle hσ) y
  have hc : ∃ h0 : σ ∈ X.H0, X.ρ ⟨σ, h0⟩ (y : X.F) ∈ V := ⟨hσ0, hu⟩
  unfold acW
  rw [dif_pos hc]
  exact he

end
end AbsoluteGrothendieck.CrossedProductExtension.W71.Ex
end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.W71.Ex
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.L0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

variable {p} {X : Ctx p} (A : Arith X)

def weightOneFormSet (M : Mod X) : Set (Fin M.h → ℂ_[p]) :=
  {c' | M.FormHasWeight 1 c' ∧ ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
    ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U → ∀ v ∈ M.V, A.ρ1 u v ∈ M.V ∧
      form c' (M.ab (A.ρ1 u v)) = chi p u * (u : padicAbsGaloisGroup p) • form c' (M.ab v)}

theorem exists_mem_weightOneFormSet_eq_form (M : Mod X) (hF : M.IsFull) {ψ : M.V → ℂ_[p]} (hψh : isContinuousHomToCp p M.V ψ)
    {H : Subgroup (padicAbsGaloisGroup p)} (hH : IsOpen (H : Set (padicAbsGaloisGroup p))) (hψ : eigenConditionOn A M.V ψ 1 H) :
    ∃ c' ∈ weightOneFormSet A M, ∀ v : M.V, ψ v = form c' (M.ab v) := by
  have hw := mem_weightHoms_of_eigenConditionOn A hH hψh hψ
  obtain ⟨c', hc'⟩ := exists_eq_form_of_weight_one M hF hψh hw
  have he : ψ = fun v : M.V => form c' (M.ab v) := funext hc'
  refine ⟨c', ⟨show (fun v : M.V => form c' (M.ab v)) ∈ HomsOfWeight₂ p X.ρ M.V 1 from he ▸ hw, H, hH, fun u hu v hv => ?_⟩, hc'⟩
  obtain ⟨hu', he'⟩ := hψ u hu ⟨v, hv⟩
  refine ⟨hu', ?_⟩
  rw [hc', hc', zpow_one] at he'
  exact he'

end
end AbsoluteGrothendieck.CrossedProductExtension.W71.Ex
end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.W71.Ex
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.L0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

variable {p} {X : Ctx p} (A : Arith X)

theorem inertiaPartOfInf₂_mono {H H' : Subgroup (padicAbsGaloisGroup p)} (h : H ≤ H') : inertiaPartOfInf₂ A H ≤ inertiaPartOfInf₂ A H' :=
  Subgroup.comap_mono (inf_le_inf_right _ h)

theorem mem_span_weightOneFormSet₃ (M : Mod X) (hF : M.IsFull) (c0 : Fin M.h → ℂ_[p]) (hc0 : M.FormHasWeight 1 c0) :
    c0 ∈ Submodule.span ℂ_[p] (weightOneFormSet A M) := by
  have hp : p ≠ 2 := X.hyp.1.1
  obtain ⟨hV, -, act, -, -, -, hP, -⟩ := M.ex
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
  let Hc : Subgroup (padicInertiaSubgroup p) := Hφ ⊓ act.G ⊓ inertiaPartOfInf₂ A (⨅ i, H i)
  have hHc : IsOpen (Hc : Set (padicInertiaSubgroup p)) := by
    rw [Subgroup.coe_inf, Subgroup.coe_inf]
    exact (hHφo.inter act.G_open).inter (inertiaPartOfInf₂_open A (isOpen_subgroup_iInf_fin H hHo))
  have hle : ∀ i, Hc ≤ inertiaPartOfInf₂ A (H i) := fun i => le_trans inf_le_right (inertiaPartOfInf₂_mono A (iInf_le H i))
  have hxw : ∀ i, AbsoluteGrothendieck.SenOperatorOnFunctions.WtA p (acW p X.ρ M.V) Hc (k i) (x i) := fun i => hasWeight_of_eigenConditionOn A (hle i) (hHe i)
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
    coeff_eq_zero_of_weight_ne_one p (WeightOneOccurrence.tateTwistNoInvariants_holds (p := p)) hp _ hHc x k hxw hli cc hφw i hi
  have hc' : ∀ i, ∃ c' : Fin M.h → ℂ_[p], cc i • c' ∈ Submodule.span ℂ_[p] (weightOneFormSet A M) ∧
      ∀ v : M.V, cc i * x i v = cc i * form c' (M.ab v) := by
    intro i
    by_cases hi : k i = 1
    · have hE : eigenConditionOn A M.V (x i) 1 (H i) := by rw [← hi]; exact hHe i
      obtain ⟨c', hc'S, hc'v⟩ := exists_mem_weightOneFormSet_eq_form A M hF (hxh i) (hHo i) hE
      exact ⟨c', Submodule.smul_mem _ _ (Submodule.subset_span hc'S), fun v => congrArg (cc i * ·) (hc'v v)⟩
    · refine ⟨0, ?_, fun v => by rw [hz i hi, zero_mul, zero_mul]⟩
      rw [hz i hi, zero_smul]
      exact Submodule.zero_mem _
  choose c' hc'S hc'v using hc'
  have heq : c0 = ∑ i, cc i • c' i := eq_of_form_ab_eq M fun v => by
    rw [form_sum_smul₂]
    have := congrFun hcc v
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => hc'v i v
  rw [heq]
  exact Submodule.sum_mem _ fun i _ => hc'S i

end
end AbsoluteGrothendieck.CrossedProductExtension.W71.Ex
end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.W71.Ex
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.L0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem open_subgroup_inertia_restriction : Alg_Cut p := by
  intro hD hG X M A hF
  obtain ⟨c, hc1, hc2, -, -⟩ := hD X M
  have hsp : Submodule.span ℂ_[p] (Set.range c) ≤ Submodule.span ℂ_[p] (weightOneFormSet A M) :=
    Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact mem_span_weightOneFormSet₃ A M hF (c j) (hc1 j))
  obtain ⟨b, hbS, hbspan, hbli⟩ := exists_linearIndependent ℂ_[p] (weightOneFormSet A M)
  have : Finite b := hbli.finite_of_isNoetherian
  letI : Fintype b := Fintype.ofFinite b
  have hcard : M.d + 1 ≤ Fintype.card b := by
    have h1 := Submodule.finrank_mono hsp
    rw [finrank_span_eq_card hc2, Fintype.card_fin, ← hbspan, finrank_span_set_eq_card hbli,
      Set.toFinset_card] at h1
    exact h1
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (M.d + 1)) (β := b)
    (by rwa [Fintype.card_fin])
  have hS : ∀ j, (f j : Fin M.h → ℂ_[p]) ∈ weightOneFormSet A M := fun j => hbS (f j).2
  choose hw U hUo hU using hS
  refine ⟨⟨fun j => (f j : Fin M.h → ℂ_[p]), hw, hbli.comp f f.injective, (hG _).some⟩, ?_⟩
  refine ⟨⨅ j, U j, isOpen_subgroup_iInf_fin U hUo, fun u hu v hv => ⟨?_, fun j => ?_⟩⟩
  · exact (hU 0 u (Subgroup.mem_iInf.1 hu 0) v hv).1
  · exact (hU j u (Subgroup.mem_iInf.1 hu j) v hv).2

end
end AbsoluteGrothendieck.CrossedProductExtension.W71.Ex
end

section
namespace AbsoluteGrothendieck.CrossedProductExtension.W71.Ex
open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.L0
variable (p : ℕ) [Fact p.Prime]

theorem ex_main (he : isCompatibleRootsOfUnity p (eps p)) (hG : ∀ g : ℕ, Nonempty (GaussField₂ p g)) : GaussPointExistence₃ p :=
  ex_of p (hodgeTate_jets_at_torsion_points p) (@cleanPairModule_holds p _) (@fullness_holds p _) (@rank_bound_holds p _) (@weight_one_dimension_holds p _)
    (@adapted_data_of_senCommutes p _ (senCommutesTwistedEquivariantMap_holds p)) (@map_of_lattices_holds p _) (@open_subgroup_inertia_restriction p _) he hG

end AbsoluteGrothendieck.CrossedProductExtension.W71.Ex
end
