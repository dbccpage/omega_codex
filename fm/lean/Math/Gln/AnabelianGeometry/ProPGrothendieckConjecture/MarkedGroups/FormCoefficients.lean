import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.GoodOverCusps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.NoNodeTheorems

noncomputable section
namespace ProPGrothendieck.D.E
open AbsoluteGrothendieck AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup Filter Topology
open ProPGrothendieck.D.L0 (Ctx Mod Pt)
open AbsoluteGrothendieck.L0 (Qb form chi GaussField₂ eps HasHodgeTateHomology)
open AbsoluteGrothendieck.TowerFormsPoints.CU (exists_algebraMap_eq_of_fixed_by_open₂ chi_ne_zero₃ mem_cyc_of_conj_mem_cyc_conj mul_comm_of_mem_cyc₄ cyc_le_of_isOpen_of_mem form_add_right₂ form_sum_smul₃ additiveOn_apply_padicPower additiveOn_apply_inv continuous_zc_cuspGroups)
variable {p : ℕ} [Fact p.Prime]
structure Arith (X : Ctx p) where
  G1 : Subgroup (padicAbsGaloisGroup p)
  G1_open : IsOpen (G1 : Set (padicAbsGaloisGroup p))
  ρ1 : G1 →* MulAut X.F
  cont : Continuous fun q : G1 × X.F => ρ1 q.1 q.2
  mem : ∀ τ : padicInertiaSubgroup p, τ ∈ X.H0 ↔ (τ : padicAbsGaloisGroup p) ∈ G1
  res : ∀ (τ : X.H0) (σ : G1), (σ : padicAbsGaloisGroup p) = ((τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) → ρ1 σ = X.ρ τ
  ht : HasHodgeTateHomology ρ1
def Alg {X : Ctx p} {M : Mod X} (z : Pt M) (A : Arith X) : Prop :=
  ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U → ∀ v ∈ M.V,
    A.ρ1 u v ∈ M.V ∧ ∀ j, form (z.c j) (M.ab (A.ρ1 u v)) = chi p u * (u : padicAbsGaloisGroup p) • form (z.c j) (M.ab v)
def WeightOneHomomorphisms₂ {X : Ctx p} (A : Arith X) (V : Subgroup X.F) : Set (X.F → ℂ_[p]) :=
  {w | ContinuousOn w V ∧ (∀ v ∈ V, ∀ v' ∈ V, w (v * v') = w v + w v') ∧ ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
    ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U → ∀ v ∈ V, A.ρ1 u v ∈ V ∧ w (A.ρ1 u v) = chi p u * (u : padicAbsGaloisGroup p) • w v}
theorem isOpen_and_exists_pair₃ {X : Ctx p} (M : Mod X) : IsOpen (M.V : Set X.F) ∧ ∃ act, Pair p X.ρ M.V act M.ab := by
  obtain ⟨h, -, act, -, -, -, hP, -⟩ := M.ex
  exact ⟨h, act, hP⟩
section
variable {X : Ctx p} (A : Arith X)
def inertiaPartInf (H : Subgroup (padicAbsGaloisGroup p)) : Subgroup (padicInertiaSubgroup p) := (H ⊓ A.G1).comap (padicInertiaSubgroup p).subtype

theorem inertiaPartInf_open {H : Subgroup (padicAbsGaloisGroup p)} (hH : IsOpen (H : Set (padicAbsGaloisGroup p))) :
    IsOpen (inertiaPartInf A H : Set (padicInertiaSubgroup p)) :=
  continuous_subtype_val.isOpen_preimage _ (hH.inter A.G1_open)

theorem inertiaPartInf_le (H : Subgroup (padicAbsGaloisGroup p)) : inertiaPartInf A H ≤ X.H0 :=
  fun σ hσ => (A.mem σ).2 (Subgroup.mem_inf.1 hσ).2

def isArithEigenOfWeight (V : Subgroup X.F) (ψ : V → ℂ_[p]) (k : ℤ) (H : Subgroup (padicAbsGaloisGroup p)) : Prop :=
  ∀ σ : A.G1, (σ : padicAbsGaloisGroup p) ∈ H → ∀ u : V, ∃ hu : A.ρ1 σ (u : X.F) ∈ V,
    ψ ⟨A.ρ1 σ (u : X.F), hu⟩ = chi p σ ^ k * (σ : padicAbsGaloisGroup p) • ψ u

theorem eigen_on_inertiaPartInf₂ {V : Subgroup X.F} {ψ : V → ℂ_[p]} {k : ℤ} {H : Subgroup (padicAbsGaloisGroup p)}
    (hψ : isArithEigenOfWeight A V ψ k H) (τ : X.H0) (hτ : (τ : padicInertiaSubgroup p) ∈ inertiaPartInf A H) (u : V) :
    ∃ hu : X.ρ τ (u : X.F) ∈ V, ψ ⟨X.ρ τ u, hu⟩ = cyclotomicCharPow p τ k * ((τ : padicInertiaSubgroup p) • ψ u) := by
  have hτ' := Subgroup.mem_inf.1 hτ
  have hr : A.ρ1 ⟨_, hτ'.2⟩ = X.ρ τ := A.res τ ⟨_, hτ'.2⟩ rfl
  obtain ⟨hu, he⟩ := hψ ⟨_, hτ'.2⟩ hτ'.1 u
  revert hu he
  rw [hr]
  intro hu he
  refine ⟨hu, ?_⟩
  rw [he, AbsoluteGrothendieck.W71.Ex.cyclotomicCharPow_eq_chi_zpow]
  rfl

theorem mem_hw_of_isArithEigenOfWeight {V : Subgroup X.F} {ψ : V → ℂ_[p]} {k : ℤ} {H : Subgroup (padicAbsGaloisGroup p)}
    (hH : IsOpen (H : Set (padicAbsGaloisGroup p))) (hψh : isContinuousHomToCp p V ψ) (hψ : isArithEigenOfWeight A V ψ k H) :
    ψ ∈ HomsOfWeight₂ p X.ρ V k := by
  refine ⟨inertiaPartInf A H, inertiaPartInf_open A hH, inertiaPartInf_le A H, hψh, fun σ hσ u h => ?_⟩
  obtain ⟨hu, he⟩ := eigen_on_inertiaPartInf₂ A hψ σ hσ u
  exact he

theorem wtA_of_isArithEigenOfWeight {V : Subgroup X.F} {ψ : V → ℂ_[p]} {k : ℤ} {H : Subgroup (padicAbsGaloisGroup p)}
    {H' : Subgroup (padicInertiaSubgroup p)} (hle : H' ≤ inertiaPartInf A H) (hψ : isArithEigenOfWeight A V ψ k H) :
    AbsoluteGrothendieck.SenOperatorOnFunctions.WtA p (acW p X.ρ V) H' k ψ := by
  intro σ hσ y
  have hσ0 : σ ∈ X.H0 := inertiaPartInf_le A H (hle hσ)
  obtain ⟨hu, he⟩ := eigen_on_inertiaPartInf₂ A hψ ⟨σ, hσ0⟩ (hle hσ) y
  have hc : ∃ h0 : σ ∈ X.H0, X.ρ ⟨σ, h0⟩ (y : X.F) ∈ V := ⟨hσ0, hu⟩
  unfold acW
  rw [dif_pos hc]
  exact he


def arithWeightOneForms₂ (M : Mod X) : Set (Fin M.h → ℂ_[p]) :=
  {c' | M.FormHasWeight₃ 1 c' ∧ ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
    ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U → ∀ v ∈ M.V, A.ρ1 u v ∈ M.V ∧
      form c' (M.ab (A.ρ1 u v)) = chi p u * (u : padicAbsGaloisGroup p) • form c' (M.ab v)}

theorem eq_of_form_ab_eq₄ (M : Mod X) {c c' : Fin M.h → ℂ_[p]}
    (h : ∀ v : M.V, form c (M.ab v) = form c' (M.ab v)) : c = c' := by
  obtain ⟨-, act, hP⟩ := isOpen_and_exists_pair₃ M
  funext j
  obtain ⟨v, hv, hab⟩ := hP.2.2.2.1 (Pi.single j 1)
  have := h ⟨v, hv⟩
  change form c (M.ab v) = form c' (M.ab v) at this
  rwa [hab, AbsoluteGrothendieck.W71.Ex.form_single_one, AbsoluteGrothendieck.W71.Ex.form_single_one] at this

theorem exists_form_eq_of_weight_one (M : Mod X) (hF : Full p X.ρ M.V M.ab) {ψ : M.V → ℂ_[p]} (hψh : isContinuousHomToCp p M.V ψ)
    (hψ : ψ ∈ HomsOfWeight₂ p X.ρ M.V 1) : ∃ c' : Fin M.h → ℂ_[p], ∀ v : M.V, ψ v = form c' (M.ab v) := by
  obtain ⟨hV, act, hP⟩ := isOpen_and_exists_pair₃ M
  obtain ⟨l, hl⟩ := HodgeTateAction.ht_factor hV hP.2.2.1 hP.2.2.2.1 hψh fun v hv => (hF v).1 hv ψ hψ
  exact ⟨l, fun v => by rw [hl v, form]; exact Finset.sum_congr rfl fun k _ => mul_comm _ _⟩

theorem exists_mem_arithWeightOneForms_form_eq (M : Mod X) (hF : Full p X.ρ M.V M.ab) {ψ : M.V → ℂ_[p]} (hψh : isContinuousHomToCp p M.V ψ)
    {H : Subgroup (padicAbsGaloisGroup p)} (hH : IsOpen (H : Set (padicAbsGaloisGroup p))) (hψ : isArithEigenOfWeight A M.V ψ 1 H) :
    ∃ c' ∈ arithWeightOneForms₂ A M, ∀ v : M.V, ψ v = form c' (M.ab v) := by
  have hw := mem_hw_of_isArithEigenOfWeight A hH hψh hψ
  obtain ⟨c', hc'⟩ := exists_form_eq_of_weight_one M hF hψh hw
  have he : ψ = fun v : M.V => form c' (M.ab v) := funext hc'
  refine ⟨c', ⟨show (fun v : M.V => form c' (M.ab v)) ∈ HomsOfWeight₂ p X.ρ M.V 1 from he ▸ hw, H, hH, fun u hu v hv => ?_⟩, hc'⟩
  obtain ⟨hu', he'⟩ := hψ u hu ⟨v, hv⟩
  refine ⟨hu', ?_⟩
  rw [hc', hc', zpow_one] at he'
  exact he'

theorem inertiaPartInf_mono {H H' : Subgroup (padicAbsGaloisGroup p)} (h : H ≤ H') : inertiaPartInf A H ≤ inertiaPartInf A H' :=
  Subgroup.comap_mono (inf_le_inf_right _ h)

theorem mem_span_arithWeightOneForms₂ (M : Mod X) (hF : Full p X.ρ M.V M.ab) (c0 : Fin M.h → ℂ_[p]) (hc0 : M.FormHasWeight₃ 1 c0) :
    c0 ∈ Submodule.span ℂ_[p] (arithWeightOneForms₂ A M) := by
  have hp : p ≠ 2 := X.hyp.1.1
  obtain ⟨hV, act, hP⟩ := isOpen_and_exists_pair₃ M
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
  let Hc : Subgroup (padicInertiaSubgroup p) := Hφ ⊓ act.G ⊓ inertiaPartInf A (⨅ i, H i)
  have hHc : IsOpen (Hc : Set (padicInertiaSubgroup p)) := by
    rw [Subgroup.coe_inf, Subgroup.coe_inf]
    exact (hHφo.inter act.G_open).inter (inertiaPartInf_open A (AbsoluteGrothendieck.W71.Ex.isOpen_subgroup_iInf_fin H hHo))
  have hle : ∀ i, Hc ≤ inertiaPartInf A (H i) := fun i => le_trans inf_le_right (inertiaPartInf_mono A (iInf_le H i))
  have hxw : ∀ i, AbsoluteGrothendieck.SenOperatorOnFunctions.WtA p (acW p X.ρ M.V) Hc (k i) (x i) := fun i => wtA_of_isArithEigenOfWeight A (hle i) (hHe i)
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
    AbsoluteGrothendieck.W71.Ex.coeff_eq_zero_of_weight_ne_one p (WeightOneOccurrence.tateTwistNoInvariants_holds (p := p)) hp _ hHc x k hxw hli cc hφw i hi
  have hc' : ∀ i, ∃ c' : Fin M.h → ℂ_[p], cc i • c' ∈ Submodule.span ℂ_[p] (arithWeightOneForms₂ A M) ∧
      ∀ v : M.V, cc i * x i v = cc i * form c' (M.ab v) := by
    intro i
    by_cases hi : k i = 1
    · have hE : isArithEigenOfWeight A M.V (x i) 1 (H i) := by rw [← hi]; exact hHe i
      obtain ⟨c', hc'S, hc'v⟩ := exists_mem_arithWeightOneForms_form_eq A M hF (hxh i) (hHo i) hE
      exact ⟨c', Submodule.smul_mem _ _ (Submodule.subset_span hc'S), fun v => congrArg (cc i * ·) (hc'v v)⟩
    · refine ⟨0, ?_, fun v => by rw [hz i hi, zero_mul, zero_mul]⟩
      rw [hz i hi, zero_smul]
      exact Submodule.zero_mem _
  choose c' hc'S hc'v using hc'
  have heq : c0 = ∑ i, cc i • c' i := eq_of_form_ab_eq₄ M fun v => by
    rw [AbsoluteGrothendieck.W71.Ex.form_sum_smul₂]
    have := congrFun hcc v
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [← this]
    exact Finset.sum_congr rfl fun i _ => hc'v i v
  rw [heq]
  exact Submodule.sum_mem _ fun i _ => hc'S i

theorem exists_alg_point_of_full (hG : ∀ g : ℕ, Nonempty (GaussField₂ p g)) (M : Mod X) (hF : Full p X.ρ M.V M.ab) : ∃ z : Pt M, Alg z A := by
  obtain ⟨c, hc1, hc2, -, -⟩ := ProPGrothendieck.D.W71.GoodOverCuspsExamples.marked_group_dimension_statement p X M
  have hsp : Submodule.span ℂ_[p] (Set.range c) ≤ Submodule.span ℂ_[p] (arithWeightOneForms₂ A M) :=
    Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact mem_span_arithWeightOneForms₂ A M hF (c j) (hc1 j))
  obtain ⟨b, hbS, hbspan, hbli⟩ := exists_linearIndependent ℂ_[p] (arithWeightOneForms₂ A M)
  have : Finite b := hbli.finite_of_isNoetherian
  letI : Fintype b := Fintype.ofFinite b
  have hcard : M.d + 1 ≤ Fintype.card b := by
    have h1 := Submodule.finrank_mono hsp
    rw [finrank_span_eq_card hc2, Fintype.card_fin, ← hbspan, finrank_span_set_eq_card hbli,
      Set.toFinset_card] at h1
    exact h1
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin (M.d + 1)) (β := b)
    (by rwa [Fintype.card_fin])
  have hS : ∀ j, (f j : Fin M.h → ℂ_[p]) ∈ arithWeightOneForms₂ A M := fun j => hbS (f j).2
  choose hw U hUo hU using hS
  refine ⟨⟨fun j => (f j : Fin M.h → ℂ_[p]), hw, hbli.comp f f.injective, (hG _).some⟩, ?_⟩
  refine ⟨⨅ j, U j, AbsoluteGrothendieck.W71.Ex.isOpen_subgroup_iInf_fin U hUo, fun u hu v hv => ⟨?_, fun j => ?_⟩⟩
  · exact (hU 0 u (Subgroup.mem_iInf.1 hu 0) v hv).1
  · exact (hU j u (Subgroup.mem_iInf.1 hu j) v hv).2

end
theorem mem_hw_of_mem_weightOneHomomorphisms {X : Ctx p} (A : Arith X) {V : Subgroup X.F} {w : X.F → ℂ_[p]} (hw : w ∈ WeightOneHomomorphisms₂ A V) :
    (fun v : V => w v) ∈ HomsOfWeight₂ p X.ρ V 1 := by
  obtain ⟨hwc, hwa, U, hU, hUa⟩ := hw
  refine ⟨(U.comap (padicInertiaSubgroup p).subtype) ⊓ X.H0, ?_, inf_le_right, ⟨?_, ?_⟩, ?_⟩
  · rw [Subgroup.coe_inf, Subgroup.coe_comap]
    exact (hU.preimage continuous_subtype_val).inter X.hyp.1.2.1
  · exact hwc.comp_continuous continuous_subtype_val (fun v => v.2)
  · intro u v; exact hwa u u.2 v v.2
  · intro σ hσ u hu
    have hσU : ((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) ∈ U := hσ.1
    let g : A.G1 := ⟨((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p), (A.mem σ).1 σ.2⟩
    have hres : A.ρ1 g = X.ρ σ := A.res σ g rfl
    obtain ⟨-, he⟩ := hUa g hσU u u.2
    show w (X.ρ σ (u : X.F)) = _
    rw [← hres, he, zpow_one]
    rfl

theorem isHom_ab_apply₆ {X : Ctx p} (M : Mod X) (i : Fin M.h) : IsHom p M.V (fun y => M.ab y i) := by
  obtain ⟨act, -, -, -, hP, -⟩ := M.ex.2.2
  exact hP.2.2.1 i

theorem exists_mem_ab_eq₆ {X : Ctx p} (M : Mod X) (a : Fin M.h → ℤ_[p]) : ∃ v ∈ M.V, M.ab v = a := by
  obtain ⟨act, -, -, -, hP, -⟩ := M.ex.2.2
  exact hP.2.2.2.1 a

theorem ab_mul_eq_add₅ {X : Ctx p} (M : Mod X) {x y : X.F} (hx : x ∈ M.V) (hy : y ∈ M.V) :
    M.ab (x * y) = M.ab x + M.ab y := funext fun i => (isHom_ab_apply₆ M i).2 x hx y hy

theorem hom_factors_through_form {X : Ctx p} (M : Mod X) {w : X.F → ℂ_[p]} (hwc : ContinuousOn w M.V)
    (hwa : ∀ v ∈ M.V, ∀ v' ∈ M.V, w (v * v') = w v + w v') (h0 : ∀ v ∈ M.V, M.ab v = 0 → w v = 0) :
    ∃ c : Fin M.h → ℂ_[p], ∀ v ∈ M.V, w v = form c (M.ab v) := by
  classical
  have hV : IsOpen (M.V : Set X.F) := M.ex.1
  have hP : ProP p X.F := X.hyp.1.2.2.1
  choose vi hvi habi using fun i : Fin M.h => exists_mem_ab_eq₆ M (Pi.single i 1)
  choose E hEc hE1 _ using fun i => AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.exists_padicInt_hom_range_cyc p hP (vi i)
  have hEV : ∀ i u, E i u ∈ M.V := fun i u => cyc_le_of_isOpen_of_mem hV (hvi i) (by
    have := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.padicInt_hom_mem_cyc p (E i) (hEc i) u; rwa [hE1] at this)
  refine ⟨fun i => w (vi i), ?_⟩
  have key : ∀ s : Finset (Fin M.h), ∀ v ∈ M.V, (∀ i ∉ s, M.ab v i = 0) →
      w v = form (fun i => w (vi i)) (M.ab v) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · intro v hv hz
      have : M.ab v = 0 := funext fun i => hz i (by simp)
      rw [h0 v hv this, this]; simp [form]
    · intro i s his ih v hv hz
      have hxV : E i (Multiplicative.ofAdd (M.ab v i)) ∈ M.V := hEV i _
      have habx : M.ab (E i (Multiplicative.ofAdd (M.ab v i))) = M.ab v i • Pi.single i 1 := by
        funext j
        have := AbsoluteGrothendieck.CrossedHomProP.Lift.padicHomOn_padic_power p M.V (fun y => M.ab y j) (isHom_ab_apply₆ M j) (E i) (hEc i) (hEV i) (M.ab v i)
        rw [this, hE1, habi]
        simp
      have hwx : w (E i (Multiplicative.ofAdd (M.ab v i))) = GaussFieldAbelConverse.zc p (M.ab v i) * w (vi i) := by
        have := additiveOn_apply_padicPower hV hwc hwa (E i) (hEc i) (by rw [hE1]; exact hvi i) (M.ab v i)
        rwa [hE1] at this
      have hy : v * (E i (Multiplicative.ofAdd (M.ab v i)))⁻¹ ∈ M.V := M.V.mul_mem hv (M.V.inv_mem hxV)
      have hab2 := ab_mul_eq_add₅ M hy hxV
      rw [inv_mul_cancel_right] at hab2
      have hw2 := hwa _ hy _ hxV
      rw [inv_mul_cancel_right] at hw2
      have hyz : ∀ j ∉ s, M.ab (v * (E i (Multiplicative.ofAdd (M.ab v i)))⁻¹) j = 0 := by
        intro j hj
        have e : M.ab (v * (E i (Multiplicative.ofAdd (M.ab v i)))⁻¹) j =
            M.ab v j - M.ab (E i (Multiplicative.ofAdd (M.ab v i))) j := by
          rw [congrFun hab2 j, Pi.add_apply]; ring
        rw [e, habx]
        by_cases hji : j = i
        · subst hji; simp
        · have := hz j (by simp [hji, hj])
          simp [hji, this]
      have h1 := ih _ hy hyz
      have hf : form (fun i => w (vi i)) (M.ab (E i (Multiplicative.ofAdd (M.ab v i)))) =
          GaussFieldAbelConverse.zc p (M.ab v i) * w (vi i) := by
        rw [habx, form, Finset.sum_eq_single i]
        · simp
        · intro b _ hb; simp [hb]
        · simp
      rw [hw2, h1, hwx]
      conv_rhs => rw [hab2, form_add_right₂, hf]
  intro v hv
  exact key Finset.univ v hv (fun i hi => absurd (Finset.mem_univ i) hi)

theorem form_mem_weightOneHomomorphisms {X : Ctx p} (A : Arith X) (M : Mod X) (z : Pt M) (hz : Alg z A) (j : Fin (M.d + 1)) :
    (fun v => form (z.c j) (M.ab v)) ∈ WeightOneHomomorphisms₂ A M.V := by
  obtain ⟨U, hU, hUa⟩ := hz
  refine ⟨?_, fun v hv v' hv' => by simp only [ab_mul_eq_add₅ M hv hv', form_add_right₂], U, hU,
    fun u hu v hv => ⟨(hUa u hu v hv).1, (hUa u hu v hv).2 j⟩⟩
  show ContinuousOn (fun v => ∑ i, GaussFieldAbelConverse.zc p (M.ab v i) * z.c j i) M.V
  exact continuousOn_finsetSum _ fun i _ =>
    (continuous_zc_cuspGroups.comp_continuousOn (isHom_ab_apply₆ M i).1).mul continuousOn_const

theorem eq_zero_of_sum_mul_form_eq_zero₄ {X : Ctx p} (M : Mod X) (z : Pt M) (d : Fin (M.d + 1) → ℂ_[p])
    (hd : ∀ v ∈ M.V, ∑ j, d j * form (z.c j) (M.ab v) = 0) : d = 0 := by
  classical
  have h1 : ∑ j, d j • z.c j = 0 := by
    funext i
    obtain ⟨v, hv, hab⟩ := exists_mem_ab_eq₆ M (Pi.single i 1)
    have := hd v hv
    rw [hab] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [form, Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  funext j
  exact Fintype.linearIndependent_iff.1 z.c_ind d h1 j

theorem exists_eq_sum_algebraMap_mul_form {X : Ctx p} (A : Arith X) (M : Mod X) (z : Pt M) (hz : Alg z A) (hF : Full p X.ρ M.V M.ab) (w) (hw : w ∈ WeightOneHomomorphisms₂ A M.V) :
    ∃ a : Fin (M.d + 1) → Qb p, ∀ v ∈ M.V, w v = ∑ j, algebraMap (Qb p) ℂ_[p] (a j) * form (z.c j) (M.ab v) := by
  have h := ProPGrothendieck.D.W71.w71_Ex p
  have h0 : ∀ v ∈ M.V, M.ab v = 0 → w v = 0 := by
    intro v hv hv0
    exact ((hF ⟨v, hv⟩).1 hv0) _ (mem_hw_of_mem_weightOneHomomorphisms A hw)
  obtain ⟨c, hc⟩ := hom_factors_through_form M hw.1 hw.2.1 h0
  have hWt : M.FormHasWeight₃ 1 c := by
    have := mem_hw_of_mem_weightOneHomomorphisms A hw
    have he : (fun v : M.V => form c (M.ab v)) = fun v : M.V => w v :=
      funext fun v => (hc v v.2).symm
    show (fun v : M.V => form c (M.ab v)) ∈ HomsOfWeight₂ p X.ρ M.V 1
    rw [he]; exact this
  have hspan := (((h.2.2.2 X).2.2 M).2.2.2.2 z).1 c hWt
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).1 hspan
  have hwb : ∀ v ∈ M.V, w v = ∑ j, b j * form (z.c j) (M.ab v) := by
    intro v hv; rw [hc v hv, ← hb, form_sum_smul₃]
  obtain ⟨-, -, U1, hU1, hU1a⟩ := hw
  obtain ⟨U2, hU2, hU2a⟩ := hz
  let U : Subgroup (padicAbsGaloisGroup p) := U1 ⊓ U2 ⊓ A.G1
  have hUo : IsOpen (U : Set (padicAbsGaloisGroup p)) := by
    show IsOpen (((U1 ⊓ U2 ⊓ A.G1 : Subgroup (padicAbsGaloisGroup p))) : Set (padicAbsGaloisGroup p))
    rw [Subgroup.coe_inf, Subgroup.coe_inf]
    exact (hU1.inter hU2).inter A.G1_open
  have hfix : ∀ u ∈ U, ∀ j, u⁻¹ • b j = b j := by
    intro u hu
    let g : A.G1 := ⟨u, hu.2⟩
    have hgu : (g : padicAbsGaloisGroup p) = u := rfl
    have hd : ∀ v ∈ M.V, ∑ j, (u⁻¹ • b j - b j) * form (z.c j) (M.ab v) = 0 := by
      intro v hv
      obtain ⟨hρV, hwρ⟩ := hU1a g hu.1.1 v hv
      obtain ⟨-, hfρ⟩ := hU2a g hu.1.2 v hv
      rw [hwb _ hρV, hwb v hv] at hwρ
      simp only [hfρ, hgu, padicAbsGalois_smul_def, map_sum, map_mul] at hwρ
      have e1 : chi p u * ∑ j, (b j - galoisExtendCompletion u (b j)) * (galoisExtendCompletion u (form (z.c j) (M.ab v))) = 0 := by
        rw [Finset.mul_sum]
        rw [Finset.mul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib] at hwρ
        rw [← hwρ]
        exact Finset.sum_congr rfl fun j _ => by ring
      have e1' := (mul_eq_zero.1 e1).resolve_left (chi_ne_zero₃ u)
      have hinv : ∀ x : ℂ_[p], galoisExtendCompletion u⁻¹ (galoisExtendCompletion u x) = x := fun x => by
        rw [← padicAbsGalois_smul_def, ← padicAbsGalois_smul_def]
        exact inv_smul_smul u x
      have e2 := congrArg (galoisExtendCompletion u⁻¹) e1'
      simp only [map_sum, map_mul, map_sub, hinv, map_zero] at e2
      simp only [padicAbsGalois_smul_def]
      exact e2
    intro j
    have := congrFun (eq_zero_of_sum_mul_form_eq_zero₄ M z _ hd) j
    simp only [Pi.zero_apply] at this
    exact sub_eq_zero.1 this
  choose a ha using fun j => exists_algebraMap_eq_of_fixed_by_open₂ U hUo (b j) (fun u hu => by
    have := hfix u⁻¹ (U.inv_mem hu) j
    rwa [inv_inv] at this)
  refine ⟨a, fun v hv => ?_⟩
  rw [hwb v hv]
  exact Finset.sum_congr rfl fun j _ => by rw [ha j]

variable {X : Ctx p}
theorem pt_unif (A : Arith X) (U : Subgroup (padicInertiaSubgroup p)) (hUo : IsOpen (U : Set (padicInertiaSubgroup p)))
    (hle : U ≤ X.H0) (W : Subgroup X.F) (hW : IsOpen (W : Set X.F)) :
    ∃ W' : Subgroup X.F, IsOpen (W' : Set X.F) ∧
      ∀ u : X.H0, (u : padicInertiaSubgroup p) ∈ U → ∀ f ∈ W', X.ρ u f ∈ W := by
  have hUc : IsCompact (U : Set (padicInertiaSubgroup p)) := (U.isClosed_of_isOpen hUo).isCompact
  haveI : CompactSpace U := isCompact_iff_compactSpace.mp hUc
  let j : U → A.G1 := fun u => ⟨((u : padicInertiaSubgroup p) : padicAbsGaloisGroup p), (A.mem _).mp (hle u.2)⟩
  have hj : Continuous j := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hK : IsCompact (Set.range j) := isCompact_range hj
  let f : A.G1 × X.F → X.F := fun q => A.ρ1 q.1 q.2
  have hn : IsOpen (f ⁻¹' (W : Set X.F)) := hW.preimage A.cont
  have hsub : Set.range j ×ˢ ({1} : Set X.F) ⊆ f ⁻¹' (W : Set X.F) := by
    rintro ⟨g, y⟩ ⟨-, hy⟩
    have hy1 : y = 1 := hy
    subst hy1
    show A.ρ1 g 1 ∈ W
    rw [map_one]
    exact W.one_mem
  obtain ⟨u0, v, -, hv, hKu, h1v, huv⟩ := generalized_tube_lemma hK isCompact_singleton hn hsub
  obtain ⟨c, hc, h1c, hcv⟩ := isTopologicalBasis_isClopen.exists_subset_of_mem_open
    (h1v (Set.mem_singleton 1)) hv
  obtain ⟨H, hH⟩ := IsTopologicalGroup.exist_openSubgroup_sub_clopen_nhds_of_one hc h1c
  refine ⟨H.toSubgroup, H.isOpen, fun u hu y hy => ?_⟩
  let g : A.G1 := ⟨((u : padicInertiaSubgroup p) : padicAbsGaloisGroup p), (A.mem _).mp u.2⟩
  have hg : g ∈ Set.range j := ⟨⟨_, hu⟩, rfl⟩
  have h := huv (Set.mk_mem_prod (hKu hg) (hcv (hH hy)))
  rw [← A.res u g rfl]
  exact h

open AbsoluteGrothendieck.SenSplittingMarkedGroup.CleanQuotientHodgeTate in
theorem exists_full_mod_of_isFreeProPBasis (hG1 : openSubgroupHomologyHodgeTate p X.H0 X.F X.ρ) (hW : OnlyWeightsZeroOne p X.ρ) (V : Subgroup X.F) (hV : IsOpen (V : Set X.F)) {R : ℕ} {b : Fin R → V}
    (hb : IsFreeProPBasis p V R b) (hz : ∃ φ ∈ HomsOfWeight₂ p X.ρ V 1, φ ≠ 0) : ∃ M : Mod X, M.V = V ∧ M.R = R ∧ Full p X.ρ M.V M.ab := by
  obtain ⟨⟨hp, -, hP0, -, hAct, -⟩, -, -, hR⟩ := X.hyp
  have hex := fun φ hφ y => cl_expand p hP0 hV hb φ hφ y
  obtain ⟨h, κ, hκ, hker⟩ := cl_lat p (cl_A p X.ρ b) (cl_A_sat p X.ρ b)
  have hF : Full p X.ρ V (cl_ab p hb κ) := fun y => by
    rw [cl_ab_V p hb κ y, hker]
    refine forall₂_congr fun φ hφ => ?_
    obtain ⟨_, -, -, hφ, -⟩ := hφ
    rw [hex φ hφ y]
  obtain ⟨act, hP, hsp⟩ := AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Ey.exists_action_of_full X.ρ hp WeightOneOccurrence.tateTwistNoInvariants_holds hAct hG1 hW hV (b := b)
    (fun φ hφ h0 => funext fun v => by simpa [h0] using hex φ hφ v) (cl_ab_hom p hb κ) (fun x => by
      obtain ⟨a', rfl⟩ := hκ x
      obtain ⟨y, rfl⟩ := cl_ab_onto p hV hb a'
      exact ⟨y, y.2, cl_ab_V p hb κ y⟩) hF
  obtain ⟨d, e, hh, c, up, hHT⟩ := (show hodgeTateDataOfFullPair p from @AbsoluteGrothendieck.SenSplittingMarkedGroup.HodgeTateAction.ht_main p _) (WeightLinearAlgebra.stableSubspaceWeightBasis_holds p) WeightOneOccurrence.tateTwistNoInvariants_holds hp
    X.H0 X.F X.ρ hAct V hV h act _ hP hF hsp hz
  subst hh
  have h1 : ProPGrothendieck.D.L0.Rad X.x ≤ V := hR.le.trans bot_le
  have h2 : ∀ y ∈ ProPGrothendieck.D.L0.Rad X.x, cl_ab p hb κ y = 0 := fun y hy => by
    rw [Subgroup.mem_bot.1 (hR.le hy)]
    funext i
    simpa using (hP.2.2.1 i).2 1 V.one_mem 1 V.one_mem
  obtain ⟨D, T, hM⟩ := ((ProPGrothendieck.D.W71.w71_Ex p).2.2.2 X).2.1 _ d e R b act _ c up hV hb h1 h2 hP hHT
  exact ⟨⟨V, d, e, R, b, _, D, T, hM, h1, h2⟩, rfl, rfl, hF⟩
end ProPGrothendieck.D.E
