import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Notation.Part01
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Classes.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Symmetries.SplittingComparison

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.W72.Sex
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.L0 Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p}

variable (M' : Mod X) (V : Subgroup X.F) (hsym : ∀ v ∈ V, ∃ y : Sym M' M', y.Conj v)

variable {M' V hsym}

variable (hnorm : ∀ v ∈ V, ∀ w, w ∈ M'.V ↔ v * w * v⁻¹ ∈ M'.V)
include hnorm

variable (hsym)

variable [hN : (M'.V.subgroupOf V).Normal]

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.W72.Sex
end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.W72.Sex
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.L0 Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} (A : Arith X.toBase) (M' : Mod X) (U1 : Subgroup (padicAbsGaloisGroup p))

def isAlgebraicFormOnOpen (c : Fin M'.h → ℂ_[p]) : Prop :=
  ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ U ≤ U1 ∧ ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U →
    ∀ v ∈ M'.V, form c (M'.ab (A.ρ1 u v)) = chi p u * (u : padicAbsGaloisGroup p) • form c (M'.ab v)

variable {A M' U1}

theorem isAlgebraicFormOnOpen_zero₄ (hU1 : IsOpen (U1 : Set (padicAbsGaloisGroup p))) : isAlgebraicFormOnOpen A M' U1 0 :=
  ⟨U1, hU1, le_rfl, fun u _ v _ => by simp only [form_zero_left₂, padicAbsGalois_smul_def, map_zero, mul_zero]⟩

theorem isAlgebraicFormOnOpen_add₄ (c c' : Fin M'.h → ℂ_[p]) (hc : isAlgebraicFormOnOpen A M' U1 c) (hc' : isAlgebraicFormOnOpen A M' U1 c') :
    isAlgebraicFormOnOpen A M' U1 (c + c') := by
  obtain ⟨U, hU, hUl, hUe⟩ := hc
  obtain ⟨U', hU', hUl', hUe'⟩ := hc'
  refine ⟨U ⊓ U', hU.inter hU', inf_le_left.trans hUl, fun u hu v hv => ?_⟩
  rw [form_add_left₂, form_add_left₂, hUe u (Subgroup.mem_inf.mp hu).1 v hv, hUe' u (Subgroup.mem_inf.mp hu).2 v hv]
  simp only [padicAbsGalois_smul_def, map_add, mul_add]

theorem isAlgebraicFormOnOpen_rat_smul₄ (q : ℚ) (c : Fin M'.h → ℂ_[p]) (hc : isAlgebraicFormOnOpen A M' U1 c) :
    isAlgebraicFormOnOpen A M' U1 ((q : ℂ_[p]) • c) := by
  obtain ⟨U, hU, hUl, hUe⟩ := hc
  refine ⟨U, hU, hUl, fun u hu v hv => ?_⟩
  rw [form_smul_left₂, form_smul_left₂, hUe u hu v hv]
  simp only [padicAbsGalois_smul_def, map_mul, map_ratCast]
  ring

theorem weight_one_of_isAlgebraicFormOnOpen₃ (c : Fin M'.h → ℂ_[p]) (hc : isAlgebraicFormOnOpen A M' U1 c) : M'.ClosedFormHasWeight 1 c := by
  obtain ⟨U, hU, -, hUe⟩ := hc
  refine ⟨(U ⊓ A.G1).comap (padicInertiaSubgroup p).subtype, ?_, ?_, isHom_form_ab₂ M' c, ?_⟩
  · exact (hU.inter A.G1_open).preimage continuous_subtype_val
  · intro τ hτ
    exact (A.mem τ).mpr (Subgroup.mem_inf.mp hτ).2
  · intro σ hσ u hu
    have hG : (((σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) ∈ A.G1 := (A.mem _).mp σ.2
    let s : A.G1 := ⟨_, hG⟩
    have hres : A.ρ1 s = X.ρ σ := A.res σ s rfl
    have hs : (s : padicAbsGaloisGroup p) ∈ U := (Subgroup.mem_inf.mp hσ).1
    have e := hUe s hs u u.2
    rw [hres] at e
    show form c (M'.ab (X.ρ σ u)) = _
    rw [e, zpow_one]
    rfl

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.W72.Sex
end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.W72.Sex
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.L0 Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X.toBase} {M' : Mod X} {U1 : Subgroup (padicAbsGaloisGroup p)}

theorem exists_open_subgroup_inv_mul_rho_mem (hU1 : IsOpen (U1 : Set (padicAbsGaloisGroup p)))
    (hU1m : ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U1 → ∀ v ∈ M'.V, A.ρ1 u v ∈ M'.V) (w : X.F) :
    ∃ Uw : Subgroup (padicAbsGaloisGroup p), IsOpen (Uw : Set (padicAbsGaloisGroup p)) ∧ Uw ≤ U1 ∧
      ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ Uw → w⁻¹ * A.ρ1 u w ∈ M'.V := by
  let S : Set A.G1 := {s | w⁻¹ * A.ρ1 s w ∈ M'.V}
  have hc : Continuous fun s : A.G1 => w⁻¹ * A.ρ1 s w :=
    continuous_const.mul (A.cont.comp (continuous_id.prodMk continuous_const))
  have hS : IsOpen S := (M'.ex.1).preimage hc
  have hO : IsOpen ((Subtype.val : A.G1 → padicAbsGaloisGroup p) '' S) := A.G1_open.isOpenMap_subtype_val S hS
  have h1 : (1 : padicAbsGaloisGroup p) ∈ (U1 : Set (padicAbsGaloisGroup p)) ∩ ((Subtype.val : A.G1 → padicAbsGaloisGroup p) '' S) :=
    ⟨U1.one_mem, ⟨1, by
      show w⁻¹ * A.ρ1 1 w ∈ M'.V
      rw [A.ρ_one, MulAut.one_apply, inv_mul_cancel]; exact M'.V.one_mem, rfl⟩⟩
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (hU1.inter hO) h1
  refine ⟨N.toSubgroup, N.isOpen, fun g hg => (hN hg).1, fun u hu => ?_⟩
  obtain ⟨s, hs, e⟩ := (hN hu).2
  obtain rfl : s = u := Subtype.ext e
  exact hs

variable {V : Subgroup X.F} {hsym : ∀ v ∈ V, ∃ y : Sym M' M', y.Conj v}

theorem isAlgebraicFormOnOpen_formPullback_conj₂ (hU1 : IsOpen (U1 : Set (padicAbsGaloisGroup p)))
    (hU1m : ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U1 → ∀ v ∈ M'.V, A.ρ1 u v ∈ M'.V)
    (hnorm : ∀ v ∈ V, ∀ w, w ∈ M'.V ↔ v * w * v⁻¹ ∈ M'.V) (w : V) (c : Fin M'.h → ℂ_[p])
    (hc : isAlgebraicFormOnOpen A M' U1 c) : isAlgebraicFormOnOpen A M' U1 (formPullback (conjLatticeMap M' V hsym w) c) := by
  obtain ⟨U, hU, hUl, hUe⟩ := hc
  obtain ⟨Uw, hUw, hUwl, hUwe⟩ := exists_open_subgroup_inv_mul_rho_mem hU1 hU1m (w : X.F)
  refine ⟨U ⊓ Uw, hU.inter hUw, inf_le_left.trans hUl, fun u hu v hv => ?_⟩
  have hu1 := (Subgroup.mem_inf.mp hu).1
  have hu2 := (Subgroup.mem_inf.mp hu).2
  have hv' : A.ρ1 u v ∈ M'.V := hU1m u (hUl hu1) v hv
  have hwv : (w : X.F) * v * (w : X.F)⁻¹ ∈ M'.V := (hnorm w w.2 v).mp hv
  rw [formPullback_form, formPullback_form, conjLatticeMap_ab₂ w _ hv', conjLatticeMap_ab₂ w v hv, ← hUe u hu1 _ hwv]
  congr 1
  have ht := hUwe u hu2
  set t := (w : X.F)⁻¹ * A.ρ1 u w with ht_def
  have e1 : A.ρ1 u ((w : X.F) * v * (w : X.F)⁻¹) = (w : X.F) * (t * A.ρ1 u v * t⁻¹) * (w : X.F)⁻¹ := by
    rw [map_mul, map_mul, map_inv, ht_def]
    group
  have htx : t * A.ρ1 u v * t⁻¹ ∈ M'.V := M'.V.mul_mem (M'.V.mul_mem ht hv') (M'.V.inv_mem ht)
  rw [e1, ← conjLatticeMap_ab₂ (hsym := hsym) w _ hv', ← conjLatticeMap_ab₂ (hsym := hsym) w _ htx, isHom_apply_conj₂ (isHom_ab_and_ab_surjective M').1 ht hv']

theorem actionClosedPredicate_isAlgebraicFormOnOpen₂ (hU1 : IsOpen (U1 : Set (padicAbsGaloisGroup p)))
    (hU1m : ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U1 → ∀ v ∈ M'.V, A.ρ1 u v ∈ M'.V)
    (hnorm : ∀ v ∈ V, ∀ w, w ∈ M'.V ↔ v * w * v⁻¹ ∈ M'.V) [(M'.V.subgroupOf V).Normal] :
    actionClosedPredicate (conjQuotientFormAction hsym hnorm) (isAlgebraicFormOnOpen A M' U1) where
  zero := isAlgebraicFormOnOpen_zero₄ hU1
  add := isAlgebraicFormOnOpen_add₄
  rat := isAlgebraicFormOnOpen_rat_smul₄
  act g x hx := by
    induction g using QuotientGroup.induction_on with
    | H v =>
      rw [conjQuotientFormAction_mk]
      exact isAlgebraicFormOnOpen_formPullback_conj₂ hU1 hU1m hnorm v⁻¹ x hx

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.ClosedSurfaceGroupGalois.W72.Sex
end
