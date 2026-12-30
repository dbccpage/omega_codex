import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.ParametricIntegrals
import Gln.Functoriality.SmallRank.Algebra.FiniteAlgebras.IdealsProductZero
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.HaarMeasures
import Gln.Functoriality.SmallRank.RealGroups.LocallySymmetricDeRham.FirstOrderOperators
section
open MeasureTheory Filter Topology
open scoped ContDiff
open UnitaryBaseChange LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace ConstantTermBasicForms
section gen
variable {G A Gf V Z : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [Group Gf] [TopologicalSpace Gf] [IsTopologicalGroup Gf]
  [TopologicalSpace Z] [T2Space Z] [LocallyCompactSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z]
  {L : LG G A}
theorem par_fin (ν : Measure Z) [IsFiniteMeasure ν] {K : Set Z} (hK : IsCompact K) (hν : ∀ᵐ z ∂ν, z ∈ K)
    (Φ : G × Gf → V) (hS : ∀ y, IsLocallySmoothRestriction L fun x => Φ (x, y)) (Jo : Subgroup Gf) (hJ : IsOpen (Jo : Set Gf))
    (hi : ∀ x y, ∀ j ∈ Jo, Φ (x, y * j) = Φ (x, y)) {g : Z → G} {p : Z → Gf} (hg : Continuous g) (hp : Continuous p) :
    IsLocallySmoothRestriction L (fun x => ∫ z, Φ (g z * x, p z) ∂ν) ∧ ∀ x, Integrable (fun z => Φ (g z * x, p z)) ν ∧
      ∀ Y, Integrable (fun z => UnitaryBaseChange.rightLieDerivative₂ L Y (fun x => Φ (x, p z)) (g z * x)) ν ∧
        UnitaryBaseChange.rightLieDerivative₂ L Y (fun x => ∫ z, Φ (g z * x, p z) ∂ν) x = ∫ z, UnitaryBaseChange.rightLieDerivative₂ L Y (fun x => Φ (x, p z)) (g z * x) ∂ν := by
  have dq : DiscreteTopology (Gf ⧸ Jo) := QuotientGroup.discreteTopology hJ
  let σ : Z → Gf ⧸ Jo := fun z => (p z : Gf ⧸ Jo)
  have hσ : Continuous σ := continuous_quotient_mk'.comp hp
  have ho : ∀ x z, Φ (x, (σ z).out) = Φ (x, p z) := fun x z => by
    obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul Jo (p z)
    show Φ (x, Quotient.out (p z : Gf ⧸ Jo)) = _
    have e' : Quotient.out (p z : Gf ⧸ Jo) = p z * h := e
    rw [e']; exact hi _ _ _ h.2
  obtain ⟨b, b1, -, cb, -⟩ := exists_continuous_one_zero_of_isCompact hK isClosed_empty (Set.disjoint_empty _)
  have fT : (σ '' tsupport b).Finite := (cb.isCompact.image hσ).finite_of_discrete
  let T : Type := ↥(σ '' tsupport b)
  have : Fintype T := fT.fintype
  let φ : G → T → V := fun x s => Φ (x, s.1.out)
  have hφ : IsLocallySmoothRestriction L φ := IsLocallySmoothRestriction.pi fun s => hS _
  classical
  let B : Z → (T → V) →L[ℝ] V := fun z => ∑ s : T, (b z * (if σ z = s.1 then 1 else 0)) • ContinuousLinearMap.proj s
  have hB : Continuous B := continuous_finsetSum _ fun s _ => by
    refine Continuous.smul (b.continuous.mul ?_) continuous_const
    exact (continuous_of_discreteTopology (f := fun q : Gf ⧸ Jo => if q = s.1 then (1 : ℝ) else 0)).comp hσ
  have cB : HasCompactSupport B := cb.mono fun z hz hb => hz (by simp [B, hb])
  have Bv : ∀ z ∈ K, ∀ f : T → V, ∀ h : σ z ∈ σ '' tsupport b, B z f = f ⟨σ z, h⟩ := fun z hz f h => by
    have e : b z = 1 := b1 hz
    simp only [B, _root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply, e, one_mul]
    rw [Finset.sum_eq_single ⟨σ z, h⟩]
    · simp
    · intro s _ hs
      have : σ z ≠ s.1 := fun e => hs (Subtype.ext e.symm)
      simp [this]
    · simp
  have mK : ∀ z ∈ K, σ z ∈ σ '' tsupport b := fun z hz => ⟨z, subset_tsupport _ (by simp [b1 hz]), rfl⟩
  have e1 : ∀ z ∈ K, ∀ x, B z (φ (g z * x * 1)) = Φ (g z * x, p z) := fun z hz x => by
    rw [Bv z hz _ (mK z hz), mul_one]; exact ho _ _
  have e2 : ∀ z ∈ K, ∀ Y x, B z (UnitaryBaseChange.rightLieDerivative₂ L Y (fun x => φ (g z * x * 1)) x) = UnitaryBaseChange.rightLieDerivative₂ L Y (fun x => Φ (x, p z)) (g z * x) := fun z hz Y x => by
    rw [Bv z hz _ (mK z hz)]
    have a : UnitaryBaseChange.rightLieDerivative₂ L Y (fun x => φ (g z * x * 1)) x = UnitaryBaseChange.rightLieDerivative₂ L Y φ (g z * x) := by simp [UnitaryBaseChange.rightLieDerivative₂, mul_assoc]
    rw [a, ← (hasDerivAt_pi.1 (hφ.hR Y (g z * x)) ⟨σ z, mK z hz⟩).deriv]
    show deriv (fun t => Φ (g z * x * L.ex Y t, (σ z).out)) 0 = _
    simp only [ho]; rfl
  have it : ∀ f : Z → V, Continuous f → Integrable f ν := fun f hf => by
    rw [← Measure.restrict_eq_self_of_ae_mem hν]
    exact hf.continuousOn.integrableOn_compact hK
  have s1 : ∀ x, ∫ z, Φ (g z * x, p z) ∂ν = ∫ z, B z (φ (g z * x * 1)) ∂ν := fun x =>
    integral_congr_ae (by filter_upwards [hν] with z hz using (e1 z hz x).symm)
  have s2 : (fun x => ∫ z, Φ (g z * x, p z) ∂ν) = fun x => ∫ z, B z (φ (g z * x * 1)) ∂ν := funext s1
  have cφ := hφ.cont
  refine ⟨by rw [s2]; exact hφ.par ν hB cB hg continuous_const, fun x => ⟨?_, fun Y => ⟨?_, ?_⟩⟩⟩
  · have c1 : Continuous fun z => B z (φ (g z * x * 1)) := hB.clm_apply (cφ.comp ((hg.mul continuous_const).mul continuous_const))
    refine (it _ c1).congr ?_
    filter_upwards [hν] with z hz using e1 z hz x
  · have c2 : Continuous fun z => B z (UnitaryBaseChange.rightLieDerivative₂ L Y φ (g z * x)) :=
      hB.clm_apply ((hφ.smooth_rightLieDerivative Y).cont.comp (hg.mul continuous_const))
    refine (it _ c2).congr ?_
    filter_upwards [hν] with z hz
    rw [← e2 z hz Y x]
    simp [UnitaryBaseChange.rightLieDerivative₂, mul_assoc]
  · rw [s2, hφ.par_R ν hB cB hg continuous_const Y x]
    exact integral_congr_ae (by filter_upwards [hν] with z hz using e2 z hz Y x)
end gen
end ConstantTermBasicForms
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology
open MeasureTheory Filter
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace ConstantTermBasicForms
section gen
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] (S : Sym G A ι κ)
  {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H] (e : H ≃ₜ* G × Gf)
  {Γ U : Subgroup H} [Countable Γ] [LocallyCompactSpace U] {ν : Measure U} {F : Set U}
def ctG (ν : Measure U) (F : Set U) (c : Frm G Gf ι) : Frm G Gf ι := fun x => ∫ w in F, c (e w.1 * x) ∂ν
structure Ok (c : Frm G Gf ι) : Prop where
  sm : IsSmoothForm₂ S c
  loc : ∃ Jo : Subgroup Gf, IsOpen (Jo : Set Gf) ∧ ∀ x y, ∀ j ∈ Jo, c (x, y * j) = c (x, y)
variable {S} {c : Frm G Gf ι}
theorem core (q : SymplecticTransfer.IsQ Γ U ν F) (hc : Ok S c) (y : Gf) : UnitaryBaseChange.IsLocallySmoothRestriction S.toLG (fun x => ctG e ν F c (x, y)) ∧
    ∀ x, IntegrableOn (fun w : U => c (e w.1 * (x, y))) F ν ∧ ∀ Z, IntegrableOn (fun w : U => dRight S Z c (e w.1 * (x, y))) F ν ∧
      dRight S Z (ctG e ν F c) (x, y) = ∫ w in F, dRight S Z c (e w.1 * (x, y)) ∂ν := by
  obtain ⟨Jo, hJ, hi⟩ := hc.loc
  obtain ⟨_, hF, h1, K, hK, hFK⟩ := q
  have : IsFiniteMeasure (ν.restrict F) := ⟨by simp [h1]⟩
  exact par_fin (L := S.toLG) (ν.restrict F) hK
    (by filter_upwards [ae_restrict_mem₀ hF.nullMeasurableSet] with w hw using hFK hw) c hc.sm Jo hJ hi
    (g := fun w : U => (e w.1).1) (p := fun w : U => (e w.1).2 * y) (by fun_prop) (by fun_prop)
theorem integrableOn_left_translate (q : SymplecticTransfer.IsQ Γ U ν F) (hc : Ok S c) (x : G × Gf) : IntegrableOn (fun w : U => c (e w.1 * x)) F ν :=
  ((core e q hc x.2).2 x.1).1
theorem integrableOn_dRight_left_translate (q : SymplecticTransfer.IsQ Γ U ν F) (hc : Ok S c) (Z) (x : G × Gf) : IntegrableOn (fun w : U => dRight S Z c (e w.1 * x)) F ν :=
  (((core e q hc x.2).2 x.1).2 Z).1
theorem dRight_ctG_eq_integral (q : SymplecticTransfer.IsQ Γ U ν F) (hc : Ok S c) (Z) (x : G × Gf) :
    dRight S Z (ctG e ν F c) x = ∫ w in F, dRight S Z c (e w.1 * x) ∂ν :=
  (((core e q hc x.2).2 x.1).2 Z).2
theorem isSmoothForm_constantTerm (q : SymplecticTransfer.IsQ Γ U ν F) (hc : Ok S c) : IsSmoothForm₂ S (ctG e ν F c) := fun y => (core e q hc y).1
theorem mv_int {X : Type} [MeasurableSpace X] {μ : Measure X} (M : Matrix (Finset ι) (Finset ι) ℂ) {f : X → Finset ι → ℂ} (hf : Integrable f μ) :
    M *ᵥ ∫ w, f w ∂μ = ∫ w, M *ᵥ f w ∂μ :=
  ((LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)).integral_comp_comm hf).symm
theorem mv_int' {X : Type} [MeasurableSpace X] {μ : Measure X} (M : Matrix (Finset ι) (Finset ι) ℂ) {f : X → Finset ι → ℂ} (hf : Integrable f μ) :
    Integrable (fun w => M *ᵥ f w) μ :=
  (LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)).integrable_comp hf
theorem sum_dRight_constantTerm_eq_zero (q : SymplecticTransfer.IsQ Γ U ν F) (hc : Ok S c) (s : Finset ι) (M : ι → Matrix (Finset ι) (Finset ι) ℂ) (Z : ι → S.g)
    (h : ∀ x, ∑ i ∈ s, M i *ᵥ dRight S (Z i) c x = 0) (x) : ∑ i ∈ s, M i *ᵥ dRight S (Z i) (ctG e ν F c) x = 0 := by
  simp only [dRight_ctG_eq_integral e q hc]
  have : ∀ i ∈ s, M i *ᵥ ∫ w in F, dRight S (Z i) c (e w.1 * x) ∂ν = ∫ w in F, M i *ᵥ dRight S (Z i) c (e w.1 * x) ∂ν :=
    fun i _ => mv_int _ (integrableOn_dRight_left_translate e q hc _ _)
  rw [Finset.sum_congr rfl this, ← integral_finsetSum _ fun i _ => mv_int' _ (integrableOn_dRight_left_translate e q hc _ _)]
  simp [h]
theorem constantTerm_apply (q : SymplecticTransfer.IsQ Γ U ν F) (hc : Ok S c) (x : G × Gf) (P : Finset ι) :
    ctG e ν F c x P = ∫ w in F, c (e w.1 * x) P ∂ν :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Finset ι => ℂ) P).integral_comp_comm (integrableOn_left_translate e q hc x)).symm
theorem integrableOn_heck_and_integral_eq_heck_ctG (q : SymplecticTransfer.IsQ Γ U ν F) (hc : Ok S c) (τ : MonoidAlgebra ℂ Gf) (x : G × Gf) (P : Finset ι) :
    IntegrableOn (fun w : U => heckeAction₂ τ c (e w.1 * x) P) F ν ∧
      ∫ w in F, heckeAction₂ τ c (e w.1 * x) P ∂ν = heckeAction₂ τ (ctG e ν F c) x P := by
  induction τ using MonoidAlgebra.induction_linear with
  | zero => simp [heckeAction₂]
  | add a b ha hb =>
    have e1 : ∀ y, heckeAction₂ (a + b) c y P = heckeAction₂ a c y P + heckeAction₂ b c y P := fun y => by simp [heckeAction₂]
    have e2 : heckeAction₂ (a + b) (ctG e ν F c) x P = heckeAction₂ a (ctG e ν F c) x P + heckeAction₂ b (ctG e ν F c) x P := by simp [heckeAction₂]
    simp only [e1, e2]
    exact ⟨ha.1.add hb.1, by rw [integral_add ha.1 hb.1, ha.2, hb.2]⟩
  | single h r =>
    have e1 : ∀ (d : Frm G Gf ι) y, heckeAction₂ (MonoidAlgebra.single h r) d y P = r * d (y.1, y.2 * h) P := fun d y => by
      simp [heckeAction₂, ArithmeticGroupCohomology.transl_single]
    have e3 : ∀ w : U, e w.1 * (x.1, x.2 * h) = ((e w.1 * x).1, (e w.1 * x).2 * h) := fun w =>
      Prod.ext rfl (mul_assoc _ _ _).symm
    have i1 := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Finset ι => ℂ) P).integrable_comp (integrableOn_left_translate e q hc (x.1, x.2 * h))
    simp only [e1]
    simp only [e3] at i1 ⊢
    refine ⟨i1.const_mul r, ?_⟩
    rw [integral_const_mul, constantTerm_apply e q hc]
    simp only [e3]
theorem constantTerm_left_invariant₂ (q : SymplecticTransfer.IsQ Γ U ν F) (hi : ∀ γ ∈ Γ, ∀ y, c (e γ * y) = c y) {n : H} (hn : n ∈ U) (x : G × Gf) :
    ctG e ν F c (e n * x) = ctG e ν F c x := by
  have := q.integral_mul_right (f := fun z : U => c (e z.1 * x)) (fun γ hγ z => by
    show c (e (γ.1 * z.1) * x) = _
    rw [map_mul, mul_assoc]; exact hi _ hγ _) ⟨n, hn⟩
  simpa [ctG, mul_assoc] using this
theorem constantTerm_invariant_of_normalizes (q : SymplecticTransfer.IsQ Γ U ν F) (hi : ∀ γ ∈ Γ, ∀ y, c (e γ * y) = c y) {b : H} (hb : b ∈ Γ)
    (hU : ∀ w, w ∈ U ↔ b⁻¹ * w * b⁻¹⁻¹ ∈ U) (x : G × Gf) : ctG e ν F c (e b * x) = ctG e ν F c x := by
  have := q.integral_conj q (g := b⁻¹) hU (fun w _ => SymplecticTransfer.conj_mem_iff (inv_mem hb) w) (f := fun h => c (e h * x))
    (fun γ hγ _ w _ => by
      show c (e (γ * w) * x) = _
      rw [map_mul, mul_assoc]; exact hi _ hγ _)
  refine Eq.trans ?_ this
  refine integral_congr_ae (.of_forall fun w => ?_)
  show c (e w.1 * (e b * x)) = c (e (b⁻¹ * w.1 * b⁻¹⁻¹) * x)
  have := hi _ (inv_mem hb) (e w.1 * (e b * x))
  rw [← this]
  simp [mul_assoc]
theorem constantTerm_equivariant_compact (q : SymplecticTransfer.IsQ Γ U ν F) (hc : Ok S c) (h : ∀ k ∈ S.K, ∀ x : G × Gf, complexify₂ (Lam (S.adp k)) *ᵥ c (x.1 * k, x.2) = c x) :
    ∀ k ∈ S.K, ∀ x : G × Gf, complexify₂ (Lam (S.adp k)) *ᵥ ctG e ν F c (x.1 * k, x.2) = ctG e ν F c x := fun k hk x => by
  refine (mv_int _ (integrableOn_left_translate e q hc _)).trans (integral_congr_ae (.of_forall fun w => ?_))
  have e3 : e w.1 * (x.1 * k, x.2) = ((e w.1 * x).1 * k, (e w.1 * x).2) := Prod.ext (mul_assoc _ _ _).symm rfl
  show complexify₂ (Lam (S.adp k)) *ᵥ c (e w.1 * (x.1 * k, x.2)) = _
  rw [e3]; exact h k hk _
theorem constantTerm_right_translate_eq_smul {u : Gf} {s : ℂ} (h : ∀ x : G × Gf, c (x.1, x.2 * u) = s • c x) (x : G × Gf) :
    ctG e ν F c (x.1, x.2 * u) = s • ctG e ν F c x := by
  refine Eq.trans (integral_congr_ae (.of_forall fun w => ?_)) (integral_smul s _)
  have e3 : e w.1 * (x.1, x.2 * u) = ((e w.1 * x).1, (e w.1 * x).2 * u) := Prod.ext rfl (mul_assoc _ _ _).symm
  show c (e w.1 * (x.1, x.2 * u)) = _
  rw [e3]; exact h _
theorem constantTerm_basic {r : ℕ} (z : CentralDirections S r) (q : SymplecticTransfer.IsQ Γ U ν F) (hc : Ok S c) (h : z.Bas c) : z.Bas (ctG e ν F c) := fun j x => by
  refine ⟨(mv_int _ (integrableOn_left_translate e q hc _)).trans ?_, fun t => integral_congr_ae (.of_forall fun w => ?_)⟩
  · simp [(h j _).1]
  · have e3 : e w.1 * (x.1 * S.ex (z.Z j) t, x.2) = ((e w.1 * x).1 * S.ex (z.Z j) t, (e w.1 * x).2) := Prod.ext (mul_assoc _ _ _).symm rfl
    show c (e w.1 * (x.1 * S.ex (z.Z j) t, x.2)) = _
    rw [e3]; exact (h j _).2 t
end gen
end ConstantTermBasicForms
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical
open MeasureTheory Filter Matrix
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace DifferentialFormCalculus
open LocallyFiniteTranslateSum WedgeContractionCliffordRelations GLTwoDatum
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] (S : Sym G A ι κ)

variable (Gf) in
structure DerivationCalculus : Prop where
  add : ∀ (Γ : Subgroup (G × Gf)) (L : ArithmeticGroupCohomology.Level ℂ Gf) (c c' : Frm G Gf ι) (s : ℂ), Form S Γ L c → Form S Γ L c' →
    Form S Γ L (s • c + c') ∧ dExt S (s • c + c') = s • dExt S c + dExt S c'
  d : ∀ (Γ : Subgroup (G × Gf)) (L : ArithmeticGroupCohomology.Level ℂ Gf) (c : Frm G Gf ι), Form S Γ L c → Form S Γ L (dExt S c) ∧ dExt S (dExt S c) = 0
  leib : ∀ (Γ : Subgroup (G × Gf)) (L : ArithmeticGroupCohomology.Level ℂ Gf) (c : Frm G Gf ι), Form S Γ L c →
    ∀ f : G × Gf → ℝ, (∀ y, UnitaryBaseChange.IsLocallySmoothRestriction S.toLG fun x => f (x, y)) → (∀ k ∈ S.K, ∀ x : G × Gf, f (x.1 * k, x.2) = f x) →
      dExt S (fun x => (f x : ℂ) • c x) = fun x => (f x : ℂ) • dExt S c x +
        ∑ i, ((deriv (fun t => f (x.1 * S.ex (S.Y i) t, x.2)) 0 : ℝ) : ℂ) • eps ℂ i *ᵥ c x

def fm (f : G × Gf → ℝ) (e : Frm G Gf ι) : Frm G Gf ι := fun x => (f x : ℂ) • e x
def grd (f : G × Gf → ℝ) (x : G × Gf) : ι → ℝ := fun i => deriv (fun t => f (x.1 * S.ex (S.Y i) t, x.2)) 0
def wf (f : G × Gf → ℝ) (e : Frm G Gf ι) : Frm G Gf ι := fun x => wd (grd S f x) *ᵥ e x

variable {S} {Γ Γ' : Subgroup (G × Gf)} {L : ArithmeticGroupCohomology.Level ℂ Gf} {n : Submodule ℝ A} {T : Type} {σ : T → G × Gf}
  {f : G × Gf → ℝ} {g e e' : Frm G Gf ι}

theorem cs (r : ℝ) (v : Finset ι → ℂ) : (r : ℂ) • v = r • v := by
  ext P; simp

theorem form_function_mul (hP : Part S Γ' L.K σ f) (he : Form S Γ' L e) : Form S Γ' L (fm f e) := by
  refine ⟨⟨fun k hk x => ?_, fun γ hγ x => ?_, fun u x => ?_⟩, fun y => ?_⟩
  · have h := hP.right k hk 1 L.K.one_mem x
    rw [mul_one] at h
    simp only [fm, h, Matrix.mulVec_smul, he.1.eqK k hk x]
  · simp only [fm, hP.left γ hγ x, he.1.inv γ hγ x]
  · have h := hP.right 1 S.K.one_mem u u.2 x
    rw [mul_one] at h
    simp only [fm, h, he.1.lev u x]
    exact smul_comm _ _ _
  · have := (hP.sm y).smul (he.2 y)
    simpa only [fm, cs] using this

theorem lf_fm_of_part (hP : Part S Γ' L.K σ f) (e : Frm G Gf ι) : LF σ (fm f e) := by
  intro x
  obtain ⟨W, hW, hf⟩ := hP.fin x
  exact ⟨W, hW, hf.subset fun t ⟨w, h1, h2⟩ => ⟨w, h1, fun h => h2 (by simp [fm, h])⟩⟩

theorem dExt_function_mul (hc : DerivationCalculus Gf S) (hP : Part S Γ' L.K σ f) (he : Form S Γ' L e) :
    dExt S (fm f e) = fm f (dExt S e) + wf S f e := by
  have := hc.leib Γ' L e he f hP.sm fun k hk x => by
    have h := hP.right k hk 1 L.K.one_mem x
    rwa [mul_one] at h
  refine this.trans (funext fun x => ?_)
  simp only [fm, wf, wd, grd, Pi.add_apply, Matrix.sum_mulVec, Matrix.smul_mulVec]

theorem wf_eq (hc : DerivationCalculus Gf S) (hP : Part S Γ' L.K σ f) (he : Form S Γ' L e) :
    wf S f e = dExt S (fm f e) + -fm f (dExt S e) := by
  rw [dExt_function_mul hc hP he]; abel

theorem form_add (hc : DerivationCalculus Gf S) (h : Form S Γ L e) (h' : Form S Γ L e') : Form S Γ L (e + e') := by
  simpa using (hc.add Γ L e e' 1 h h').1

theorem d_add (hc : DerivationCalculus Gf S) (h : Form S Γ L e) (h' : Form S Γ L e') : dExt S (e + e') = dExt S e + dExt S e' := by
  simpa using (hc.add Γ L e e' 1 h h').2

theorem form_neg (hc : DerivationCalculus Gf S) (h : Form S Γ L e) : Form S Γ L (-e) := by
  have h0 : Form S Γ L (0 : Frm G Gf ι) := by
    simpa using (hc.add Γ L e e (-1) h h).1
  simpa using (hc.add Γ L e 0 (-1) h h0).1

theorem d_neg (hc : DerivationCalculus Gf S) (h : Form S Γ L e) : dExt S (-e) = -dExt S e := by
  have h0 : Form S Γ L (0 : Frm G Gf ι) := by
    simpa using (hc.add Γ L e e (-1) h h).1
  have z : dExt S (0 : Frm G Gf ι) = 0 := by
    funext x; simp [dExt, dRight]
  simpa [z] using (hc.add Γ L e 0 (-1) h h0).2

theorem form_wf (hc : DerivationCalculus Gf S) (hP : Part S Γ' L.K σ f) (he : Form S Γ' L e) : Form S Γ' L (wf S f e) := by
  rw [wf_eq hc hP he]
  exact form_add hc (hc.d _ _ _ (form_function_mul hP he)).1 (form_neg hc (form_function_mul hP (hc.d _ _ _ he).1))

theorem lf_wf_of_part (hc : DerivationCalculus Gf S) (hP : Part S Γ' L.K σ f) (he : Form S Γ' L e) : LF σ (wf S f e) := by
  rw [wf_eq hc hP he]
  exact (lf_fm_of_part hP e).dExt.add (lf_fm_of_part hP _).neg

theorem tr_map (Φ : (Finset ι → ℂ) →ₗ[ℂ] (Finset ι → ℂ)) (hl : LF σ g) (x' x : G × Gf)
    (h : ∀ t, Φ (g (σ t * x')) = e (σ t * x)) : Φ (tr σ g x') = tr σ e x := by
  obtain ⟨F, W, hW, z, E⟩ := tr_loc hl x'
  have m := mem_of_mem_nhds hW
  have := E x'.1 m
  change tr σ g x' = _ at this
  change _ = ∑ᶠ t, e (σ t * x)
  rw [this, map_sum, finsum_eq_sum_of_support_subset (s := F)]
  · exact Finset.sum_congr rfl fun t _ => h t
  · intro t ht
    by_contra hF
    apply ht
    change e (σ t * x) = 0
    rw [← h t]
    have := z _ m t hF _ m
    change g (σ t * x') = 0 at this
    rw [this, map_zero]

theorem tr_form (hs : Sec S Γ Γ' n σ) (he : Form S Γ' L g) (hl : LF σ g) : Form S Γ L (tr σ g) := by
  refine ⟨⟨fun k hk x => ?_, fun γ hγ x => ?_, fun u x => ?_⟩, smooth_tr₂ he.2 hl⟩
  · refine tr_map (Matrix.mulVecLin (complexify₂ (Lam (S.adp k)))) hl _ x fun t => ?_
    have := he.1.eqK k hk (σ t * x)
    rw [Matrix.mulVecLin_apply, ← this]
    congr 2
    exact Prod.ext (by simp [mul_assoc]) (by simp)
  · obtain ⟨π, hπ⟩ := hs.perm γ hγ
    have h1 : ∀ t, g (σ t * (γ * x)) = g (σ (π t) * x) := fun t => by
      have := he.1.inv _ (hπ t) (σ (π t) * x)
      rw [← this]
      congr 1
      group
    exact (finsum_congr h1).trans (finsum_comp_equiv π (f := fun t => g (σ t * x)))
  · refine (tr_map ((L.χ u : ℂ) • LinearMap.id) hl x _ fun t => ?_).symm
    have := he.1.lev u (σ t * x)
    simp only [LinearMap.smul_apply, LinearMap.id_apply]
    rw [← this]
    congr 1
    exact Prod.ext (by simp) (by simp [mul_assoc])

theorem tr_one (hs : Sec S Γ Γ' n σ) (hP : Part S Γ' L.K σ f) (he : ∀ γ ∈ Γ, ∀ x, e (γ * x) = e x) : tr σ (fm f e) = e := by
  funext x
  obtain ⟨W, hW, hf⟩ := hP.fin x
  have m := mem_of_mem_nhds hW
  have z : ∀ t ∉ hf.toFinset, f (σ t * x) = 0 := fun t ht => by
    by_contra h
    exact ht (hf.mem_toFinset.2 ⟨x.1, m, h⟩)
  have h1 := hP.sum x
  rw [finsum_eq_sum_of_support_subset (s := hf.toFinset) _ (fun t ht => by
    by_contra h
    exact ht (z t h))] at h1
  change ∑ᶠ t, fm f e (σ t * x) = _
  rw [finsum_eq_sum_of_support_subset (s := hf.toFinset) _ (fun t ht => by
    by_contra h
    apply ht
    simp [fm, z t h])]
  simp only [fm, he _ (hs.mem _) x]
  rw [← Finset.sum_smul, ← Complex.ofReal_sum, h1]
  simp

theorem tr_inv (hs : Sec S Γ Γ' n σ) (hg : IsLeftExpInvariant S n g) : IsLeftExpInvariant S n (tr σ g) := by
  intro Z hZ s x
  refine finsum_congr fun t => ?_
  obtain ⟨Z', hZ', h1, h2⟩ := hs.ad t Z hZ
  have e : σ t * (S.ex Z s * x.1, x.2) = (S.ex Z' s * (σ t * x).1, (σ t * x).2) :=
    Prod.ext (by simp [← mul_assoc, h2]) rfl
  rw [e]
  exact hg Z' hZ' s _

theorem leftFlowVectorField_eq_of_intertwine {s : G} {Z Z' : S.g} (h : S.r s * Z.1 = Z'.1 * S.r s) (x : G) : leftFlowVectorField S Z x = leftFlowVectorField S Z' (s * x) := by
  unfold leftFlowVectorField
  congr 1
  have : S.r s⁻¹ * Z'.1 * S.r s = Z.1 := by
    rw [mul_assoc, ← h, ← mul_assoc, S.toLG.rr, one_mul]
  rw [← this]
  simp only [_root_.mul_inv_rev, map_mul, mul_assoc]

theorem lift_list (hs : Sec S Γ Γ' n σ) (t : T) (y : G) (l : List S.g) (h : ∀ Z ∈ l, Z.1 ∈ n) :
    ∃ l' : List S.g, (∀ Z ∈ l', Z.1 ∈ n) ∧ l'.length = l.length ∧
      l.map (fun Z => leftFlowVectorField S Z y) = l'.map fun Z => leftFlowVectorField S Z ((σ t).1 * y) := by
  induction l with
  | nil => exact ⟨[], by simp, rfl, rfl⟩
  | cons a l ih =>
    obtain ⟨l', h1, h2, h3⟩ := ih fun Z hZ => h Z (List.mem_cons_of_mem _ hZ)
    obtain ⟨a', ha', e, -⟩ := hs.ad t a (h a List.mem_cons_self)
    refine ⟨a' :: l', ?_, by simp [h2], ?_⟩
    · intro Z hZ
      rcases List.mem_cons.1 hZ with rfl | hZ
      · exact ha'
      · exact h1 Z hZ
    · simp only [List.map_cons, h3, leftFlowVectorField_eq_of_intertwine e y]

theorem map_contr (l : List S.g) (y : G) : (l.map fun Z => contr (leftFlowVectorField S Z y)) = (l.map fun Z => leftFlowVectorField S Z y).map contr := by
  simp

theorem filtration_trace_mem (hs : Sec S Γ Γ' n σ) {q : ℕ} (hg : IsKilledByContractions S n q g) (hl : LF σ g) : IsKilledByContractions S n q (tr σ g) := by
  intro l hn hq x
  have := tr_map (e := 0) (Matrix.mulVecLin (l.map fun Z => contr (leftFlowVectorField S Z x.1)).prod) hl x x fun t => ?_
  · rw [Matrix.mulVecLin_apply] at this
    rw [this]
    simp [tr]
  · obtain ⟨l', h1, h2, h3⟩ := lift_list hs t x.1 l hn
    rw [Matrix.mulVecLin_apply, map_contr, h3, ← map_contr]
    exact hg l' h1 (h2.trans hq) (σ t * x)

theorem invariant_function_mul (hf : IsLeftExpInvariant S n f) (he : IsLeftExpInvariant S n e) : IsLeftExpInvariant S n (fm f e) := fun Z hZ s x => by
  simp only [fm, hf Z hZ s x, he Z hZ s x]

theorem grd_inv (hf : IsLeftExpInvariant S n f) (Z : S.g) (hZ : Z.1 ∈ n) (s : ℝ) (x : G × Gf) :
    grd S f (S.ex Z s * x.1, x.2) = grd S f x := by
  funext i
  simp only [grd, mul_assoc]
  congr 1
  funext t
  exact hf Z hZ s (x.1 * S.ex (S.Y i) t, x.2)

theorem wf_inv (hf : IsLeftExpInvariant S n f) (he : IsLeftExpInvariant S n e) : IsLeftExpInvariant S n (wf S f e) := fun Z hZ s x => by
  simp only [wf, grd_inv hf Z hZ s x, he Z hZ s x]

theorem dot_grd (hP : Part S Γ' L.K σ f) (hf : IsLeftExpInvariant S n f) (Z : S.g) (hZ : Z.1 ∈ n) (x : G × Gf) :
    leftFlowVectorField S Z x.1 ⬝ᵥ grd S f x = 0 := by
  obtain ⟨Tm, -, h1, h2⟩ := (hP.sm x.2).exT x.1
  set W := S.r x.1⁻¹ * Z.1 * S.r x.1 with hW
  have hWg : W ∈ S.g := S.ad _ _ Z.2
  obtain ⟨a, ha⟩ := FlowProjection.inCompactLieAlgebra_sub_vecY_proj S hWg
  have e0 : UnitaryBaseChange.dL S.toLG Z (fun w => f (w, x.2)) x.1 = 0 := by
    have : (fun t => f (S.ex Z t * x.1, x.2)) = fun _ => f x := by
      funext t; exact hf Z hZ t x
    simp [UnitaryBaseChange.dL, this]
  have eX : ∀ b, Tm (S.r x.1 * (S.X b).1) = 0 := fun b => by
    rw [← h2]
    have : (fun t => f (x.1 * S.ex (S.X b) t, x.2)) = fun _ => f x := by
      funext t
      have h := hP.right _ (S.exK b t) 1 L.K.one_mem x
      rwa [mul_one] at h
    simp [UnitaryBaseChange.rightLieDerivative₂, this]
  have eY : ∀ i, Tm (S.r x.1 * (S.Y i).1) = grd S f x i := fun i => (h2 (S.Y i)).symm
  have eZ : Z.1 * S.r x.1 = S.r x.1 * W := by
    rw [hW, ← mul_assoc, ← mul_assoc, S.toLG.rr', one_mul]
  have eW : W = noncompactCombination S (FlowProjection.proj S W) + ∑ b, a b • (S.X b).1 := by
    rw [← ha]; abel
  rw [h1, eZ, eW, mul_add] at e0
  simp only [noncompactCombination, Finset.mul_sum, mul_smul_comm, map_add, map_sum, map_smul, eX, eY, smul_zero,
    Finset.sum_const_zero, add_zero] at e0
  simpa [dotProduct, leftFlowVectorField, hW] using e0

theorem filtration_weighted_form_mem (hP : Part S Γ' L.K σ f) (hf : IsLeftExpInvariant S n f) {q : ℕ} (he : IsKilledByContractions S n q e) : IsKilledByContractions S n q (wf S f e) := by
  intro l hn hq x
  have h := prod_wd (l.map fun Z => leftFlowVectorField S Z x.1) (grd S f x) (by
    intro v hv
    obtain ⟨Z, hZ, rfl⟩ := List.mem_map.1 hv
    exact dot_grd hP hf Z (hn Z hZ) x)
  have e1 := he l hn hq x
  rw [map_contr] at e1 ⊢
  simp only [wf]
  rw [Matrix.mulVec_mulVec, h, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, e1, Matrix.mulVec_zero, smul_zero]

end DifferentialFormCalculus
end LocallySymmetricDeRham
end
end
section
open scoped Matrix Topology Classical
open MeasureTheory Filter Matrix
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocallySymmetricDeRham
namespace InvariantFormHomotopy
open LocallyFiniteTranslateSum DifferentialFormCalculus GLTwoDatum
variable {G A ι κ Gf : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  [Group Gf] [TopologicalSpace Gf] [MeasurableSpace Gf] [LG Gf] {S : Sym G A ι κ}
  {Γ Γ' : Subgroup (G × Gf)} {L : ArithmeticGroupCohomology.Level ℂ Gf} {n : Submodule ℝ A} {T : Type} {σ : T → G × Gf}
  {f : G × Gf → ℝ} {c e : Frm G Gf ι} {P h : Frm G Gf ι → Frm G Gf ι} {b : G × Gf → ℝ}

theorem form_res (hs : Sec S Γ Γ' n σ) (he : Form S Γ L e) : Form S Γ' L e :=
  ⟨⟨he.1.eqK, fun γ hγ => he.1.inv γ (hs.le hγ), he.1.lev⟩, he.2⟩

def Hh (σ : T → G × Gf) (f : G × Gf → ℝ) (h : Frm G Gf ι → Frm G Gf ι) (c : Frm G Gf ι) : Frm G Gf ι :=
  tr σ (fm f (h c))

theorem form_H (hs : Sec S Γ Γ' n σ) (hP : Part S Γ' L.K σ f) (hH : AveragingHomotopy S Γ' L n P h) (he : Form S Γ L e) :
    Form S Γ L (Hh σ f h e) :=
  tr_form hs (form_function_mul hP (hH.form e (form_res hs he)).2) (lf_fm_of_part hP _)

theorem q_eq (hc : DerivationCalculus Gf S) (hs : Sec S Γ Γ' n σ) (hP : Part S Γ' L.K σ f) (hH : AveragingHomotopy S Γ' L n P h) (he : Form S Γ L c) :
    c + dExt S (Hh σ f h c) + Hh σ f h (dExt S c) = tr σ (fm f (P c)) + tr σ (wf S f (h c)) := by
  have c' := form_res hs he
  have fh := (hH.form c c').2
  have e1 : dExt S (Hh σ f h c) = tr σ (fm f (dExt S (h c))) + tr σ (wf S f (h c)) := by
    unfold Hh
    rw [dExt_tr (form_function_mul hP fh).2 (lf_fm_of_part hP _), dExt_function_mul hc hP fh, tr_add (lf_fm_of_part hP _) (lf_wf_of_part hc hP fh)]
  have e2 : fm f (dExt S (h c)) + fm f (h (dExt S c)) + fm f c = fm f (P c) := by
    have := hH.eq c c'
    have e : P c = dExt S (h c) + h (dExt S c) + c := by rw [this]; abel
    rw [e]; funext x; simp [fm, smul_add]
  have e3 := congrArg (tr σ) e2
  rw [tr_add ((lf_fm_of_part hP _).add (lf_fm_of_part hP _)) (lf_fm_of_part hP _), tr_add (lf_fm_of_part hP _) (lf_fm_of_part hP _), tr_one hs hP he.1.inv] at e3
  rw [e1, ← e3]; unfold Hh; abel

def IsInvariantAddContractionKilled (S : Sym G A ι κ) (Γ : Subgroup (G × Gf)) (L : ArithmeticGroupCohomology.Level ℂ Gf) (n : Submodule ℝ A) (q : ℕ) (c : Frm G Gf ι) : Prop :=
  ∃ i v, Form S Γ L i ∧ Form S Γ L v ∧ IsLeftExpInvariant S n i ∧ IsKilledByContractions S n q v ∧ c = i + v

theorem step (hc : DerivationCalculus Gf S) (hs : Sec S Γ Γ' n σ) (hP : Part S Γ' L.K σ f) (hf : IsLeftExpInvariant S n f) (hH : AveragingHomotopy S Γ' L n P h)
    (hPi : ∀ c, Form S Γ' L c → IsLeftExpInvariant S n (P c)) (he : Form S Γ L c) {q : ℕ} (hd : IsInvariantAddContractionKilled S Γ L n (q + 1) c) :
    IsInvariantAddContractionKilled S Γ L n q (c + dExt S (Hh σ f h c) + Hh σ f h (dExt S c)) := by
  rw [q_eq hc hs hP hH he]
  obtain ⟨i, v, fi, fv, ii, vv, rfl⟩ := hd
  have fi' := form_res hs fi
  have fv' := form_res hs fv
  have fhi := (hH.form i fi').2
  have fhv := (hH.form v fv').2
  have fc' := form_res hs he
  have e : wf S f (h (i + v)) = wf S f (h i) + wf S f (h v) := by
    rw [(hH.add i v fi' fv').2]
    funext x; simp [wf, Matrix.mulVec_add]
  rw [e, tr_add (lf_wf_of_part hc hP fhi) (lf_wf_of_part hc hP fhv)]
  refine ⟨tr σ (fm f (P (i + v))) + tr σ (wf S f (h i)), tr σ (wf S f (h v)), ?_, ?_, ?_, ?_, (add_assoc _ _ _).symm⟩
  · exact form_add hc (tr_form hs (form_function_mul hP (hH.form _ fc').1) (lf_fm_of_part hP _)) (tr_form hs (form_wf hc hP fhi) (lf_wf_of_part hc hP fhi))
  · exact tr_form hs (form_wf hc hP fhv) (lf_wf_of_part hc hP fhv)
  · intro Z hZ s x
    simp only [Pi.add_apply]
    rw [tr_inv hs (invariant_function_mul hf (hPi _ fc')) Z hZ s x, tr_inv hs (wf_inv hf (hH.inv i fi' ii).2) Z hZ s x]
  · exact filtration_trace_mem hs (filtration_weighted_form_mem hP hf ((hH.low v q fv').2 vv)) (lf_wf_of_part hc hP fhv)

theorem d_loc (hLip : Lip b) {T₀ : ℝ} (h0 : ∀ x, T₀ < b x → e x = 0) : ∃ T₁, ∀ x, T₁ < b x → dExt S e x = 0 := by
  have hQ : IsCompact (⋃ i, (fun t : ℝ => (S.ex (S.Y i) t, (1 : Gf))) '' Set.Icc (-1) 1) :=
    isCompact_iUnion fun i => isCompact_Icc.image ((S.ex_cont _).prodMk continuous_const)
  obtain ⟨C, hC⟩ := hLip _ hQ
  refine ⟨T₀ + C, fun x hx => ?_⟩
  unfold dExt
  refine Finset.sum_eq_zero fun i _ => ?_
  have : dRight S (S.Y i) e x = 0 := by
    unfold dRight
    have ev : (fun t => e (x.1 * S.ex (S.Y i) t, x.2)) =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with t ht
      have h := hC x (S.ex (S.Y i) t, 1) (Set.mem_iUnion.2 ⟨i, t, ht, rfl⟩)
      have e' : x * (S.ex (S.Y i) t, (1 : Gf)) = (x.1 * S.ex (S.Y i) t, x.2) := Prod.ext rfl (by simp)
      rw [e'] at h
      exact h0 _ (by have := abs_le.1 h; linarith [this.1])
    rw [ev.deriv_eq]; simp
  rw [this, Matrix.mulVec_zero]

theorem loc_H (hs : Sec S Γ Γ' n σ) (hH : AveragingHomotopy S Γ' L n P h) (hbi : IsLeftExpInvariant S n b) (hbΓ : ∀ γ ∈ Γ, ∀ x, b (γ * x) = b x)
    (he : Form S Γ L e) {T₀ : ℝ} (h0 : ∀ x, T₀ < b x → e x = 0) : ∀ x, T₀ < b x → Hh σ f h e x = 0 := by
  intro x hx
  have hO : IsLeftExpInvariant S n (· ∈ {x | T₀ < b x}) := fun Z hZ s x => by
    simp only [Set.mem_ofPred_eq, hbi Z hZ s x]
  have hl := hH.loc e (form_res hs he) {x | T₀ < b x} hO h0
  have z : ∀ t, fm f (h e) (σ t * x) = 0 := fun t => by
    have : T₀ < b (σ t * x) := by rw [hbΓ _ (hs.mem t) x]; exact hx
    simp [fm, (hl _ this).2]
  exact (finsum_congr z).trans finsum_zero

theorem form_zero (hc : DerivationCalculus Gf S) (he : Form S Γ L e) : Form S Γ L (0 : Frm G Gf ι) := by
  simpa using (hc.add Γ L e e (-1) he he).1

theorem main_ind (hc : DerivationCalculus Gf S) (hs : Sec S Γ Γ' n σ) (hP : Part S Γ' L.K σ f) (hf : IsLeftExpInvariant S n f) (hH : AveragingHomotopy S Γ' L n P h)
    (hPi : ∀ c, Form S Γ' L c → IsLeftExpInvariant S n (P c)) (hLip : Lip b) (hbi : IsLeftExpInvariant S n b) (hbΓ : ∀ γ ∈ Γ, ∀ x, b (γ * x) = b x) (q : ℕ) :
    ∀ c, Form S Γ L c → ClN S b c → IsInvariantAddContractionKilled S Γ L n q c →
      ∃ c', Form S Γ L c' ∧ ClN S b c' ∧ IsLeftExpInvariant S n c' ∧ IsExactNearCusp S Γ L b (c - c') := by
  induction q with
  | zero =>
    rintro c fc cl ⟨i, v, fi, fv, ii, vv, rfl⟩
    have hv : v = 0 := funext fun x => by simpa using vv [] (by simp) rfl x
    subst hv
    refine ⟨i + 0, fc, cl, by simpa using ii, 0, form_zero hc fc, 0, fun x _ => ?_⟩
    simp [dExt, dRight]
  | succ q ih =>
    intro c fc cl hd
    have fH := form_H hs hP hH fc
    have fdc := (hc.d _ _ _ fc).1
    have fHd := form_H hs hP hH fdc
    have fdH := (hc.d _ _ _ fH).1
    have fcd := form_add hc fc fdH
    have fQ := form_add hc fcd fHd
    obtain ⟨T₀, h0⟩ := cl
    have hHd := loc_H (f := f) hs hH hbi hbΓ fdc h0
    obtain ⟨T₁, h1⟩ := d_loc (S := S) hLip hHd
    have clQ : ClN S b (c + dExt S (Hh σ f h c) + Hh σ f h (dExt S c)) := by
      refine ⟨max T₀ T₁, fun x hx => ?_⟩
      rw [d_add hc fcd fHd, d_add hc fc fdH, (hc.d _ _ _ fH).2]
      simp only [Pi.add_apply, h0 x (lt_of_le_of_lt (le_max_left _ _) hx), h1 x (lt_of_le_of_lt (le_max_right _ _) hx)]
      simp
    obtain ⟨c', f', cl', i', γ, fγ, T₂, h2⟩ := ih _ fQ clQ (step hc hs hP hf hH hPi fc hd)
    refine ⟨c', f', cl', i', -Hh σ f h c + γ, form_add hc (form_neg hc fH) fγ, max T₀ T₂, fun x hx => ?_⟩
    have a := hHd x (lt_of_le_of_lt (le_max_left _ _) hx)
    have b' := h2 x (lt_of_le_of_lt (le_max_right _ _) hx)
    rw [d_add hc (form_neg hc fH) fγ, d_neg hc fH, Pi.add_apply, ← b']
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, a]
    abel

end InvariantFormHomotopy
namespace GLTwoDatum
open LocallyFiniteTranslateSum DifferentialFormCalculus InvariantFormHomotopy

theorem redQ_holds : CuspClosedFormCohomologousInvariant := by
  intro hC G A ι κ Gf _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S hLG Γ Γ' L n T σ f b P h hs hP hf hH hPi hLip hbi hbΓ c fc cl
  have hCS := hC G A ι κ Gf S hLG
  have cal : DerivationCalculus Gf S := {
    add := fun Γ L c c' s h h' => let a := (hCS Γ L).1 c c' s h h'; ⟨a.1, a.2.1⟩
    d := fun Γ L c h => let a := (hCS Γ L).2.1 c h; ⟨a.1, a.2.2.1⟩
    leib := fun Γ L c h => ((hCS Γ L).2.1 c h).2.2.2.2.2.2.2.2.2 }
  refine main_ind cal hs hP hf hH hPi hLip hbi hbΓ (Fintype.card ι + 1) c fc cl
    ⟨0, c, form_zero cal fc, fc, fun _ _ _ _ => rfl, fun l _ hl x => ?_, (zero_add c).symm⟩
  rw [map_contr]
  exact list_zero _ (by simpa using hl) _

end GLTwoDatum
end LocallySymmetricDeRham
end
end
