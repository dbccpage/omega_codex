import Gln.Functoriality.SmallRank.Analysis.SpectralTheory.CommutingNormalOperators
import Gln.Functoriality.SmallRank.TraceFormula.TwistedAssembly.EulerPoincareTestFunctions
import Gln.Functoriality.SmallRank.RealGroups.ChainMapKernels.Defs
import Gln.Functoriality.SmallRank.RealGroups.GelfandInvariants.CentralResolvent
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField
open MeasureTheory Filter LocalHarmonicAnalysis
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace S
section gen
variable {H : Type} [Group H] [TopologicalSpace H]
def coordinatewiseUnitaryRep (π : UnitaryContinuousRep H) (ι : Type) [Fintype ι] : UnitaryContinuousRep H where
  E := PiLp 2 (fun _ : ι => π.E)
  ρ := { toFun := fun g => LinearIsometryEquiv.piLpCongrRight 2 fun _ => π.ρ g
         map_one' := by ext x i; simp
         map_mul' := fun g h => by ext x i; simp }
  cont := fun x => by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    exact π.cont (x i)
def restrictUnitaryRep {G : Type} [Group G] [TopologicalSpace G] (π : UnitaryContinuousRep H) (j : G →* H) (hj : Continuous j) : UnitaryContinuousRep G where
  E := π.E
  ρ := π.ρ.comp j
  cont := fun x => (π.cont x).comp hj
def cwL {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (ι : Type) [Fintype ι] (A : E →L[ℂ] E) :
    PiLp 2 (fun _ : ι => E) →L[ℂ] PiLp 2 (fun _ : ι => E) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => E)).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.pi fun i => A.comp (ContinuousLinearMap.proj i)).comp
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => E)).toContinuousLinearMap)
end gen
end S
section glob
open UnitaryBaseChange UnitaryTraceFormula LocalHarmonicAnalysis SymplecticTransfer EisensteinContinuation.N S
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
abbrev L2A (d : LatticeDatumChoices E n) : UnitaryContinuousRep d.g.H := SimpleTraceFormula.LC (∅ : Set (Subgroup d.g.H)) d.g.hD
def cuspidalL2Submodule (d : LatticeDatumChoices E n) : Submodule ℂ (L2A d).E := (Submodule.span ℂ {v | ∃ (φ : d.g.H → ℂ)
  (h : φ ∈ C2S d.g.Γ d.g.μ d.g.D ∅), Cuspidal d.g.Γ d.g.𝒩 φ ∧
    v = jH (cuspidalL2Space_closed_invariant (𝒩 := (∅ : Set (Subgroup d.g.H))) d.g.hD) ⟨φ, h⟩}).topologicalClosure
abbrev IxC (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (δ : (A0 E n).I → Type) : Type :=
  ∀ i : (A0 E n).I, CochainIndex (n + 1) (δ i)
abbrev GlobalCochainSpace (d : LatticeDatumChoices E n) (δ : (A0 E n).I → Type) [∀ i, Fintype (δ i)] : Type :=
  PiLp 2 (fun _ : IxC E n δ => (L2A d).E)
def jP (d : LatticeDatumChoices E n) (i : (A0 E n).I) : GC (n + 1) →* d.g.H :=
  d.g.j1.comp (MonoidHom.mulSingle (fun _ => GL (Fin (n + 1)) ℂ) i)
def placeKernelOperator (d : LatticeDatumChoices E n) {δ : (A0 E n).I → Type} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)]
    (μ : Measure (GC (n + 1))) (i : (A0 E n).I) (B : GC (n + 1) → CochainMatrix (n + 1) (δ i)) (c : GlobalCochainSpace d δ) : GlobalCochainSpace d δ :=
  (WithLp.equiv 2 _).symm fun p => ∫ x, ∑ q : CochainIndex (n + 1) (δ i), B x (p i) q •
    (L2A d).ρ (jP d i x) (c (Function.update p i q)) ∂μ
def L2f (d : LatticeDatumChoices E n) : UnitaryContinuousRep (FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1))) := restrictUnitaryRep (L2A d) (UnitaryBaseChange.Glob.j2 d.g)
  ((UnitaryBaseChange.Glob.e d.g).symm.continuous.comp (continuous_const.prodMk continuous_id))
def opFin (d : LatticeDatumChoices E n) (δ : (A0 E n).I → Type) [∀ i, Fintype (δ i)] (φ : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ) :
    GlobalCochainSpace d δ →L[ℂ] GlobalCochainSpace d δ := cwL (IxC E n δ) (SimpleTraceFormula.Op (L2f d) d.μf φ)
def cuspidalCochains (d : LatticeDatumChoices E n) (δ : (A0 E n).I → Type) [∀ i, Fintype (δ i)] : Submodule ℂ (GlobalCochainSpace d δ) where
  carrier := {c | ∀ p, c p ∈ cuspidalL2Submodule d}
  add_mem' {a b} ha hb p := by simpa using (cuspidalL2Submodule d).add_mem (ha p) (hb p)
  zero_mem' p := by simp
  smul_mem' z a ha p := by simpa using (cuspidalL2Submodule d).smul_mem z (ha p)
end glob
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace
open MeasureTheory Filter LocalHarmonicAnalysis
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace S.PI
section cu
variable {X α β E : Type} [Fintype X] [Fintype α] [Fintype β] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
def cu (s : X ≃ α × β) : PiLp 2 (fun _ : X => E) ≃ₗᵢ[ℂ] PiLp 2 (fun _ : α => PiLp 2 (fun _ : β => E)) :=
  LinearIsometryEquiv.mk
    { toFun := fun c => WithLp.toLp 2 fun a => WithLp.toLp 2 fun b => c (s.symm (a, b))
      invFun := fun u => WithLp.toLp 2 fun x => u (s x).1 (s x).2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun c => by ext x; simp
      right_inv := fun u => by ext a b; simp } fun c => by
    have h : ∀ y : PiLp 2 (fun _ : X => E), ‖y‖ ^ 2 = ∑ x, ‖y x‖ ^ 2 := fun y => PiLp.norm_sq_eq_of_L2 _ y
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    show ‖(WithLp.toLp 2 fun a => WithLp.toLp 2 fun b => c (s.symm (a, b)) :
      PiLp 2 (fun _ : α => PiLp 2 (fun _ : β => E)))‖ ^ 2 = _
    rw [PiLp.norm_sq_eq_of_L2, h, ← Equiv.sum_comp s.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact PiLp.norm_sq_eq_of_L2 _ _
theorem piLp_curry_apply (s : X ≃ α × β) (c : PiLp 2 (fun _ : X => E)) (a b) : cu s c a b = c (s.symm (a, b)) := rfl
end cu
section op
variable {G H : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [SecondCountableTopology G]
  [BorelSpace G] [Group H] [TopologicalSpace H] (σ : UnitaryContinuousRep H) (j : G →* H) (hj : Continuous j) (μ : Measure G)
theorem op_eq (τ : UnitaryContinuousRep G) {a : G → ℂ} (ha : Integrable a μ) (v : τ.E) :
    SimpleTraceFormula.Op τ μ a v = ∫ x, a x • τ.ρ x v ∂μ := by
  unfold SimpleTraceFormula.Op; rw [dif_pos ha]; rfl
theorem op_comm (a : G → ℂ) (h : H) (hc : ∀ x, j x * h = h * j x) (v : σ.E) :
    SimpleTraceFormula.Op (restrictUnitaryRep σ j hj) μ a (σ.ρ h v) = σ.ρ h (SimpleTraceFormula.Op (restrictUnitaryRep σ j hj) μ a v) := by
  by_cases ha : Integrable a μ
  · have e1 := op_eq μ (restrictUnitaryRep σ j hj) ha (σ.ρ h v)
    have e2 := op_eq μ (restrictUnitaryRep σ j hj) ha v
    have := (σ.ρ h).toLinearIsometry.integral_comp_comm (μ := μ) (fun x => a x • σ.ρ (j x) v)
    refine e1.trans (Eq.trans (integral_congr_ae (.of_forall fun x => ?_)) (this.trans (congrArg (σ.ρ h) e2.symm)))
    show a x • σ.ρ (j x) (σ.ρ h v) = σ.ρ h (a x • σ.ρ (j x) v)
    rw [map_smul, ← UnitaryContinuousRep.mul, ← UnitaryContinuousRep.mul, hc]
  · have hz : ∀ u, SimpleTraceFormula.Op (restrictUnitaryRep σ j hj) μ a u = 0 := fun u => by
      unfold SimpleTraceFormula.Op; rw [dif_neg ha]; rfl
    exact (hz _).trans ((map_zero (σ.ρ h)).symm.trans (congrArg (σ.ρ h) (hz v).symm))
end op
end S.PI
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace
open MeasureTheory Filter LocalHarmonicAnalysis
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace S.PI
variable {G H I : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [SecondCountableTopology G]
  [BorelSpace G] [Group H] [TopologicalSpace H] [DecidableEq I] {D : I → Type} [∀ i, Fintype (D i)]
  (σ : UnitaryContinuousRep H) (jj : I → G →* H) (μ : Measure G) (i : I) [Fintype (∀ j, D j)] [Fintype (∀ j : {j // j ≠ i}, D j)]
abbrev OtherPlaceIndices (D : I → Type) (i : I) : Type := ∀ j : {j // j ≠ i}, D j
abbrev sp (D : I → Type) (i : I) : (∀ j, D j) ≃ D i × OtherPlaceIndices D i := Equiv.piSplitAt i D

theorem splitAtPlace_symm_apply_self (a : D i) (b : OtherPlaceIndices D i) : (sp D i).symm (a, b) i = a := by simp [Equiv.piSplitAt]
theorem sp_symm_apply_of_ne (a : D i) (b : OtherPlaceIndices D i) {j : I} (h : j ≠ i) : (sp D i).symm (a, b) j = b ⟨j, h⟩ := by
  simp [Equiv.piSplitAt, h]
theorem update_sp_symm_self (a q : D i) (b : OtherPlaceIndices D i) : Function.update ((sp D i).symm (a, b)) i q = (sp D i).symm (q, b) := by
  funext j
  by_cases h : j = i
  · subst h; rw [Function.update_self, splitAtPlace_symm_apply_self]
  · rw [Function.update_of_ne h, sp_symm_apply_of_ne _ _ _ h, sp_symm_apply_of_ne _ _ _ h]
theorem update_sp_symm_of_ne (a : D i) (b : OtherPlaceIndices D i) {j : I} (h : j ≠ i) (q : D j) :
    Function.update ((sp D i).symm (a, b)) j q = (sp D i).symm (a, Function.update b ⟨j, h⟩ q) := by
  funext l
  by_cases hl : l = i
  · subst hl; rw [Function.update_of_ne h.symm, splitAtPlace_symm_apply_self, splitAtPlace_symm_apply_self]
  · rw [sp_symm_apply_of_ne _ _ _ hl]
    by_cases hj : l = j
    · subst hj; rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hj, sp_symm_apply_of_ne _ _ _ hl, Function.update_of_ne (by simpa [Subtype.ext_iff] using hj)]
theorem sp_symm_apply_snd (p : ∀ j, D j) : (sp D i).symm (p i, (sp D i p).2) = p := (sp D i).symm_apply_apply p
theorem sp_symm_eq_update (p : ∀ j, D j) (q : D i) : (sp D i).symm (q, (sp D i p).2) = Function.update p i q := by
  rw [← update_sp_symm_self, sp_symm_apply_snd]

def opG (B : G → Matrix (D i) (D i) ℂ) (c : PiLp 2 (fun _ : (∀ j, D j) => σ.E)) :
    PiLp 2 (fun _ : (∀ j, D j) => σ.E) :=
  (WithLp.equiv 2 _).symm fun p => ∫ x, ∑ q : D i, B x (p i) q • σ.ρ (jj i x) (c (Function.update p i q)) ∂μ
def opFg (τ : UnitaryContinuousRep G) {X : Type} [Fintype X] (k : G → Matrix X X ℂ) (c : PiLp 2 (fun _ : X => τ.E)) :
    PiLp 2 (fun _ : X => τ.E) :=
  (WithLp.equiv 2 _).symm fun p => ∫ x, ∑ q, k x p q • τ.ρ x (c q) ∂μ
variable (hc : Continuous (jj i))
abbrev tau : UnitaryContinuousRep G := restrictUnitaryRep (coordinatewiseUnitaryRep σ (OtherPlaceIndices D i)) (jj i) hc
def coL (b : OtherPlaceIndices D i) : (tau (D := D) σ jj i hc).E →L[ℂ] σ.E :=
  (ContinuousLinearMap.proj b).comp (PiLp.continuousLinearEquiv 2 ℂ (fun _ : OtherPlaceIndices D i => σ.E)).toContinuousLinearMap
def eI : PiLp 2 (fun _ : (∀ j, D j) => σ.E) ≃ₗᵢ[ℂ] PiLp 2 (fun _ : D i => (tau (D := D) σ jj i hc).E) :=
  cu (sp D i)
variable {σ jj μ i hc}
theorem tau_ext {u v : (tau (D := D) σ jj i hc).E} (h : ∀ b, coL σ jj i hc b u = coL σ jj i hc b v) : u = v :=
  PiLp.ext h
theorem co_rho (b) (g) (u : (tau (D := D) σ jj i hc).E) :
    coL σ jj i hc b ((tau (D := D) σ jj i hc).ρ g u) = σ.ρ (jj i g) (coL σ jj i hc b u) := rfl
theorem coordinate_placeEquiv_apply (b) (c : PiLp 2 (fun _ : (∀ j, D j) => σ.E)) (a) :
    coL σ jj i hc b (eI σ jj i hc c a) = c ((sp D i).symm (a, b)) := rfl

theorem cl1 (B : G → Matrix (D i) (D i) ℂ) (hB : ∀ P Q, Integrable (fun x => B x P Q) μ) (c) :
    eI σ jj i hc (opG σ jj μ i B c) = opFg μ (tau (D := D) σ jj i hc) B (eI σ jj i hc c) := by
  ext1 a
  refine tau_ext (hc := hc) fun b => ?_
  have hint : Integrable (fun x => ∑ q, B x a q • (tau (D := D) σ jj i hc).ρ x (eI σ jj i hc c q)) μ :=
    integrable_finsetSum _ fun q _ => UnitaryContinuousRep.op_int _ (hB a q) _
  rw [coordinate_placeEquiv_apply]
  show _ = coL σ jj i hc b (∫ x, ∑ q, B x a q • (tau (D := D) σ jj i hc).ρ x (eI σ jj i hc c q) ∂μ)
  rw [← ContinuousLinearMap.integral_comp_comm _ hint]
  show ∫ x, ∑ q : D i, B x ((sp D i).symm (a, b) i) q • σ.ρ (jj i x) (c (Function.update ((sp D i).symm (a, b)) i q)) ∂μ = _
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [map_sum, map_smul, co_rho, coordinate_placeEquiv_apply, splitAtPlace_symm_apply_self, update_sp_symm_self]

theorem cl2 (k : G → Matrix (D i) (D i) ℂ) (K : Set G) (c : PiLp 2 (fun _ : (∀ j, D j) => σ.E)) :
    (∀ g ∈ K, ∀ p, ∑ q : D i, k g (p i) q • σ.ρ (jj i g) (c (Function.update p i q)) = c p) ↔
    ∀ g ∈ K, ∀ a, ∑ q, k g a q • (tau (D := D) σ jj i hc).ρ g (eI σ jj i hc c q) = eI σ jj i hc c a := by
  constructor
  · intro h g hg a
    refine tau_ext (hc := hc) fun b => ?_
    have := h g hg ((sp D i).symm (a, b))
    simp only [splitAtPlace_symm_apply_self, update_sp_symm_self] at this
    simp only [map_sum, map_smul, co_rho, coordinate_placeEquiv_apply]
    exact this
  · intro h g hg p
    have := congrArg (coL σ jj i hc (sp D i p).2) (h g hg (p i))
    simp only [map_sum, map_smul, co_rho, coordinate_placeEquiv_apply, sp_symm_eq_update, Function.update_eq_self] at this
    exact this
end S.PI
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace
open MeasureTheory Filter LocalHarmonicAnalysis
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace S.PI
variable {G H I : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [SecondCountableTopology G]
  [BorelSpace G] [Group H] [TopologicalSpace H] [DecidableEq I] {D : I → Type} [∀ i, Fintype (D i)]
  (σ : UnitaryContinuousRep H) (jj : I → G →* H) (μ : Measure G) (i : I) [Fintype (∀ j, D j)] [Fintype (∀ j : {j // j ≠ i}, D j)]
  (hc : Continuous (jj i)) {j : I} (hj : j ≠ i) (hcj : Continuous (jj j)) (B : G → Matrix (D j) (D j) ℂ)
def KernelEntryOperator (P Q : D j) : σ.E →L[ℂ] σ.E := SimpleTraceFormula.Op (restrictUnitaryRep σ (jj j) hcj) μ (fun x => B x P Q)
def KernelOnMultiplicity : (tau (D := D) σ jj i hc).E →L[ℂ] (tau (D := D) σ jj i hc).E :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : OtherPlaceIndices D i => σ.E)).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.pi fun b : OtherPlaceIndices D i => ∑ q : D j, (KernelEntryOperator σ jj μ hcj B (b ⟨j, hj⟩) q).comp
      (ContinuousLinearMap.proj (Function.update b ⟨j, hj⟩ q))).comp
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ : OtherPlaceIndices D i => σ.E)).toContinuousLinearMap)
variable {σ jj μ i hc hj hcj B}
theorem kernelOnMultiplicity_co (b) (u : (tau (D := D) σ jj i hc).E) :
    coL σ jj i hc b (KernelOnMultiplicity σ jj μ i hc hj hcj B u) =
      ∑ q : D j, KernelEntryOperator σ jj μ hcj B (b ⟨j, hj⟩) q (coL σ jj i hc (Function.update b ⟨j, hj⟩ q) u) := by
  show (∑ q : D j, (KernelEntryOperator σ jj μ hcj B (b ⟨j, hj⟩) q).comp
      (ContinuousLinearMap.proj (Function.update b ⟨j, hj⟩ q)))
      ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : OtherPlaceIndices D i => σ.E)) u) = _
  rw [_root_.sum_apply]
  rfl

theorem kernelOnMultiplicity_comm (hcm : ∀ x g, jj j x * jj i g = jj i g * jj j x) (g) (u : (tau (D := D) σ jj i hc).E) :
    KernelOnMultiplicity σ jj μ i hc hj hcj B ((tau (D := D) σ jj i hc).ρ g u) =
      (tau (D := D) σ jj i hc).ρ g (KernelOnMultiplicity σ jj μ i hc hj hcj B u) := by
  refine tau_ext (hc := hc) fun b => ?_
  rw [co_rho, kernelOnMultiplicity_co, kernelOnMultiplicity_co, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [co_rho]
  exact op_comm σ (jj j) hcj μ _ (jj i g) (fun x => hcm x g) _

theorem cl3 (hB : ∀ P Q, Integrable (fun x => B x P Q) μ) (c) :
    eI σ jj i hc (opG σ jj μ j B c) = cwL (D i) (KernelOnMultiplicity σ jj μ i hc hj hcj B) (eI σ jj i hc c) := by
  ext1 a
  refine tau_ext (hc := hc) fun b => ?_
  rw [coordinate_placeEquiv_apply]
  show _ = coL σ jj i hc b (KernelOnMultiplicity σ jj μ i hc hj hcj B (eI σ jj i hc c a))
  rw [kernelOnMultiplicity_co]
  show ∫ x, ∑ q : D j, B x ((sp D i).symm (a, b) j) q •
    σ.ρ (jj j x) (c (Function.update ((sp D i).symm (a, b)) j q)) ∂μ = _
  have hi : ∀ q : D j, Integrable (fun x => B x ((sp D i).symm (a, b) j) q •
      σ.ρ (jj j x) (c (Function.update ((sp D i).symm (a, b)) j q))) μ := fun q =>
    UnitaryContinuousRep.op_int (restrictUnitaryRep σ (jj j) hcj) (hB _ q) _
  rw [integral_finsetSum _ fun q _ => hi q]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [sp_symm_apply_of_ne _ _ _ hj, update_sp_symm_of_ne _ _ _ hj]
  exact (op_eq μ (restrictUnitaryRep σ (jj j) hcj) (hB _ q) _).symm

variable (σ jj i hc)
def CoordinatewiseOperator (T : σ.E →L[ℂ] σ.E) : (tau (D := D) σ jj i hc).E →L[ℂ] (tau (D := D) σ jj i hc).E := cwL (OtherPlaceIndices D i) T
variable {σ jj i hc}
theorem Ac_comm {T : σ.E →L[ℂ] σ.E} (hT : ∀ g v, T (σ.ρ (jj i g) v) = σ.ρ (jj i g) (T v)) (g)
    (u : (tau (D := D) σ jj i hc).E) :
    CoordinatewiseOperator (D := D) σ jj i hc T ((tau (D := D) σ jj i hc).ρ g u) =
      (tau (D := D) σ jj i hc).ρ g (CoordinatewiseOperator (D := D) σ jj i hc T u) :=
  tau_ext (hc := hc) fun b => hT g _
theorem cl4 (T : σ.E →L[ℂ] σ.E) (c) :
    eI σ jj i hc (cwL _ T c) = cwL (D i) (CoordinatewiseOperator (D := D) σ jj i hc T) (eI σ jj i hc c) := rfl
end S.PI
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace
open MeasureTheory Filter LocalHarmonicAnalysis
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace S.CochainOperators
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [SecondCountableTopology G]
  [BorelSpace G] (π : UnitaryContinuousRep G) (μ : Measure G)
theorem op_zero {a : G → ℂ} (ha : ¬ Integrable a μ) : SimpleTraceFormula.Op π μ a = 0 := by
  unfold SimpleTraceFormula.Op; rw [dif_neg ha]
theorem op_ap {a : G → ℂ} (ha : Integrable a μ) (v : π.E) : SimpleTraceFormula.Op π μ a v = ∫ x, a x • π.ρ x v ∂μ :=
  PI.op_eq μ π ha v
theorem op_add {a b : G → ℂ} (ha : Integrable a μ) (hb : Integrable b μ) :
    SimpleTraceFormula.Op π μ (a + b) = SimpleTraceFormula.Op π μ a + SimpleTraceFormula.Op π μ b := by
  ext v
  rw [op_ap π μ (ha.add hb), _root_.add_apply, op_ap π μ ha, op_ap π μ hb,
    ← integral_add (π.op_int ha v) (π.op_int hb v)]
  exact integral_congr_ae (.of_forall fun x => add_smul _ _ _)
theorem op_smul (c : ℂ) {a : G → ℂ} (ha : Integrable a μ) : SimpleTraceFormula.Op π μ (c • a) = c • SimpleTraceFormula.Op π μ a := by
  ext v
  rw [op_ap π μ (ha.smul c), _root_.smul_apply, op_ap π μ ha, ← integral_smul]
  exact integral_congr_ae (.of_forall fun x => by simp [mul_smul])
theorem integratedOperator_comm_of_commute (T : π.E →L[ℂ] π.E) (a : G → ℂ) (v : π.E) (h : ∀ x, T (π.ρ x v) = π.ρ x (T v)) :
    T (SimpleTraceFormula.Op π μ a v) = SimpleTraceFormula.Op π μ a (T v) := by
  by_cases ha : Integrable a μ
  · rw [op_ap π μ ha, op_ap π μ ha, ← T.integral_comp_comm (π.op_int ha v)]
    exact integral_congr_ae (.of_forall fun x => by simp [h x])
  · simp [op_zero π μ ha]
section grp
variable [IsTopologicalGroup G]
theorem integratedOperator_comp_mul_right [μ.IsMulRightInvariant] {a : G → ℂ} (ha : Integrable a μ) (g : G) (v : π.E) :
    SimpleTraceFormula.Op π μ (fun x => a (x * g)) v = SimpleTraceFormula.Op π μ a (π.ρ g⁻¹ v) := by
  have h2 : Integrable (fun x => a (x * g)) μ := ha.comp_mul_right g
  rw [op_ap π μ h2, op_ap π μ ha, ← integral_mul_right_eq_self (fun x => a x • π.ρ x (π.ρ g⁻¹ v)) g]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have : π.ρ (x * g) (π.ρ g⁻¹ v) = π.ρ x v := by rw [← UnitaryContinuousRep.mul]; simp
  show a (x * g) • π.ρ x v = a (x * g) • π.ρ (x * g) (π.ρ g⁻¹ v)
  rw [this]
theorem op_lt [μ.IsMulLeftInvariant] {a : G → ℂ} (ha : Integrable a μ) (g : G) (v : π.E) :
    π.ρ g (SimpleTraceFormula.Op π μ a v) = SimpleTraceFormula.Op π μ (fun x => a (g⁻¹ * x)) v := by
  have h2 : Integrable (fun x => a (g⁻¹ * x)) μ := ha.comp_mul_left g⁻¹
  rw [op_ap π μ h2, op_ap π μ ha, ← π.L_apply, ← (π.L g).integral_comp_comm (π.op_int ha v),
    ← integral_mul_left_eq_self (fun x => a (g⁻¹ * x) • π.ρ x v) g]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [inv_mul_cancel_left, UnitaryContinuousRep.mul]
  exact (map_smul (π.L g) _ _).trans rfl
end grp
section proj
variable {H : Type} [Group H] [TopologicalSpace H] (σ : UnitaryContinuousRep H) (C : Submodule ℂ σ.E) [C.HasOrthogonalProjection]
theorem proj_comm (hC : ∀ g, ∀ v ∈ C, σ.ρ g v ∈ C) (g : H) (v : σ.E) :
    C.starProjection (σ.ρ g v) = σ.ρ g (C.starProjection v) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (hC g _ (Submodule.starProjection_apply_mem _ _)) fun w hw => ?_
  have e : ⟪σ.ρ g v - σ.ρ g (C.starProjection v), w⟫_ℂ = ⟪σ.ρ g (v - C.starProjection v), σ.ρ g (σ.ρ g⁻¹ w)⟫_ℂ := by
    have : σ.ρ g (σ.ρ g⁻¹ w) = w := by rw [← UnitaryContinuousRep.mul]; simp
    rw [map_sub, this]
  rw [e, LinearIsometryEquiv.inner_map_map]
  exact Submodule.starProjection_inner_eq_zero _ _ (hC _ _ hw)
theorem rho_comm {a b : H} (h : a * b = b * a) (v : σ.E) : σ.ρ a (σ.ρ b v) = σ.ρ b (σ.ρ a v) := by
  rw [← UnitaryContinuousRep.mul, ← UnitaryContinuousRep.mul, h]
theorem ad_comm (T : σ.E →L[ℂ] σ.E) (h : H) (hT : ∀ v, T (σ.ρ h⁻¹ v) = σ.ρ h⁻¹ (T v)) (v : σ.E) :
    T.adjoint (σ.ρ h v) = σ.ρ h (T.adjoint v) := by
  refine ext_inner_right ℂ fun y => ?_
  have e : ∀ y, y = σ.ρ h (σ.ρ h⁻¹ y) := fun y => by rw [← UnitaryContinuousRep.mul]; simp
  rw [ContinuousLinearMap.adjoint_inner_left]
  conv_rhs => rw [e y]
  rw [LinearIsometryEquiv.inner_map_map, ContinuousLinearMap.adjoint_inner_left, hT]
  conv_lhs => rw [e (T y)]
  rw [LinearIsometryEquiv.inner_map_map]
end proj
end S.CochainOperators
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace Classical
open MeasureTheory Filter LocalHarmonicAnalysis
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace S.CompactIdempotent
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] (π : UnitaryContinuousRep G) (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
  (K : Subgroup G)
def eK (x : G) : ℂ := (μ.real (K : Set G))⁻¹ • (if x ∈ K then (1 : ℂ) else 0)
variable {K}
theorem compactIdempotent_eq_indicator (hKo : IsOpen (K : Set G)) :
    eK μ K = (K : Set G).indicator (fun _ => (((μ.real (K : Set G))⁻¹ : ℝ) : ℂ)) := by
  funext x
  simp only [eK, Set.indicator, SetLike.mem_coe]
  split_ifs <;> simp [Complex.real_smul]
theorem vol_pos (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G)) : 0 < μ.real (K : Set G) :=
  ENNReal.toReal_pos (hKo.measure_ne_zero μ ⟨1, K.one_mem⟩) hKc.measure_lt_top.ne
theorem integrable_compactIdempotent (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G)) : Integrable (eK μ K) μ := by
  rw [compactIdempotent_eq_indicator μ hKo, integrable_indicator_iff hKo.measurableSet]
  exact integrableOn_const hKc.measure_lt_top.ne
theorem integral_eK_eq_one (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G)) : ∫ x, eK μ K x ∂μ = 1 := by
  rw [compactIdempotent_eq_indicator μ hKo, integral_indicator hKo.measurableSet, setIntegral_const]
  have := (vol_pos μ hKo hKc).ne'
  rw [Complex.real_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ this, Complex.ofReal_one]
theorem compactIdempotent_eq_zero_of_notMem {x : G} (hx : x ∉ K) : eK μ K x = 0 := by simp [eK, hx]
variable (K)
def IsFixedBySubgroup₃ (v : π.E) : Prop := ∀ k ∈ K, π.ρ k v = v
variable {K}
theorem rho_inner (g : G) (u z : π.E) : ⟪u, π.ρ g z⟫_ℂ = ⟪π.ρ g⁻¹ u, z⟫_ℂ := by
  rw [← (π.ρ g).inner_map_map (π.ρ g⁻¹ u) z, ← UnitaryContinuousRep.mul, mul_inv_cancel, UnitaryContinuousRep.one]
theorem op_fix (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G)) {v : π.E} (hv : IsFixedBySubgroup₃ π K v) :
    SimpleTraceFormula.Op π μ (eK μ K) v = v := by
  rw [CochainOperators.op_ap π μ (integrable_compactIdempotent μ hKo hKc)]
  have : ∀ x, eK μ K x • π.ρ x v = eK μ K x • v := fun x => by
    by_cases hx : x ∈ K
    · rw [hv x hx]
    · rw [compactIdempotent_eq_zero_of_notMem μ hx, zero_smul, zero_smul]
  simp_rw [this]
  rw [integral_smul_const, integral_eK_eq_one μ hKo hKc, one_smul]
theorem op_inv (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G)) (u : π.E) :
    IsFixedBySubgroup₃ π K (SimpleTraceFormula.Op π μ (eK μ K) u) := fun k hk => by
  rw [CochainOperators.op_lt π μ (integrable_compactIdempotent μ hKo hKc)]
  congr 2
  funext x
  simp only [eK]
  congr 2
  exact propext ⟨fun h => by simpa using K.mul_mem hk h, fun h => K.mul_mem (K.inv_mem hk) h⟩
theorem integratedOperator_apply_rho_of_right_invariant {φ : G → ℂ} (hφ : Integrable φ μ) (hr : ∀ k ∈ K, ∀ x, φ (x * k) = φ x) {k : G} (hk : k ∈ K)
    (u : π.E) : SimpleTraceFormula.Op π μ φ (π.ρ k u) = SimpleTraceFormula.Op π μ φ u := by
  have := CochainOperators.integratedOperator_comp_mul_right π μ hφ k⁻¹ u
  rw [inv_inv] at this
  rw [← this]
  congr 2
  funext x
  exact hr _ (K.inv_mem hk) x
theorem op_abs (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G)) {φ : G → ℂ} (hφ : Integrable φ μ)
    (hr : ∀ k ∈ K, ∀ x, φ (x * k) = φ x) (u : π.E) :
    SimpleTraceFormula.Op π μ φ (SimpleTraceFormula.Op π μ (eK μ K) u) = SimpleTraceFormula.Op π μ φ u := by
  rw [CochainOperators.op_ap π μ (integrable_compactIdempotent μ hKo hKc) u, ← ContinuousLinearMap.integral_comp_comm _ (π.op_int (integrable_compactIdempotent μ hKo hKc) u)]
  have : ∀ x, SimpleTraceFormula.Op π μ φ (eK μ K x • π.ρ x u) = eK μ K x • SimpleTraceFormula.Op π μ φ u := fun x => by
    rw [map_smul]
    by_cases hx : x ∈ K
    · rw [integratedOperator_apply_rho_of_right_invariant π μ hφ hr hx]
    · rw [compactIdempotent_eq_zero_of_notMem μ hx, zero_smul, zero_smul]
  simp_rw [this]
  rw [integral_smul_const, integral_eK_eq_one μ hKo hKc, one_smul]
theorem inner_op (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G)) {v : π.E} (hv : IsFixedBySubgroup₃ π K v) (x : π.E) :
    ⟪v, SimpleTraceFormula.Op π μ (eK μ K) x⟫_ℂ = ⟪v, x⟫_ℂ := by
  rw [CochainOperators.op_ap π μ (integrable_compactIdempotent μ hKo hKc), ← integral_inner (π.op_int (integrable_compactIdempotent μ hKo hKc) x)]
  have : ∀ y, ⟪v, eK μ K y • π.ρ y x⟫_ℂ = eK μ K y * ⟪v, x⟫_ℂ := fun y => by
    rw [inner_smul_right]
    by_cases hy : y ∈ K
    · rw [rho_inner, hv _ (K.inv_mem hy)]
    · rw [compactIdempotent_eq_zero_of_notMem μ hy, zero_mul, zero_mul]
  simp_rw [this]
  rw [integral_mul_const, integral_eK_eq_one μ hKo hKc, one_mul]
theorem star_fix {φ : G → ℂ} (hφ : Integrable φ μ) (hr : ∀ k ∈ K, ∀ x, φ (x * k) = φ x) (v : π.E) :
    IsFixedBySubgroup₃ π K (star (SimpleTraceFormula.Op π μ φ) v) := fun k hk => by
  refine ext_inner_left ℂ fun u => ?_
  rw [rho_inner, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_right, integratedOperator_apply_rho_of_right_invariant π μ hφ hr (K.inv_mem hk)]
theorem op_tr {ι : Type} [Fintype ι] (c : ι → ℂ) (b : ι → G) {φ : G → ℂ} (hφ : Integrable φ μ) (v : π.E) :
    SimpleTraceFormula.Op π μ (fun y => ∑ i, c i * φ (y * b i)) v = SimpleTraceFormula.Op π μ φ (∑ i, c i • π.ρ (b i)⁻¹ v) := by
  have hi : ∀ i, Integrable (fun y => c i * φ (y * b i)) μ := fun i => (hφ.comp_mul_right (b i)).const_mul (c i)
  rw [CochainOperators.op_ap π μ (integrable_finsetSum _ fun i _ => hi i), map_sum]
  simp_rw [Finset.sum_smul]
  rw [integral_finsetSum _ fun i _ => π.op_int (hi i) v]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, ← CochainOperators.integratedOperator_comp_mul_right π μ hφ, CochainOperators.op_ap π μ (hφ.comp_mul_right (b i)), ← integral_smul]
  simp_rw [mul_smul]
theorem tr_int {ι : Type} [Fintype ι] (c : ι → ℂ) (b : ι → G) {φ : G → ℂ} (hφ : Integrable φ μ) :
    Integrable (fun y => ∑ i, c i * φ (y * b i)) μ :=
  integrable_finsetSum _ fun i _ => (hφ.comp_mul_right (b i)).const_mul (c i)
end CompactIdempotent
end S
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S
section
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ]
def SpK (w : (SymmetricComplexGL N).CoefficientSystem δ) (μ : Measure (GC N)) (c : ℝ) (S : GC N → CochainMatrix N δ) (η : ℝ) : Prop :=
  0 < η ∧ Chain w S ∧ (∀ A, Chain w A → ∃ h, Ker w h ∧ LowersDegreeByOne h ∧ ∀ x, kernelConvolution₂ μ S A x - A x = dK w 1 h x) ∧
    ∀ (π : UnitaryContinuousRep (GC N)) (R : CH π δ →L[ℂ] CH π δ), IsCentralResolvent w μ π R → ∀ x ∈ CoK w π,
      ‖opF μ π S x‖ ≤ ‖x‖ ∧
      (∀ g : ℝ → ℝ, Continuous g → (∀ t, g t ≠ 0 → t ≤ 1 / (1 + c)) →
        ‖opF μ π S (cfc g R x)‖ ≤ (1 - η) * ‖cfc g R x‖) ∧ (R x = x → opF μ π S x = x)
end
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
attribute [local instance] complexPlaceLinearOrder
def KInvariantGlobalCochains (d : LatticeDatumChoices E n) {δ : (A0 E n).I → Type} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)]
    (w : ∀ i, (SymmetricComplexGL (n + 1)).CoefficientSystem (δ i)) : Set (GlobalCochainSpace d δ) :=
  {c | ∀ i, ∀ g ∈ (SymmetricComplexGL (n + 1)).K, ∀ p, ∑ q : CochainIndex (n + 1) (δ i), kA (w i) g (p i) q •
    (L2A d).ρ (jP d i g) (c (Function.update p i q)) = c p}
def LevelInvariantGlobalCochains (d : LatticeDatumChoices E n) (δ : (A0 E n).I → Type) [∀ i, Fintype (δ i)] (J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)) :
    Set (GlobalCochainSpace d δ) :=
  {c | ∀ j : SimpleTraceFormula.GF E (n + 1), (∀ w, SimpleTraceFormula.cp w j ∈ J w) → ∀ p, (L2f d).ρ ((e0 E (n + 1)).symm j) (c p) = c p}
def hkP (d : LatticeDatumChoices E n) (J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)) (V : Finset (Pl E))
    (P : MvPolynomial (V × Fin (n + 1)) ℂ) : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ :=
  fun y => (d.μf.real {y' | ∀ w, SimpleTraceFormula.cp w (e0 E (n + 1) y') ∈ J w})⁻¹ •
    hP V P (fun x => if ∀ w, SimpleTraceFormula.cp w x ∈ J w then (1 : ℂ) else 0) (e0 E (n + 1) y)
def Uop (d : LatticeDatumChoices E n) {δ : (A0 E n).I → Type} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)]
    (μ : Measure (GC (n + 1))) (S : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (δ i)) (a : ℕ) (T : GlobalCochainSpace d δ →L[ℂ] GlobalCochainSpace d δ)
    (x : GlobalCochainSpace d δ) : GlobalCochainSpace d δ :=
  (Finset.univ.sort (· ≤ ·)).foldr (fun i y => (placeKernelOperator d μ i (S i))^[a] y) (T x)
def SpecBd : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n))
  (μ : Measure (GC (n + 1))), μ.IsHaarMeasure → UnitaryLift.Unr E →
  ∀ J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w), IsLevel J →
  ∃ 𝒟 : Finset (AutomorphicTensorProduct.Isob E), (∀ B ∈ 𝒟, Adm J l.a B) ∧
  ∀ (V : Finset (Pl E)), (∀ w ∈ V, AutomorphicTensorProduct.Split w) → (∀ w ∈ V, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin (n + 1))) →
  ∀ P : MvPolynomial (V × Fin (n + 1)) ℂ, (∀ B ∈ 𝒟, evP V P (fun w => AutomorphicTensorProduct.satI B w) = 0) →
  ∀ η : ℝ, 0 < η → ∃ (c : ℝ) (a : ℕ), 0 < c ∧
  ∀ (S : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (Fin (l.d i) × Fin (l.d i))) (ηS : (A0 E n).I → ℝ),
    (∀ i, SpK (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ c (S i) (ηS i)) → ∃ C : ℝ, ∀ (m : ℕ) (x : GlobalCochainSpace d (fun i => Fin (l.d i) × Fin (l.d i))),
      x ∈ KInvariantGlobalCochains d (fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) → x ∈ LevelInvariantGlobalCochains d _ J → x ∈ (cuspidalCochains d _)ᗮ →
      ‖(Uop d μ S a (opFin d _ (hkP d J V P)))^[m] x‖ ≤ C * η ^ m * ‖x‖
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S
def PlaceIso : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : LatticeDatumChoices E n) (δ : (A0 E n).I → Type)
  [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)] (i : (A0 E n).I), ∃ (π : UnitaryContinuousRep (GC (n + 1))) (e : GlobalCochainSpace d δ ≃ₗᵢ[ℂ] CH π (δ i)),
  (∀ (μ : Measure (GC (n + 1))) (B : GC (n + 1) → CochainMatrix (n + 1) (δ i)) c, e (placeKernelOperator d μ i B c) = opF μ π B (e c)) ∧
  (∀ (w : (SymmetricComplexGL (n + 1)).CoefficientSystem (δ i)) (c : GlobalCochainSpace d δ), (∀ g ∈ (SymmetricComplexGL (n + 1)).K, ∀ p, ∑ q : CochainIndex (n + 1) (δ i), kA w g (p i) q •
      (L2A d).ρ (jP d i g) (c (Function.update p i q)) = c p) ↔ e c ∈ CoK w π) ∧
  (∀ (A : GlobalCochainSpace d δ →L[ℂ] GlobalCochainSpace d δ), (∀ (μ : Measure (GC (n + 1))) (B : GC (n + 1) → CochainMatrix (n + 1) (δ i)) c,
      A (placeKernelOperator d μ i B c) = placeKernelOperator d μ i B (A c)) → (∀ g c p, (A c) p = (A ((WithLp.equiv 2 _).symm fun p' =>
        (L2A d).ρ (jP d i g) (c p'))) p → True) → True)
def ResComm : Prop := ∀ (N : ℕ) (δ : Type) [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) (μ : Measure (GC N)),
  μ.IsHaarMeasure → ∀ (π : UnitaryContinuousRep (GC N)) (R : CH π δ →L[ℂ] CH π δ), IsCentralResolvent w μ π R → ∀ A : π.E →L[ℂ] π.E,
    (∀ g v, A (π.ρ g v) = π.ρ g (A v)) → R.comp (cwL (CochainIndex N δ) A) = (cwL (CochainIndex N δ) A).comp R
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S
def PlaceIso2 : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (d : LatticeDatumChoices E n) (δ : (A0 E n).I → Type)
  [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)] (w : ∀ i, (SymmetricComplexGL (n + 1)).CoefficientSystem (δ i)) (μ : Measure (GC (n + 1))),
  μ.IsHaarMeasure → ∀ i : (A0 E n).I, ∃ (π : UnitaryContinuousRep (GC (n + 1))) (e : GlobalCochainSpace d δ ≃ₗᵢ[ℂ] CH π (δ i)),
  (∀ (B : GC (n + 1) → CochainMatrix (n + 1) (δ i)) c, e (placeKernelOperator d μ i B c) = opF μ π B (e c)) ∧
  (∀ c : GlobalCochainSpace d δ, (∀ g ∈ (SymmetricComplexGL (n + 1)).K, ∀ p, ∑ q : CochainIndex (n + 1) (δ i), kA (w i) g (p i) q •
      (L2A d).ρ (jP d i g) (c (Function.update p i q)) = c p) ↔ e c ∈ CoK (w i) π) ∧
  (∀ j, j ≠ i → ∀ B : GC (n + 1) → CochainMatrix (n + 1) (δ j), Ker (w j) B → ∃ A : π.E →L[ℂ] π.E,
      (∀ g v, A (π.ρ g v) = π.ρ g (A v)) ∧ ∀ c, e (placeKernelOperator d μ j B c) = cwL (CochainIndex (n + 1) (δ i)) A (e c)) ∧
  ∀ φ : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ, ∃ A : π.E →L[ℂ] π.E,
      (∀ g v, A (π.ρ g v) = π.ρ g (A v)) ∧ ∀ c, e (opFin d δ φ c) = cwL (CochainIndex (n + 1) (δ i)) A (e c)
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S
namespace S.RC
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) {π : UnitaryContinuousRep (GC N)}
  (A : π.E →L[ℂ] π.E)

theorem coordinatewise_apply {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype ι] (A : E →L[ℂ] E)
    (c : PiLp 2 (fun _ : ι => E)) (p : ι) : cwL ι A c p = A (c p) := rfl

theorem smoothCochain_iff {c : CH π δ} : SmC π c ↔ ∀ p, c p ∈ SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π := Iff.rfl

def CommutesOnSmoothVectors (f : π.E → π.E) : Prop := ∀ v ∈ SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π, f v ∈ SmoothVectorEstimates.SmoothVectors₄ (SymmetricComplexGL N) π ∧ f (A v) = A (f v)
def GC' (f : CH π δ → CH π δ) : Prop := ∀ c, SmC π c → SmC π (f c) ∧ f (cwL _ A c) = cwL _ A (f c)

variable {A}
theorem CommutesOnSmoothVectors.lift {f : π.E → π.E} (h : CommutesOnSmoothVectors A f) :
    GC' (δ := δ) A (fun c => (WithLp.equiv 2 _).symm fun p => f (c p)) := fun c hc =>
  ⟨fun p => (h _ (hc p)).1, by ext p; exact (h _ (hc p)).2⟩
theorem CommutesOnSmoothVectors.comp {f g : π.E → π.E} (hf : CommutesOnSmoothVectors A f) (hg : CommutesOnSmoothVectors A g) : CommutesOnSmoothVectors A (fun v => f (g v)) := fun v hv =>
  ⟨(hf _ (hg v hv).1).1, by beta_reduce; rw [(hg v hv).2, (hf _ (hg v hv).1).2]⟩
theorem CommutesOnSmoothVectors.add {f g : π.E → π.E} (hf : CommutesOnSmoothVectors A f) (hg : CommutesOnSmoothVectors A g) : CommutesOnSmoothVectors A (fun v => f v + g v) := fun v hv =>
  ⟨Submodule.add_mem _ (hf v hv).1 (hg v hv).1, by beta_reduce; rw [(hg v hv).2, (hf v hv).2, map_add]⟩
theorem CommutesOnSmoothVectors.sub {f g : π.E → π.E} (hf : CommutesOnSmoothVectors A f) (hg : CommutesOnSmoothVectors A g) : CommutesOnSmoothVectors A (fun v => f v - g v) := fun v hv =>
  ⟨Submodule.sub_mem _ (hf v hv).1 (hg v hv).1, by beta_reduce; rw [(hg v hv).2, (hf v hv).2, map_sub]⟩
theorem CommutesOnSmoothVectors.smul {f : π.E → π.E} (a : ℂ) (hf : CommutesOnSmoothVectors A f) : CommutesOnSmoothVectors A (fun v => a • f v) := fun v hv =>
  ⟨Submodule.smul_mem _ a (hf v hv).1, by beta_reduce; rw [(hf v hv).2, map_smul]⟩
theorem CommutesOnSmoothVectors.sum {ι : Type} (s : Finset ι) {f : ι → π.E → π.E} (hf : ∀ i ∈ s, CommutesOnSmoothVectors A (f i)) :
    CommutesOnSmoothVectors A (fun v => ∑ i ∈ s, f i v) := fun v hv =>
  ⟨Submodule.sum_mem _ fun i hi => (hf i hi v hv).1, by
    rw [map_sum]; exact Finset.sum_congr rfl fun i hi => (hf i hi v hv).2⟩
theorem GV_id : CommutesOnSmoothVectors A (fun v => v) := fun v hv => ⟨hv, rfl⟩

variable (hA : ∀ g v, A (π.ρ g v) = π.ρ g (A v))
include hA
theorem GV_DL (Z) : CommutesOnSmoothVectors A ((SymmetricComplexGL N).DL π Z) := fun v hv => ⟨SmoothVectorEstimates.DL_mem_smooth hv Z, by
  have := SmoothVectorEstimates.cL A (SmoothVectorEstimates.hD0 hv Z)
  simp only [hA] at this
  exact this.deriv⟩
theorem GV_DLp (Z) : CommutesOnSmoothVectors A (DLp π Z) := GV_DL hA _
theorem GV_hp (h : Bool) (a b : Fin N) : CommutesOnSmoothVectors A (hp (DLp π) h a b) := by
  unfold hp
  exact ((GV_DLp hA _).add ((GV_DLp hA _).smul _)).smul _
theorem GV_gel (h r : Bool) (k : ℕ) : CommutesOnSmoothVectors A (gelfandInvariant₂ (DLp π) h r k) := by
  unfold gelfandInvariant₂
  refine CommutesOnSmoothVectors.sum _ fun i _ => ?_
  generalize (List.ofFn fun j : Fin k => if r then (i (finRotate k j), i j) else (i j, i (finRotate k j))) = l
  induction l with
  | nil => exact GV_id
  | cons x l ih => exact (GV_hp hA h x.1 x.2).comp ih
end S.RC
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace
open MeasureTheory Filter LocalHarmonicAnalysis
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace S.PI
variable {G H I : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [SecondCountableTopology G]
  [BorelSpace G] [Group H] [TopologicalSpace H] [DecidableEq I] {D : I → Type} [∀ i, Fintype (D i)]
  (σ : UnitaryContinuousRep H) (jj : I → G →* H) (i : I) [Fintype (∀ j, D j)]
def PlaceMatrixOperator (j : I) (M : D j → D j → σ.E →L[ℂ] σ.E) :
    PiLp 2 (fun _ : (∀ j, D j) => σ.E) →L[ℂ] PiLp 2 (fun _ : (∀ j, D j) => σ.E) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : (∀ j, D j) => σ.E)).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.pi fun p : (∀ j, D j) => ∑ q : D j, (M (p j) q).comp
      (ContinuousLinearMap.proj (Function.update p j q))).comp
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ : (∀ j, D j) => σ.E)).toContinuousLinearMap)
variable {σ}
theorem Bop_ap (j : I) (M : D j → D j → σ.E →L[ℂ] σ.E) (c) (p : ∀ j, D j) :
    PlaceMatrixOperator σ j M c p = ∑ q : D j, M (p j) q (c (Function.update p j q)) := by
  show (∑ q : D j, (M (p j) q).comp (ContinuousLinearMap.proj (Function.update p j q)))
      ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : (∀ j, D j) => σ.E)) c) = _
  rw [_root_.sum_apply]
  rfl
variable (σ) [Fintype (∀ j : {j // j ≠ i}, D j)] (hc : Continuous (jj i)) {j : I} (hj : j ≠ i)
  (M : D j → D j → σ.E →L[ℂ] σ.E)
def MatrixOnMultiplicity : (tau (D := D) σ jj i hc).E →L[ℂ] (tau (D := D) σ jj i hc).E :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : OtherPlaceIndices D i => σ.E)).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.pi fun b : OtherPlaceIndices D i => ∑ q : D j, (M (b ⟨j, hj⟩) q).comp
      (ContinuousLinearMap.proj (Function.update b ⟨j, hj⟩ q))).comp
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ : OtherPlaceIndices D i => σ.E)).toContinuousLinearMap)
variable {σ jj i hc hj M}
theorem matrixOnMultiplicity_co (b) (u : (tau (D := D) σ jj i hc).E) :
    coL σ jj i hc b (MatrixOnMultiplicity σ jj i hc hj M u) =
      ∑ q : D j, M (b ⟨j, hj⟩) q (coL σ jj i hc (Function.update b ⟨j, hj⟩ q) u) := by
  show (∑ q : D j, (M (b ⟨j, hj⟩) q).comp
      (ContinuousLinearMap.proj (Function.update b ⟨j, hj⟩ q)))
      ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : OtherPlaceIndices D i => σ.E)) u) = _
  rw [_root_.sum_apply]
  rfl
theorem matrixOnMultiplicity_comm (hM : ∀ P Q g v, M P Q (σ.ρ (jj i g) v) = σ.ρ (jj i g) (M P Q v)) (g)
    (u : (tau (D := D) σ jj i hc).E) :
    MatrixOnMultiplicity σ jj i hc hj M ((tau (D := D) σ jj i hc).ρ g u) =
      (tau (D := D) σ jj i hc).ρ g (MatrixOnMultiplicity σ jj i hc hj M u) := by
  refine tau_ext (hc := hc) fun b => ?_
  rw [co_rho, matrixOnMultiplicity_co, matrixOnMultiplicity_co, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [co_rho]
  exact hM _ _ g _
theorem clB (c) : eI σ jj i hc (PlaceMatrixOperator σ j M c) = cwL (D i) (MatrixOnMultiplicity σ jj i hc hj M) (eI σ jj i hc c) := by
  ext1 a
  refine tau_ext (hc := hc) fun b => ?_
  rw [coordinate_placeEquiv_apply, Bop_ap]
  show _ = coL σ jj i hc b (MatrixOnMultiplicity σ jj i hc hj M (eI σ jj i hc c a))
  rw [matrixOnMultiplicity_co]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [sp_symm_apply_of_ne _ _ _ hj, update_sp_symm_of_ne _ _ _ hj]
  rfl
variable (σ jj i hc)
def IsCoordinatewiseIntertwiner (Z : PiLp 2 (fun _ : (∀ j, D j) => σ.E) →L[ℂ] PiLp 2 (fun _ : (∀ j, D j) => σ.E)) : Prop :=
  ∃ A : (tau (D := D) σ jj i hc).E →L[ℂ] (tau (D := D) σ jj i hc).E,
    (∀ g v, A ((tau (D := D) σ jj i hc).ρ g v) = (tau (D := D) σ jj i hc).ρ g (A v)) ∧
    ∀ c, eI σ jj i hc (Z c) = cwL (D i) A (eI σ jj i hc c)
variable {σ jj i hc}
theorem isCoordinatewiseIntertwiner_B (hj : j ≠ i) (hM : ∀ P Q g v, M P Q (σ.ρ (jj i g) v) = σ.ρ (jj i g) (M P Q v)) :
    IsCoordinatewiseIntertwiner (D := D) σ jj i hc (PlaceMatrixOperator σ j M) :=
  ⟨MatrixOnMultiplicity σ jj i hc hj M, matrixOnMultiplicity_comm hM, clB⟩
theorem isCoordinatewiseIntertwiner_isCoordinatewiseIntertwiner {T : σ.E →L[ℂ] σ.E} (hT : ∀ g v, T (σ.ρ (jj i g) v) = σ.ρ (jj i g) (T v)) :
    IsCoordinatewiseIntertwiner (D := D) σ jj i hc (cwL _ T) :=
  ⟨CoordinatewiseOperator (D := D) σ jj i hc T, Ac_comm hT, cl4 T⟩
theorem placeEquiv_placeMatrixOperator_eq_sum (N : D i → D i → σ.E →L[ℂ] σ.E) (c) (b) (x : D i) :
    coL σ jj i hc b (eI σ jj i hc (PlaceMatrixOperator σ i N c) x) = ∑ q, N x q (coL σ jj i hc b (eI σ jj i hc c q)) := by
  rw [coordinate_placeEquiv_apply, Bop_ap]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [splitAtPlace_symm_apply_self, update_sp_symm_self, coordinate_placeEquiv_apply]
open scoped Classical in
variable (σ jj) in
def PlaceMatrixUnit (a a' : D i) : D i → D i → σ.E →L[ℂ] σ.E := fun P Q => if P = a ∧ Q = a' then ContinuousLinearMap.id ℂ _ else 0
open scoped Classical in
variable (σ jj) in
def DiagonalGroupAction (g : G) : D i → D i → σ.E →L[ℂ] σ.E := fun P Q =>
  if P = Q then (σ.ρ (jj i g)).toLinearIsometry.toContinuousLinearMap else 0
open scoped Classical in
theorem placeEquiv_placeMatrixOperator_matrixUnit (a a' : D i) (c) (x : D i) : eI σ jj i hc (PlaceMatrixOperator σ i (PlaceMatrixUnit σ a a') c) x =
    if x = a then eI σ jj i hc c a' else 0 := by
  refine tau_ext (hc := hc) fun b => ?_
  rw [placeEquiv_placeMatrixOperator_eq_sum]
  by_cases h : x = a
  · subst h
    rw [Finset.sum_eq_single a', if_pos rfl]
    · simp [PlaceMatrixUnit]
    · intro q _ hq; simp [PlaceMatrixUnit, hq]
    · simp
  · simp [PlaceMatrixUnit, h]
open scoped Classical in
theorem placeEquiv_placeMatrixOperator_diagonalGroupAction (g : G) (c) (x : D i) : eI σ jj i hc (PlaceMatrixOperator σ i (DiagonalGroupAction σ jj g) c) x =
    (tau (D := D) σ jj i hc).ρ g (eI σ jj i hc c x) := by
  refine tau_ext (hc := hc) fun b => ?_
  rw [placeEquiv_placeMatrixOperator_eq_sum, co_rho, Finset.sum_eq_single x]
  · simp [DiagonalGroupAction]
  · intro q _ hq; simp [DiagonalGroupAction, hq.symm]
  · simp
open scoped Classical in
variable (σ jj hc) in
def sg (a : D i) : (tau (D := D) σ jj i hc).E →L[ℂ] PiLp 2 (fun _ : D i => (tau (D := D) σ jj i hc).E) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : D i => (tau (D := D) σ jj i hc).E)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.single ℂ (fun _ : D i => (tau (D := D) σ jj i hc).E) a)
open scoped Classical in
theorem singleCoordinate_apply (a : D i) (u) (x : D i) : sg σ jj hc a u x = if x = a then u else 0 := by
  show (Pi.single a u : D i → _) x = _
  simp [Pi.single_apply]
open scoped Classical in
theorem isCoordinatewiseIntertwiner_of_comm [Nonempty (D i)] (Z : PiLp 2 (fun _ : (∀ j, D j) => σ.E) →L[ℂ] PiLp 2 (fun _ : (∀ j, D j) => σ.E))
    (hU : ∀ (a a' : D i) c, Z (PlaceMatrixOperator σ i (PlaceMatrixUnit σ a a') c) = PlaceMatrixOperator σ i (PlaceMatrixUnit σ a a') (Z c))
    (hD : ∀ g c, Z (PlaceMatrixOperator σ i (DiagonalGroupAction σ jj g) c) = PlaceMatrixOperator σ i (DiagonalGroupAction σ jj g) (Z c)) : IsCoordinatewiseIntertwiner (D := D) σ jj i hc Z := by
  let a0 : D i := Classical.arbitrary _
  let e := eI (D := D) σ jj i hc
  let F : PiLp 2 (fun _ : D i => (tau (D := D) σ jj i hc).E) →L[ℂ] PiLp 2 (fun _ : D i => (tau (D := D) σ jj i hc).E) :=
    e.toLinearIsometry.toContinuousLinearMap.comp (Z.comp e.symm.toLinearIsometry.toContinuousLinearMap)
  have hF : ∀ w, F w = e (Z (e.symm w)) := fun _ => rfl
  let A : (tau (D := D) σ jj i hc).E →L[ℂ] (tau (D := D) σ jj i hc).E :=
    ((ContinuousLinearMap.proj a0).comp (PiLp.continuousLinearEquiv 2 ℂ
      (fun _ : D i => (tau (D := D) σ jj i hc).E)).toContinuousLinearMap).comp (F.comp (sg σ jj hc a0))
  have hA : ∀ u, A u = F (sg σ jj hc a0 u) a0 := fun _ => rfl
  have k1 : ∀ a u, F (sg σ jj hc a u) = sg σ jj hc a (A u) := fun a u => by
    have s : sg σ jj hc a u = e (PlaceMatrixOperator σ i (PlaceMatrixUnit σ a a0) (e.symm (sg σ jj hc a0 u))) := by
      ext1 x
      rw [placeEquiv_placeMatrixOperator_matrixUnit]
      simp only [e, LinearIsometryEquiv.apply_symm_apply, singleCoordinate_apply]
      simp
    rw [hF, s, LinearIsometryEquiv.symm_apply_apply, hU]
    ext1 x
    rw [placeEquiv_placeMatrixOperator_matrixUnit, singleCoordinate_apply, hA, hF]
  refine ⟨A, fun g u => ?_, fun c => ?_⟩
  · have s : sg σ jj hc a0 ((tau (D := D) σ jj i hc).ρ g u) = e (PlaceMatrixOperator σ i (DiagonalGroupAction σ jj g) (e.symm (sg σ jj hc a0 u))) := by
      ext1 x
      rw [placeEquiv_placeMatrixOperator_diagonalGroupAction]
      simp only [e, LinearIsometryEquiv.apply_symm_apply, singleCoordinate_apply]
      split_ifs <;> simp
    rw [hA, s, hF, LinearIsometryEquiv.symm_apply_apply, hD, placeEquiv_placeMatrixOperator_diagonalGroupAction, hA, hF]
  · have s : e c = ∑ a, sg σ jj hc a (e c a) := by
      ext1 x
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      simp only [singleCoordinate_apply]
      simp
    have t : e (Z c) = F (e c) := by rw [hF, LinearIsometryEquiv.symm_apply_apply]
    show e (Z c) = cwL (D i) A (e c)
    rw [t]
    conv_lhs => rw [s]
    rw [map_sum]
    simp only [k1]
    ext1 x
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [singleCoordinate_apply, S.RC.coordinatewise_apply]
    simp
end S.PI
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
open UnitaryBaseChange UnitaryTraceFormula S
namespace S.RC
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) {π : UnitaryContinuousRep (GC N)}

def shiftedCentralNormSqApply (π : UnitaryContinuousRep (GC N)) (h : Bool) (k : ℕ) (v : π.E) : π.E :=
  ((-1 : ℂ) ^ k) • gelfandInvariant₂ (DLp π) (!h) true k (gelfandInvariant₂ (DLp π) h false k v)
    - (starRingEnd ℂ (cW w h false k)) • gelfandInvariant₂ (DLp π) h false k v
    - (cW w h false k) • (((-1 : ℂ) ^ k) • gelfandInvariant₂ (DLp π) (!h) true k v)
    + ((starRingEnd ℂ (cW w h false k)) * cW w h false k) • v
def yv (π : UnitaryContinuousRep (GC N)) (v : π.E) : π.E :=
  ((w.cas : ℂ) • v - (∑ i, (SymmetricComplexGL N).DL π ((SymmetricComplexGL N).Y i) ((SymmetricComplexGL N).DL π ((SymmetricComplexGL N).Y i) v) -
    ∑ a, (SymmetricComplexGL N).DL π ((SymmetricComplexGL N).X a) ((SymmetricComplexGL N).DL π ((SymmetricComplexGL N).X a) v)))
  + ∑ h : Bool, ∑ k ∈ Finset.range (N + 1), shiftedCentralNormSqApply w π h k v

theorem Yop_ap₂ (c : CH π δ) (p) : Yop w π c p = yv w π (c p) := by
  simp [Yop, Lap, centralSquareOperator, zC, yv, shiftedCentralNormSqApply]

variable {A : π.E →L[ℂ] π.E} (hA : ∀ g v, A (π.ρ g v) = π.ρ g (A v))
include hA
theorem GV_yv : CommutesOnSmoothVectors A (yv w π) := by
  refine CommutesOnSmoothVectors.add (CommutesOnSmoothVectors.sub (GV_id.smul _) (CommutesOnSmoothVectors.sub (CommutesOnSmoothVectors.sum _ fun i _ => (GV_DL hA _).comp (GV_DL hA _))
    (CommutesOnSmoothVectors.sum _ fun i _ => (GV_DL hA _).comp (GV_DL hA _)))) (CommutesOnSmoothVectors.sum _ fun h _ => CommutesOnSmoothVectors.sum _ fun k _ => ?_)
  exact CommutesOnSmoothVectors.add (CommutesOnSmoothVectors.sub (CommutesOnSmoothVectors.sub (((GV_gel hA _ _ _).comp (GV_gel hA _ _ _)).smul _) ((GV_gel hA _ _ _).smul _))
    (((GV_gel hA _ _ _).smul _).smul _)) (GV_id.smul _)

theorem smoothCochain_coordinatewise {c : CH π δ} (h : SmC π c) : SmC π (cwL _ A c) := fun p x => by
  obtain ⟨F, hF, e⟩ := h p x
  exact ⟨fun a => A (F a), (A.restrictScalars ℝ).contDiff.comp hF, e.mono fun y ey => by
    rw [coordinatewise_apply, ← hA, ey]⟩

theorem Yop_comm_cwL {c : CH π δ} (h : SmC π c) : Yop w π (cwL _ A c) = cwL _ A (Yop w π c) := by
  ext p
  rw [Yop_ap₂, coordinatewise_apply, coordinatewise_apply, Yop_ap₂]
  exact (GV_yv w hA _ (h p)).2

theorem iter_L (M : ℕ) {c : CH π δ} (h : ∀ j ≤ M, SmC π ((Yop w π)^[j] c)) :
    ∀ j ≤ M, (Yop w π)^[j] (cwL _ A c) = cwL _ A ((Yop w π)^[j] c) := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega), Yop_comm_cwL w hA (h j (by omega))]

theorem coordinatewise_mem_equivariantCochains {c : CH π δ} (h : c ∈ CoK w π) : cwL _ A c ∈ CoK w π := fun g hg p => by
  have := congrArg A (h g hg p)
  simp only [map_sum, map_smul, hA] at this
  simpa only [coordinatewise_apply] using this

theorem ad_int : ∀ g v, A.adjoint (π.ρ g v) = π.ρ g (A.adjoint v) := fun g v => by
  refine ext_inner_right ℂ fun u => ?_
  obtain ⟨u, rfl⟩ := (π.ρ g).surjective u
  rw [ContinuousLinearMap.adjoint_inner_left, hA, LinearIsometryEquiv.inner_map_map,
    LinearIsometryEquiv.inner_map_map, ContinuousLinearMap.adjoint_inner_left]
omit hA

theorem inner_coordinatewise_eq_adjoint (A : π.E →L[ℂ] π.E) (c c' : CH π δ) :
    ⟪cwL (CochainIndex N δ) A c, c'⟫_ℂ = ⟪c, cwL (CochainIndex N δ) A.adjoint c'⟫_ℂ := by
  simp only [PiLp.inner_apply, coordinatewise_apply, ContinuousLinearMap.adjoint_inner_right]

theorem isClosed_equivariantCochains : IsClosed ((CoK w π : Submodule ℂ (CH π δ)) : Set (CH π δ)) := by
  have : ((CoK w π : Submodule ℂ (CH π δ)) : Set (CH π δ)) =
      ⋂ g ∈ (SymmetricComplexGL N).K, ⋂ p, {c : CH π δ | ∑ q, kA w g p q • π.ρ g (c q) = c p} := by
    ext c; simp [CoK]
  rw [this]
  refine isClosed_biInter fun g _ => isClosed_iInter fun p => isClosed_eq ?_ (PiLp.continuous_apply 2 _ p)
  refine continuous_finsetSum _ fun q _ => ((π.ρ g).continuous.comp (PiLp.continuous_apply 2 _ q)).const_smul _

end S.RC
open S.RC in
theorem resComm : ResComm := by
  intro N δ _ _ w μ hμ π R hR A hA
  have hs : ∀ x y, ⟪R x, y⟫_ℂ = ⟪x, R y⟫_ℂ := fun x y =>
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hR.sa x y
  have hB := ad_int hA
  have step1 : ∀ v ∈ CoK w π, R (cwL _ A v) = cwL _ A (R v) := by
    intro v hv
    have hu := (CoK w π).sub_mem (hR.inv _ (coordinatewise_mem_equivariantCochains w hA hv)) (coordinatewise_mem_equivariantCochains w hA (hR.inv _ hv))
    refine sub_eq_zero.1 (hR.dn _ hu fun c hc hsm => ?_)
    have h1 : R (c + Yop w π c) = c := hR.res c hc hsm
    have hit := iter_L w hB _ hsm
    have h2 : R (cwL _ A.adjoint (c + Yop w π c)) = cwL _ A.adjoint c := by
      have : cwL _ A.adjoint (c + Yop w π c) = cwL _ A.adjoint c + Yop w π (cwL _ A.adjoint c) := by
        have h0c : SmC π c := hsm 0 (Nat.zero_le _)
        rw [map_add, Yop_comm_cwL w hB h0c]
      rw [this]
      refine hR.res _ (coordinatewise_mem_equivariantCochains w hB hc) fun j hj => ?_
      rw [hit j hj]
      exact smoothCochain_coordinatewise hB (hsm j hj)
    rw [inner_sub_left, hs, inner_coordinatewise_eq_adjoint, h1, inner_coordinatewise_eq_adjoint, hs, h2, sub_self]
  have step2 : ∀ c ∈ (CoK w π)ᗮ, R (cwL _ A c) = cwL _ A (R c) := by
    intro c hc
    have h0 : R c = 0 := hR.perp c fun c' hc' => (Submodule.mem_orthogonal _ _).1 hc c' hc'
    rw [h0, map_zero]
    refine hR.perp _ fun c' hc' => ?_
    have := (Submodule.mem_orthogonal _ _).1 hc _ (coordinatewise_mem_equivariantCochains w hB hc')
    rw [← this]
    have e := inner_coordinatewise_eq_adjoint A.adjoint c' c
    rw [ContinuousLinearMap.adjoint_adjoint] at e
    exact e.symm
  have : CompleteSpace (CoK w π) := (isClosed_equivariantCochains w).completeSpace_coe
  ext1 x
  obtain ⟨a, ha, b, hb, rfl⟩ := (CoK w π).exists_add_mem_mem_orthogonal x
  simp only [ContinuousLinearMap.comp_apply, map_add, step1 a ha, step2 b hb]
end TwistedTraceFormula
end
end
