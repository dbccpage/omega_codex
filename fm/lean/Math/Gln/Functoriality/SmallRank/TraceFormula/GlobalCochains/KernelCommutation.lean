import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalSpectrum.Periodisation
import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.SpectralBound
import Gln.Functoriality.SmallRank.RealGroups.ChainMapKernels.Convolution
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
attribute [local instance] complexPlaceLinearOrder
namespace S
namespace PlaceKernelCommutation
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (d : LatticeDatumChoices E n) {δ : (A0 E n).I → Type}
  [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)] {w : ∀ i, (SymmetricComplexGL (n + 1)).CoefficientSystem (δ i)} {μ : Measure (GC (n + 1))}
theorem fold_comm {α β : Type} (Y : β → β) (f : α → β → β) (l : List α) (h : ∀ a ∈ l, ∀ y, Y (f a y) = f a (Y y)) (y : β) :
    Y (l.foldr f y) = l.foldr f (Y y) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldr_cons]
    rw [h a (by simp), ih fun b hb => h b (by simp [hb])]
theorem iter_comm {β : Type} (Y f : β → β) (h : ∀ y, Y (f y) = f (Y y)) (a : ℕ) (y : β) : Y (f^[a] y) = f^[a] (Y y) :=
  (Function.Semiconj.iterate_right (f := Y) (ga := f) (gb := f) h a) y
theorem exists_clm_eq_placeKernelOperator₂ [μ.IsHaarMeasure] {i : (A0 E n).I} {k : GC (n + 1) → CochainMatrix (n + 1) (δ i)} (hk : Ker (w i) k) :
    ∃ K : GlobalCochainSpace d δ →L[ℂ] GlobalCochainSpace d δ, ∀ c, K c = placeKernelOperator d μ i k c :=
  ⟨Rc d i (BumpSmoothing.opA (piP d δ i) μ hk), fun c => (placeKernelOperator_eq_placeOperator_opA hk c).symm⟩
theorem placeKernelOperator_comm_of_intertwiner [μ.IsHaarMeasure] {i : (A0 E n).I} {k : GC (n + 1) → CochainMatrix (n + 1) (δ i)} (hk : Ker (w i) k)
    {Y : GlobalCochainSpace d δ →L[ℂ] GlobalCochainSpace d δ} (hY : CwG d δ i Y) (c : GlobalCochainSpace d δ) : Y (placeKernelOperator d μ i k c) = placeKernelOperator d μ i k (Y c) :=
  (congrArg Y (placeKernelOperator_eq_placeOperator_opA (d := d) (μ := μ) hk c)).trans ((placeOperator_opA_commute hk hY c).symm.trans (placeKernelOperator_eq_placeOperator_opA (d := d) (μ := μ) hk (Y c)).symm)
theorem eP_placeKernelOperator [μ.IsHaarMeasure] {i : (A0 E n).I} {k : GC (n + 1) → CochainMatrix (n + 1) (δ i)} (hk : Ker (w i) k) (c : GlobalCochainSpace d δ) :
    eP d δ i (placeKernelOperator d μ i k c) = opF μ (piP d δ i) k (eP d δ i c) :=
  (congrArg (eP d δ i) (placeKernelOperator_eq_placeOperator_opA (d := d) (μ := μ) hk c)).trans ((apply_cjE _ _ _).trans (BumpSmoothing.opA_eq_opF _ μ hk _))
theorem placeKernelOperator_convK [μ.IsHaarMeasure] {i : (A0 E n).I} {A B : GC (n + 1) → CochainMatrix (n + 1) (δ i)} (a : Ker (w i) A) (b : Ker (w i) B)
    (c : GlobalCochainSpace d δ) : placeKernelOperator d μ i (kernelConvolution₂ μ A B) c = placeKernelOperator d μ i A (placeKernelOperator d μ i B c) :=
  (eP d δ i).injective ((eP_placeKernelOperator d (RingValuedConvolution.ker_conv μ a b) c).trans ((RingValuedConvolution.opF_convK μ _ a b _).trans
    ((congrArg (opF μ (piP d δ i) A) (eP_placeKernelOperator d b c).symm).trans (eP_placeKernelOperator d a _).symm)))
theorem kInvariantAtPlace_placeKernelOperator [μ.IsHaarMeasure] {i j : (A0 E n).I} (hij : j ≠ i) {k : GC (n + 1) → CochainMatrix (n + 1) (δ j)} (hk : Ker (w j) k)
    {c : GlobalCochainSpace d δ} (h : IsKInvariantAtPlace d w i c) : IsKInvariantAtPlace d w i (placeKernelOperator d μ j k c) := by
  refine (isKInvariantAtPlace_iff d).2 fun g hg => ?_
  exact (placeKernelOperator_comm_of_intertwiner d hk (CwG_Bop_of_comm d hij.symm (kM_comm_rho_jP d w hij.symm g)) c).trans (congrArg (placeKernelOperator d μ j k) ((isKInvariantAtPlace_iff d).1 h g hg))
theorem isKInvariantAtPlace_fold [μ.IsHaarMeasure] (B : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (δ i)) (hB : ∀ i, Ker (w i) (B i)) (i : (A0 E n).I)
    (l : List (A0 E n).I) (hl : i ∈ l) (hn : l.Nodup) (c : GlobalCochainSpace d δ) :
    IsKInvariantAtPlace d w i (l.foldr (fun i y => placeKernelOperator d μ i (B i) y) c) := by
  induction l with
  | nil => simp at hl
  | cons a t ih =>
    simp only [List.foldr_cons]
    by_cases e : a = i
    · subst e
      have e := placeKernelOperator_eq_placeOperator_opA (d := d) (μ := μ) (hB a) (t.foldr (fun i y => placeKernelOperator d μ i (B i) y) c)
      rw [e]
      exact kInvariantAtPlace_placeOperator_opA (hB a) _
    · have : i ∈ t := by simpa [Ne.symm e] using hl
      exact kInvariantAtPlace_placeKernelOperator d e (hB a) (ih this hn.of_cons)
end PlaceKernelCommutation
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
attribute [local instance] complexPlaceLinearOrder
namespace S
namespace PlaceKernelCommutation
theorem op_lt {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [SecondCountableTopology G]
    [BorelSpace G] (π : UnitaryContinuousRep G) (μ : Measure G) [μ.IsMulLeftInvariant] {a : G → ℂ} (b : G) (h : ∀ y, a (b * y) = a y) (v : π.E) :
    π.ρ b (SimpleTraceFormula.Op π μ a v) = SimpleTraceFormula.Op π μ a v := by
  by_cases ha : Integrable a μ
  · rw [CochainOperators.op_ap π μ ha, ← π.L_apply, ← (π.L b).integral_comp_comm (π.op_int ha v),
      ← integral_mul_left_eq_self (fun y => a y • π.ρ y v) b]
    refine integral_congr_ae (.of_forall fun y => ?_)
    show π.L b (a y • π.ρ y v) = a (b * y) • π.ρ (b * y) v
    rw [h, UnitaryContinuousRep.mul, map_smul, π.L_apply]
  · simp [CochainOperators.op_zero π μ ha]
theorem rho_sub {G : Type} [Group G] [TopologicalSpace G] (π : UnitaryContinuousRep G) (g : G) (u v : π.E) :
    π.ρ g u - π.ρ g v = π.ρ g (u - v) := (map_sub (π.ρ g) u v).symm
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (d : LatticeDatumChoices E n) {δ : (A0 E n).I → Type}
  [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)] {w : ∀ i, (SymmetricComplexGL (n + 1)).CoefficientSystem (δ i)} {μ : Measure (GC (n + 1))}
theorem isCuspidalProjection_cwL_Qc : IsCuspidalProjection d (cwL (IxC E n δ) (CuspidalProjection d)) := by
  have mem : ∀ v, CuspidalProjection d v ∈ cuspidalL2Submodule d := fun v => Submodule.starProjection_apply_mem _ _
  have fix : ∀ v, v ∈ cuspidalL2Submodule d → CuspidalProjection d v = v := fun v hv => Submodule.starProjection_eq_self_iff.2 hv
  refine ⟨fun c p => mem _, fun c hc => ?_, fun c => ?_⟩
  · ext1 p
    exact fix _ (hc p)
  · refine (mem_orth d).2 fun p => ?_
    show CuspidalProjection d (c p - CuspidalProjection d (c p)) = 0
    rw [map_sub, fix _ (mem _), sub_self]
theorem cwG_cwL_cuspidalProjection (i : (A0 E n).I) : CwG d δ i (cwL (IxC E n δ) (CuspidalProjection d)) := cwG_cwL_of_commute d fun g v => Qc_comm d _ v
theorem qc_fin (φ : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ) (x : GlobalCochainSpace d δ) :
    cwL (IxC E n δ) (CuspidalProjection d) (opFin d δ φ x) = opFin d δ φ (cwL (IxC E n δ) (CuspidalProjection d) x) := by
  have := d.lgF
  ext1 p
  exact CochainOperators.integratedOperator_comm_of_commute (L2f d) d.μf (CuspidalProjection d) φ (x p) fun y => Qc_comm d _ _
theorem foldr_placeKernelOperator_comm [μ.IsHaarMeasure] (B : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (δ i)) (hB : ∀ i, Ker (w i) (B i))
    {Y : GlobalCochainSpace d δ →L[ℂ] GlobalCochainSpace d δ} (hY : ∀ i, CwG d δ i Y) (l : List (A0 E n).I) (y : GlobalCochainSpace d δ) :
    Y (l.foldr (fun i y => placeKernelOperator d μ i (B i) y) y) = l.foldr (fun i y => placeKernelOperator d μ i (B i) y) (Y y) :=
  fold_comm Y _ l (fun i _ y => placeKernelOperator_comm_of_intertwiner d (hB i) (hY i) y) y
theorem foldr_iterate_placeKernelOperator_comm [μ.IsHaarMeasure] (B : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (δ i)) (hB : ∀ i, Ker (w i) (B i)) (a : ℕ)
    {Y : GlobalCochainSpace d δ →L[ℂ] GlobalCochainSpace d δ} (hY : ∀ i, CwG d δ i Y) (l : List (A0 E n).I) (y : GlobalCochainSpace d δ) :
    Y (l.foldr (fun i y => (placeKernelOperator d μ i (B i))^[a] y) y) = l.foldr (fun i y => (placeKernelOperator d μ i (B i))^[a] y) (Y y) :=
  fold_comm Y _ l (fun i _ y => iter_comm Y _ (fun y => placeKernelOperator_comm_of_intertwiner d (hB i) (hY i) y) a y) y
theorem fold_J [μ.IsHaarMeasure] (J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)) (φ : SimpleTraceFormula.GF E (n + 1) → ℂ)
    (hφ : ∀ j : SimpleTraceFormula.GF E (n + 1), (∀ w, SimpleTraceFormula.cp w j ∈ J w) → ∀ x, φ (j * x) = φ x)
    (B : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (δ i)) (hB : ∀ i, Ker (w i) (B i)) (l : List (A0 E n).I) (x : GlobalCochainSpace d δ) :
    l.foldr (fun i y => placeKernelOperator d μ i (B i) y) (opFin d δ (φ ∘ e0 E (n + 1)) x) ∈ LevelInvariantGlobalCochains d δ J := by
  intro j hj p
  have := d.lgF
  have := d.hf
  have hY : ∀ i, CwG d δ i (cwL (IxC E n δ) (FiniteAdelicUnitary d ((e0 E (n + 1)).symm j))) :=
    fun i => cwG_cwL_of_commute d fun g v => Ub_comm_rho_jP d _ i g v
  have e := foldr_placeKernelOperator_comm (μ := μ) d B hB hY l (opFin d δ (φ ∘ e0 E (n + 1)) x)
  have e2 : cwL (IxC E n δ) (FiniteAdelicUnitary d ((e0 E (n + 1)).symm j)) (opFin d δ (φ ∘ e0 E (n + 1)) x) = opFin d δ (φ ∘ e0 E (n + 1)) x := by
    ext1 q
    refine op_lt (L2f d) d.μf _ (fun y => ?_) (x q)
    show φ (e0 E (n + 1) (_ * y)) = φ (e0 E (n + 1) y)
    rw [map_mul, (e0 E (n + 1)).apply_symm_apply]
    exact hφ j hj _
  rw [e2] at e
  exact congrArg (fun c : GlobalCochainSpace d δ => c p) e
theorem sub_inv (J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)) {x : GlobalCochainSpace d δ} (h1 : x ∈ KInvariantGlobalCochains d w) (h2 : x ∈ LevelInvariantGlobalCochains d δ J) :
    x - cwL (IxC E n δ) (CuspidalProjection d) x ∈ KInvariantGlobalCochains d w ∧ x - cwL (IxC E n δ) (CuspidalProjection d) x ∈ LevelInvariantGlobalCochains d δ J := by
  have e : x - cwL (IxC E n δ) (CuspidalProjection d) x = cwL (IxC E n δ) (ContinuousLinearMap.id ℂ _ - CuspidalProjection d) x := by
    ext1 p
    rfl
  constructor
  · rw [e]
    intro i
    have hh : IsKInvariantAtPlace d w i x := h1 i
    refine kInvariantAtPlace_cwL d (T := ContinuousLinearMap.id ℂ _ - CuspidalProjection d) (fun g v => ?_) hh
    have q := Qc_comm d (jP d i g) v
    show (L2A d).ρ (jP d i g) v - CuspidalProjection d ((L2A d).ρ (jP d i g) v) = (L2A d).ρ (jP d i g) (v - CuspidalProjection d v)
    exact (congrArg (fun u => (L2A d).ρ (jP d i g) v - u) q).trans (rho_sub (L2A d) _ _ _)
  · intro j hj p
    have a := h2 j hj p
    have a2 : (L2f d).ρ ((e0 E (n + 1)).symm j) (CuspidalProjection d (x p)) = CuspidalProjection d (x p) :=
      (Qc_comm d (Glob.j2 d.g ((e0 E (n + 1)).symm j)) (x p)).symm.trans (congrArg (CuspidalProjection d) a)
    show (L2f d).ρ ((e0 E (n + 1)).symm j) (x p - CuspidalProjection d (x p)) = x p - CuspidalProjection d (x p)
    exact (rho_sub (L2f d) _ _ _).symm.trans (congrArg₂ (fun u v => u - v) a a2)
end PlaceKernelCommutation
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
attribute [local instance] complexPlaceLinearOrder
namespace S
namespace PlaceKernelCommutation
theorem ker_iterate_convK {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] {w : (SymmetricComplexGL N).CoefficientSystem δ} (μ : Measure (GC N)) [μ.IsHaarMeasure]
    {A : GC N → CochainMatrix N δ} (a : Ker w A) (k : ℕ) : Ker w ((fun A' => kernelConvolution₂ μ A A')^[k] A) := by
  induction k with
  | zero => exact a
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact RingValuedConvolution.ker_conv μ a ih
theorem fold_arg {α β : Type} (f : α → β → β) (l : List α) {y z : β} (h : y = z) : l.foldr f y = l.foldr f z := by rw [h]
theorem fold_congr {α β : Type} {f g : α → β → β} (l : List α) (h : ∀ a b, f a b = g a b) (y : β) :
    l.foldr f y = l.foldr g y := by
  have : f = g := funext fun a => funext fun b => h a b
  rw [this]
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (d : LatticeDatumChoices E n) {δ : (A0 E n).I → Type}
  [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)] {w : ∀ i, (SymmetricComplexGL (n + 1)).CoefficientSystem (δ i)} {μ : Measure (GC (n + 1))}
theorem exists_clm_eq_foldr (f : (A0 E n).I → GlobalCochainSpace d δ → GlobalCochainSpace d δ) (l : List (A0 E n).I)
    (h : ∀ a, ∃ K : GlobalCochainSpace d δ →L[ℂ] GlobalCochainSpace d δ, ∀ c, K c = f a c) (T : GlobalCochainSpace d δ →L[ℂ] GlobalCochainSpace d δ) :
    ∃ A : GlobalCochainSpace d δ →L[ℂ] GlobalCochainSpace d δ, ∀ c, A c = l.foldr f (T c) := by
  induction l with
  | nil => exact ⟨T, fun _ => rfl⟩
  | cons a t ih =>
    obtain ⟨A, hA⟩ := ih
    have ha := h a
    obtain ⟨K, hK⟩ := ha
    exact ⟨K.comp A, fun c => (hK (A c)).trans (congrArg (f a) (hA c))⟩
theorem exists_clm_eq_iterate (f : GlobalCochainSpace d δ → GlobalCochainSpace d δ) (h : ∃ K : GlobalCochainSpace d δ →L[ℂ] GlobalCochainSpace d δ, ∀ c, K c = f c) (a : ℕ) :
    ∃ K : GlobalCochainSpace d δ →L[ℂ] GlobalCochainSpace d δ, ∀ c, K c = f^[a] c := by
  obtain ⟨K, hK⟩ := h
  induction a with
  | zero => exact ⟨ContinuousLinearMap.id ℂ _, fun _ => rfl⟩
  | succ a ih =>
    obtain ⟨A, hA⟩ := ih
    exact ⟨A.comp K, fun c => (hA (K c)).trans (congrArg (f^[a]) (hK c))⟩
theorem exists_clm_comm_cuspidalProjection_mem_invariants [μ.IsHaarMeasure] (J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)) (φ : SimpleTraceFormula.GF E (n + 1) → ℂ)
    (hφ : ∀ j : SimpleTraceFormula.GF E (n + 1), (∀ w, SimpleTraceFormula.cp w j ∈ J w) → ∀ x, φ (j * x) = φ x)
    (B : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (δ i)) (hB : ∀ i, Ker (w i) (B i)) :
    ∃ AR : GlobalCochainSpace d δ →L[ℂ] GlobalCochainSpace d δ, opB d μ B (φ ∘ e0 E (n + 1)) AR ∧
      (∀ x, cwL (IxC E n δ) (CuspidalProjection d) (AR x) = AR (cwL (IxC E n δ) (CuspidalProjection d) x)) ∧
      ∀ x, AR x ∈ KInvariantGlobalCochains d w ∧ AR x ∈ LevelInvariantGlobalCochains d δ J := by
  have hf := exists_clm_eq_foldr d (fun i y => placeKernelOperator d μ i (B i) y) (Finset.univ.sort (· ≤ ·))
    (fun i => exists_clm_eq_placeKernelOperator₂ d (hB i)) (opFin d δ (φ ∘ e0 E (n + 1)))
  obtain ⟨AR, hAR⟩ := hf
  have nd : (Finset.univ.sort (· ≤ ·) : List (A0 E n).I).Nodup := Finset.sort_nodup _ _
  refine ⟨AR, hAR, fun x => ?_, fun x => ⟨fun i => ?_, ?_⟩⟩
  · exact (congrArg (cwL (IxC E n δ) (CuspidalProjection d)) (hAR x)).trans ((foldr_placeKernelOperator_comm (μ := μ) d B hB (cwG_cwL_cuspidalProjection d) _ _).trans
      ((fold_arg _ _ (qc_fin d _ x)).trans (hAR _).symm))
  · exact (congrArg (IsKInvariantAtPlace d w i) (hAR x)).mpr (isKInvariantAtPlace_fold d B hB i _ ((Finset.mem_sort _).2 (Finset.mem_univ i)) nd _)
  · exact (congrArg (fun z => z ∈ LevelInvariantGlobalCochains d δ J) (hAR x)).mpr (fold_J d J φ hφ B hB _ x)
theorem exists_clm_eq_Uop_preserves_cuspidal [μ.IsHaarMeasure] (ψ : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ) (S : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (δ i))
    (hS : ∀ i, Ker (w i) (S i)) (a : ℕ) :
    ∃ Ucl : GlobalCochainSpace d δ →L[ℂ] GlobalCochainSpace d δ, (∀ x, Ucl x = Uop d μ S a (opFin d δ ψ) x) ∧ ∀ x ∈ cuspidalCochains d δ, Ucl x ∈ cuspidalCochains d δ := by
  have hf := exists_clm_eq_foldr d (fun i y => (placeKernelOperator d μ i (S i))^[a] y) (Finset.univ.sort (· ≤ ·))
    (fun i => exists_clm_eq_iterate d _ (exists_clm_eq_placeKernelOperator₂ d (hS i)) a) (opFin d δ ψ)
  obtain ⟨Ucl, hU⟩ := hf
  refine ⟨Ucl, hU, fun x hx => ?_⟩
  have hPc := isCuspidalProjection_cwL_Qc (δ := δ) d
  have e : cwL (IxC E n δ) (CuspidalProjection d) (Ucl x) = Ucl x :=
    (congrArg (cwL (IxC E n δ) (CuspidalProjection d)) (hU x)).trans ((foldr_iterate_placeKernelOperator_comm (μ := μ) d S hS a (cwG_cwL_cuspidalProjection d) _ _).trans
      ((fold_arg _ _ ((qc_fin d _ x).trans (congrArg (opFin d δ ψ) (hPc.2.1 x hx)))).trans (hU x).symm))
  exact (congrArg (fun z => z ∈ cuspidalCochains d δ) e).mp (hPc.1 _)
theorem exists_eq_foldr_placeKernelOperator_opFin [μ.IsHaarMeasure] (ψ : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ) (A K : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (δ i))
    (hA : ∀ i, Ker (w i) (A i)) (hK : ∀ i, Ker (w i) (K i)) :
    ∃ Am : GlobalCochainSpace d δ →L[ℂ] GlobalCochainSpace d δ, opB d μ (fun i => kernelConvolution₂ μ (A i) (K i)) ψ Am ∧
      ∀ x, Am x = (Finset.univ.sort (· ≤ ·)).foldr (fun i y => placeKernelOperator d μ i (A i) (placeKernelOperator d μ i (K i) y)) (opFin d δ ψ x) := by
  have hf := exists_clm_eq_foldr d (fun i y => placeKernelOperator d μ i (kernelConvolution₂ μ (A i) (K i)) y) (Finset.univ.sort (· ≤ ·))
    (fun i => exists_clm_eq_placeKernelOperator₂ d (RingValuedConvolution.ker_conv μ (hA i) (hK i))) (opFin d δ ψ)
  obtain ⟨Am, hAm⟩ := hf
  exact ⟨Am, hAm, fun x => (hAm x).trans (fold_congr _ (fun i y => placeKernelOperator_convK d (hA i) (hK i) y) _)⟩
end PlaceKernelCommutation
open PlaceKernelCommutation in
theorem boundedOperatorCommutations_holds : BoundedOperatorCommutations := by
  intro E _ _ n d l μ hμ hs hUn J hJ V u φ huV hSp hVJ hu hφ P c S Φ' Φ'' ηS a hS h' h''
  have := hμ
  have kS : ∀ i, Ker (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) (S i) := fun i => (hS i).2.1.1
  have k1 : ∀ i, Ker (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) (Φ' i) := fun i => (h' i).1.1
  have k2 : ∀ i, Ker (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) (Φ'' i) := fun i => (h'' i).1.1
  have kA : ∀ i, Ker (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) (kernelConvolution₂ μ (S i) (Φ'' i)) := fun i => RingValuedConvolution.ker_conv μ (kS i) (k2 i)
  have hA := exists_clm_comm_cuspidalProjection_mem_invariants (μ := μ) d J φ (fun j hj x => (hφ.inv j hj x).1) _ kA
  obtain ⟨AR, a1, a2, a3⟩ := hA
  have hU := exists_clm_eq_Uop_preserves_cuspidal (μ := μ) d (hkP d J V P) S kS a
  obtain ⟨Ucl, u1, u2⟩ := hU
  refine ⟨cwL _ (CuspidalProjection d), AR, Ucl, isCuspidalProjection_cwL_Qc d, kA, a1, u1, a2, u2, a3, fun x h1 h2 => sub_inv d J h1 h2, fun m => ?_⟩
  exact exists_eq_foldr_placeKernelOperator_opFin (μ := μ) d _ Φ' _ k1 (fun i => RingValuedConvolution.ker_conv μ (ker_iterate_convK μ (kS i) _) (k2 i))
end S
end TwistedTraceFormula
end
end
