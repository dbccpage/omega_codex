import Gln.Functoriality.SmallRank.HarmonicAnalysis.Regularity.RegularRepresentationPairing
import Gln.Functoriality.SmallRank.TraceFormula.GlobalCochains.ApproximateIdentity
import Gln.Functoriality.SmallRank.LieTheory.PerelomovPopov.GelfandWords
import Gln.Functoriality.SmallRank.RealGroups.GelfandInvariants.ModulusOfContinuity
import Gln.Functoriality.SmallRank.RealGroups.ChainMapKernels.LinearCombinations
import Gln.Functoriality.SmallRank.RealGroups.GelfandInvariants.FunctionalCalculus
section
open scoped InnerProductSpace NumberField Matrix Topology Classical Matrix.Norms.Operator
open NumberField MeasureTheory Filter LocalHarmonicAnalysis
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace S
open UnitaryBaseChange UnitaryTraceFormula
attribute [local instance] complexPlaceLinearOrder
namespace CommutingOperatorFamily
open TwistedTraceFormula.ChainKernelAnalysis
theorem pairs {I X Op ι : Type} (ev : Op → X → X) (P Cw : I → Op → Prop)
    (hcm : ∀ i Z Y, P i Z → Cw i Y → ∀ c, ev Z (ev Y c) = ev Y (ev Z c))
    (hcw : ∀ i j Z, P j Z → i ≠ j → Cw i Z) (K Ks : ι → Op) (pl : ι → Option I) (C : Set X)
    (hP : ∀ a i, pl a = some i → P i (K a) ∧ P i (Ks a))
    (hG : ∀ a, pl a = none → ∀ i, Cw i (K a) ∧ Cw i (Ks a))
    (hN : ∀ a b, pl a = none → pl b = none → ∀ c ∈ C, ev (K a) (ev (K b) c) = ev (K b) (ev (K a) c) ∧
      ev (K a) (ev (Ks b) c) = ev (Ks b) (ev (K a) c))
    (hS : ∀ a b i, pl a = some i → pl b = some i → ∀ c ∈ C, ev (K a) (ev (K b) c) = ev (K b) (ev (K a) c) ∧
      ev (K a) (ev (Ks b) c) = ev (Ks b) (ev (K a) c))
    (a b : ι) (c : X) (hc : c ∈ C) : ev (K a) (ev (K b) c) = ev (K b) (ev (K a) c) ∧
      ev (K a) (ev (Ks b) c) = ev (Ks b) (ev (K a) c) := by
  obtain ea | ⟨i, ea⟩ := Option.eq_none_or_eq_some (pl a)
  · obtain eb | ⟨j, eb⟩ := Option.eq_none_or_eq_some (pl b)
    · exact hN a b ea eb c hc
    · have h1 := hG a ea j
      have h2 := hP b j eb
      exact ⟨(hcm _ _ _ h2.1 h1.1 c).symm, (hcm _ _ _ h2.2 h1.1 c).symm⟩
  · obtain eb | ⟨j, eb⟩ := Option.eq_none_or_eq_some (pl b)
    · have h1 := hG b eb i
      have h2 := hP a i ea
      exact ⟨hcm _ _ _ h2.1 h1.1 c, hcm _ _ _ h2.1 h1.2 c⟩
    · by_cases e : i = j
      · subst e; exact hS a b i ea eb c hc
      · have h1 := hP b j eb
        have h2 := hP a i ea
        exact ⟨hcm _ _ _ h2.1 (hcw _ _ _ h1.1 e) c, hcm _ _ _ h2.1 (hcw _ _ _ h1.2 e) c⟩
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (d : LatticeDatumChoices E n) {δ : (A0 E n).I → Type}
  [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)] (w : ∀ i, (SymmetricComplexGL (n + 1)).CoefficientSystem (δ i)) (μ : Measure (GC (n + 1)))
section lk
variable [μ.IsHaarMeasure] {i : (A0 E n).I} {k k' : GC (n + 1) → CochainMatrix (n + 1) (δ i)}
def PlaceKernelOperator₃ (hk : Ker (w i) k) : GlobalCochainSpace d δ →L[ℂ] GlobalCochainSpace d δ := Rc d i (BumpSmoothing.opA (piP d δ i) μ hk)
variable {d w μ}
theorem liftedKernel_at_place (hk : Ker (w i) k) (c : GlobalCochainSpace d δ) :
    eP d δ i (PlaceKernelOperator₃ d w μ hk c) = opF μ (piP d δ i) k (eP d δ i c) := by
  exact (apply_cjE (eP d δ i) (BumpSmoothing.opA (piP d δ i) μ hk) c).trans (BumpSmoothing.opA_eq_opF _ μ hk _)
theorem liftedKernel_apply (hk : Ker (w i) k) (c : GlobalCochainSpace d δ) : PlaceKernelOperator₃ d w μ hk c = placeKernelOperator d μ i k c := by
  exact (eP d δ i).injective ((liftedKernel_at_place hk c).trans (c1 d δ i μ k (BumpSmoothing.ker_int μ hk) c).symm)
theorem liftedKernel_congr (hk : Ker (w i) k) (hk' : Ker (w i) k') (e : k = k') : PlaceKernelOperator₃ d w μ hk = PlaceKernelOperator₃ d w μ hk' := by
  subst e; rfl
theorem star_liftedKernel (hk : Ker (w i) k) : star (PlaceKernelOperator₃ d w μ hk) = PlaceKernelOperator₃ d w μ (Ker_kS hk) := by
  have e : BumpSmoothing.opA (piP d δ i) μ (Ker_kS hk) = star (BumpSmoothing.opA (piP d δ i) μ hk) := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    refine (ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y => ?_
    refine (congrArg (fun z => ⟪z, y⟫_ℂ) (BumpSmoothing.opA_eq_opF _ μ (Ker_kS hk) x)).trans ?_
    refine Eq.trans ?_ (congrArg (fun z => ⟪x, z⟫_ℂ) (BumpSmoothing.opA_eq_opF _ μ hk y)).symm
    have := inner_opF_left_eq_inner_opF_kS μ (Ker_kS hk) x y
    rwa [CommutingOperatorFamily.kernelAdjoint_involutive] at this
  exact ((cjE (eP d δ i)).map_star' (BumpSmoothing.opA (piP d δ i) μ hk)).symm.trans (congrArg (cjE (eP d δ i)) e.symm)
theorem liftedKernel_comm {a b : GC (n + 1) → CochainMatrix (n + 1) (δ i)} (ha : Ker (w i) a) (hb : Ker (w i) b) {c : GlobalCochainSpace d δ}
    (h : opF μ (piP d δ i) a (opF μ (piP d δ i) b (eP d δ i c)) =
      opF μ (piP d δ i) b (opF μ (piP d δ i) a (eP d δ i c))) :
    PlaceKernelOperator₃ d w μ ha (PlaceKernelOperator₃ d w μ hb c) = PlaceKernelOperator₃ d w μ hb (PlaceKernelOperator₃ d w μ ha c) := by
  refine (eP d δ i).injective ?_
  exact (liftedKernel_at_place ha (PlaceKernelOperator₃ d w μ hb c)).trans ((congrArg _ (liftedKernel_at_place hb c)).trans (h.trans
    ((congrArg _ (liftedKernel_at_place ha c)).symm.trans (liftedKernel_at_place hb (PlaceKernelOperator₃ d w μ ha c)).symm)))
theorem resolvent_LK_comm {R : GlobalCochainSpace d δ →L[ℂ] GlobalCochainSpace d δ} (hR : IsGlobalResolventAtPlace d w μ i R) (hk : Ker (w i) k) {c : GlobalCochainSpace d δ}
    (hc : IsKInvariantAtPlace d w i c) : R (PlaceKernelOperator₃ d w μ hk c) = PlaceKernelOperator₃ d w μ hk (R c) := by
  obtain ⟨π, e, R', h1, h2, hR', hRe⟩ := hR
  have hi := BumpSmoothing.ker_int μ hk
  have e2 : ∀ x, e (R x) = R' (e x) := fun x => (congrArg e (hRe x)).trans (e.apply_symm_apply _)
  have a1 : R (placeKernelOperator d μ i k c) = placeKernelOperator d μ i k (R c) := e.injective ((e2 _).trans ((congrArg R' (h1 k hi c)).trans
    ((hR'.comm k hk _ ((h2 c).1 hc)).trans ((congrArg (opF μ π k) (e2 c)).symm.trans (h1 k hi (R c)).symm))))
  exact (congrArg R (liftedKernel_apply hk c)).trans (a1.trans (liftedKernel_apply hk (R c)).symm)
end lk
structure PlaceOperator (i : (A0 E n).I) (Z : GlobalCochainSpace d δ →L[ℂ] GlobalCochainSpace d δ) : Prop where
  cm : ∀ Y, CwG d δ i Y → ∀ c, Z (Y c) = Y (Z c)
  ck : ∀ c, IsKInvariantAtPlace d w i c → IsKInvariantAtPlace d w i (Z c)
  cw : ∀ j, j ≠ i → CwG d δ j Z
variable {d w μ}
theorem placeOperator_LK [μ.IsHaarMeasure] (hμ : μ.IsHaarMeasure) {i : (A0 E n).I} {k : GC (n + 1) → CochainMatrix (n + 1) (δ i)} (hk : Ker (w i) k) :
    PlaceOperator d w i (PlaceKernelOperator₃ d w μ hk) := by
  refine ⟨fun Y hY c => placeOperator_opA_commute hk hY c, fun c _ => ?_, fun j hj => ?_⟩
  · refine (c2 d δ i (w i) _).2 ?_
    rw [liftedKernel_at_place]
    exact BumpSmoothing.opF_mem_CoK _ μ hk _
  · obtain ⟨A, hA, h⟩ := c3 d δ j μ hμ hj.symm (w i) k hk
    exact ⟨A, hA, fun c => by rw [liftedKernel_apply]; exact h c⟩
theorem placeOperator_of_resolvent (hμ : μ.IsHaarMeasure) {i : (A0 E n).I} {R : GlobalCochainSpace d δ →L[ℂ] GlobalCochainSpace d δ} (hR : IsGlobalResolventAtPlace d w μ i R) :
    PlaceOperator d w i R :=
  ⟨fun Y hY c => ApproximateIdentityCommutant.resolvent_commute_intertwinerLift hμ hR hY c, fun c hc => ApproximateIdentityCommutant.resolvent_kInvariantAtPlace hR hc, fun j hj => ApproximateIdentityCommutant.intertwinerLift_of_resolvent_of_ne hμ hj.symm hR⟩
end CommutingOperatorFamily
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
namespace S
open UnitaryBaseChange UnitaryTraceFormula
attribute [local instance] complexPlaceLinearOrder
namespace CommutingOperatorFamily
open TwistedTraceFormula.ChainKernelAnalysis
theorem pairsG {I P L X Op : Type} (ev : Op → X → X) (PP Cw : I → Op → Prop)
    (hcm : ∀ i Z Y, PP i Z → Cw i Y → ∀ c, ev Z (ev Y c) = ev Y (ev Z c))
    (hcw : ∀ i j Z, PP j Z → i ≠ j → Cw i Z) (R : I → Op) (T Ts : P → Op) (q : I → Op) (z zs : I → L → Op) (C : Set X)
    (pR : ∀ i, PP i (R i)) (pq : ∀ i, PP i (q i)) (pz : ∀ i t, PP i (z i t)) (ps : ∀ i t, PP i (zs i t))
    (hT : ∀ p i, Cw i (T p) ∧ Cw i (Ts p))
    (hTT : ∀ p q, ∀ c ∈ C, ev (T p) (ev (T q) c) = ev (T q) (ev (T p) c) ∧ ev (T p) (ev (Ts q) c) = ev (Ts q) (ev (T p) c))
    (gq : ∀ i, ∀ c ∈ C, ev (R i) (ev (q i) c) = ev (q i) (ev (R i) c))
    (gz : ∀ i t, ∀ c ∈ C, ev (R i) (ev (z i t) c) = ev (z i t) (ev (R i) c))
    (gs : ∀ i t, ∀ c ∈ C, ev (R i) (ev (zs i t) c) = ev (zs i t) (ev (R i) c))
    (qz : ∀ i t, ∀ c ∈ C, ev (q i) (ev (z i t) c) = ev (z i t) (ev (q i) c))
    (qs : ∀ i t, ∀ c ∈ C, ev (q i) (ev (zs i t) c) = ev (zs i t) (ev (q i) c))
    (zz : ∀ i t t', ∀ c ∈ C, ev (z i t) (ev (z i t') c) = ev (z i t') (ev (z i t) c))
    (zs' : ∀ i t t', ∀ c ∈ C, ev (z i t) (ev (zs i t') c) = ev (zs i t') (ev (z i t) c))
    (a b : (I ⊕ P) ⊕ (I ⊕ (I × L))) (c : X) (hc : c ∈ C) :
    ev (Sum.elim (Sum.elim R T) (Sum.elim q fun t => z t.1 t.2) a) (ev (Sum.elim (Sum.elim R T) (Sum.elim q fun t => z t.1 t.2) b) c) =
      ev (Sum.elim (Sum.elim R T) (Sum.elim q fun t => z t.1 t.2) b) (ev (Sum.elim (Sum.elim R T) (Sum.elim q fun t => z t.1 t.2) a) c) ∧
    ev (Sum.elim (Sum.elim R T) (Sum.elim q fun t => z t.1 t.2) a) (ev (Sum.elim (Sum.elim R Ts) (Sum.elim q fun t => zs t.1 t.2) b) c) =
      ev (Sum.elim (Sum.elim R Ts) (Sum.elim q fun t => zs t.1 t.2) b) (ev (Sum.elim (Sum.elim R T) (Sum.elim q fun t => z t.1 t.2) a) c) := by
  refine pairs ev PP Cw hcm hcw _ _
    (Sum.elim (Sum.elim some fun _ => none) (Sum.elim some fun t => some t.1)) C ?_ ?_ ?_ ?_ a b c hc
  · rintro ((i | p) | (i | ⟨i, t⟩)) j e
    · obtain rfl : i = j := Option.some.inj e
      exact ⟨pR i, pR i⟩
    · simp only [Sum.elim_inl, Sum.elim_inr, reduceCtorEq] at e
    · obtain rfl : i = j := Option.some.inj e
      exact ⟨pq i, pq i⟩
    · obtain rfl : i = j := Option.some.inj e
      exact ⟨pz i t, ps i t⟩
  · rintro ((i | p) | (i | ⟨i, t⟩)) e j
    · simp only [Sum.elim_inl, Sum.elim_inr, reduceCtorEq] at e
    · exact hT p j
    · simp only [Sum.elim_inl, Sum.elim_inr, reduceCtorEq] at e
    · simp only [Sum.elim_inl, Sum.elim_inr, reduceCtorEq] at e
  · rintro ((i | p) | (i | ⟨i, t⟩)) ((j | q') | (j | ⟨j, t'⟩)) ea eb c hc
    all_goals simp only [Sum.elim_inl, Sum.elim_inr, reduceCtorEq] at ea eb
    exact hTT p q' c hc
  · rintro ((i | p) | (i | ⟨i, t⟩)) ((j | q') | (j | ⟨j, t'⟩)) x ea eb c hc
    all_goals simp only [Sum.elim_inl, Sum.elim_inr, reduceCtorEq, Option.some.injEq] at ea eb
    all_goals (subst ea; subst eb)
    · exact ⟨rfl, rfl⟩
    · exact ⟨gq _ c hc, gq _ c hc⟩
    · exact ⟨gz _ _ c hc, gs _ _ c hc⟩
    · exact ⟨(gq _ c hc).symm, (gq _ c hc).symm⟩
    · exact ⟨rfl, rfl⟩
    · exact ⟨qz _ _ c hc, qs _ _ c hc⟩
    · exact ⟨(gz _ _ c hc).symm, (gz _ _ c hc).symm⟩
    · exact ⟨(qz _ _ c hc).symm, (qz _ _ c hc).symm⟩
    · exact ⟨zz _ _ _ c hc, zs' _ _ _ c hc⟩
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} {d : LatticeDatumChoices E n} {δ : (A0 E n).I → Type}
  [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)] {w : ∀ i, (SymmetricComplexGL (n + 1)).CoefficientSystem (δ i)} {μ : Measure (GC (n + 1))}
  [μ.IsHaarMeasure] {Q : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (δ i)} {zQ : ∀ i, Bool → ℕ → GC (n + 1) → CochainMatrix (n + 1) (δ i)}
abbrev IxF (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (P : Type) :=
  ((A0 E n).I ⊕ P) ⊕ ((A0 E n).I ⊕ ((A0 E n).I × Bool × Fin (n + 2)))
def plF (P : Type) : IxF E n P → Option (A0 E n).I :=
  Sum.elim (Sum.elim some fun _ => none) (Sum.elim some fun t => some t.1)
variable (μ) in
def CommutingOperatorFamily₃ {P : Type} (hQ : ∀ i, Ker (w i) (Q i)) (hz : ∀ i h k, Ker (w i) (zQ i h k))
    (R : (A0 E n).I → GlobalCochainSpace d δ →L[ℂ] GlobalCochainSpace d δ) (T : P → GlobalCochainSpace d δ →L[ℂ] GlobalCochainSpace d δ) : IxF E n P → GlobalCochainSpace d δ →L[ℂ] GlobalCochainSpace d δ :=
  Sum.elim (Sum.elim R T) (Sum.elim (fun i => PlaceKernelOperator₃ d w μ (hQ i)) fun t => PlaceKernelOperator₃ d w μ (hz t.1 t.2.1 t.2.2))
variable (μ) in
def AdjointFamily {P : Type} (hQ : ∀ i, Ker (w i) (Q i)) (hz : ∀ i h k, Ker (w i) (zQ i h k))
    (R : (A0 E n).I → GlobalCochainSpace d δ →L[ℂ] GlobalCochainSpace d δ) (T : P → GlobalCochainSpace d δ →L[ℂ] GlobalCochainSpace d δ) : IxF E n P → GlobalCochainSpace d δ →L[ℂ] GlobalCochainSpace d δ :=
  Sum.elim (Sum.elim R fun p => star (T p))
    (Sum.elim (fun i => PlaceKernelOperator₃ d w μ (hQ i)) fun t => PlaceKernelOperator₃ d w μ (Ker_kS (hz t.1 t.2.1 t.2.2)))
theorem star_KF_eq_KS {P : Type} (hQ : ∀ i, Ker (w i) (Q i)) (hs : ∀ i, kS (Q i) = Q i) (hz : ∀ i h k, Ker (w i) (zQ i h k))
    {R : (A0 E n).I → GlobalCochainSpace d δ →L[ℂ] GlobalCochainSpace d δ} (hR : ∀ i, IsGlobalResolventAtPlace d w μ i (R i)) (T : P → GlobalCochainSpace d δ →L[ℂ] GlobalCochainSpace d δ) (a : IxF E n P) :
    star (CommutingOperatorFamily₃ μ hQ hz R T a) = AdjointFamily μ hQ hz R T a := by
  rcases a with (i | p) | (i | t)
  · exact (ApproximateIdentityCommutant.resolvent_isSelfAdjoint (hR i)).star_eq
  · rfl
  · exact (star_liftedKernel (hQ i)).trans (liftedKernel_congr _ _ (hs i))
  · exact star_liftedKernel _
theorem pairsF (hμ : μ.IsHaarMeasure) {P : Type} (hQ : ∀ i, Ker (w i) (Q i)) (hs : ∀ i, kS (Q i) = Q i)
    (hz : ∀ i h k, Ker (w i) (zQ i h k))
    (hzz : ∀ i (π : UnitaryContinuousRep (GC (n + 1))) (x : CH π (δ i)), x ∈ CoK (w i) π → ∀ h k,
      opF μ π (zQ i h k) x = zC π h false k (opF μ π (Q i) x))
    {R : (A0 E n).I → GlobalCochainSpace d δ →L[ℂ] GlobalCochainSpace d δ} (hR : ∀ i, IsGlobalResolventAtPlace d w μ i (R i)) (T : P → GlobalCochainSpace d δ →L[ℂ] GlobalCochainSpace d δ)
    (hT : ∀ p i, CwG d δ i (T p) ∧ CwG d δ i (star (T p))) (C : Set (GlobalCochainSpace d δ)) (hC : ∀ c ∈ C, ∀ i, IsKInvariantAtPlace d w i c)
    (hTT : ∀ p q, ∀ c ∈ C, T p (T q c) = T q (T p c) ∧ T p (star (T q) c) = star (T q) (T p c))
    (a b : IxF E n P) (c : GlobalCochainSpace d δ) (hc : c ∈ C) :
    CommutingOperatorFamily₃ μ hQ hz R T a (CommutingOperatorFamily₃ μ hQ hz R T b c) = CommutingOperatorFamily₃ μ hQ hz R T b (CommutingOperatorFamily₃ μ hQ hz R T a c) ∧
      CommutingOperatorFamily₃ μ hQ hz R T a (AdjointFamily μ hQ hz R T b c) = AdjointFamily μ hQ hz R T b (CommutingOperatorFamily₃ μ hQ hz R T a c) := by
  have hk : ∀ c ∈ C, ∀ i, eP d δ i c ∈ CoK (w i) (piP d δ i) := fun c hc i => (c2 d δ i (w i) c).1 (hC c hc i)
  have gz : ∀ i {k : GC (n + 1) → CochainMatrix (n + 1) (δ i)} (h : Ker (w i) k) c, c ∈ C → R i (PlaceKernelOperator₃ d w μ h c) = PlaceKernelOperator₃ d w μ h (R i c) :=
    fun i k h c hc => resolvent_LK_comm (hR i) h (hC c hc i)
  have qz : ∀ i h m (c : GlobalCochainSpace d δ), PlaceKernelOperator₃ d w μ (hQ i) (PlaceKernelOperator₃ d w μ (hz i h m) c) = PlaceKernelOperator₃ d w μ (hz i h m) (PlaceKernelOperator₃ d w μ (hQ i) c) :=
    fun i h m c => liftedKernel_comm (hQ i) (hz i h m) (q_b μ (hQ i) (hz i h m) h m (fun x hx => hzz i _ x hx h m) _)
  have qs : ∀ i h m (c : GlobalCochainSpace d δ), PlaceKernelOperator₃ d w μ (hQ i) (PlaceKernelOperator₃ d w μ (Ker_kS (hz i h m)) c) =
      PlaceKernelOperator₃ d w μ (Ker_kS (hz i h m)) (PlaceKernelOperator₃ d w μ (hQ i) c) :=
    fun i h m c => liftedKernel_comm (hQ i) (Ker_kS (hz i h m)) (kernelOperator_comm_kernelAdjoint μ (hQ i) (hs i) (hz i h m) h m (fun x hx => hzz i _ x hx h m) _)
  have zz : ∀ i h m h' m', ∀ c ∈ C, PlaceKernelOperator₃ d w μ (hz i h m) (PlaceKernelOperator₃ d w μ (hz i h' m') c) =
      PlaceKernelOperator₃ d w μ (hz i h' m') (PlaceKernelOperator₃ d w μ (hz i h m) c) := fun i h m h' m' c hc =>
    (liftedKernel_comm (hz i h' m') (hz i h m) (comm_of μ (hQ i) h m (fun x hx => hzz i _ x hx h m) (hz i h' m')
      (fun x _ => (q_b μ (hQ i) (hz i h' m') h' m' (fun x hx => hzz i _ x hx h' m') x).symm) (hk c hc i))).symm
  have zs : ∀ i h m h' m', ∀ c ∈ C, PlaceKernelOperator₃ d w μ (hz i h m) (PlaceKernelOperator₃ d w μ (Ker_kS (hz i h' m')) c) =
      PlaceKernelOperator₃ d w μ (Ker_kS (hz i h' m')) (PlaceKernelOperator₃ d w μ (hz i h m) c) := fun i h m h' m' c hc =>
    (liftedKernel_comm (Ker_kS (hz i h' m')) (hz i h m) (comm_of μ (hQ i) h m (fun x hx => hzz i _ x hx h m) (Ker_kS (hz i h' m'))
      (fun x _ => (kernelOperator_comm_kernelAdjoint μ (hQ i) (hs i) (hz i h' m') h' m' (fun x hx => hzz i _ x hx h' m') x).symm) (hk c hc i))).symm
  exact pairsG (L := Bool × Fin (n + 2)) (fun (Z : GlobalCochainSpace d δ →L[ℂ] GlobalCochainSpace d δ) c => Z c) (fun i Z => PlaceOperator d w i Z)
    (fun i Y => CwG d δ i Y) (fun i Z Y h1 h2 c => h1.cm Y h2 c) (fun i j Z h1 h2 => h1.cw i h2) R T (fun p => star (T p))
    (fun i => PlaceKernelOperator₃ d w μ (hQ i)) (fun i t => PlaceKernelOperator₃ d w μ (hz i t.1 t.2)) (fun i t => PlaceKernelOperator₃ d w μ (Ker_kS (hz i t.1 t.2))) C
    (fun i => placeOperator_of_resolvent hμ (hR i)) (fun i => placeOperator_LK hμ (hQ i)) (fun i t => placeOperator_LK hμ (hz i t.1 t.2))
    (fun i t => placeOperator_LK hμ (Ker_kS (hz i t.1 t.2))) hT hTT (fun i c hc => gz i (hQ i) c hc)
    (fun i t c hc => gz i (hz i t.1 t.2) c hc) (fun i t c hc => gz i (Ker_kS (hz i t.1 t.2)) c hc)
    (fun i t c _ => qz i t.1 t.2 c) (fun i t c _ => qs i t.1 t.2 c)
    (fun i t t' c hc => zz i t.1 t.2 t'.1 t'.2 c hc) (fun i t t' c hc => zs i t.1 t.2 t'.1 t'.2 c hc) a b c hc
end CommutingOperatorFamily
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
namespace S
open UnitaryBaseChange UnitaryTraceFormula
attribute [local instance] complexPlaceLinearOrder
namespace CommutingOperatorFamily
open TwistedTraceFormula.ChainKernelAnalysis
theorem sumElim_family_apply_mem {I P L X Op : Type} (ev : Op → X → X) (PP : I → Op → Prop) (C : Set X) (R : I → Op) (T : P → Op)
    (q : I → Op) (z : I → L → Op) (pres : ∀ i Z, PP i Z → ∀ c ∈ C, ev Z c ∈ C)
    (pR : ∀ i, PP i (R i)) (pq : ∀ i, PP i (q i)) (pz : ∀ i t, PP i (z i t)) (hT : ∀ p, ∀ c ∈ C, ev (T p) c ∈ C)
    (a : (I ⊕ P) ⊕ (I ⊕ (I × L))) (c : X) (hc : c ∈ C) :
    ev (Sum.elim (Sum.elim R T) (Sum.elim q fun t => z t.1 t.2) a) c ∈ C := by
  rcases a with (i | p) | (i | ⟨i, t⟩)
  · exact pres _ _ (pR i) c hc
  · exact hT p c hc
  · exact pres _ _ (pq i) c hc
  · exact pres _ _ (pz i t) c hc
theorem fin_gen {X Op ι : Type} (ev : Op → X → X) (sf : Op → Op) (F K Ks : ι → Op) (hF : F = K)
    (hS : ∀ a, sf (K a) = Ks a) (C : Set X)
    (hp : ∀ a b, ∀ c ∈ C, ev (K a) (ev (K b) c) = ev (K b) (ev (K a) c) ∧ ev (K a) (ev (Ks b) c) = ev (Ks b) (ev (K a) c))
    (h1 : ∀ a, ∀ c ∈ C, ev (K a) c ∈ C) (h2 : ∀ a, ∀ c ∈ C, ev (Ks a) c ∈ C) :
    (∀ a b, ∀ c ∈ C, ev (F a) (ev (F b) c) = ev (F b) (ev (F a) c) ∧
      ev (F a) (ev (sf (F b)) c) = ev (sf (F b)) (ev (F a) c)) ∧
    (∀ a, ∀ c ∈ C, ev (F a) c ∈ C) ∧ (∀ a, ∀ c ∈ C, ev (sf (F a)) c ∈ C) := by
  subst hF
  simp only [hS]
  exact ⟨hp, h1, h2⟩
section
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ} (d : LatticeDatumChoices E n) (l : AlgebraicWeight₂ (A0 E n)) (μ : Measure (GC (n + 1)))
  [μ.IsHaarMeasure] (J : ∀ w : Pl E, Subgroup (GLv (Fin (n + 1)) w)) (V : Finset (Pl E))
  (R : (A0 E n).I → GlobalCochainSpace d (dl l) →L[ℂ] GlobalCochainSpace d (dl l))
  (Q : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (Fin (l.d i) × Fin (l.d i)))
  (zQ : ∀ i, Bool → ℕ → GC (n + 1) → CochainMatrix (n + 1) (Fin (l.d i) × Fin (l.d i)))
  (hQ : ∀ i, Ker (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) (Q i)) (hz : ∀ i h k, Ker (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) (zQ i h k))
  (Kq : (A0 E n).I → GlobalCochainSpace d (dl l) →L[ℂ] GlobalCochainSpace d (dl l)) (Kz : (A0 E n).I × Bool × Fin (n + 2) → GlobalCochainSpace d (dl l) →L[ℂ] GlobalCochainSpace d (dl l))
theorem fam_eq (eq1 : Kq = fun i => PlaceKernelOperator₃ d (fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ (hQ i))
  (eq2 : Kz = fun t => PlaceKernelOperator₃ d (fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ (hz t.1 t.2.1 t.2.2)) :
  ResolventHeckeKernelFamily d l J V R Kq Kz = CommutingOperatorFamily₃ (δ := dl l) (w := fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ hQ hz R (Th d l J V) :=
    congrArg₂ (fun A B => Sum.elim (Fam d l J V R) (Sum.elim A B)) eq1 eq2
theorem star_commutingOperatorFamily_eq (hR : ∀ i, IsGlobalResolventAtPlace d (fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ i (R i)) (hs : ∀ i, kS (Q i) = Q i) a :
  star (CommutingOperatorFamily₃ (δ := dl l) (w := fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ hQ hz R (Th d l J V) a) =
      AdjointFamily (δ := dl l) (w := fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ hQ hz R (Th d l J V) a := star_KF_eq_KS hQ hs hz hR _ a
theorem componentwise_heckeOperator_and_star (p) (i) : CwG d (dl l) i (Th d l J V p) ∧ CwG d (dl l) i (star (Th d l J V p)) := ⟨cwG_opFin d _ i, cwG_star_opFin d _ i⟩
theorem noncuspidalInvariantCochains_isKInvariantAtPlace : ∀ c ∈ NoncuspidalInvariantCochains d l J, ∀ i, IsKInvariantAtPlace d (fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) i c := fun c hc i => hc.1.1 i
theorem cc_keep : ∀ i Z, PlaceOperator d (fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) i Z → ∀ c ∈ NoncuspidalInvariantCochains d l J, Z c ∈ NoncuspidalInvariantCochains d l J :=
    fun i Z h c hc => cc_pres d h.cm h.ck hc
theorem pairs4 (hμ : μ.IsHaarMeasure) (hR : ∀ i, IsGlobalResolventAtPlace d (fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ i (R i)) (hs : ∀ i, kS (Q i) = Q i)
    (hzz : ∀ i (π : UnitaryContinuousRep (GC (n + 1))) (x : CH π (Fin (l.d i) × Fin (l.d i))), x ∈ CoK (UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) π →
      ∀ h k, opF μ π (zQ i h k) x = zC π h false k (opF μ π (Q i) x))
    (hTT : ∀ p q, ∀ c ∈ NoncuspidalInvariantCochains d l J, Th d l J V p (Th d l J V q c) = Th d l J V q (Th d l J V p c) ∧
      Th d l J V p (star (Th d l J V q) c) = star (Th d l J V q) (Th d l J V p c)) (a b) (c) (hc : c ∈ NoncuspidalInvariantCochains d l J) :
    CommutingOperatorFamily₃ (δ := dl l) (w := fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ hQ hz R (Th d l J V) a
      (CommutingOperatorFamily₃ (δ := dl l) (w := fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ hQ hz R (Th d l J V) b c) =
    CommutingOperatorFamily₃ (δ := dl l) (w := fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ hQ hz R (Th d l J V) b
      (CommutingOperatorFamily₃ (δ := dl l) (w := fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ hQ hz R (Th d l J V) a c) ∧
    CommutingOperatorFamily₃ (δ := dl l) (w := fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ hQ hz R (Th d l J V) a
      (AdjointFamily (δ := dl l) (w := fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ hQ hz R (Th d l J V) b c) =
    AdjointFamily (δ := dl l) (w := fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ hQ hz R (Th d l J V) b
      (CommutingOperatorFamily₃ (δ := dl l) (w := fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ hQ hz R (Th d l J V) a c) :=
  pairsF hμ hQ hs hz hzz hR (Th d l J V) (componentwise_heckeOperator_and_star d l J V) (NoncuspidalInvariantCochains d l J) (noncuspidalInvariantCochains_isKInvariantAtPlace d l J) hTT a b c hc
theorem keepK (hμ : μ.IsHaarMeasure) (hR : ∀ i, IsGlobalResolventAtPlace d (fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ i (R i))
    (hT : ∀ p, ∀ c ∈ NoncuspidalInvariantCochains d l J, Th d l J V p c ∈ NoncuspidalInvariantCochains d l J) (a) (c) (hc : c ∈ NoncuspidalInvariantCochains d l J) :
    CommutingOperatorFamily₃ (δ := dl l) (w := fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ hQ hz R (Th d l J V) a c ∈ NoncuspidalInvariantCochains d l J :=
  sumElim_family_apply_mem (L := Bool × Fin (n + 2)) (fun (Z : GlobalCochainSpace d (dl l) →L[ℂ] GlobalCochainSpace d (dl l)) c => Z c)
      (fun i Z => PlaceOperator d (fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) i Z) (NoncuspidalInvariantCochains d l J) R (Th d l J V)
      (fun i => PlaceKernelOperator₃ d (fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ (hQ i)) (fun i t => PlaceKernelOperator₃ d (fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ (hz i t.1 t.2))
      (cc_keep d l J) (fun i => placeOperator_of_resolvent hμ (hR i)) (fun i => placeOperator_LK hμ (hQ i)) (fun i t => placeOperator_LK hμ (hz i t.1 t.2)) hT a c hc
theorem adjointFamily_preserves_noncuspidal (hμ : μ.IsHaarMeasure) (hR : ∀ i, IsGlobalResolventAtPlace d (fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ i (R i))
    (hT : ∀ p, ∀ c ∈ NoncuspidalInvariantCochains d l J, star (Th d l J V p) c ∈ NoncuspidalInvariantCochains d l J) (a) (c) (hc : c ∈ NoncuspidalInvariantCochains d l J) :
    AdjointFamily (δ := dl l) (w := fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ hQ hz R (Th d l J V) a c ∈ NoncuspidalInvariantCochains d l J :=
  sumElim_family_apply_mem (L := Bool × Fin (n + 2)) (fun (Z : GlobalCochainSpace d (dl l) →L[ℂ] GlobalCochainSpace d (dl l)) c => Z c)
      (fun i Z => PlaceOperator d (fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) i Z) (NoncuspidalInvariantCochains d l J) R (fun p => star (Th d l J V p))
      (fun i => PlaceKernelOperator₃ d (fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ (hQ i))
      (fun i t => PlaceKernelOperator₃ d (fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ (Ker_kS (hz i t.1 t.2)))
      (cc_keep d l J) (fun i => placeOperator_of_resolvent hμ (hR i)) (fun i => placeOperator_LK hμ (hQ i))
      (fun i t => placeOperator_LK hμ (Ker_kS (hz i t.1 t.2))) hT a c hc
end
end CommutingOperatorFamily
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
namespace S
open UnitaryBaseChange UnitaryTraceFormula
attribute [local instance] complexPlaceLinearOrder
open CommutingOperatorFamily TwistedTraceFormula.ChainKernelAnalysis in
theorem invSub2 (hHN : HeckeN) : InvSub2 := by
  intro E _ _ n d l μ hμ hU J hJ V hV hVJ R hR Q zQ hQZ Kq Kz hK
  have := hμ
  have hQ := hQZ.1
  have hQs := hQZ.2.1
  have hz := hQZ.2.2.1
  have hzz := hQZ.2.2.2
  have hKq := hK.1
  have hKz := hK.2
  have hN := hHN E n d l hU J hJ V hV hVJ
  have hs : ∀ i, kS (Q i) = Q i := fun i => funext fun x => by
    simp only [kS, hQs i x, Matrix.conjTranspose_conjTranspose]
  have eq1 : Kq = fun i => PlaceKernelOperator₃ d (fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ (hQ i) :=
    funext fun i => ContinuousLinearMap.ext fun c => (hKq i c).trans (liftedKernel_apply (hQ i) c).symm
  have eq2 : Kz = fun t => PlaceKernelOperator₃ d (fun i => UnitaryBaseChange.Wt.generalLinearCoefficientSystem (l.hw i)) μ (hz t.1 t.2.1 t.2.2) :=
    funext fun t => ContinuousLinearMap.ext fun c => (hKz t.1 t.2.1 t.2.2 c).trans (liftedKernel_apply _ c).symm
  have hF := fam_eq d l μ J V R Q zQ hQ hz Kq Kz eq1 eq2
  have G := fin_gen (fun (Z : GlobalCochainSpace d (dl l) →L[ℂ] GlobalCochainSpace d (dl l)) c => Z c) star _ _ _ hF
    (star_commutingOperatorFamily_eq d l μ J V R Q zQ hQ hz hR hs) (NoncuspidalInvariantCochains d l J)
    (fun a b c hc => pairs4 d l μ J V R Q zQ hQ hz hμ hR hs hzz (fun p q c hc => (hN p q c hc).2.2) a b c hc)
    (fun a c hc => keepK d l μ J V R Q zQ hQ hz hμ hR (fun p c hc => (hN p p c hc).1) a c hc)
    (fun a c hc => adjointFamily_preserves_noncuspidal d l μ J V R Q zQ hQ hz hμ hR (fun p c hc => (hN p p c hc).2.1) a c hc)
  exact ⟨NoncuspidalCochainSubmodule d l J, fun u => ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩, isClosed_noncuspidalCochainSubmodule d l J, G.1, G.2.1, G.2.2⟩
end S
end TwistedTraceFormula
end
end
section
open MeasureTheory Matrix Filter Topology Set
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open scoped Kronecker Matrix.Norms.Operator ContDiff InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace UnitaryTraceFormula.SelfAdjointFormLimit
open UnitaryBaseChange UnitaryBaseChange.SmoothVectorEstimates TwistedTraceFormula TwistedTraceFormula.RingValuedConvolution TwistedTraceFormula.GelfandInvariantAction₂ TwistedTraceFormula.BumpSmoothing TwistedTraceFormula.NelsonBound TwistedTraceFormula.CompactAveragingDensity
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) {π : UnitaryContinuousRep (GC N)}
  (μ : Measure (GC N)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
theorem form_le {Q zk : GC N → CochainMatrix N δ} (hQ : Ker w Q) (hz : Ker w zk) {R : CH π δ →L[ℂ] CH π δ} (hR : IsCentralResolvent w μ π R)
    {h : Bool} {k : ℕ} (hk : k ∈ Finset.range (N + 1)) (hsm : ∀ c ∈ CoK w π, opF μ π Q c ∈ DD w π)
    (hzc : ∀ x ∈ CoK w π, opF μ π zk x = zC π h false k (opF μ π Q x)) (u : DD w π) :
    ‖(opA π μ hz - cW w h false k • opA π μ hQ) u.1‖ ^ 2 ≤
      RCLike.re ⟪opA π μ hQ (TT w π (tY w π) u - u.1), opA π μ hQ u.1⟫_ℂ := by
  have hv : opA π μ hQ u.1 ∈ DD w π := by rw [opA_eq_opF]; exact hsm _ u.2.1
  obtain ⟨v, hvd⟩ : ∃ v : DD w π, v.1 = opA π μ hQ u.1 := ⟨⟨_, hv⟩, rfl⟩
  have dK : TT w π (tY w π) u ∈ CoK w π := TT_mem w (CZ_tY w π) u
  have hRd : R (TT w π (tY w π) u) = u.1 := by
    rw [TT_Y]; exact hR.res u.1 u.2.1 fun j _ => (Yop_iterate_mem_DD w π u j).2
  have hRv : R (v.1 + Yop w π v.1) = v.1 := hR.res v.1 v.2.1 fun j _ => (Yop_iterate_mem_DD w π v j).2
  have hcm : R (opA π μ hQ (TT w π (tY w π) u)) = v.1 := by
    rw [hvd, opA_eq_opF, hR.comm Q hQ _ dK, hRd, opA_eq_opF]
  have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hR.sa
  have e1 : ⟪opA π μ hQ (TT w π (tY w π) u), v.1⟫_ℂ = ⟪v.1, v.1 + Yop w π v.1⟫_ℂ := by
    calc _ = ⟪opA π μ hQ (TT w π (tY w π) u), R (v.1 + Yop w π v.1)⟫_ℂ := by rw [hRv]
      _ = ⟪R (opA π μ hQ (TT w π (tY w π) u)), v.1 + Yop w π v.1⟫_ℂ := (hsym _ _).symm
      _ = _ := by rw [hcm]
  have e2 := TwistedTraceFormula.SelfAdjointFunctionalCalculus.Y_in v
  have e3 := TT_pos w (sum_norm_sq_le_re_ip_tv w π) v
  rw [TT_lap] at e3
  have e4 : ‖zC π h false k v.1 - cW w h false k • v.1‖ ^ 2 ≤
      ∑ h : Bool, ∑ k ∈ Finset.range (N + 1), ‖zC π h false k v.1 - cW w h false k • v.1‖ ^ 2 :=
    (Finset.single_le_sum (f := fun k => ‖zC π h false k v.1 - cW w h false k • v.1‖ ^ 2) (fun _ _ => by positivity) hk).trans
      (Finset.single_le_sum (f := fun h => ∑ k ∈ Finset.range (N + 1), ‖zC π h false k v.1 - cW w h false k • v.1‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ h))
  have e5 : (opA π μ hz - cW w h false k • opA π μ hQ) u.1 = zC π h false k v.1 - cW w h false k • v.1 := by
    show opA π μ hz u.1 - cW w h false k • opA π μ hQ u.1 = _
    rw [hvd, opA_eq_opF π μ hz, hzc _ u.2.1, opA_eq_opF π μ hQ]
  have e6 : RCLike.re ⟪opA π μ hQ (TT w π (tY w π) u - u.1), opA π μ hQ u.1⟫_ℂ =
      RCLike.re ⟪opA π μ hQ (TT w π (tY w π) u), v.1⟫_ℂ - ‖v.1‖ ^ 2 := by
    rw [map_sub, inner_sub_left, ← hvd, map_sub, inner_self_eq_norm_sq (𝕜 := ℂ)]
  rw [e5, e6, e1]
  linarith
theorem dn_T {R : CH π δ →L[ℂ] CH π δ} (hR : IsCentralResolvent w μ π R) : ∀ v ∈ CoK w π,
    (∀ d ∈ LinearMap.range (TT w π (tY w π)), ⟪v, d⟫_ℂ = 0) → v = 0 := fun v hv ho =>
  hR.dn v hv fun c hc hs' => by
    have e := TT_Y w π (⟨c, hc, hs' 0 (Nat.zero_le _)⟩ : DD w π)
    simp only at e
    rw [← e]
    exact ho _ ⟨_, rfl⟩
theorem T_le {F G : CH π δ → ℝ} (hF : Continuous F) (hG : Continuous G) {R : CH π δ →L[ℂ] CH π δ} (hR : IsCentralResolvent w μ π R)
    (h : ∀ u : DD w π, F (TT w π (tY w π) u) ≤ G (TT w π (tY w π) u)) {b : CH π δ} (hb : b ∈ CoK w π) : F b ≤ G b :=
  dense_le (CoK w π) (LinearMap.range (TT w π (tY w π))) (isClosed_CoK w)
    (fun d ⟨c, e⟩ => e ▸ TT_mem w (CZ_tY w π) c) (dn_T w μ hR) hF hG (fun d ⟨c, e⟩ => e ▸ h c) hb
theorem R_T {R : CH π δ →L[ℂ] CH π δ} (hR : IsCentralResolvent w μ π R) (u : DD w π) : R (TT w π (tY w π) u) = u.1 := by
  rw [TT_Y]; exact hR.res u.1 u.2.1 fun j _ => (Yop_iterate_mem_DD w π u j).2
theorem form_all {Q zk : GC N → CochainMatrix N δ} (hQ : Ker w Q) (hz : Ker w zk) {R : CH π δ →L[ℂ] CH π δ} (hR : IsCentralResolvent w μ π R)
    {h : Bool} {k : ℕ} (hk : k ∈ Finset.range (N + 1)) (hsm : ∀ c ∈ CoK w π, opF μ π Q c ∈ DD w π)
    (hzc : ∀ x ∈ CoK w π, opF μ π zk x = zC π h false k (opF μ π Q x)) {x : CH π δ} (hx : x ∈ CoK w π) :
    ‖(opA π μ hz - cW w h false k • opA π μ hQ) (R x)‖ ^ 2 ≤
      RCLike.re ⟪opA π μ hQ (x - R x), opA π μ hQ (R x)⟫_ℂ := by
  refine T_le w μ (F := fun x => ‖(opA π μ hz - cW w h false k • opA π μ hQ) (R x)‖ ^ 2)
    (G := fun x => RCLike.re ⟪opA π μ hQ (x - R x), opA π μ hQ (R x)⟫_ℂ) (by fun_prop) ?_ hR (fun u => ?_) hx
  · exact RCLike.continuous_re.comp (Continuous.inner (by fun_prop) (by fun_prop))
  · simp only [R_T w μ hR u]
    exact form_le w μ hQ hz hR hk hsm hzc u
end UnitaryTraceFormula.SelfAdjointFormLimit
namespace TwistedTraceFormula.S
open UnitaryBaseChange UnitaryBaseChange.SmoothVectorEstimates TwistedTraceFormula.RingValuedConvolution TwistedTraceFormula.GelfandInvariantAction₂ TwistedTraceFormula.BumpSmoothing TwistedTraceFormula.NelsonBound TwistedTraceFormula.CompactAveragingDensity UnitaryTraceFormula.SelfAdjointFormLimit
theorem spectralGelfandKernelExists_holds : SpectralGelfandKernelExists := fun N δ _ _ w μ hμ => by
  have := gc_right μ
  obtain ⟨C, C0, hC⟩ := grad w
  set n : ℝ := ((Fintype.card (CochainIndex N δ) : ℕ) : ℝ) with hn
  have n0 : 0 ≤ n := by positivity
  set η₀ : ℝ := 1 / 4 / (n + 1) / (C + 1) with hηd
  have hη₀ : 0 < η₀ := by positivity
  obtain ⟨U, hU, hnear⟩ := near_gen (S := SymmetricComplexGL N) η₀ hη₀
  obtain ⟨a, a1, a2, a3, a4⟩ := bump μ hU
  have cs : HasCompactSupport fun x => (a x : ℂ) := a1.cs.comp_left (g := Complex.ofReal) rfl
  obtain ⟨t, t1, t2⟩ := IsLocallySmooth.test a1.sm cs
  have hsm : IsLocallySmoothRestriction (LL N) fun x => (a x : ℂ) := a1.sm
  have hQ := T2_ker w hsm cs
  have opQ : ∀ (π : UnitaryContinuousRep (GC N)) (c : CH π δ), c ∈ CoK w π → opF μ π (T2 w fun x => (a x : ℂ)) c = bc μ a1 c := fun π c hc =>
    opF_T2_eq_of_op_eq w π μ hsm cs (a1.int μ) hc (fun r => rfl) (bc_mem_CoK w μ a1 a2 hc)
  have hzk : ∀ (hb : Bool) (k : ℕ), ∃ zk : GC N → CochainMatrix N δ, Ker w zk ∧ ∀ (π : UnitaryContinuousRep (GC N)) (x : CH π δ), x ∈ CoK w π →
      opF μ π zk x = zC π hb false k (opF μ π (T2 w fun x => (a x : ℂ)) x) := fun hb k => by
    have ht : IsMatrixTestFunction (gT hb false k t) := isMatrixTestFunction_gT hb false k t1
    have hsz : IsLocallySmoothRestriction (LL N) fun x : GC N => gT hb false k t ((LL N).r x) := fun x => ⟨_, ht.1, .of_forall fun _ => rfl⟩
    have hiz : Integrable (fun x : GC N => gT hb false k t ((LL N).r x)) μ := ht.cont.integrable_of_hasCompactSupport ht.2
    refine ⟨T2 w fun x => gT hb false k t ((LL N).r x), T2_ker w hsz ht.2, fun π x hx => ?_⟩
    rw [opQ π x hx]
    refine opF_T2_eq_of_op_eq w π μ hsz ht.2 hiz hx (fun q => ?_) (zC_mem_CoK w hb false k (bc_mem_CoK w μ a1 a2 hx) (bc_mem_smD μ a1 x))
    have e : a1.op μ π (x q) = testFunctionAction π μ t (x q) := by
      show ∫ y, (a y : ℂ) • π.ρ y (x q) ∂μ = ∫ y, t ((LL N).r y) • π.ρ y (x q) ∂μ
      exact integral_congr_ae (.of_forall fun y => by
        have : (a y : ℂ) = t ((LL N).r y) := congrFun t2 y
        beta_reduce
        rw [this])
    show testFunctionAction π μ (gT hb false k t) (x q) = gelfandInvariant₂ (DLp π) hb false k (a1.op μ π (x q))
    rw [e, gelfandInvariant_oT π μ hb false k t1]
  choose zk hzK hzE using hzk
  refine ⟨T2 w fun x => (a x : ℂ), zk, hQ, T2_star w a1.cont a1.sym, hzK, fun π x hx h k => hzE h k π x hx, fun η hη =>
    ⟨min (1 / 4) (η ^ 4 / 8), by positivity, fun π R hR a' b z happ hre => ?_⟩⟩
  have hA : ∀ x ∈ CoK w π, ‖opA π μ hQ x‖ ≤ ‖x‖ := fun x hx => by
    rw [opA_eq_opF, opQ π x hx]; exact norm_bc_le μ a1 a3 x
  have hsmQ : ∀ c ∈ CoK w π, opF μ π (T2 w fun x => (a x : ℂ)) c ∈ DD w π := fun c hc => by
    rw [opQ π c hc]; exact ⟨bc_mem_CoK w μ a1 a2 hc, bc_mem_smD μ a1 c⟩
  have hN : ∀ x ∈ CoK w π, ‖R x - opA π μ hQ (R x)‖ ≤ 1 / 4 * ‖x‖ := fun x hx => by
    refine T_le w μ (F := fun x => ‖R x - opA π μ hQ (R x)‖) (G := fun x => 1 / 4 * ‖x‖)
      (by fun_prop) (by fun_prop) hR (fun c => ?_) hx
    simp only [R_T w μ hR c]
    rw [opA_eq_opF, opQ π c.1 c.2.1]
    set T := ‖TT w π (tY w π) c‖ with hT
    have T0 : 0 ≤ T := norm_nonneg _
    have := norm_sub_bc_le μ a1 a3 c.1 (D := η₀ * (C * T)) (by positivity) fun p y hy =>
      (hnear y (a4 y hy) π (c.1 p) (c.2.2 p)).trans (mul_le_mul_of_nonneg_left (hC π c p) hη₀.le)
    refine this.trans ?_
    have e2 : (n + 1) * (η₀ * (C * T)) = 1 / 4 * (C / (C + 1)) * T := by
      rw [hηd]; field_simp
    rw [e2]
    have e3 : C / (C + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    exact mul_le_mul_of_nonneg_right (by linarith) T0
  have hp : ∀ ε : ℝ, 0 < ε → ∃ c ∈ CoK w π, ‖c‖ = 1 ∧ ‖R c - a' • c‖ < ε ∧ ‖opA π μ hQ c - b • c‖ < ε ∧
      ∀ (h : Bool) (k : Fin (N + 1)), ‖opA π μ (hzK h k) c - z h k • c‖ < ε := fun ε he => by
    obtain ⟨c, hc, n1, hs⟩ := happ ε he
    have s0 : 0 ≤ ∑ h : Bool, ∑ k : Fin (N + 1), ‖opF μ π (zk h k) c - z h k • c‖ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    have x1 := norm_nonneg (R c - a' • c)
    have x2 := norm_nonneg (opF μ π (T2 w fun x => (a x : ℂ)) c - b • c)
    refine ⟨c, hc, n1, by linarith, by rw [opA_eq_opF]; linarith, fun h k => ?_⟩
    rw [opA_eq_opF]
    have e := (Finset.single_le_sum (f := fun k : Fin (N + 1) => ‖opF μ π (zk h k) c - z h k • c‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ k)).trans
      (Finset.single_le_sum (f := fun h => ∑ k : Fin (N + 1), ‖opF μ π (zk h k) c - z h k • c‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ h))
    linarith
  have h1 : ‖a'‖ ≤ 1 := a_le (C := CoK w π) hR.le_one fun ε he => by
    obtain ⟨c, hc, n1, e1, -⟩ := hp ε he
    exact ⟨c, hc, n1, e1⟩
  have hρ : min (1 / 4) (η ^ 4 / 8) ≤ 1 / 4 := min_le_left _ _
  have h3 : 3 / 4 ≤ ‖a'‖ := by
    have := Complex.re_le_norm a'
    linarith
  refine ⟨b_half hN h1 h3 fun ε he => ?_, fun h k => ?_⟩
  · obtain ⟨c, hc, n1, e1, e2, -⟩ := hp ε he
    exact ⟨c, hc, n1, e1, e2⟩
  · refine t_le hη (min_le_right _ _) h1 h3 hre (norm_nonneg _) (z_bd (C := CoK w π) (A := opA π μ hQ) (Z := opA π μ (hzK h k)) hR.inv hA h1
      (fun x hx => form_all w μ hQ (hzK h k) hR (Finset.mem_range.2 k.2) hsmQ (hzE h k π) hx) fun ε he => ?_)
    obtain ⟨c, hc, n1, e1, e2, e3⟩ := hp ε he
    exact ⟨c, hc, n1, e1, e2, e3 h k⟩
end TwistedTraceFormula.S
end
end
