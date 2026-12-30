import Mathlib
import Gln.Functoriality.SmallRank.TraceFormula.SpectralSeparation.TraceCalculus
import Gln.Functoriality.SmallRank.TraceFormula.JacquetLanglandsGeometric.Statement
import Gln.Functoriality.SmallRank.TraceFormula.GlobalCochains.TraceIdentity
import Gln.Functoriality.SmallRank.TraceFormula.GlobalCochains.BoundedOperators
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace S
namespace PlacewiseOperatorProducts
section ml
variable {I : Type} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem list_add [DecidableEq I] (T : I → V →L[ℂ] V) (i : I) (x y : V →L[ℂ] V) (l : List I) (hl : l.Nodup) (hi : i ∈ l) :
    (l.map (Function.update T i (x + y))).prod =
      (l.map (Function.update T i x)).prod + (l.map (Function.update T i y)).prod := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    obtain ⟨hj, hn⟩ := List.nodup_cons.1 hl
    by_cases e : j = i
    · subst e
      have h : ∀ z : V →L[ℂ] V, l.map (Function.update T j z) = l.map T := fun z =>
        List.map_congr_left fun a ha => Function.update_of_ne (ne_of_mem_of_not_mem ha hj) _ _
      simp only [List.map_cons, List.prod_cons, Function.update_self, h, add_mul]
    · have hi' : i ∈ l := by simpa [Ne.symm e] using hi
      simp only [List.map_cons, List.prod_cons, Function.update_of_ne e, ih hn hi', mul_add]

theorem list_smul [DecidableEq I] (T : I → V →L[ℂ] V) (i : I) (c : ℂ) (x : V →L[ℂ] V) (l : List I) (hl : l.Nodup) (hi : i ∈ l) :
    (l.map (Function.update T i (c • x))).prod = c • (l.map (Function.update T i x)).prod := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    obtain ⟨hj, hn⟩ := List.nodup_cons.1 hl
    by_cases e : j = i
    · subst e
      have h : ∀ z : V →L[ℂ] V, l.map (Function.update T j z) = l.map T := fun z =>
        List.map_congr_left fun a ha => Function.update_of_ne (ne_of_mem_of_not_mem ha hj) _ _
      simp only [List.map_cons, List.prod_cons, Function.update_self, h, smul_mul_assoc]
    · have hi' : i ∈ l := by simpa [Ne.symm e] using hi
      simp only [List.map_cons, List.prod_cons, Function.update_of_ne e, ih hn hi', mul_smul_comm]

def orderedProductMultilinear (l : List I) (hl : l.Nodup) (hf : ∀ i, i ∈ l) :
    MultilinearMap ℂ (fun _ : I => V →L[ℂ] V) (V →L[ℂ] V) where
  toFun T := (l.map T).prod
  map_update_add' T i x y := list_add T i x y l hl (hf i)
  map_update_smul' T i c x := list_smul T i c x l hl (hf i)
end ml
variable {I : Type} [Fintype I] [DecidableEq I] {X : I → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

def stp (i : I) (M : X i → X i → V →L[ℂ] V) (c : (∀ j, X j) → V) (p : ∀ j, X j) : V :=
  ∑ q, M (p i) q (c (Function.update p i q))

theorem foldr_stp_single (M : ∀ i, X i → X i → V →L[ℂ] V) (p : ∀ j, X j) (v : V) (l : List I) (hl : l.Nodup) (q : ∀ j, X j) :
    l.foldr (fun i y => stp i (M i) y) (Pi.single p v) q =
      if ∀ i, i ∉ l → q i = p i then (l.map fun i => M i (q i) (p i)).prod v else 0 := by
  induction l generalizing q with
  | nil =>
    by_cases h : q = p
    · subst h; simp
    · have : ¬ ∀ i, q i = p i := fun h' => h (funext h')
      simp [h, this]
  | cons i l ih =>
    obtain ⟨hj, hn⟩ := List.nodup_cons.1 hl
    have e : ∀ b, (l.map fun j => M j (Function.update q i b j) (p j)) = l.map fun j => M j (q j) (p j) := fun b =>
      List.map_congr_left fun a ha => by
        rw [Function.update_of_ne (ne_of_mem_of_not_mem ha hj)]
    show ∑ b, M i (q i) b (List.foldr (fun i y => stp i (M i) y) (Pi.single p v) l (Function.update q i b)) = _
    simp only [ih hn, e]
    by_cases h : ∀ j, j ∉ i :: l → q j = p j
    · rw [if_pos h, Finset.sum_eq_single (p i)]
      · rw [if_pos]
        · simp
        · intro j hj'
          by_cases e' : j = i
          · subst e'; simp
          · rw [Function.update_of_ne e']
            exact h j (by simp [e', hj'])
      · intro b _ hb
        rw [if_neg, map_zero]
        intro h'
        have := h' i hj
        simp at this
        exact hb this
      · simp
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [if_neg, map_zero]
      intro h'
      refine h fun j hj' => ?_
      have hne : j ≠ i := fun e' => hj' (by simp [e'])
      have := h' j (fun hm => hj' (by simp [hm]))
      rwa [Function.update_of_ne hne] at this

theorem sum_blocks (M : ∀ i, X i → X i → V →L[ℂ] V) (s : ∀ i, X i → X i → ℂ) (v : V) (l : List I) (hl : l.Nodup)
    (hf : ∀ i, i ∈ l) :
    ∑ p : ∀ j, X j, ∑ q : ∀ j, X j, (∏ i, s i (p i) (q i)) • l.foldr (fun i y => stp i (M i) y) (Pi.single p v) q =
      (l.map fun i => ∑ a, ∑ b, s i a b • M i b a).prod v := by
  have e1 : (l.map fun i => ∑ a, ∑ b, s i a b • M i b a).prod =
      ∑ p : ∀ j, X j, ∑ q : ∀ j, X j, (∏ i, s i (p i) (q i)) • (l.map fun i => M i (q i) (p i)).prod := by
    have a1 := (orderedProductMultilinear (V := V) l hl hf).map_sum (fun i a => ∑ b, s i a b • M i b a)
    have a2 : ∀ p : ∀ j, X j, (orderedProductMultilinear (V := V) l hl hf) (fun i => ∑ b, s i (p i) b • M i b (p i)) =
        ∑ q : ∀ j, X j, (∏ i, s i (p i) (q i)) • (l.map fun i => M i (q i) (p i)).prod := fun p => by
      rw [(orderedProductMultilinear (V := V) l hl hf).map_sum (fun i b => s i (p i) b • M i b (p i))]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [(orderedProductMultilinear (V := V) l hl hf).map_smul_univ]
      rfl
    simp only [a2] at a1
    exact a1
  rw [e1, _root_.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [_root_.sum_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [foldr_stp_single M p v l hl q, if_pos fun i hi => absurd (hf i) hi]
  rfl
end PlacewiseOperatorProducts
end S
end TwistedTraceFormula
end
end
section
open MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace S
namespace PlacewiseOperatorProducts
variable {G : Type} [TopologicalSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

def oP {m : ℕ} (U : Fin m → G → V →L[ℂ] V) (x : Fin m → G) : V →L[ℂ] V := (List.ofFn fun i => U i (x i)).prod

theorem oP_succ {m : ℕ} (U : Fin (m + 1) → G → V →L[ℂ] V) (x : Fin (m + 1) → G) (v : V) :
    oP U x v = U 0 (x 0) (oP (fun i => U i.succ) (fun i => x i.succ) v) := by
  simp [oP, List.ofFn_succ]

theorem norm_oP {m : ℕ} (U : Fin m → G → V →L[ℂ] V) (hU : ∀ i y v, ‖U i y v‖ = ‖v‖) (x : Fin m → G) (v : V) :
    ‖oP U x v‖ = ‖v‖ := by
  induction m with
  | zero => simp [oP]
  | succ m ih => rw [oP_succ, hU, ih _ fun i => hU i.succ]

theorem joint_cont (U : G → V →L[ℂ] V) (hU : ∀ y v, ‖U y v‖ = ‖v‖) (hc : ∀ v, Continuous fun y => U y v) :
    Continuous fun p : G × V => U p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨y, v⟩ => Metric.continuousAt_iff'.2 fun ε hε => ?_
  have h1 : ∀ᶠ p : G × V in nhds (y, v), U p.1 v ∈ Metric.ball (U y v) (ε / 2) :=
    ((hc v).comp continuous_fst).continuousAt.eventually (Metric.ball_mem_nhds (U y v) (half_pos hε))
  have h2 : ∀ᶠ p : G × V in nhds (y, v), p.2 ∈ Metric.ball v (ε / 2) :=
    continuous_snd.continuousAt.eventually (Metric.ball_mem_nhds v (half_pos hε))
  filter_upwards [h1, h2] with p a b
  have e : dist (U p.1 p.2) (U p.1 v) = dist p.2 v := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, hU]
  have t := dist_triangle (U p.1 p.2) (U p.1 v) (U y v)
  rw [Metric.mem_ball] at a b
  show dist (U p.1 p.2) (U y v) < ε
  linarith

theorem continuous_oP {m : ℕ} (U : Fin m → G → V →L[ℂ] V) (hU : ∀ i y v, ‖U i y v‖ = ‖v‖)
    (hc : ∀ i v, Continuous fun y => U i y v) (v : V) : Continuous fun x => oP U x v := by
  induction m with
  | zero => simpa [oP] using continuous_const
  | succ m ih =>
    simp only [oP_succ]
    have h2 : Continuous fun x : Fin (m + 1) → G => (x 0, oP (fun i => U i.succ) (fun i => x i.succ) v) :=
      Continuous.prodMk (continuous_apply 0)
        ((ih _ (fun i => hU i.succ) (fun i => hc i.succ)).comp (continuous_pi fun i => continuous_apply i.succ))
    exact (joint_cont (U 0) (hU 0) (hc 0)).comp h2

theorem integrable_smul_of_norm_const {X : Type} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    {ν : Measure X} {a : X → ℂ} (ha : Integrable a ν) {h : X → V} (hh : Continuous h) (C : ℝ) (hC : ∀ x, ‖h x‖ = C) :
    Integrable (fun x => a x • h x) ν :=
  (ha.norm.mul_const C).mono' (ha.1.smul hh.aestronglyMeasurable) (.of_forall fun x => by rw [norm_smul, hC])

variable (μ : Measure G) [SigmaFinite μ]

theorem int_pi {m : ℕ} {f : Fin m → G → ℂ} (hf : ∀ i, Integrable (f i) μ) :
    Integrable (fun x : Fin m → G => ∏ i, f i (x i)) (Measure.pi fun _ => μ) :=
  Integrable.fintype_prod hf

theorem fubini_integral_pi_eq_prod_operators {m : ℕ} (U : Fin m → G → V →L[ℂ] V) (hU : ∀ i y v, ‖U i y v‖ = ‖v‖) (hc : ∀ i v, Continuous fun y => U i y v)
    (f : Fin m → G → ℂ) (hf : ∀ i, Integrable (f i) μ) (T : Fin m → V →L[ℂ] V)
    (hT : ∀ i v, T i v = ∫ y, f i y • U i y v ∂μ) (v : V) :
    ∫ x, (∏ i, f i (x i)) • oP U x v ∂(Measure.pi fun _ => μ) = (List.ofFn T).prod v := by
  induction m generalizing v with
  | zero =>
    rw [Measure.pi_of_empty]
    simp [oP]
  | succ m ih =>
    have mp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) 0
    set F : (Fin (m + 1) → G) → V := fun x => (∏ i, f i (x i)) • oP U x v with hF
    have hFi : Integrable F (Measure.pi fun _ => μ) :=
      integrable_smul_of_norm_const (int_pi μ hf) (continuous_oP U hU hc v) ‖v‖ (norm_oP U hU · v)
    have e1 : ∫ x, F x ∂(Measure.pi fun _ => μ) = ∫ z, F ((MeasurableEquiv.piFinSuccAbove (fun _ => G) 0).symm z)
        ∂(μ.prod (Measure.pi fun _ : Fin m => μ)) :=
      (mp.symm.integral_comp' F).symm
    have hFi' : Integrable (fun z => F ((MeasurableEquiv.piFinSuccAbove (fun _ => G) 0).symm z))
        (μ.prod (Measure.pi fun _ : Fin m => μ)) :=
      (mp.symm.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hFi
    set U' : Fin m → G → V →L[ℂ] V := fun i => U i.succ
    set f' : Fin m → G → ℂ := fun i => f i.succ
    set g : (Fin m → G) → V := fun x' => (∏ i, f' i (x' i)) • oP U' x' v with hg
    have hgi : Integrable g (Measure.pi fun _ => μ) :=
      integrable_smul_of_norm_const (int_pi μ fun i => hf i.succ) (continuous_oP U' (fun i => hU i.succ) (fun i => hc i.succ) v) ‖v‖
        (norm_oP U' (fun i => hU i.succ) · v)
    have e2 : ∀ y x', F ((MeasurableEquiv.piFinSuccAbove (fun _ => G) 0).symm (y, x')) = f 0 y • U 0 y (g x') := fun y x' => by
      simp [hF, hg, Fin.prod_univ_succ, oP_succ, MeasurableEquiv.piFinSuccAbove, smul_smul, U', f']
    rw [show ∫ x, (∏ i, f i (x i)) • oP U x v ∂(Measure.pi fun _ => μ) = _ from e1, integral_prod _ hFi']
    simp only [e2]
    have e3 : ∀ y, ∫ x', f 0 y • U 0 y (g x') ∂(Measure.pi fun _ : Fin m => μ) = f 0 y • U 0 y ((List.ofFn fun i => T i.succ).prod v) := fun y => by
      rw [integral_smul, ContinuousLinearMap.integral_comp_comm _ hgi, ih U' (fun i => hU i.succ) (fun i => hc i.succ) f'
        (fun i => hf i.succ) (fun i => T i.succ) (fun i v => hT i.succ v)]
    simp only [e3, List.ofFn_succ, List.prod_cons]
    exact (hT 0 _).symm
end PlacewiseOperatorProducts
end S
end TwistedTraceFormula
end
end
section
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace S
namespace PlacewiseOperatorProducts
section tr
variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

def piLpInclusion (p : ι) : V →L[ℂ] PiLp 2 (fun _ : ι => V) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => V)).symm.toContinuousLinearMap.comp (ContinuousLinearMap.single ℂ (fun _ : ι => V) p)
def kI (p : ι) : PiLp 2 (fun _ : ι => V) →L[ℂ] V :=
  (ContinuousLinearMap.proj p).comp (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => V)).toContinuousLinearMap

theorem piLpInclusion_apply (p : ι) (v : V) : piLpInclusion p v = WithLp.toLp 2 (Pi.single p v) := rfl
theorem piLpProjection_apply (p : ι) (c : PiLp 2 (fun _ : ι => V)) : kI p c = c p := rfl

theorem sum_jI_kI (c : PiLp 2 (fun _ : ι => V)) : ∑ p, piLpInclusion p (kI p c) = c := by
  ext q
  simp [piLpInclusion_apply, piLpProjection_apply, Pi.single_apply]

theorem block_tr (T : PiLp 2 (fun _ : ι => V) →L[ℂ] PiLp 2 (fun _ : ι => V)) {t : ℂ} (h : SimpleTraceFormula.HasTr T t) :
    SimpleTraceFormula.HasTr (∑ p, kI p ∘L T ∘L piLpInclusion p) t := by
  have N := SimpleTraceFormula.traceCalculus_holds
  have hc := fun p : ι => (N _).2.2.2.2.2.2.2 V (piLpInclusion p) (kI p) T t h
  choose c h1 h2 using hc
  have s2 := QuaternionJacquetLanglands.FiniteTraceCalculus.hasTr_sum N _ c h2 Finset.univ
  have e : ∑ p, piLpInclusion p ∘L kI p ∘L T = T := by
    ext1 x
    simpa using sum_jI_kI (T x)
  rw [e] at s2
  have : t = ∑ p, c p := (N _).1 T _ _ h s2
  rw [this]
  exact QuaternionJacquetLanglands.FiniteTraceCalculus.hasTr_sum N _ c h1 Finset.univ
theorem proj_jI_eq_jI_proj_of_orthogonal (C : Submodule ℂ V) (Cg : Submodule ℂ (PiLp 2 (fun _ : ι => V))) (hCg : ∀ c, c ∈ Cg ↔ ∀ p, c p ∈ C)
    {Pc : PiLp 2 (fun _ : ι => V) →L[ℂ] PiLp 2 (fun _ : ι => V)} {P0 : V →L[ℂ] V} (h1 : ∀ c, Pc c ∈ Cg)
    (h3 : ∀ c, c - Pc c ∈ Cgᗮ) (g1 : ∀ v, P0 v ∈ C) (g3 : ∀ v, v - P0 v ∈ Cᗮ) (p : ι) (v : V) :
    Pc (piLpInclusion p v) = piLpInclusion p (P0 v) := by
  have hx : piLpInclusion p (P0 v) ∈ Cg := (hCg _).2 fun q => by
    by_cases e : q = p
    · subst e; simpa [piLpInclusion_apply] using g1 v
    · simpa [piLpInclusion_apply, Pi.single_apply, e] using C.zero_mem
  have ho : piLpInclusion p v - piLpInclusion p (P0 v) ∈ Cgᗮ := by
    rw [Submodule.mem_orthogonal]
    intro g hg
    have := (Submodule.mem_orthogonal _ _).1 (g3 v) (g p) ((hCg _).1 hg p)
    rw [PiLp.inner_apply, Finset.sum_eq_single p]
    · simpa [piLpInclusion_apply] using this
    · intro b _ hb
      simp [piLpInclusion_apply, hb]
    · simp
  have hm : Pc (piLpInclusion p v) - piLpInclusion p (P0 v) ∈ Cg := Cg.sub_mem (h1 _) hx
  have hn : Pc (piLpInclusion p v) - piLpInclusion p (P0 v) ∈ Cgᗮ := by
    have := Cgᗮ.sub_mem ho (h3 (piLpInclusion p v))
    simpa using this
  have := (Submodule.mem_orthogonal _ _).1 hn _ hm
  exact sub_eq_zero.1 (inner_self_eq_zero.1 this)
end tr
section pr
variable {I : Type} [DecidableEq I] {G : Type} [Monoid G]

theorem prod_single (y : I → G) (l : List I) (hl : l.Nodup) (j : I) :
    (l.map fun i => (Pi.mulSingle i (y i) : I → G)).prod j = if j ∈ l then y j else 1 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hj, hn⟩ := List.nodup_cons.1 hl
    simp only [List.map_cons, List.prod_cons, Pi.mul_apply, ih hn, Pi.mulSingle_apply]
    by_cases e : j = i
    · subst e; simp [hj]
    · simp [e]

theorem prod_single' (y : I → G) (l : List I) (hl : l.Nodup) (hf : ∀ i, i ∈ l) :
    (l.map fun i => (Pi.mulSingle i (y i) : I → G)).prod = y :=
  funext fun j => by rw [prod_single y l hl j, if_pos (hf j)]
end pr
end PlacewiseOperatorProducts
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
open UnitaryBaseChange UnitaryTraceFormula LocalHarmonicAnalysis SymplecticTransfer EisensteinContinuation.N S
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
namespace S
namespace PlacewiseOperatorProducts
variable (d : LatticeDatumChoices E n)

theorem j1_cont : Continuous (UnitaryBaseChange.Glob.j1 d.g) :=
  (UnitaryBaseChange.Glob.e d.g).symm.continuous.comp (continuous_id.prodMk continuous_const)

theorem continuous_jP_at_place (i : (A0 E n).I) : Continuous (jP d i) :=
  (j1_cont d).comp (by
    have := continuous_mulSingle (A := fun _ : (A0 E n).I => GC (n + 1)) i
    convert this
    rw [MonoidHom.mulSingle_apply])

def pI (i : (A0 E n).I) : UnitaryContinuousRep (GC (n + 1)) := restrictUnitaryRep (L2A d) (jP d i) (continuous_jP_at_place d i)

theorem Op_ap {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] (π : UnitaryContinuousRep H) (μ : Measure H) {a : H → ℂ} (h : Integrable a μ) (v : π.E) :
    SimpleTraceFormula.Op π μ a v = ∫ x, a x • π.ρ x v ∂μ := by
  unfold SimpleTraceFormula.Op
  rw [dif_pos h]
  rfl

variable {δ : (A0 E n).I → Type} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)]

theorem placeKernelOperator_eq {μ : Measure (GC (n + 1))} (hμ : μ.IsHaarMeasure) {i : (A0 E n).I} {wi : (SymmetricComplexGL (n + 1)).CoefficientSystem (δ i)}
    {Bi : GC (n + 1) → CochainMatrix (n + 1) (δ i)} (hB : Ker wi Bi) (c : GlobalCochainSpace d δ) :
    placeKernelOperator d μ i Bi c = WithLp.toLp 2 (stp i (fun a b => SimpleTraceFormula.Op (pI d i) μ fun x => Bi x a b) c.ofLp) := by
  ext p
  show ∫ x, ∑ q : CochainIndex (n + 1) (δ i), Bi x (p i) q • (L2A d).ρ (jP d i x) (c (Function.update p i q)) ∂μ =
    ∑ q, SimpleTraceFormula.Op (pI d i) μ (fun x => Bi x (p i) q) (c (Function.update p i q))
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun q _ => ?_
    exact (Op_ap (pI d i) μ (ker_int hB hμ _ _) _).symm
  · intro q _
    exact UnitaryContinuousRep.op_int (pI d i) (ker_int hB hμ _ _) _

theorem fold_placeKernelOperator {μ : Measure (GC (n + 1))} (hμ : μ.IsHaarMeasure) {w : ∀ i, (SymmetricComplexGL (n + 1)).CoefficientSystem (δ i)}
    {B : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (δ i)} (hB : ∀ i, Ker (w i) (B i)) (l : List (A0 E n).I)
    (c : IxC E n δ → (L2A d).E) :
    l.foldr (fun i y => placeKernelOperator d μ i (B i) y) (WithLp.toLp 2 c : GlobalCochainSpace d δ) = WithLp.toLp 2 (l.foldr (fun i y =>
      stp i (fun a b => SimpleTraceFormula.Op (pI d i) μ fun x => B i x a b) y) c) :=
  List.foldr_hom _ fun i y => placeKernelOperator_eq d hμ (hB i) _

theorem cuspidalProjection_jI {Pc : GlobalCochainSpace d δ →L[ℂ] GlobalCochainSpace d δ} {P0 : (L2A d).E →L[ℂ] (L2A d).E} (hc : IsCuspidalProjection d Pc) (h0 : IsCuspidalProjection₂ d P0)
    (p : IxC E n δ) (v : (L2A d).E) : Pc (piLpInclusion p v) = piLpInclusion p (P0 v) :=
  proj_jI_eq_jI_proj_of_orthogonal (cuspidalL2Submodule d) (cuspidalCochains d δ) (fun _ => Iff.rfl) hc.1 hc.2.2 h0.1 h0.2.2 p v
end PlacewiseOperatorProducts
end S
end TwistedTraceFormula
end
end
section
open MeasureTheory Filter LocalHarmonicAnalysis
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace S
namespace PlacewiseOperatorProducts
section asm
variable {I : Type} [Fintype I] [DecidableEq I] {X : I → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

theorem abs_main (M : ∀ i, X i → X i → V →L[ℂ] V) (s : ∀ i, X i → X i → ℂ) (l : List I) (hl : l.Nodup) (hf : ∀ i, i ∈ l)
    (T A Pc : PiLp 2 (fun _ : (∀ j, X j) => V) →L[ℂ] PiLp 2 (fun _ : (∀ j, X j) => V)) (Iθ Q R P0 : V →L[ℂ] V) {t : ℂ}
    (hA : ∀ p u, A (piLpInclusion p u) = WithLp.toLp 2 (l.foldr (fun i y => stp i (M i) y) (Pi.single p (R u))))
    (hPc : ∀ p v, Pc (piLpInclusion p v) = piLpInclusion p (P0 v))
    (hT : ∀ c p, T c p = ∑ q : ∀ j, X j, (∏ i, s i (p i) (q i)) • Iθ (A (Pc c) q))
    (hF : ∀ v, (l.map fun i => ∑ a, ∑ b, s i a b • M i b a).prod v = Q v) (ht : SimpleTraceFormula.HasTr T t) :
    SimpleTraceFormula.HasTr (Iθ ∘L Q ∘L R ∘L P0) t := by
  have h := block_tr T ht
  have e : Iθ ∘L Q ∘L R ∘L P0 = ∑ p, kI p ∘L T ∘L piLpInclusion p := by
    ext1 u
    show Iθ (Q (R (P0 u))) = _
    rw [← hF, ← sum_blocks M s _ l hl hf, _root_.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    show _ = T (piLpInclusion p u) p
    rw [hT, hPc, hA, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_smul]
  rw [e]
  exact h
end asm
section lin
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  (π : UnitaryContinuousRep G) (μ : Measure G) {X : Type} [Fintype X]

theorem Op_lin (k : G → X → X → ℂ) (hk : ∀ a b, Integrable (fun x => k x a b) μ) (s : X → X → ℂ) (f : G → ℂ)
    (hf : ∀ x, f x = ∑ a, ∑ b, s a b * k x b a) :
    (∑ a, ∑ b, s a b • SimpleTraceFormula.Op π μ (fun x => k x b a) : π.E →L[ℂ] π.E) = SimpleTraceFormula.Op π μ f := by
  have hi : Integrable f μ := by
    rw [show f = fun x => ∑ a, ∑ b, s a b * k x b a from funext hf]
    exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hk b a).const_mul _
  ext1 v
  rw [Op_ap π μ hi, _root_.sum_apply]
  simp only [hf, Finset.sum_smul, _root_.sum_apply]
  have i2 : ∀ a b, Integrable (fun x => (s a b * k x b a) • π.ρ x v) μ := fun a b => by
    simp only [mul_smul]
    exact (UnitaryContinuousRep.op_int π (hk b a) v).smul (s a b)
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => i2 a b]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => i2 a b]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [_root_.smul_apply, mul_smul]
  rw [integral_smul, Op_ap π μ (hk b a)]
end lin
end PlacewiseOperatorProducts
end S
end TwistedTraceFormula
end
end
section
open MeasureTheory Filter LocalHarmonicAnalysis
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace S
namespace PlacewiseOperatorProducts
section abs
variable {H : Type} [Group H] [TopologicalSpace H] (π : UnitaryContinuousRep H) {I : Type} [Fintype I] [DecidableEq I]
  {G : Type} [Group G] [TopologicalSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

def SingleCoordinateOperator (j : (I → G) →* H) (i : I) (y : G) : π.E →L[ℂ] π.E :=
  (π.ρ (j (Pi.mulSingle i y))).toLinearIsometry.toContinuousLinearMap

theorem prod_Ua_eq_rho_prod_mulSingle (j : (I → G) →* H) (y : I → G) (l : List I) (v : π.E) :
    (l.map fun i => SingleCoordinateOperator π j i (y i)).prod v = π.ρ (j (l.map fun i => (Pi.mulSingle i (y i) : I → G)).prod) v := by
  induction l generalizing v with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, map_mul]
    show SingleCoordinateOperator π j i (y i) ((l.map fun i => SingleCoordinateOperator π j i (y i)).prod v) = _
    rw [ih]
    rfl

theorem prod_Ua_eq_rho_of_nodup (j : (I → G) →* H) (y : I → G) (l : List I) (hl : l.Nodup) (hf : ∀ i, i ∈ l) (v : π.E) :
    (l.map fun i => SingleCoordinateOperator π j i (y i)).prod v = π.ρ (j y) v := by
  rw [prod_Ua_eq_rho_prod_mulSingle, prod_single' y l hl hf]

theorem op_prod_abs [MeasurableSpace (I → G)] [BorelSpace (I → G)] (j : (I → G) →* H) (hj : Continuous j)
    (hs : ∀ i, Continuous (j.comp (MonoidHom.mulSingle (fun _ => G) i))) (ν : Measure (I → G))
    {μ : Measure G} [SigmaFinite μ]
    (hm : ∀ s : I → Set G, (∀ i, MeasurableSet (s i)) → ν (Set.univ.pi s) = ∏ i, μ (s i))
    (f : I → G → ℂ) (hf : ∀ i, Integrable (f i) μ) (l : List I) (hl : l.Nodup) (hfl : ∀ i, i ∈ l) (v : π.E) :
    (List.map (β := π.E →L[ℂ] π.E) (fun i => SimpleTraceFormula.Op (restrictUnitaryRep π _ (hs i)) μ (f i)) l).prod v =
      SimpleTraceFormula.Op (restrictUnitaryRep π j hj) ν (fun x => ∏ i, f i (x i)) v := by
  let e : Fin l.length ≃ I := hl.getEquivOfForallMemList l hfl
  have hel : ∀ (A : Type) (T : I → A), l.map T = List.ofFn fun k => T (e k) := fun A T => by
    conv_lhs => rw [← List.ofFn_get l]
    rw [List.map_ofFn]
    rfl
  let ψ : (I → G) → Fin l.length → G := fun y k => y (e k)
  have hψ : Measurable ψ := (continuous_pi fun k => continuous_apply (e k)).measurable
  have hmap : Measure.pi (fun _ : Fin l.length => μ) = ν.map ψ := by
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply hψ (MeasurableSet.univ_pi hs)]
    have h1 : ψ ⁻¹' Set.univ.pi s = Set.univ.pi (fun i => s (e.symm i)) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
      exact ⟨fun h i => by simpa [ψ] using h (e.symm i), fun h k => by simpa [ψ] using h (e k)⟩
    rw [h1, hm _ fun i => hs _]
    exact Equiv.prod_comp e.symm fun k => μ (s k)
  have hU : ∀ i y (u : π.E), ‖SingleCoordinateOperator π j i y u‖ = ‖u‖ := fun i y u => LinearIsometryEquiv.norm_map _ _
  have hc : ∀ i (u : π.E), Continuous fun y => SingleCoordinateOperator π j i y u := fun i u => (restrictUnitaryRep π _ (hs i)).cont u
  have hfub := fubini_integral_pi_eq_prod_operators μ (fun k => SingleCoordinateOperator π j (e k)) (fun k => hU _) (fun k => hc _) (fun k => f (e k)) (fun k => hf _)
    (fun k => SimpleTraceFormula.Op (restrictUnitaryRep π _ (hs (e k))) μ (f (e k))) (fun k u => Op_ap (restrictUnitaryRep π _ (hs (e k))) μ (hf _) u) v
  have hA := int_pi μ (f := fun k => f (e k)) fun k => hf _
  have hG := integrable_smul_of_norm_const hA (continuous_oP _ (fun k => hU (e k)) (fun k => hc (e k)) v) ‖v‖ (norm_oP _ (fun k => hU (e k)) · v)
  have e1 : ∀ y : I → G, ∏ k, f (e k) (ψ y k) = ∏ i, f i (y i) := fun y => Equiv.prod_comp e fun i => f i (y i)
  have hI : Integrable (fun x : I → G => ∏ i, f i (x i)) ν := by
    rw [hmap] at hA
    have := hA.comp_measurable hψ
    simpa only [Function.comp_def, e1] using this
  refine ((congrArg (fun L : List (π.E →L[ℂ] π.E) => L.prod v) (hel (π.E →L[ℂ] π.E)
    (fun i => SimpleTraceFormula.Op (restrictUnitaryRep π _ (hs i)) μ (f i)))).trans hfub.symm).trans ?_
  refine Eq.trans ?_ (Op_ap (restrictUnitaryRep π j hj) ν hI v).symm
  rw [hmap, integral_map hψ.aemeasurable (hmap ▸ hG.1)]
  refine integral_congr_ae (.of_forall fun y => ?_)
  show (∏ k, f (e k) (ψ y k)) • oP _ (ψ y) v = _
  rw [e1]
  congr 1
  have := prod_Ua_eq_rho_of_nodup π j y l hl hfl v
  rw [hel (π.E →L[ℂ] π.E)] at this
  exact this
end abs
end PlacewiseOperatorProducts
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
open UnitaryBaseChange UnitaryTraceFormula LocalHarmonicAnalysis SymplecticTransfer EisensteinContinuation.N S
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsCMField E] {n : ℕ}
attribute [local instance] complexPlaceLinearOrder
namespace S
namespace PlacewiseOperatorProducts
theorem fk_eq_sum {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) (k : GC N → CochainMatrix N δ)
    (x : GC N) : fk w k x = ∑ a, ∑ b, sI w a b * k x b a := by
  simp [fk, Matrix.trace, Matrix.mul_apply]

theorem integrable_fk {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] {w : (SymmetricComplexGL N).CoefficientSystem δ} {k : GC N → CochainMatrix N δ} (h : Ker w k)
    {μ : Measure (GC N)} (hμ : μ.IsHaarMeasure) : Integrable (fk w k) μ := by
  rw [show fk w k = fun x => ∑ a, ∑ b, sI w a b * k x b a from funext (fk_eq_sum w k)]
  exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (ker_int h hμ b a).const_mul _

theorem coordinatewiseLift_piLpInclusion {ι : Type} [Fintype ι] [DecidableEq ι] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (R : V →L[ℂ] V) (p : ι) (u : V) : cwL ι R (piLpInclusion p u) = piLpInclusion p (R u) := by
  ext q
  show R ((piLpInclusion p u : PiLp 2 fun _ : ι => V) q) = _
  by_cases e : q = p
  · subst e; simp [piLpInclusion_apply]
  · simp [piLpInclusion_apply, e]

variable (d : LatticeDatumChoices E n) {δ : (A0 E n).I → Type} [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)]

theorem sIG_cwL (w : ∀ i, (SymmetricComplexGL (n + 1)).CoefficientSystem (δ i)) (J : (L2A d).E →L[ℂ] (L2A d).E) (x : GlobalCochainSpace d δ) (p : IxC E n δ) :
    sIG d w (cwL _ J x) p = ∑ q : IxC E n δ, (∏ i, sI (w i) (p i) (q i)) • J (x q) := rfl

theorem stepA {μ : Measure (GC (n + 1))} (hμ : μ.IsHaarMeasure) {w : ∀ i, (SymmetricComplexGL (n + 1)).CoefficientSystem (δ i)}
    {B : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (δ i)} (hB : ∀ i, Ker (w i) (B i)) {φ : FiniteAdelicUnits₃ E (StandardMatrixAlgebra E (n + 1)) → ℂ}
    {A : GlobalCochainSpace d δ →L[ℂ] GlobalCochainSpace d δ} (hA : opB d μ B φ A) (p : IxC E n δ) (u : (L2A d).E) :
    A (piLpInclusion p u) = WithLp.toLp 2 ((Finset.univ.sort (· ≤ ·)).foldr (fun i y =>
      stp i (fun a b => SimpleTraceFormula.Op (pI d i) μ fun x => B i x a b) y) (Pi.single p (SimpleTraceFormula.Op (L2f d) d.μf φ u))) := by
  refine (hA _).trans ?_
  have e : opFin d δ φ (piLpInclusion p u) = WithLp.toLp 2 (Pi.single p (SimpleTraceFormula.Op (L2f d) d.μf φ u)) :=
    coordinatewiseLift_piLpInclusion (SimpleTraceFormula.Op (L2f d) d.μf φ) p u
  refine (congrArg (fun y => (Finset.univ.sort (· ≤ ·)).foldr (fun i y => placeKernelOperator d μ i (B i) y) y) e).trans ?_
  exact fold_placeKernelOperator d hμ hB _ _

theorem stepF {μ : Measure (GC (n + 1))} (hμ : μ.IsHaarMeasure) [SigmaFinite μ]
    (hm : ∀ s : (A0 E n).I → Set (GC (n + 1)), (∀ i, MeasurableSet (s i)) → d.μG (Set.univ.pi s) = ∏ i, μ (s i))
    {w : ∀ i, (SymmetricComplexGL (n + 1)).CoefficientSystem (δ i)}
    {B : ∀ i, GC (n + 1) → CochainMatrix (n + 1) (δ i)} (hB : ∀ i, Ker (w i) (B i)) (l : List (A0 E n).I) (hl : l.Nodup)
    (hfl : ∀ i, i ∈ l) (v : (L2A d).E) :
    haveI := d.lgH
    (List.map (β := (L2A d).E →L[ℂ] (L2A d).E)
      (fun i => ∑ a, ∑ b, sI (w i) a b • SimpleTraceFormula.Op (pI d i) μ fun x => B i x b a) l).prod v =
      SimpleTraceFormula.Op (S.L2ArchimedeanRestriction d) d.μG (S.aB w B) v := by
  have := d.lgH
  have e : ∀ i, (∑ a, ∑ b, sI (w i) a b • SimpleTraceFormula.Op (pI d i) μ fun x => B i x b a : (L2A d).E →L[ℂ] (L2A d).E) =
      SimpleTraceFormula.Op (pI d i) μ (fk (w i) (B i)) := fun i =>
    Op_lin (pI d i) μ (B i) (fun a b => ker_int (hB i) hμ a b) _ _ (fk_eq_sum (w i) (B i))
  simp only [e]
  exact op_prod_abs (L2A d) d.g.j1 (j1_cont d) (fun i => continuous_jP_at_place d i) d.μG hm (fun i => fk (w i) (B i))
    (fun i => integrable_fk (hB i) hμ) l hl hfl v
end PlacewiseOperatorProducts
end S
open S.PlacewiseOperatorProducts in
theorem strRed : StrRed := by
  intro E _ _ n d μ hμ hm δ _ _ w B φ Iθ Pc A T P0 t hB hφ hI hPc h0 hA hT ht
  have := d.lgH
  have : SigmaFinite μ := inferInstance
  have hl : (Finset.univ.sort (· ≤ ·) : List (A0 E n).I).Nodup := Finset.sort_nodup _ _
  have hfl : ∀ i, i ∈ (Finset.univ.sort (· ≤ ·) : List (A0 E n).I) := fun i => by simp
  exact abs_main (fun i a b => SimpleTraceFormula.Op (pI d i) μ fun x => B i x a b) (fun i => sI (w i)) _ hl hfl T A Pc _
    (SimpleTraceFormula.Op (S.L2ArchimedeanRestriction d) d.μG (S.aB w B)) (SimpleTraceFormula.Op (L2f d) d.μf φ) P0 (stepA d hμ hB hA) (cuspidalProjection_jI d hPc h0)
    (fun c p => (congrArg (fun y : GlobalCochainSpace d δ => y p) (hT c)).trans (sIG_cwL d w _ _ p))
    (stepF d hμ hm hB _ hl hfl) ht
end TwistedTraceFormula
end
end
