import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeTori.SplittingStatement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.SmoothRepresentations
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.AdelicGeneralLinearGroup
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.QuotientIntegrals
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.GlobalOrbitalSplitting
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele adelicMatrixHom₂ jG)
open RankinSelbergTheory (G AdelicRowVector ArchimedeanRowVector μV rv ad Rap Bd)
open SimpleTraceFormula (LG)
namespace LocalActionTorus
open AdelicSymplecticBasics (Pl)
section
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {v : Pl K}
theorem cval : Continuous fun g : GLv (Fin n) v => g.val := Units.continuous_val
theorem continuous_inv_val : Continuous fun g : GLv (Fin n) v => (g⁻¹).val := Units.continuous_val.comp continuous_inv
theorem continuous_matrixPart : Continuous (mt : X (Fv K v) n → Matrix (Fin n) (Fin n) (Fv K v)) :=
  continuous_matrix fun a b => continuous_apply _
theorem c_rw : Continuous (rw : X (Fv K v) n → Fin n → Fv K v) := continuous_pi fun a => continuous_apply _
theorem c_cl : Continuous (cl : X (Fv K v) n → Fin n → Fv K v) := continuous_pi fun a => continuous_apply _
theorem c_mk {Z : Type} [TopologicalSpace Z] {g : Z → Matrix (Fin n) (Fin n) (Fv K v)} {x y : Z → Fin n → Fv K v}
    (hg : Continuous g) (hx : Continuous x) (hy : Continuous y) : Continuous fun z => (mk (g z) (x z) (y z) : X (Fv K v) n) := by
  refine continuous_pi fun i => ?_
  rcases i with ⟨a, b⟩ | a | a
  · exact (continuous_apply_apply a b).comp hg
  · exact (continuous_apply a).comp hx
  · exact (continuous_apply a).comp hy
theorem c_act : Continuous fun z : GLv (Fin n) v × X (Fv K v) n => act z.1 z.2 :=
  c_mk (((continuous_inv_val.comp continuous_fst).matrix_mul (continuous_matrixPart.comp continuous_snd)).matrix_mul (cval.comp continuous_fst))
    ((c_rw.comp continuous_snd).matrix_vecMul (cval.comp continuous_fst))
    ((continuous_inv_val.comp continuous_fst).matrix_mulVec (c_cl.comp continuous_snd))
theorem c_act' {Z : Type} [TopologicalSpace Z] {f : Z → GLv (Fin n) v} {p : Z → X (Fv K v) n} (hf : Continuous f)
    (hp : Continuous p) : Continuous fun z => act (f z) (p z) :=
  c_mk (((continuous_inv_val.comp hf).matrix_mul (continuous_matrixPart.comp hp)).matrix_mul (cval.comp hf))
    ((c_rw.comp hp).matrix_vecMul (cval.comp hf)) ((continuous_inv_val.comp hf).matrix_mulVec (c_cl.comp hp))
theorem matrixPart_mk_local (g : Matrix (Fin n) (Fin n) (Fv K v)) (x y) : mt (mk g x y : X (Fv K v) n) = g := rfl
theorem rw_mk (g : Matrix (Fin n) (Fin n) (Fv K v)) (x y) : rw (mk g x y : X (Fv K v) n) = x := rfl
theorem cl_mk (g : Matrix (Fin n) (Fin n) (Fv K v)) (x y) : cl (mk g x y : X (Fv K v) n) = y := rfl
theorem act_act (x y : GLv (Fin n) v) (p : X (Fv K v) n) : act y (act x p) = act (x * y) p := by
  simp only [act, matrixPart_mk_local, rw_mk, cl_mk, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc, vecMul_vecMul, mulVec_mulVec]
theorem supp_cpt {g : X (Fv K v) n → ℂ} (hg : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ g) (hd : ∀ p, g p ≠ 0 → (mt p).det ≠ 0) :
    ∃ Q : Set (GLv (Fin n) v), IsCompact Q ∧ ∀ b : GLv (Fin n) v, (∃ x y, g (mk b.val x y) ≠ 0) → b ∈ Q := by
  have hc : IsCompact {p | g p ≠ 0} := hg.2.of_isClosed_subset
    (by
      have := (hg.1.isOpen_fiber 0).isClosed_compl
      exact this) (subset_tsupport g)
  refine ⟨_, SimpleTraceFormula.SupercuspidalOrbitalVanishing.cpt_val (hc.image continuous_matrixPart) ?_, fun b ⟨x, y, e⟩ => ⟨_, e, rfl⟩⟩
  rintro _ ⟨p, hp, rfl⟩; exact hd p hp
variable {S : Finset (Pl K)}
theorem p_γ {s : Spl (G K n) (G1 n S)} (hs : IsSplittingAt s) (γ : SquareMatrix₅ K n) (h : γ.det ≠ 0) (v : S) :
    s.p (γG γ h) v = GeneralLinearGroup.map (algebraMap K (Fv K v.1)) (GeneralLinearGroup.mkOfDetNeZero γ h) :=
  (hs.1 _ v).trans (Units.ext (Matrix.ext fun _ _ => rfl))
theorem sep_v {γ : SquareMatrix₅ K n} (h : γ.det ≠ 0) (hi : Irreducible γ.charpoly) (v : Pl K) :
    (GeneralLinearGroup.map (algebraMap K (Fv K v)) (GeneralLinearGroup.mkOfDetNeZero γ h)).val.charpoly.Separable := by
  rw [show (GeneralLinearGroup.map (algebraMap K (Fv K v)) (GeneralLinearGroup.mkOfDetNeZero γ h)).val =
    γ.map (algebraMap K (Fv K v)) from rfl, Matrix.charpoly_map]
  exact hi.separable.map
theorem proper_centralizer_of_irreducible_charpoly {s : Spl (G K n) (G1 n S)} (hs : IsSplittingAt s) {γ : SquareMatrix₅ K n} (h : γ.det ≠ 0) (hn : 0 < n)
    (hi : Irreducible γ.charpoly) : SimpleTraceFormula.IsTwistedConjProperMod (SimpleTraceFormula.ElementCentralizer (s.p (γG γ h))).subtype id (s.p (γG γ h)) :=
  SimpleTraceFormula.ProperConjugation.prp_centralizer_pi fun v => by
    have := ((SimpleTraceFormula.conjugationProperFinitePlace_holds K v.1 n hn).1 _ (sep_v h hi v.1)).1
    rwa [← p_γ hs γ h v] at this
theorem loc_comm {s : Spl (G K n) (G1 n S)} (hs : IsSplittingAt s) {γ : SquareMatrix₅ K n} (h : γ.det ≠ 0) (hn : 0 < n)
    (hi : Irreducible γ.charpoly) : ∀ a ∈ SimpleTraceFormula.ElementCentralizer (s.p (γG γ h)), ∀ b ∈ SimpleTraceFormula.ElementCentralizer (s.p (γG γ h)), a * b = b * a :=
  SimpleTraceFormula.ProperConjugation.comm_pi fun v => by
    have := ((SimpleTraceFormula.conjugationProperFinitePlace_holds K v.1 n hn).1 _ (sep_v h hi v.1)).2.1
    rwa [← p_γ hs γ h v] at this
theorem isClosed_adelicCentraliser {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] (g : H) :
    IsClosed ((SimpleTraceFormula.ElementCentralizer g : Subgroup H) : Set H) := by
  have : ((SimpleTraceFormula.ElementCentralizer g : Subgroup H) : Set H) = {k : H | k * g = g * k} :=
    Set.ext fun k => Subgroup.mem_centralizer_singleton_iff
  rw [this]; exact isClosed_eq (continuous_mul_const g) (continuous_const_mul g)
end
end LocalActionTorus
end CyclicBaseChange.E.GlobalOrbitalSplitting
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.GlobalOrbitalSplitting
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele adelicMatrixHom₂ jG)
open RankinSelbergTheory (G AdelicRowVector ArchimedeanRowVector μV rv ad Rap Bd)
open SimpleTraceFormula (LG)
namespace LocalActionTorus
open AdelicSymplecticBasics (Pl)
section
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {S : Finset (Pl K)}
abbrev LocalRowColumnVectors (K : Type) [Field K] [NumberField K] (n : ℕ) (S : Finset (Pl K)) := ∀ v : S, Fin n ⊕ Fin n → Fv K v.1
def LocalTestFunctionProduct (γ : SquareMatrix₅ K n) (g : ∀ v : Pl K, X (Fv K v) n → ℂ) (a : G1 n S) (q : LocalRowColumnVectors K n S) : ℂ :=
  ∏ v : S, g v.1 (act (a v) (mk (gL v.1 γ) (q v ∘ .inl) (q v ∘ .inr)))
def fq (C : UnitaryIdeleCharacterPair K) (μ₁ : Measure (G1 n S)) (β : G1 n S → ℝ) (γ : SquareMatrix₅ K n) (g : ∀ v : Pl K, X (Fv K v) n → ℂ) (q : LocalRowColumnVectors K n S) : ℂ :=
  ∫ a, β a * (mu1 C a * LocalTestFunctionProduct γ g a q) ∂μ₁
theorem c_pt (γ : SquareMatrix₅ K n) (v : S) : Continuous fun z : G1 n S × LocalRowColumnVectors K n S =>
    act (z.1 v) (mk (gL v.1 γ) (z.2 v ∘ .inl) (z.2 v ∘ .inr)) := by
  have c : Continuous fun z : G1 n S × LocalRowColumnVectors K n S => (z.2 v : Fin n ⊕ Fin n → Fv K v.1) :=
    (continuous_apply v).comp continuous_snd
  have c2 : Continuous fun z : G1 n S × LocalRowColumnVectors K n S => (mk (gL v.1 γ) (z.2 v ∘ .inl) (z.2 v ∘ .inr) : X (Fv K v.1) n) :=
    c_mk continuous_const (continuous_pi fun i => (continuous_apply (Sum.inl i)).comp c)
      (continuous_pi fun i => (continuous_apply (Sum.inr i)).comp c)
  have c1 : Continuous fun z : G1 n S × LocalRowColumnVectors K n S => z.1 v := (continuous_apply v).comp continuous_fst
  exact c_act' c1 c2
theorem Hq_eventually_eq {γ : SquareMatrix₅ K n} {g : ∀ v : Pl K, X (Fv K v) n → ℂ} (hg : IsInvertibleSupportedTestFamily S g) (z : G1 n S × LocalRowColumnVectors K n S) :
    ∀ᶠ y in 𝓝 z, LocalTestFunctionProduct γ g y.1 y.2 = LocalTestFunctionProduct γ g z.1 z.2 := by
  have : ∀ v : S, ∀ᶠ y in 𝓝 z, g v.1 (act (y.1 v) (mk (gL v.1 γ) (y.2 v ∘ .inl) (y.2 v ∘ .inr))) =
      g v.1 (act (z.1 v) (mk (gL v.1 γ) (z.2 v ∘ .inl) (z.2 v ∘ .inr))) := fun v =>
    (((hg v.1 v.2).1.1.comp_continuous (c_pt γ v))).eventually_eq z
  filter_upwards [eventually_all.2 this] with y hy
  exact Finset.prod_congr rfl fun v _ => hy v
theorem isLocallyConstant_fq {C : UnitaryIdeleCharacterPair K} {μ₁ : Measure (G1 n S)} {β : G1 n S → ℝ} (hβ : IsNonnegCompactlySupported β) {γ : SquareMatrix₅ K n} {g : ∀ v : Pl K, X (Fv K v) n → ℂ}
    (hg : IsInvertibleSupportedTestFamily S g) : IsLocallyConstant (fq C μ₁ β γ g) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun q₀ => ?_
  have tube : ∀ᶠ q in 𝓝 q₀, ∀ a ∈ tsupport β, LocalTestFunctionProduct γ g a q = LocalTestFunctionProduct γ g a q₀ := by
    refine hβ.2.1.eventually_forall_of_forall_eventually fun a _ => ?_
    have e1 := Hq_eventually_eq (γ := γ) hg (a, q₀)
    have e2 : ∀ᶠ y : G1 n S × LocalRowColumnVectors K n S in 𝓝 (a, q₀), LocalTestFunctionProduct γ g y.1 q₀ = LocalTestFunctionProduct γ g a q₀ :=
      ((Continuous.prodMk continuous_fst continuous_const : Continuous fun y : G1 n S × LocalRowColumnVectors K n S => (y.1, q₀)).tendsto (a, q₀)).eventually
        (Hq_eventually_eq (γ := γ) hg (a, q₀))
    have e3 : ∀ᶠ y : LocalRowColumnVectors K n S × G1 n S in 𝓝 (q₀, a), LocalTestFunctionProduct γ g y.2 y.1 = LocalTestFunctionProduct γ g a q₀ ∧ LocalTestFunctionProduct γ g y.2 q₀ = LocalTestFunctionProduct γ g a q₀ :=
      (continuous_swap.tendsto (q₀, a)).eventually (e1.and e2)
    filter_upwards [e3] with y hy
    exact hy.1.trans hy.2.symm
  filter_upwards [tube] with q hq
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  by_cases ha : a ∈ tsupport β
  · simp only [hq a ha]
  · simp [image_eq_zero_of_notMem_tsupport ha]
theorem hasCompactSupport_fq {C : UnitaryIdeleCharacterPair K} {μ₁ : Measure (G1 n S)} {β : G1 n S → ℝ} (hβ : IsNonnegCompactlySupported β) {γ : SquareMatrix₅ K n} {g : ∀ v : Pl K, X (Fv K v) n → ℂ}
    (hg : IsInvertibleSupportedTestFamily S g) : HasCompactSupport (fq C μ₁ β γ g) := by
  let M : G1 n S × (∀ v : S, X (Fv K v.1) n) → LocalRowColumnVectors K n S := fun z v =>
    Sum.elim (rw (z.2 v) ᵥ* (z.1 v)⁻¹.val) ((z.1 v).val *ᵥ cl (z.2 v))
  have cM : Continuous M := by
    refine continuous_pi fun v => continuous_pi fun i => ?_
    have c1 : Continuous fun z : G1 n S × (∀ v : S, X (Fv K v.1) n) => z.1 v := (continuous_apply v).comp continuous_fst
    have c2 : Continuous fun z : G1 n S × (∀ v : S, X (Fv K v.1) n) => z.2 v := (continuous_apply v).comp continuous_snd
    rcases i with i | i
    · exact (continuous_apply i).comp ((c_rw.comp c2).matrix_vecMul (continuous_inv_val.comp c1))
    · exact (continuous_apply i).comp ((cval.comp c1).matrix_mulVec (c_cl.comp c2))
  have hB := (hβ.2.1.isCompact.prod (isCompact_univ_pi fun v : S => (hg v.1 v.2).1.2.isCompact)).image cM
  refine HasCompactSupport.of_support_subset_isCompact hB fun q hq => ?_
  obtain ⟨a, ha⟩ : ∃ a, β a * (mu1 C a * LocalTestFunctionProduct γ g a q) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hq (by simp only [fq, hc, integral_zero])
  have h1 : β a ≠ 0 := fun e => ha (by simp [e])
  have h2 : LocalTestFunctionProduct γ g a q ≠ 0 := fun e => ha (by simp [e])
  refine ⟨(a, fun v => act (a v) (mk (gL v.1 γ) (q v ∘ .inl) (q v ∘ .inr))),
    ⟨subset_tsupport β h1, fun v _ => subset_tsupport _ (Finset.prod_ne_zero_iff.1 h2 v (Finset.mem_univ v))⟩, ?_⟩
  funext v i
  rcases i with i | i
  · simp only [M, Sum.elim_inl, act, rw_mk, vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one, vecMul_one]
    rfl
  · simp only [M, Sum.elim_inr, act, cl_mk, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
    rfl
theorem locK_ph0 {C : UnitaryIdeleCharacterPair K} {μ₁ : Measure (G1 n S)} {β : G1 n S → ℝ} (hβ : IsNonnegCompactlySupported β) {γ : SquareMatrix₅ K n} {g : ∀ v : Pl K, X (Fv K v) n → ℂ}
    (hg : IsInvertibleSupportedTestFamily S g) : IsRowColumnTestFunctionAtPlaces S (ph0 C μ₁ β γ g) := ⟨fq C μ₁ β γ g, ⟨isLocallyConstant_fq hβ hg, hasCompactSupport_fq hβ hg⟩, fun p => rfl⟩
end
end LocalActionTorus
end CyclicBaseChange.E.GlobalOrbitalSplitting
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.GlobalOrbitalSplitting
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele adelicMatrixHom₂ jG)
open RankinSelbergTheory (G AdelicRowVector ArchimedeanRowVector μV rv ad Rap Bd)
open SimpleTraceFormula (LG)
namespace LocalActionTorus
section sc
open AdelicSymplecticBasics (Pl)
variable {K : Type} [Field K] [NumberField K]
def sc (T : Finset (Pl K)) (q : ∀ w : T, Fv K w.1) : AdeleRingProduct K := (0, ∑ w : T, upd w.1 0 (q w))
theorem ev_sc (T : Finset (Pl K)) (q : ∀ w : T, Fv K w.1) (w : T) : ev w.1 (sc T q).2 = q w := by
  simp only [sc, map_sum]
  rw [Finset.sum_eq_single w (fun u _ hu => ?_) (fun h => absurd (Finset.mem_univ w) h), ev_update_self]
  rw [ev_update_ne (fun e => hu (Subtype.ext e.symm)), map_zero]
theorem c_sc (T : Finset (Pl K)) : Continuous (sc T) :=
  continuous_const.prodMk (continuous_finsetSum _ fun u _ =>
    (continuous_update_finiteAdele u.1 (zero_mem _)).comp (continuous_apply u))
end sc
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
section fr
variable {k L : Fld} [NumberField k] [NumberField L] {n : ℕ} {h : k ≤ L} {θ : L} {γ : SquareMatrix₅ k n}
def Tq (F : Fr h θ γ) (S : Finset (AutomorphicTensorProduct.Pl k)) (q : ∀ w : ovS h S, Fin 2 → Fv L w.1) : LocalRowColumnVectors k n S := fun v =>
  cv v.1 (Sum.elim (F.R.symm (sc _ fun w => q w 0)) (F.Cc.symm (sc _ fun w => q w 1)))
def LocalFrameCoordinates (F : Fr h θ γ) (S : Finset (AutomorphicTensorProduct.Pl k)) (c : LocalRowColumnVectors k n S) : ∀ w : ovS h S, Fin 2 → Fv L w.1 := fun w =>
  ![ev w.1 (F.R (fun i => sc S fun v => c v (.inl i))).2, ev w.1 (F.Cc (fun i => sc S fun v => c v (.inr i))).2]
theorem continuous_torus_frame_map (F : Fr h θ γ) (S : Finset (AutomorphicTensorProduct.Pl k)) : Continuous (Tq F S) := by
  refine continuous_pi fun v => continuous_pi fun i => ?_
  have c0 : Continuous fun q : (∀ w : ovS h S, Fin 2 → Fv L w.1) => sc (ovS h S) fun w => q w 0 :=
    (c_sc _).comp (continuous_pi fun w => (continuous_apply 0).comp (continuous_apply w))
  have c1 : Continuous fun q : (∀ w : ovS h S, Fin 2 → Fv L w.1) => sc (ovS h S) fun w => q w 1 :=
    (c_sc _).comp (continuous_pi fun w => (continuous_apply 1).comp (continuous_apply w))
  rcases i with i | i
  · exact (ev_cont v.1).comp (continuous_snd.comp ((continuous_apply i).comp ((map_continuous F.R.symm).comp c0)))
  · exact (ev_cont v.1).comp (continuous_snd.comp ((continuous_apply i).comp ((map_continuous F.Cc.symm).comp c1)))
theorem continuous_localFrameCoordinates (F : Fr h θ γ) (S : Finset (AutomorphicTensorProduct.Pl k)) : Continuous (LocalFrameCoordinates F S) := by
  refine continuous_pi fun w => continuous_pi fun j => ?_
  have c0 : Continuous fun c : LocalRowColumnVectors k n S => (fun i => sc S fun v => c v (.inl i) : AdelicRowVector k (Fin n)) :=
    continuous_pi fun i => (c_sc _).comp (continuous_pi fun v => (continuous_apply (Sum.inl i)).comp (continuous_apply v))
  have c1 : Continuous fun c : LocalRowColumnVectors k n S => (fun i => sc S fun v => c v (.inr i) : AdelicRowVector k (Fin n)) :=
    continuous_pi fun i => (c_sc _).comp (continuous_pi fun v => (continuous_apply (Sum.inr i)).comp (continuous_apply v))
  fin_cases j
  · exact (ev_cont w.1).comp (continuous_snd.comp ((map_continuous F.R).comp c0))
  · exact (ev_cont w.1).comp (continuous_snd.comp ((map_continuous F.Cc).comp c1))
theorem cv_sumElim_eq_Tq (F : Fr h θ γ) (S : Finset (AutomorphicTensorProduct.Pl k)) (p : V2 L) :
    (fun v : S => cv v.1 (Sum.elim (F.R.symm (p 0)) (F.Cc.symm (p 1)) : AdelicRowColumn k n)) = Tq F S fun w => cv w.1 p := by
  funext v i
  have key : ∀ w ∈ ov h v.1, w ∈ ovS h S := fun w hw => Finset.mem_biUnion.2 ⟨v.1, v.2, hw⟩
  rcases i with i | i
  · refine congrFun ((F.loc v.1 (F.R.symm (p 0)) (F.R.symm (sc _ fun w => cv w.1 p 0))).2 fun w hw => ?_) i
    rw [F.R.apply_symm_apply, F.R.apply_symm_apply, ev_sc _ _ ⟨w, key w hw⟩]; rfl
  · refine congrFun ((F.locC v.1 (F.Cc.symm (p 1)) (F.Cc.symm (sc _ fun w => cv w.1 p 1))).2 fun w hw => ?_) i
    rw [F.Cc.apply_symm_apply, F.Cc.apply_symm_apply, ev_sc _ _ ⟨w, key w hw⟩]; rfl
theorem Ti_Tq_eq_self (F : Fr h θ γ) (S : Finset (AutomorphicTensorProduct.Pl k)) (q : ∀ w : ovS h S, Fin 2 → Fv L w.1) : LocalFrameCoordinates F S (Tq F S q) = q := by
  funext w j
  obtain ⟨v, hv, hw⟩ := Finset.mem_biUnion.1 w.2
  fin_cases j
  · have e : cv v (fun i => sc S fun u => Tq F S q u (.inl i) : AdelicRowVector k (Fin n)) = cv v (F.R.symm (sc _ fun w => q w 0)) :=
      funext fun i => ev_sc S _ ⟨v, hv⟩
    have := (F.loc v _ _).1 e w.1 hw
    rw [F.R.apply_symm_apply, ev_sc _ _ w] at this
    exact this
  · have e : cv v (fun i => sc S fun u => Tq F S q u (.inr i) : AdelicRowVector k (Fin n)) = cv v (F.Cc.symm (sc _ fun w => q w 1)) :=
      funext fun i => ev_sc S _ ⟨v, hv⟩
    have := (F.locC v _ _).1 e w.1 hw
    rw [F.Cc.apply_symm_apply, ev_sc _ _ w] at this
    exact this
theorem locS_pull_of_locK (F : Fr h θ γ) (S : Finset (AutomorphicTensorProduct.Pl k)) (Ψ : AdelicRowColumn k n → ℂ) (hΨ : IsRowColumnTestFunctionAtPlaces S Ψ) : IsPairTestFunctionAtPlaces (ovS h S) (F.pull Ψ) := by
  obtain ⟨f, hf, e⟩ := hΨ
  refine ⟨f ∘ Tq F S, ⟨hf.1.comp_continuous (continuous_torus_frame_map F S), ?_⟩, fun p => ?_⟩
  · refine HasCompactSupport.of_support_subset_isCompact (hf.2.isCompact.image (continuous_localFrameCoordinates F S)) fun q hq => ?_
    exact ⟨Tq F S q, subset_tsupport _ hq, Ti_Tq_eq_self F S q⟩
  · rw [Fr.pull, e, Function.comp_apply, ← cv_sumElim_eq_Tq F S p]
end fr
end LocalActionTorus
end CyclicBaseChange.E.GlobalOrbitalSplitting
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.GlobalOrbitalSplitting
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele adelicMatrixHom₂ jG)
open RankinSelbergTheory (G AdelicRowVector ArchimedeanRowVector μV rv ad Rap Bd)
open SimpleTraceFormula (LG)
namespace LocalActionTorus
section abs
open scoped Pointwise
variable {A : Type} [Group A] [TopologicalSpace A] [MeasurableSpace A] [LG A]
theorem integral_subgroup_unfolding (μ : Measure A) [μ.IsHaarMeasure] (T : Subgroup A) (hT : IsClosed (T : Set A)) (ν : Measure T) [LG T] [SimpleTraceFormula.IsTwoSidedHaarMeasure ν]
    {β : A → ℝ} (hβ : IsNonnegCompactlySupported β) {Ξ : A → ℂ} (hΞ : Continuous Ξ) (hc : HasCompactSupport Ξ)
    (h1 : ∀ a, Ξ a ≠ 0 → ∫ t : T, β (t.1 * a) ∂ν = 1) :
    ∫ z : T, ∫ a, (β a : ℂ) * Ξ (z.1 * a) ∂μ ∂ν = ∫ a, Ξ a ∂μ := by
  have e1 : ∀ z : T, ∫ a, (β a : ℂ) * Ξ (z.1 * a) ∂μ = ∫ a, (β (z.1⁻¹ * a) : ℂ) * Ξ a ∂μ := fun z => by
    rw [← integral_mul_left_eq_self (fun a => (β (z.1⁻¹ * a) : ℂ) * Ξ a) z.1]
    simp only [inv_mul_cancel_left]
  simp only [e1]
  let f : T → A → ℂ := fun z a => (β (z.1⁻¹ * a) : ℂ) * Ξ a
  have cf : Continuous (Function.uncurry f) := by
    refine Continuous.mul (Complex.continuous_ofReal.comp (hβ.1.comp ?_)) (hΞ.comp continuous_snd)
    exact (continuous_subtype_val.comp continuous_fst).inv.mul continuous_snd
  have ci : IsCompact ((Subtype.val : T → A) ⁻¹' (tsupport Ξ * (tsupport β)⁻¹)) :=
    hT.isClosedEmbedding_subtypeVal.isCompact_preimage (hc.isCompact.mul hβ.2.1.isCompact.inv)
  have hs : HasCompactSupport (Function.uncurry f) := by
    refine HasCompactSupport.of_support_subset_isCompact (ci.prod hc.isCompact) fun z hz => ?_
    have h2 : β (z.1.1⁻¹ * z.2) ≠ 0 := fun e => hz (by simp [Function.uncurry, f, e])
    have h3 : Ξ z.2 ≠ 0 := fun e => hz (by simp [Function.uncurry, f, e])
    refine ⟨?_, subset_tsupport _ h3⟩
    refine Set.mem_preimage.2 (Set.mem_mul.2 ⟨z.2, subset_tsupport _ h3, (z.1.1⁻¹ * z.2)⁻¹, ?_, by group⟩)
    exact Set.inv_mem_inv.2 (subset_tsupport _ h2)
  rw [integral_integral_swap (f := f) (cf.integrable_of_hasCompactSupport hs)]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  show ∫ z : T, (β (z.1⁻¹ * a) : ℂ) * Ξ a ∂ν = Ξ a
  rw [integral_mul_const]
  by_cases h0 : Ξ a = 0
  · simp [h0]
  have := integral_inv_eq_self (fun z : T => (β (z.1 * a) : ℂ)) ν
  simp only [InvMemClass.coe_inv] at this
  rw [this, integral_complex_ofReal, h1 a h0]; simp
theorem chg {I T : Type} [Group I] [TopologicalSpace I] [IsTopologicalGroup I] [MeasurableSpace I] [BorelSpace I]
    [Group T] [TopologicalSpace T] [MeasurableSpace T] [LG T] (e : I ≃* T) (ce : Continuous e) (ce' : Continuous e.symm)
    (m : Measure I) [m.IsHaarMeasure] (ν : Measure T) [ν.IsHaarMeasure] :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ f : T → ℂ, ∫ t, f (e t) ∂m = c * ∫ z, f z ∂ν := by
  have hH : (m.map e).IsHaarMeasure := e.isHaarMeasure_map m ce ce'
  have c1 := Measure.isMulLeftInvariant_eq_smul (m.map e) ν
  have p1 := Measure.haarScalarFactor_pos_of_isHaarMeasure (m.map e) ν
  have he : MeasurableEmbedding e := (Homeomorph.mk e.toEquiv ce ce').measurableEmbedding
  generalize Measure.haarScalarFactor (m.map e) ν = a₁ at c1 p1
  refine ⟨((a₁ : ℝ) : ℂ), Complex.ofReal_ne_zero.2 (NNReal.coe_ne_zero.2 p1.ne'), fun f => ?_⟩
  rw [← he.integral_map, c1, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
end abs
open AdelicSymplecticBasics (Pl)
section reg
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {v : Pl K}
def M1 (p : X (Fv K v) n) : Matrix (Fin n) (Fin n) (Fv K v) := of fun i : Fin n => rw p ᵥ* mt p ^ i.val
def M2 (p : X (Fv K v) n) : Matrix (Fin n) (Fin n) (Fv K v) := of fun i : Fin n => mt p ^ i.val *ᵥ cl p
theorem c_M1 : Continuous (M1 : X (Fv K v) n → _) := continuous_pi fun i => c_rw.matrix_vecMul (continuous_matrixPart.pow i.val)
theorem c_M2 : Continuous (M2 : X (Fv K v) n → _) := continuous_pi fun i => (continuous_matrixPart.pow i.val).matrix_mulVec c_cl
theorem M1_act (b : GLv (Fin n) v) (p : X (Fv K v) n) : M1 (act b p) = M1 p * b.val := by
  refine Matrix.ext fun i j => ?_
  have : rw (act b p) ᵥ* mt (act b p) ^ i.val = (rw p ᵥ* mt p ^ i.val) ᵥ* b.val := by
    have cj : ((b⁻¹).val * mt p * b.val) ^ i.val = (b⁻¹).val * mt p ^ i.val * b.val := Units.conj_pow' b _ _
    simp only [act, matrixPart_mk_local, rw_mk, cj]
    rw [vecMul_vecMul, vecMul_vecMul]
    congr 1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
  exact congrFun this j
theorem M2_act (b : GLv (Fin n) v) (p : X (Fv K v) n) : M2 (act b p) = M2 p * (b⁻¹).valᵀ := by
  refine Matrix.ext fun i j => ?_
  have : mt (act b p) ^ i.val *ᵥ cl (act b p) = (mt p ^ i.val *ᵥ cl p) ᵥ* (b⁻¹).valᵀ := by
    have cj : ((b⁻¹).val * mt p * b.val) ^ i.val = (b⁻¹).val * mt p ^ i.val * b.val := Units.conj_pow' b _ _
    simp only [act, matrixPart_mk_local, cl_mk, cj]
    rw [vecMul_transpose, mulVec_mulVec, mulVec_mulVec]
    congr 1
    rw [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
  exact congrFun this j
theorem orb_cpt {p : X (Fv K v) n} (h1 : D1 p ≠ 0) (h2 : D2 p ≠ 0) {D : Set (X (Fv K v) n)} (hD : IsCompact D) :
    ∃ Q : Set (GLv (Fin n) v), IsCompact Q ∧ ∀ b, act b p ∈ D → b ∈ Q := by
  have u1 : IsUnit (M1 p).det := isUnit_iff_ne_zero.2 h1
  have u2 : IsUnit (M2 p).det := isUnit_iff_ne_zero.2 h2
  have E1 := hD.image (continuous_const.matrix_mul c_M1 : Continuous fun d => (M1 p)⁻¹ * M1 d)
  have E2 := hD.image ((continuous_const.matrix_mul c_M2).matrix_transpose : Continuous fun d => ((M2 p)⁻¹ * M2 d)ᵀ)
  have hc := Units.isClosedEmbedding_embedProduct (α := Matrix (Fin n) (Fin n) (Fv K v))
  refine ⟨_, hc.isCompact_preimage (E1.prod (E2.image MulOpposite.continuous_op)), fun b hb => ?_⟩
  refine ⟨⟨_, hb, ?_⟩, ⟨(b⁻¹).val, ⟨_, hb, ?_⟩, rfl⟩⟩
  · show (M1 p)⁻¹ * M1 (act b p) = b.val
    rw [M1_act, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ u1, Matrix.one_mul]
  · show ((M2 p)⁻¹ * M2 (act b p))ᵀ = (b⁻¹).val
    rw [M2_act, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ u2, Matrix.one_mul, Matrix.transpose_transpose]
end reg
end LocalActionTorus
end CyclicBaseChange.E.GlobalOrbitalSplitting
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.GlobalOrbitalSplitting
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele adelicMatrixHom₂ jG)
open RankinSelbergTheory (G AdelicRowVector ArchimedeanRowVector μV rv ad Rap Bd)
open SimpleTraceFormula (LG)
namespace LocalActionTorus
open AdelicSymplecticBasics (Pl)
open LocalHarmonicAnalysis.FlathNumberField (eV)
section selfDualEulerProduct_of_whittakerL1Bound
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem map_eval_eq_localComponent (z : G K n) (v : Pl K) : (adelicMatrixHom₂ z).map (eV v) = (cp v z.2).val := Matrix.ext fun _ _ => rfl
theorem cv_vecMul_vG (x : AdelicRowVector K (Fin n)) (z : G K n) (v : Pl K) : cv v (x ᵥ* adelicMatrixHom₂ z) = cv v x ᵥ* (cp v z.2).val := by
  funext i
  have := RingHom.map_vecMul (eV v) (adelicMatrixHom₂ z) x i
  rw [map_eval_eq_localComponent] at this
  exact this
theorem localComponent_mulVec (x : AdelicRowVector K (Fin n)) (z : G K n) (v : Pl K) : cv v (adelicMatrixHom₂ z *ᵥ x) = (cp v z.2).val *ᵥ cv v x := by
  funext i
  have := RingHom.map_mulVec (eV v) (adelicMatrixHom₂ z) x i
  rw [map_eval_eq_localComponent] at this
  exact this
theorem inf_vecMul (x : AdelicRowVector K (Fin n)) {z : G K n} (hz : z.1 = 1) : RankinSelbergTheory.inf (x ᵥ* adelicMatrixHom₂ z) = RankinSelbergTheory.inf x := by
  funext i
  have := RingHom.map_vecMul (RingHom.fst (ArchimedeanCompletionProduct K) (FiniteAdeles₄ K)) (adelicMatrixHom₂ z) x i
  have e1 : (adelicMatrixHom₂ z).map (RingHom.fst (ArchimedeanCompletionProduct K) (FiniteAdeles₄ K)) = (adelicMatrixHom₂ (1 : G K n)).map (RingHom.fst (ArchimedeanCompletionProduct K) (FiniteAdeles₄ K)) := Matrix.ext fun b c => by
    show ((fun w => (z.1.1 w).val b c, fun w => (z.1.2 w).val b c) : ArchimedeanCompletionProduct K) =
      ((fun w => ((1 : G K n).1.1 w).val b c, fun w => ((1 : G K n).1.2 w).val b c) : ArchimedeanCompletionProduct K)
    rw [hz]; rfl
  rw [e1, map_one, Matrix.map_one _ (map_zero _) (map_one _), vecMul_one] at this
  exact this
theorem inf_one {z : G K n} (h : ∀ b c, (adelicMatrixHom₂ z b c).1 = (adelicMatrixHom₂ (1 : G K n) b c).1) : z.1 = 1 :=
  Prod.ext (funext fun w => Units.ext (Matrix.ext fun b c => congrFun (congrArg Prod.fst (h b c)) w))
    (funext fun w => Units.ext (Matrix.ext fun b c => congrFun (congrArg Prod.snd (h b c)) w))
theorem fin_one {z : G K n} {v : Pl K} (h : ∀ b c, ev v (adelicMatrixHom₂ z b c).2 = ev v (adelicMatrixHom₂ (1 : G K n) b c).2) : cp v z.2 = 1 :=
  Units.ext (Matrix.ext fun b c => (h b c).trans ((congrFun (congrFun (map_eval_eq_localComponent (1 : G K n) v) b) c).trans (by
    rw [show (1 : G K n).2 = 1 from rfl, map_one])))
theorem single_vecMul_eq_row (z : G K n) (b : Fin n) : (Pi.single b 1 : AdelicRowVector K (Fin n)) ᵥ* adelicMatrixHom₂ z = adelicMatrixHom₂ z b := by
  funext c; simp [Matrix.vecMul, dotProduct, Pi.single_apply]
theorem single_eq_row_one (b : Fin n) : (Pi.single b 1 : AdelicRowVector K (Fin n)) = adelicMatrixHom₂ (1 : G K n) b := by
  rw [← single_vecMul_eq_row, map_one, vecMul_one]
variable {S : Finset (Pl K)} {s : Spl (G K n) (G1 n S)}
theorem j_eq (hs : IsSplittingAt s) {x : G K n} (h1 : x.1 = 1) (h2 : ∀ v ∉ S, cp v x.2 = 1) : s.j (s.p x) = x := by
  have hj := hs.2 (s.p x)
  refine Prod.ext (hj.1.trans h1.symm) (Units.ext (Matrix.ext fun b c => ext_ev fun v => ?_))
  have : cp v (s.j (s.p x)).2 = cp v x.2 := by
    by_cases hv : v ∈ S
    · have e := hs.1 (s.j (s.p x)) ⟨v, hv⟩
      rw [s.pj] at e
      rw [← e]; exact hs.1 x ⟨v, hv⟩
    · rw [hj.2 v hv, h2 v hv]
  exact congrArg (fun g : GLv (Fin n) v => g.val b c) this
variable {γ : SquareMatrix₅ K n} {hγ : γ.det ≠ 0}
theorem inclusion_mem_adelicCentraliser (hz : ∀ x, x ∈ AdelicCentraliser γ ↔ Commute x (γG γ hγ)) {a : G1 n S} (ha : a ∈ SimpleTraceFormula.ElementCentralizer (s.p (γG γ hγ))) : s.j a ∈ AdelicCentraliser γ := (hz _).2 <| by
  have c1 : Commute a (s.p (γG γ hγ)) := (commute_iff_eq _ _).2 (Subgroup.mem_centralizer_singleton_iff.1 ha)
  have c2 : Commute (s.j a) (s.j (s.p (γG γ hγ))) := c1.map s.j
  have c3 := s.com a ((s.j (s.p (γG γ hγ)))⁻¹ * γG γ hγ) (by simp [s.pj])
  have := c2.mul_right c3
  rwa [mul_inv_cancel_left] at this
theorem projection_mem_adelicCentraliser (hz : ∀ x, x ∈ AdelicCentraliser γ ↔ Commute x (γG γ hγ)) {x : G K n} (hx : x ∈ AdelicCentraliser γ) : s.p x ∈ SimpleTraceFormula.ElementCentralizer (s.p (γG γ hγ)) :=
  Subgroup.mem_centralizer_singleton_iff.2 ((commute_iff_eq _ _).1 (((hz x).1 hx).map s.p))
end selfDualEulerProduct_of_whittakerL1Bound
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
section fr
variable {k L : Fld} [NumberField k] [NumberField L] {n : ℕ} {h : k ≤ L} {θ : L} {γ : SquareMatrix₅ k n} (F : Fr h θ γ) {S : Finset (AutomorphicTensorProduct.Pl k)}
theorem tau_inf (t : IdelesSupportedAt (ovS h S)) : (F.τ t.1).1.1 = 1 := by
  refine inf_one fun b c => ?_
  have e := F.Rτ (Pi.single b 1) t.1
  have e1 : (F.R ((Pi.single b 1 : AdelicRowVector k (Fin n)) ᵥ* adelicMatrixHom₂ (F.τ t.1).1)).1 = (F.R (Pi.single b 1)).1 := by
    have e0 : (ideleToAdele t.1).1 = 1 := by
      show ((fun w => (t.1.1.1 w).val, fun w => (t.1.1.2 w).val) : ArchimedeanCompletionProduct L) = 1
      rw [t.2.1]; rfl
    rw [e, Prod.fst_mul, e0, mul_one]
  rw [(F.inf _).1, (F.inf _).1] at e1
  have e3 := congrFun (F.RI.injective e1) c
  rw [single_vecMul_eq_row, single_eq_row_one] at e3
  exact e3
theorem tau_fin (t : IdelesSupportedAt (ovS h S)) {v : AutomorphicTensorProduct.Pl k} (hv : v ∉ S) : cp v (F.τ t.1).1.2 = 1 := fin_one fun b c => by
  have e := F.Rτ (Pi.single b 1) t.1
  have e1 : cv v ((Pi.single b 1 : AdelicRowVector k (Fin n)) ᵥ* adelicMatrixHom₂ (F.τ t.1).1) = cv v (Pi.single b 1) := (F.loc v _ _).2 fun w hw => by
    have hw' : w ∉ ovS h S := fun m => by
      obtain ⟨v', hv', m'⟩ := Finset.mem_biUnion.1 m
      exact hv ((BaseChangeAndInduction.mem_placesOver₆.1 hw).symm.trans (BaseChangeAndInduction.mem_placesOver₆.1 m') ▸ hv')
    have : ev w (ideleToAdele t.1).2 = 1 := t.2.2 w hw'
    rw [e, Prod.snd_mul, map_mul, this, mul_one]
  have e3 := congrFun e1 c
  rw [single_vecMul_eq_row, single_eq_row_one] at e3
  exact e3
theorem IS_tau {t : IdeleGroup₃ L} (h1 : (F.τ t).1.1 = 1) (h2 : ∀ v ∉ S, cp v (F.τ t).1.2 = 1) : t ∈ IdelesSupportedAt (ovS h S) := by
  have e := F.Rτ (rv F.v₀) t
  rw [F.R1, one_mul] at e
  show t.1 = 1 ∧ ∀ w ∉ ovS h S, ev w t.2.val = 1
  constructor
  · have e1 : (ideleToAdele t).1 = 1 := by
      rw [← e, (F.inf _).1, inf_vecMul _ h1, ← (F.inf _).1, F.R1]; rfl
    exact Prod.ext (funext fun w => Units.ext (congrFun (congrArg Prod.fst e1) w))
      (funext fun w => Units.ext (congrFun (congrArg Prod.snd e1) w))
  · intro w hw
    have hv : und h w ∉ S := fun m => hw (Finset.mem_biUnion.2 ⟨_, m, BaseChangeAndInduction.mem_placesOver₆.2 rfl⟩)
    have e2 : cv (und h w) (rv F.v₀ ᵥ* adelicMatrixHom₂ (F.τ t).1) = cv (und h w) (rv F.v₀) := by
      rw [cv_vecMul_vG, h2 _ hv, Units.val_one, vecMul_one]
    have := (F.loc _ _ _).1 e2 w (BaseChangeAndInduction.mem_placesOver₆.2 rfl)
    rw [e, F.R1] at this
    exact this.trans (map_one _)
variable {hγ : γ.det ≠ 0} {s : Spl (G k n) (G1 n S)}
def eT (hs : IsSplittingAt s) (hz : ∀ x, x ∈ AdelicCentraliser γ ↔ Commute x (γG γ hγ)) : IdelesSupportedAt (ovS h S) ≃* SimpleTraceFormula.ElementCentralizer (s.p (γG γ hγ)) where
  toFun t := ⟨s.p (F.τ t.1).1, projection_mem_adelicCentraliser hz (F.τ t.1).2⟩
  invFun z := ⟨F.τ.symm ⟨s.j z.1, inclusion_mem_adelicCentraliser hz z.2⟩, IS_tau F (by rw [F.τ.apply_symm_apply]; exact (hs.2 _).1)
    (fun v hv => by rw [F.τ.apply_symm_apply]; exact (hs.2 _).2 v hv)⟩
  left_inv t := Subtype.ext <| by
    have : (⟨s.j (s.p (F.τ t.1).1), inclusion_mem_adelicCentraliser hz (projection_mem_adelicCentraliser hz (F.τ t.1).2)⟩ : AdelicCentraliser γ) = F.τ t.1 :=
      Subtype.ext (j_eq hs (tau_inf F t) fun v hv => tau_fin F t hv)
    show F.τ.symm ⟨s.j (s.p (F.τ t.1).1), _⟩ = t.1
    rw [this, F.τ.symm_apply_apply]
  right_inv z := Subtype.ext <| by
    show s.p (F.τ (F.τ.symm ⟨s.j z.1, _⟩)).1 = z.1
    rw [F.τ.apply_symm_apply, s.pj]
  map_mul' a b := Subtype.ext <| by
    show s.p (F.τ (a.1 * b.1)).1 = s.p (F.τ a.1).1 * s.p (F.τ b.1).1
    rw [map_mul, Subgroup.coe_mul, map_mul]
theorem eT_val (hs : IsSplittingAt s) (hz : ∀ x, x ∈ AdelicCentraliser γ ↔ Commute x (γG γ hγ)) (t : IdelesSupportedAt (ovS h S)) :
    ((eT F hs hz t).1 : G1 n S) = s.p (F.τ t.1).1 := rfl
theorem j_eT (hs : IsSplittingAt s) (hz : ∀ x, x ∈ AdelicCentraliser γ ↔ Commute x (γG γ hγ)) (t : IdelesSupportedAt (ovS h S)) :
    s.j (eT F hs hz t).1 = (F.τ t.1).1 := j_eq hs (tau_inf F t) fun v hv => tau_fin F t hv
theorem eT_cont (hs : IsSplittingAt s) (hz : ∀ x, x ∈ AdelicCentraliser γ ↔ Commute x (γG γ hγ)) : Continuous (eT F hs hz) :=
  Continuous.subtype_mk (s.cp.comp (continuous_subtype_val.comp ((map_continuous F.τ).comp continuous_subtype_val))) _
theorem eT_cont' (hs : IsSplittingAt s) (hz : ∀ x, x ∈ AdelicCentraliser γ ↔ Commute x (γG γ hγ)) : Continuous (eT F hs hz).symm :=
  Continuous.subtype_mk ((map_continuous F.τ.symm).comp (Continuous.subtype_mk (s.cj.comp continuous_subtype_val) _)) _
end fr
end LocalActionTorus
end CyclicBaseChange.E.GlobalOrbitalSplitting
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace CyclicBaseChange.E.GlobalOrbitalSplitting
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele adelicMatrixHom₂ jG)
open RankinSelbergTheory (G AdelicRowVector ArchimedeanRowVector μV rv ad Rap Bd)
open SimpleTraceFormula (LG)
namespace LocalActionTorus
open AdelicSymplecticBasics (Pl)
open LocalHarmonicAnalysis.FlathNumberField (eV)
section loc
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {v : Pl K}
theorem act_comm (b : GLv (Fin n) v) {g : Matrix (Fin n) (Fin n) (Fv K v)} (hb : b.val * g = g * b.val) (x y) :
    act b (mk g x y) = mk g (x ᵥ* b.val) ((b⁻¹).val *ᵥ y) := by
  simp only [act, matrixPart_mk_local, rw_mk, cl_mk]
  rw [Matrix.mul_assoc, ← hb, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
theorem D1_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (p : X A n) : D1 (f ∘ p) = f (D1 p) := by
  rw [D1, D1, RingHom.map_det]
  congr 1
  refine Matrix.ext fun i j => ?_
  have e : mt (f ∘ p) ^ i.val = (mt p ^ i.val).map f := (map_pow f.mapMatrix (mt p) i.val).symm
  have := RingHom.map_vecMul f (mt p ^ i.val) (rw p) j
  show (rw (f ∘ p) ᵥ* mt (f ∘ p) ^ i.val) j = f ((rw p ᵥ* mt p ^ i.val) j)
  rw [this, e]; rfl
theorem D2_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (p : X A n) : D2 (f ∘ p) = f (D2 p) := by
  rw [D2, D2, RingHom.map_det]
  congr 1
  refine Matrix.ext fun i j => ?_
  have e : mt (f ∘ p) ^ i.val = (mt p ^ i.val).map f := (map_pow f.mapMatrix (mt p) i.val).symm
  have := RingHom.map_mulVec f (mt p ^ i.val) (cl p) j
  show (mt (f ∘ p) ^ i.val *ᵥ cl (f ∘ p)) j = f ((mt p ^ i.val *ᵥ cl p) j)
  rw [this, e]; rfl
theorem D1_P {c : GLv (Fin n) v} {g : Matrix (Fin n) (Fin n) (Fv K v)} (hc : c.val * g = g * c.val) (x y) :
    D1 (mk g (x ᵥ* c.val) y : X (Fv K v) n) = D1 (mk g x y : X (Fv K v) n) * c.val.det := by
  have e : (mk g (x ᵥ* c.val) y : X (Fv K v) n) = act c (mk g x (c.val *ᵥ y)) := by
    rw [act_comm c hc, mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
  have e2 := M1_act c (mk g x (c.val *ᵥ y) : X (Fv K v) n)
  rw [e]
  show (M1 _).det = (M1 (mk g x y : X (Fv K v) n)).det * _
  rw [e2, Matrix.det_mul]; rfl
end loc
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
section fr
variable {k L : Fld} [NumberField k] [NumberField L] {n : ℕ} {h : k ≤ L} {θ : L} {γ : SquareMatrix₅ k n} (F : Fr h θ γ) {S : Finset (AutomorphicTensorProduct.Pl k)}
def IdelePointAtPlace (a : IdeleGroup₃ L) (v : AutomorphicTensorProduct.Pl k) : X (Fv k v) n := mk (gL v γ) (cv v (F.R.symm (ideleToAdele a))) (cv v (rv F.w₀))
theorem R_sym (a : IdeleGroup₃ L) : F.R.symm (ideleToAdele a) = rv F.v₀ ᵥ* adelicMatrixHom₂ (F.τ a).1 := by
  have := F.Rτ (rv F.v₀) a
  rw [F.R1, one_mul] at this
  rw [← this, F.R.symm_apply_apply]
theorem C_sym (a : IdeleGroup₃ L) : F.Cc.symm (ideleToAdele a) = adelicMatrixHom₂ (F.τ a).1 *ᵥ rv F.w₀ := by
  have := F.Cτ (rv F.w₀) a
  rw [F.C1, one_mul] at this
  rw [← this, F.Cc.symm_apply_apply]
theorem cp_mul_gL_comm {x : G k n} (hx : x ∈ AdelicCentraliser γ) (v : AutomorphicTensorProduct.Pl k) : (cp v x.2).val * gL v γ = gL v γ * (cp v x.2).val := by
  have e := congrArg (fun M => M.map (eV v)) (show adelicMatrixHom₂ x * γ.map (φK k) = γ.map (φK k) * adelicMatrixHom₂ x from hx)
  simp only [Matrix.map_mul, map_eval_eq_localComponent] at e
  exact e
theorem mk_map (v : AutomorphicTensorProduct.Pl k) : (mk (gL v γ) (cv v (rv F.v₀)) (cv v (rv F.w₀)) : X (Fv k v) n) =
    algebraMap k (Fv k v) ∘ mk γ F.v₀ F.w₀ := by
  funext i
  rcases i with ⟨a, b⟩ | a | a <;> rfl
theorem D1_ne (a : IdeleGroup₃ L) (v : AutomorphicTensorProduct.Pl k) : D1 (IdelePointAtPlace F a v) ≠ 0 := by
  rw [IdelePointAtPlace, R_sym, cv_vecMul_vG, D1_P (c := cp v (F.τ a).1.2) (cp_mul_gL_comm (F.τ a).2 v)]
  refine mul_ne_zero ?_ ((Matrix.isUnit_iff_isUnit_det _).1 (cp v (F.τ a).1.2).isUnit).ne_zero
  rw [mk_map, D1_map]
  exact (map_ne_zero _).2 F.reg.1.ne_zero
theorem D2_ne (a : IdeleGroup₃ L) (v : AutomorphicTensorProduct.Pl k) : D2 (IdelePointAtPlace F a v) ≠ 0 := by
  have : D2 (IdelePointAtPlace F a v) = D2 (mk (gL v γ) (cv v (rv F.v₀)) (cv v (rv F.w₀)) : X (Fv k v) n) := rfl
  rw [this, mk_map, D2_map]
  exact (map_ne_zero _).2 F.reg.2.ne_zero
variable {hγ : γ.det ≠ 0} {s : Spl (G k n) (G1 n S)}
theorem b_v (hs : IsSplittingAt s) (hz : ∀ x, x ∈ AdelicCentraliser γ ↔ Commute x (γG γ hγ)) (t : IdelesSupportedAt (ovS h S)) (v : S) :
    (eT F hs hz t).1 v = cp v.1 (F.τ t.1).1.2 := hs.1 _ v
theorem pt_eq (hs : IsSplittingAt s) (hz : ∀ x, x ∈ AdelicCentraliser γ ↔ Commute x (γG γ hγ)) (a : IdeleGroup₃ L) (t : IdelesSupportedAt (ovS h S)) (v : S) :
    (mk (gL v.1 γ) (cv v.1 (F.R.symm (ideleToAdele (a * t.1)))) (cv v.1 (F.Cc.symm (ideleToAdele t.1⁻¹))) : X (Fv k v.1) n) =
      act ((eT F hs hz t).1 v) (IdelePointAtPlace F a v.1) := by
  have e1 : F.R.symm (ideleToAdele (a * t.1)) = F.R.symm (ideleToAdele a) ᵥ* adelicMatrixHom₂ (F.τ t.1).1 := by
    have : F.R (F.R.symm (ideleToAdele a) ᵥ* adelicMatrixHom₂ (F.τ t.1).1) = ideleToAdele (a * t.1) := by rw [F.Rτ, F.R.apply_symm_apply, map_mul]
    rw [← this, F.R.symm_apply_apply]
  have e2 : cp v.1 (F.τ t.1⁻¹).1.2 = (cp v.1 (F.τ t.1).1.2)⁻¹ := by
    rw [map_inv, InvMemClass.coe_inv, show ((F.τ t.1).1⁻¹).2 = ((F.τ t.1).1.2)⁻¹ from rfl, map_inv]
  rw [b_v, IdelePointAtPlace, act_comm _ (cp_mul_gL_comm (F.τ t.1).2 v.1), e1, C_sym, cv_vecMul_vG, localComponent_mulVec, e2]
end fr
section xi
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {S : Finset (AdelicSymplecticBasics.Pl K)}
def SplitPlacesIntegrand (C : UnitaryIdeleCharacterPair K) (g : ∀ v : AdelicSymplecticBasics.Pl K, X (Fv K v) n → ℂ) (P : ∀ v : AdelicSymplecticBasics.Pl K, X (Fv K v) n) (x : G1 n S) : ℂ :=
  mu1 C x * ∏ v : S, g v.1 (act (x v) (P v.1))
theorem characterQuotient_eq_div {C : UnitaryIdeleCharacterPair K} {s : Spl (G K n) (G1 n S)}
    (sj : ∀ a, ∀ χ : IdeleGroup₃ K →* ℂˣ, χ (adelicDet (s.j a)) = ∏ v : S, χ (localIdeleEmbedding₂ v.1 (GeneralLinearGroup.det (a v)))) (a : G1 n S) :
    mu1 C a = (C.χ₁ (adelicDet (s.j a)) / C.χ₂ (adelicDet (s.j a)) : ℂ) := by
  rw [sj a C.χ₁, sj a C.χ₂, Units.coe_prod, Units.coe_prod, mu1, Finset.prod_div_distrib]
theorem characterQuotient_mul {C : UnitaryIdeleCharacterPair K} {s : Spl (G K n) (G1 n S)}
    (sj : ∀ a, ∀ χ : IdeleGroup₃ K →* ℂˣ, χ (adelicDet (s.j a)) = ∏ v : S, χ (localIdeleEmbedding₂ v.1 (GeneralLinearGroup.det (a v)))) (a b : G1 n S) :
    mu1 C (a * b) = mu1 C a * mu1 C b := by
  simp only [characterQuotient_eq_div sj, map_mul, adelicDet_mul, Units.val_mul]
  rw [mul_div_mul_comm]
theorem continuous_characterQuotient {C : UnitaryIdeleCharacterPair K} {s : Spl (G K n) (G1 n S)}
    (sj : ∀ a, ∀ χ : IdeleGroup₃ K →* ℂˣ, χ (adelicDet (s.j a)) = ∏ v : S, χ (localIdeleEmbedding₂ v.1 (GeneralLinearGroup.det (a v)))) :
    Continuous (mu1 C : G1 n S → ℂ) := by
  have e : (mu1 C : G1 n S → ℂ) = fun a => (C.χ₁ (adelicDet (s.j a)) / C.χ₂ (adelicDet (s.j a)) : ℂ) := funext (characterQuotient_eq_div sj)
  rw [e]
  have c : Continuous fun a : G1 n S => adelicDet (s.j a) := continuous_adelicDet.comp s.cj
  exact (Units.continuous_val.comp (C.c₁.comp c)).div (Units.continuous_val.comp (C.c₂.comp c)) fun a => (C.χ₂ _).ne_zero
theorem Xi_cont {C : UnitaryIdeleCharacterPair K} {s : Spl (G K n) (G1 n S)} {g : ∀ v : AdelicSymplecticBasics.Pl K, X (Fv K v) n → ℂ} (hg : IsInvertibleSupportedTestFamily S g) (P : ∀ v : AdelicSymplecticBasics.Pl K, X (Fv K v) n)
    (sj : ∀ a, ∀ χ : IdeleGroup₃ K →* ℂˣ, χ (adelicDet (s.j a)) = ∏ v : S, χ (localIdeleEmbedding₂ v.1 (GeneralLinearGroup.det (a v)))) :
    Continuous (SplitPlacesIntegrand C g P : G1 n S → ℂ) :=
  (continuous_characterQuotient sj).mul (continuous_finsetProd _ fun v _ => (hg v.1 v.2).1.1.continuous.comp
    (c_act' (continuous_apply v) continuous_const))
theorem Xi_cs {C : UnitaryIdeleCharacterPair K} {g : ∀ v : AdelicSymplecticBasics.Pl K, X (Fv K v) n → ℂ} (hg : IsInvertibleSupportedTestFamily S g) {P : ∀ v : AdelicSymplecticBasics.Pl K, X (Fv K v) n}
    (h1 : ∀ v, D1 (P v) ≠ 0) (h2 : ∀ v, D2 (P v) ≠ 0) : HasCompactSupport (SplitPlacesIntegrand C g P : G1 n S → ℂ) := by
  have : T2Space (G1 n S) := SimpleTraceFormula.LG.toT2Space
  choose Q hQ hm using fun v : S => orb_cpt (h1 v.1) (h2 v.1) (hg v.1 v.2).1.2.isCompact
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_univ_pi hQ) fun x hx v _ => hm v _ (subset_tsupport _ ?_)
  have h3 : ∏ v : S, g v.1 (act (x v) (P v.1)) ≠ 0 := fun e => hx (by rw [SplitPlacesIntegrand, e, mul_zero])
  exact Finset.prod_ne_zero_iff.1 h3 v (Finset.mem_univ v)
theorem Xi_int (C : UnitaryIdeleCharacterPair K) (g : ∀ v : AdelicSymplecticBasics.Pl K, X (Fv K v) n → ℂ) (P : ∀ v : AdelicSymplecticBasics.Pl K, X (Fv K v) n) (μ : ∀ v : AdelicSymplecticBasics.Pl K, Measure (GLv (Fin n) v))
    [∀ v, SigmaFinite (μ v)] : ∫ x, (SplitPlacesIntegrand C g P x : ℂ) ∂Measure.pi (fun v : S => μ v.1) = ∏ v : S, localOrbitalIntegral C (μ v.1) (g v.1) (P v.1) := by
  simp only [localOrbitalIntegral]
  rw [← integral_fintype_prod_eq_prod]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [SplitPlacesIntegrand, mu1]
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun v _ => mul_comm _ _
end xi
end LocalActionTorus
end CyclicBaseChange.E.GlobalOrbitalSplitting
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace CyclicBaseChange.E.GlobalOrbitalSplitting
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele adelicMatrixHom₂ jG)
open RankinSelbergTheory (G AdelicRowVector ArchimedeanRowVector μV rv ad Rap Bd)
open SimpleTraceFormula (LG)
namespace LocalActionTorus
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
section fr
variable {k L : Fld} [NumberField k] [NumberField L] {n : ℕ} {h : k ≤ L} {θ : L} {γ : SquareMatrix₅ k n} (F : Fr h θ γ) {S : Finset (AutomorphicTensorProduct.Pl k)}
  {hγ : γ.det ≠ 0} {s : Spl (G k n) (G1 n S)}
theorem pull_mul_characterQuotient_eq_integral {C : UnitaryIdeleCharacterPair k} {C' : UnitaryIdeleCharacterPair L} (hN : IsNormPullbackCharacters h C C') (hs : IsSplittingAt s) (hz : ∀ x, x ∈ AdelicCentraliser γ ↔ Commute x (γG γ hγ))
    (sj : ∀ a, ∀ χ : IdeleGroup₃ k →* ℂˣ, χ (adelicDet (s.j a)) = ∏ v : S, χ (localIdeleEmbedding₂ v.1 (GeneralLinearGroup.det (a v))))
    (μ₁ : Measure (G1 n S)) (β : G1 n S → ℝ) (g : ∀ v : AutomorphicTensorProduct.Pl k, X (Fv k v) n → ℂ) (a : IdeleGroup₃ L) (t : IdelesSupportedAt (ovS h S)) :
    F.pull (ph0 C μ₁ β γ g) ![ideleToAdele (a * t.1), ideleToAdele t.1⁻¹] * (C'.χ₁ t.1 / C'.χ₂ t.1 : ℂ) =
      ∫ x, (β x : ℂ) * SplitPlacesIntegrand C g (IdelePointAtPlace F a) ((eT F hs hz t).1 * x) ∂μ₁ := by
  have hc : (C'.χ₁ t.1 / C'.χ₂ t.1 : ℂ) = mu1 C (eT F hs hz t).1 := by
    rw [characterQuotient_eq_div sj, j_eT, F.det, (hN t.1).1, (hN t.1).2]
  rw [hc, Fr.pull, ph0, ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have e : ∀ v : S, g v.1 (act (x v) (mk (gL v.1 γ) (cv v.1 (F.R.symm (ideleToAdele (a * t.1)))) (cv v.1 (F.Cc.symm (ideleToAdele t.1⁻¹))))) =
      g v.1 (act (((eT F hs hz t).1 * x) v) (IdelePointAtPlace F a v.1)) := fun v => by
    rw [pt_eq F hs hz a t v, act_act]; rfl
  show (β x : ℂ) * (mu1 C x * ∏ v : S, g v.1 (act (x v) (mk (gL v.1 γ) (cv v.1 (F.R.symm (ideleToAdele (a * t.1))))
    (cv v.1 (F.Cc.symm (ideleToAdele t.1⁻¹)))))) * mu1 C (eT F hs hz t).1 = (β x : ℂ) * SplitPlacesIntegrand C g (IdelePointAtPlace F a) ((eT F hs hz t).1 * x)
  rw [Finset.prod_congr rfl fun v _ => e v, SplitPlacesIntegrand, characterQuotient_mul sj]
  ring
theorem xi_c {C : UnitaryIdeleCharacterPair k} (g : ∀ v : AutomorphicTensorProduct.Pl k, X (Fv k v) n → ℂ) (hg : IsInvertibleSupportedTestFamily S g)
    (sj : ∀ a, ∀ χ : IdeleGroup₃ k →* ℂˣ, χ (adelicDet (s.j a)) = ∏ v : S, χ (localIdeleEmbedding₂ v.1 (GeneralLinearGroup.det (a v)))) (a : IdeleGroup₃ L) :
    Continuous (SplitPlacesIntegrand C g (IdelePointAtPlace F a) : G1 n S → ℂ) := Xi_cont hg _ sj
theorem xi_h {C : UnitaryIdeleCharacterPair k} (g : ∀ v : AutomorphicTensorProduct.Pl k, X (Fv k v) n → ℂ) (hg : IsInvertibleSupportedTestFamily S g) (a : IdeleGroup₃ L) :
    HasCompactSupport (SplitPlacesIntegrand C g (IdelePointAtPlace F a) : G1 n S → ℂ) := Xi_cs hg (D1_ne F a) (D2_ne F a)
theorem torusIntegral_all {C : UnitaryIdeleCharacterPair k} {C' : UnitaryIdeleCharacterPair L} (hN : IsNormPullbackCharacters h C C') (hs : IsSplittingAt s) (hz : ∀ x, x ∈ AdelicCentraliser γ ↔ Commute x (γG γ hγ))
    (sj : ∀ a, ∀ χ : IdeleGroup₃ k →* ℂˣ, χ (adelicDet (s.j a)) = ∏ v : S, χ (localIdeleEmbedding₂ v.1 (GeneralLinearGroup.det (a v))))
    (μ₁ : Measure (G1 n S)) (β : G1 n S → ℝ) (g : ∀ v : AutomorphicTensorProduct.Pl k, X (Fv k v) n → ℂ) (a : IdeleGroup₃ L) (m : Measure (IdelesSupportedAt (ovS h S))) :
    WL C' (ovS h S) m (F.pull (ph0 C μ₁ β γ g)) a =
      ∫ t : IdelesSupportedAt (ovS h S), (fun z : SimpleTraceFormula.ElementCentralizer (s.p (γG γ hγ)) => ∫ x, (β x : ℂ) * SplitPlacesIntegrand C g (IdelePointAtPlace F a) (z.1 * x) ∂μ₁) (eT F hs hz t) ∂m :=
  integral_congr_ae (Eventually.of_forall fun t => pull_mul_characterQuotient_eq_integral F hN hs hz sj μ₁ β g a t)
theorem integral_cutoff_centraliser_eq_one {C : UnitaryIdeleCharacterPair k} {g : ∀ v : AutomorphicTensorProduct.Pl k, X (Fv k v) n → ℂ} (hs : IsSplittingAt s) {ν₁ : Measure (SimpleTraceFormula.ElementCentralizer (s.p (γG γ hγ)))} {β : G1 n S → ℝ}
    (hB : IsBruhatFunctionOnOrbit (s.p (γG γ hγ)) ν₁ g β) (a : IdeleGroup₃ L) (x : G1 n S) (hx : SplitPlacesIntegrand C g (IdelePointAtPlace F a) x ≠ 0) :
    ∫ t : SimpleTraceFormula.ElementCentralizer (s.p (γG γ hγ)), β (t.1 * x) ∂ν₁ = 1 := by
  refine hB.2 x fun v => ?_
  have h3 : ∏ v : S, g v.1 (act (x v) (IdelePointAtPlace F a v.1)) ≠ 0 := fun e => hx (by rw [SplitPlacesIntegrand, e, mul_zero])
  have h4 := Finset.prod_ne_zero_iff.1 h3 v (Finset.mem_univ v)
  have e : ((x v)⁻¹ * s.p (γG γ hγ) v * x v).val = (x v)⁻¹.val * gL v.1 γ * (x v).val := by
    rw [Units.val_mul, Units.val_mul, p_γ hs γ hγ v]; rfl
  exact ⟨_, _, by rw [e]; exact h4⟩
theorem integral_integral_mul_Xi {C : UnitaryIdeleCharacterPair k} {g : ∀ v : AutomorphicTensorProduct.Pl k, X (Fv k v) n → ℂ} (hg : IsInvertibleSupportedTestFamily S g) (hs : IsSplittingAt s)
    (hcm : ∀ a ∈ SimpleTraceFormula.ElementCentralizer (s.p (γG γ hγ)), ∀ b ∈ SimpleTraceFormula.ElementCentralizer (s.p (γG γ hγ)), a * b = b * a)
    (sj : ∀ a, ∀ χ : IdeleGroup₃ k →* ℂˣ, χ (adelicDet (s.j a)) = ∏ v : S, χ (localIdeleEmbedding₂ v.1 (GeneralLinearGroup.det (a v))))
    (μ₁ : Measure (G1 n S)) [μ₁.IsHaarMeasure] (ν₁ : Measure (SimpleTraceFormula.ElementCentralizer (s.p (γG γ hγ)))) [ν₁.IsHaarMeasure] {β : G1 n S → ℝ}
    (hB : IsBruhatFunctionOnOrbit (s.p (γG γ hγ)) ν₁ g β) (a : IdeleGroup₃ L) :
    ∫ z : SimpleTraceFormula.ElementCentralizer (s.p (γG γ hγ)), ∫ x, (β x : ℂ) * SplitPlacesIntegrand C g (IdelePointAtPlace F a) (z.1 * x) ∂μ₁ ∂ν₁ = ∫ x, SplitPlacesIntegrand C g (IdelePointAtPlace F a) x ∂μ₁ :=
  have hcl := isClosed_adelicCentraliser (s.p (γG γ hγ))
  have hlg : LG (SimpleTraceFormula.ElementCentralizer (s.p (γG γ hγ))) := SimpleTraceFormula.LG.sub _ hcl
  have huh : SimpleTraceFormula.IsTwoSidedHaarMeasure ν₁ := SimpleTraceFormula.IsTwoSidedHaarMeasure.of_comm' ν₁ fun x y => Subtype.ext (hcm x x.2 y y.2)
  integral_subgroup_unfolding μ₁ _ hcl ν₁ hB.1 (xi_c F g hg sj a) (xi_h F g hg a) (integral_cutoff_centraliser_eq_one F hs hB a)
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem torusIntegral_eq_prod_localOrbitalIntegral {C : UnitaryIdeleCharacterPair k} {C' : UnitaryIdeleCharacterPair L} (hN : IsNormPullbackCharacters h C C') {g : ∀ v : AutomorphicTensorProduct.Pl k, X (Fv k v) n → ℂ} (hg : IsInvertibleSupportedTestFamily S g) (hs : IsSplittingAt s)
    (hz : ∀ x, x ∈ AdelicCentraliser γ ↔ Commute x (γG γ hγ))
    (hcm : ∀ a ∈ SimpleTraceFormula.ElementCentralizer (s.p (γG γ hγ)), ∀ b ∈ SimpleTraceFormula.ElementCentralizer (s.p (γG γ hγ)), a * b = b * a)
    (sj : ∀ a, ∀ χ : IdeleGroup₃ k →* ℂˣ, χ (adelicDet (s.j a)) = ∏ v : S, χ (localIdeleEmbedding₂ v.1 (GeneralLinearGroup.det (a v))))
    (μ₁ : Measure (G1 n S)) [μ₁.IsHaarMeasure] (ν₁ : Measure (SimpleTraceFormula.ElementCentralizer (s.p (γG γ hγ)))) [ν₁.IsHaarMeasure] {β : G1 n S → ℝ}
    (hB : IsBruhatFunctionOnOrbit (s.p (γG γ hγ)) ν₁ g β) (m : Measure (IdelesSupportedAt (ovS h S))) [m.IsHaarMeasure] (μ : ∀ v : AutomorphicTensorProduct.Pl k, Measure (GLv (Fin n) v))
    [∀ v, (μ v).IsHaarMeasure] : ∃ c ≠ 0, ∀ a : IdeleGroup₃ L, WL C' (ovS h S) m (F.pull (ph0 C μ₁ β γ g)) a =
      c * ∏ v ∈ S, localOrbitalIntegral C (μ v) (g v) (mk (gL v γ) (cv v (F.R.symm (ideleToAdele a))) (cv v (rv F.w₀))) := by
  have hlg : LG (SimpleTraceFormula.ElementCentralizer (s.p (γG γ hγ))) := SimpleTraceFormula.LG.sub _ (isClosed_adelicCentraliser _)
  have hμu : ∀ v, SimpleTraceFormula.IsTwoSidedHaarMeasure (μ v) := fun v => SimpleTraceFormula.Soft.isTwoSidedHaarMeasure_localGL v (μ v)
  have hsf : ∀ v, SigmaFinite (μ v) := fun v => by
    have := hasCompactOpenSubgroupBasis_local (n := n) v
    infer_instance
  obtain ⟨a₁, n₁, f₁⟩ := chg (eT F hs hz) (eT_cont F hs hz) (eT_cont' F hs hz) m ν₁
  obtain ⟨a₂, n₂, f₂⟩ := chg (MulEquiv.refl (G1 n S)) continuous_id continuous_id μ₁ (Measure.pi fun v : S => μ v.1)
  refine ⟨a₁ * a₂, mul_ne_zero n₁ n₂, fun a => ?_⟩
  have s3 : ∫ x, SplitPlacesIntegrand C g (IdelePointAtPlace F a) x ∂μ₁ = a₂ * ∫ x, SplitPlacesIntegrand C g (IdelePointAtPlace F a) x ∂(Measure.pi fun v : S => μ v.1) := f₂ _
  rw [torusIntegral_all F hN hs hz sj μ₁ β g a m, f₁ fun z => ∫ x, (β x : ℂ) * SplitPlacesIntegrand C g (IdelePointAtPlace F a) (z.1 * x) ∂μ₁,
    integral_integral_mul_Xi F hg hs hcm sj μ₁ ν₁ hB a, s3, Xi_int,
    Finset.prod_coe_sort S fun v => localOrbitalIntegral C (μ v) (g v) (IdelePointAtPlace F a v), mul_assoc]
  rfl
end fr
end LocalActionTorus
open LocalActionTorus in
theorem centralizerBruhatFunction_of_exists (bru : BruhatFunctionExists) : CentralizerBruhatFunction := by
  intro K _ _ n S s γ h g ν₁ hs hn hi hg hν
  have hp := proper_centralizer_of_irreducible_charpoly hs h hn hi
  have hc := loc_comm hs h hn hi
  choose Q hQ hQm using fun v : S => supp_cpt (hg v.1 v.2).1 (hg v.1 v.2).2
  obtain ⟨Q', hQ', hq⟩ := hp _ (isCompact_univ_pi hQ)
  obtain ⟨β, hβ, h1, h2⟩ := bru (G1 n S) (SimpleTraceFormula.ElementCentralizer (s.p (γG γ h))) ν₁ Q' (isClosed_adelicCentraliser _) hc hν hQ'
  refine ⟨β, hβ, fun a ha => ?_⟩
  obtain ⟨t, q, hqm, e⟩ := hq a (fun v _ => hQm v _ (ha v))
  rw [e]; exact h2 t.1 t.2 q hqm
open LocalActionTorus WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction in
theorem ph1 : AveragedFunctionIsLocal := fun k L _ _ h n θ γ F C C' _ S => ⟨fun μ₁ β g _ hβ hg => locK_ph0 hβ hg, fun Ψ hΨ => locS_pull_of_locK F S Ψ hΨ⟩
set_option backward.isDefEq.respectTransparency false in
open LocalActionTorus WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction in
theorem ph2 (sec : SplittingAndTorusExistence) : KirillovFunctionFormula := fun k L _ _ h n θ γ F C C' hN hγ S s μ₁ ν₁ β g hs hn hi hμ₁ hν₁ hg hB m μ hm hμ =>
  torusIntegral_eq_prod_localOrbitalIntegral F hN hg hs ((sec k n).2.2 γ hγ hn hi).1 (loc_comm hs hγ hn hi) (fun a => ((sec k n).2.1 S s hs a).1) μ₁ ν₁ hB m μ
end CyclicBaseChange.E.GlobalOrbitalSplitting
end
end
