import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.Defs
import Gln.ForMathlib.Compatibility.ShortNames
open MeasureTheory Matrix Filter Topology Set
open LocalHarmonicAnalysis LocalHarmonicAnalysis.IntertwinerWhittakerLemmas
open scoped ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange
variable {G A : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {V V' V'' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']
  [NormedAddCommGroup V''] [NormedSpace ℝ V''] (L : LG G A)
def IsLocallySmoothRestriction (φ : G → V) : Prop := ∀ x, ∃ F : A → V, ContDiff ℝ ∞ F ∧ ∀ᶠ y in 𝓝 x, φ y = F (L.r y)
def dL (Z : L.g) (φ : G → V) (x : G) : V := deriv (fun t => φ (L.ex Z t * x)) 0
def rightLieDerivative₂ (Z : L.g) (φ : G → V) (x : G) : V := deriv (fun t => φ (x * L.ex Z t)) 0
variable {L} {φ : G → V} {ψ : G → V'}
theorem exists_glob {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {F : E → V} {M : E}
    (h : ∀ᶠ N in 𝓝 M, ContDiffAt ℝ ∞ F N) : ∃ F' : E → V, ContDiff ℝ ∞ F' ∧ F =ᶠ[𝓝 M] F' := by
  obtain ⟨W, hW, oW, mW⟩ := eventually_nhds_iff.1 h
  obtain ⟨ε, e0, hε⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (oW.mem_nhds mW)
  let b : ContDiffBump M := ⟨ε / 2, ε, by positivity, by linarith⟩
  refine ⟨fun N => b N • F N, contDiff_iff_contDiffAt.2 fun N => ?_, ?_⟩
  · by_cases hN : N ∈ W
    · exact b.contDiff.contDiffAt.smul (hW N hN)
    · have : N ∉ tsupport b := by rw [b.tsupport_eq]; exact fun h => hN (hε h)
      refine contDiffAt_const (c := 0) |>.congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 this] with y hy using by simp [hy]
  · filter_upwards [b.eventuallyEq_one] with y hy using by simp [hy]
theorem IsLocallySmoothRestriction.of_ev (h : ∀ x, ∃ F : A → V, (∀ᶠ N in 𝓝 (L.r x), ContDiffAt ℝ ∞ F N) ∧ ∀ᶠ y in 𝓝 x, φ y = F (L.r y)) :
    IsLocallySmoothRestriction L φ := fun x => by
  obtain ⟨F, h1, h2⟩ := h x
  obtain ⟨F', h3, h4⟩ := exists_glob h1
  exact ⟨F', h3, by filter_upwards [h2, L.emb.continuous.continuousAt.eventually h4] with y a b using a.trans b⟩
theorem IsLocallySmoothRestriction.cont (h : IsLocallySmoothRestriction L φ) : Continuous φ := continuous_iff_continuousAt.2 fun x => by
  obtain ⟨F, h1, h2⟩ := h x
  exact (h1.continuous.comp L.emb.continuous).continuousAt.congr (h2.mono fun y a => a.symm)
theorem smooth_const_lieGroup (c : V) : IsLocallySmoothRestriction L fun _ => c := fun _ => ⟨fun _ => c, contDiff_const, .of_forall fun _ => rfl⟩
theorem smooth_r₂ : IsLocallySmoothRestriction L L.r := fun _ => ⟨id, contDiff_id, .of_forall fun _ => rfl⟩
theorem IsLocallySmoothRestriction.comp (h : IsLocallySmoothRestriction L φ) {f : V → V'} (hf : ContDiff ℝ ∞ f) : IsLocallySmoothRestriction L fun x => f (φ x) := fun x => by
  obtain ⟨F, h1, h2⟩ := h x
  exact ⟨_, hf.comp h1, h2.mono fun y a => congrArg f a⟩
theorem IsLocallySmoothRestriction.comp_at (h : IsLocallySmoothRestriction L φ) {f : V → V'} (hf : ∀ x, ∀ᶠ v in 𝓝 (φ x), ContDiffAt ℝ ∞ f v) :
    IsLocallySmoothRestriction L fun x => f (φ x) := IsLocallySmoothRestriction.of_ev fun x => by
  obtain ⟨F, h1, h2⟩ := h x
  refine ⟨f ∘ F, ?_, h2.mono fun y a => congrArg f a⟩
  have := hf x
  rw [h2.self_of_nhds] at this
  filter_upwards [h1.continuous.continuousAt.eventually this] with N hN using hN.comp N h1.contDiffAt
theorem IsLocallySmoothRestriction.prod (h : IsLocallySmoothRestriction L φ) (h' : IsLocallySmoothRestriction L ψ) : IsLocallySmoothRestriction L fun x => (φ x, ψ x) := fun x => by
  obtain ⟨F, h1, h2⟩ := h x
  obtain ⟨F', h3, h4⟩ := h' x
  exact ⟨_, h1.prodMk h3, by filter_upwards [h2, h4] with y a b using by rw [a, b]⟩
theorem IsLocallySmoothRestriction.pi {I : Type} [Fintype I] {φ : G → I → V} (h : ∀ i, IsLocallySmoothRestriction L fun x => φ x i) : IsLocallySmoothRestriction L φ := fun x => by
  choose F h1 h2 using fun i => h i x
  exact ⟨fun M i => F i M, contDiff_pi.2 h1, by
    filter_upwards [eventually_all.2 h2] with y a using funext a⟩
theorem IsLocallySmoothRestriction.app {I : Type} [Fintype I] {φ : G → I → V} (h : IsLocallySmoothRestriction L φ) (i : I) : IsLocallySmoothRestriction L fun x => φ x i :=
  h.comp (contDiff_apply ℝ V i)
theorem IsLocallySmoothRestriction.add {φ' : G → V} (h : IsLocallySmoothRestriction L φ) (h' : IsLocallySmoothRestriction L φ') : IsLocallySmoothRestriction L fun x => φ x + φ' x :=
  (h.prod h').comp (contDiff_fst.add contDiff_snd)
theorem IsLocallySmoothRestriction.sub {φ' : G → V} (h : IsLocallySmoothRestriction L φ) (h' : IsLocallySmoothRestriction L φ') : IsLocallySmoothRestriction L fun x => φ x - φ' x :=
  (h.prod h').comp (contDiff_fst.sub contDiff_snd)
theorem IsLocallySmoothRestriction.smul {f : G → ℝ} (h : IsLocallySmoothRestriction L f) (h' : IsLocallySmoothRestriction L φ) : IsLocallySmoothRestriction L fun x => f x • φ x :=
  (h.prod h').comp (contDiff_fst.smul contDiff_snd)
theorem IsLocallySmoothRestriction.mul {R : Type} [NormedRing R] [NormedAlgebra ℝ R] {f f' : G → R} (h : IsLocallySmoothRestriction L f) (h' : IsLocallySmoothRestriction L f') :
    IsLocallySmoothRestriction L fun x => f x * f' x := (h.prod h').comp (contDiff_fst.mul contDiff_snd)
theorem IsLocallySmoothRestriction.sum {I : Type} (s : Finset I) {φ : I → G → V} (h : ∀ i, IsLocallySmoothRestriction L (φ i)) : IsLocallySmoothRestriction L fun x => ∑ i ∈ s, φ i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using smooth_const_lieGroup (0 : V)
  | insert i s hi ih => simpa [Finset.sum_insert hi] using (h i).add ih
theorem IsLocallySmoothRestriction.shift (h : IsLocallySmoothRestriction L φ) (g g' : G) : IsLocallySmoothRestriction L fun x => φ (g * x * g') := fun x => by
  obtain ⟨F, h1, h2⟩ := h (g * x * g')
  refine ⟨fun M => F (L.r g * M * L.r g'), h1.comp (by fun_prop), ?_⟩
  have : Continuous fun y => g * y * g' := by fun_prop
  filter_upwards [this.continuousAt.eventually h2] with y a using by simpa using a
theorem IsLocallySmoothRestriction.shL (h : IsLocallySmoothRestriction L φ) (g : G) : IsLocallySmoothRestriction L fun x => φ (g * x) := by simpa using h.shift g 1
theorem IsLocallySmoothRestriction.shR (h : IsLocallySmoothRestriction L φ) (g : G) : IsLocallySmoothRestriction L fun x => φ (x * g) := by simpa using h.shift 1 g
theorem IsLocallySmoothRestriction.inv (h : IsLocallySmoothRestriction L φ) : IsLocallySmoothRestriction L fun x => φ x⁻¹ := IsLocallySmoothRestriction.of_ev fun x => by
  obtain ⟨F, h1, h2⟩ := h x⁻¹
  refine ⟨fun M => F (Ring.inverse M), ?_, ?_⟩
  · filter_upwards [Units.isOpen.mem_nhds (show L.r x ∈ {M | IsUnit M} from (Group.isUnit x).map L.r)] with N hN
    obtain ⟨u, rfl⟩ := hN
    exact h1.contDiffAt.comp _ (contDiffAt_ringInverse ℝ u)
  · filter_upwards [continuous_inv.continuousAt.eventually h2] with y a
    rw [a]; congr 1
    exact (Ring.inverse_unit ⟨L.r y, L.r y⁻¹, L.rr' y, L.rr y⟩).symm
theorem cv {F : A → V} (hF : ContDiff ℝ ∞ F) {y} (h : ∀ᶠ z in 𝓝 y, φ z = F (L.r z)) {γ : ℝ → G} {v t}
    (h0 : γ t = y) (hd : HasDerivAt (fun t => L.r (γ t)) v t) :
    HasDerivAt (fun t => φ (γ t)) (fderiv ℝ F (L.r y) v) t := by
  subst h0
  have c : ContinuousAt γ t := L.emb.isInducing.continuousAt_iff.2 hd.continuousAt
  exact ((hF.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hd).congr_of_eventuallyEq (c.eventually h)
theorem cL (Z : L.g) (x : G) : HasDerivAt (fun t => L.r (L.ex Z t * x)) (Z.1 * L.r x) 0 := by
  simpa [L.ex_zero] using (L.ex_d Z 0).mul_const (L.r x)
theorem cR (Z : L.g) (x : G) : HasDerivAt (fun t => L.r (x * L.ex Z t)) (L.r x * Z.1) 0 := by
  simpa [L.ex_zero] using (L.ex_d Z 0).const_mul (L.r x)
theorem IsLocallySmoothRestriction.exT (h : IsLocallySmoothRestriction L φ) (x : G) : ∃ T : A →L[ℝ] V, (∀ (γ : ℝ → G) v t, γ t = x →
    HasDerivAt (fun t => L.r (γ t)) v t → HasDerivAt (fun t => φ (γ t)) (T v) t) ∧
    (∀ Z, dL L Z φ x = T (Z.1 * L.r x)) ∧ ∀ Z, rightLieDerivative₂ L Z φ x = T (L.r x * Z.1) := by
  obtain ⟨F, h1, h2⟩ := h x
  exact ⟨_, fun γ v t a b => cv h1 h2 a b, fun Z => (cv h1 h2 (by simp [L.ex_zero]) (cL Z x)).deriv,
    fun Z => (cv h1 h2 (by simp [L.ex_zero]) (cR Z x)).deriv⟩
theorem IsLocallySmoothRestriction.hL (h : IsLocallySmoothRestriction L φ) (Z x) : HasDerivAt (fun t => φ (L.ex Z t * x)) (dL L Z φ x) 0 := by
  obtain ⟨T, h1, h2, -⟩ := h.exT x
  rw [h2]; exact h1 _ _ _ (by simp [L.ex_zero]) (cL Z x)
theorem IsLocallySmoothRestriction.hR (h : IsLocallySmoothRestriction L φ) (Z x) : HasDerivAt (fun t => φ (x * L.ex Z t)) (rightLieDerivative₂ L Z φ x) 0 := by
  obtain ⟨T, h1, -, h2⟩ := h.exT x
  rw [h2]; exact h1 _ _ _ (by simp [L.ex_zero]) (cR Z x)
theorem IsLocallySmoothRestriction.rep (h : IsLocallySmoothRestriction L φ) (x) : ∃ F : A → V, ContDiff ℝ ∞ F ∧ ∀ᶠ y in 𝓝 x, φ y = F (L.r y) ∧
    (∀ Z, UnitaryBaseChange.dL L Z φ y = fderiv ℝ F (L.r y) (Z.1 * L.r y)) ∧ ∀ Z, UnitaryBaseChange.rightLieDerivative₂ L Z φ y = fderiv ℝ F (L.r y) (L.r y * Z.1) := by
  obtain ⟨F, h1, h2⟩ := h x
  exact ⟨F, h1, h2.eventually_nhds.mono fun y a => ⟨a.self_of_nhds, fun Z => (cv h1 a (by simp [L.ex_zero]) (cL Z y)).deriv,
    fun Z => (cv h1 a (by simp [L.ex_zero]) (cR Z y)).deriv⟩⟩
theorem IsLocallySmoothRestriction.dL (h : IsLocallySmoothRestriction L φ) (Z) : IsLocallySmoothRestriction L (dL L Z φ) := fun x => by
  obtain ⟨F, h1, h2⟩ := h.rep x
  exact ⟨fun M => fderiv ℝ F M (Z.1 * M), (h1.fderiv_right (m := ∞) (by simp)).clm_apply (by fun_prop),
    h2.mono fun y a => a.2.1 Z⟩
theorem IsLocallySmoothRestriction.smooth_rightLieDerivative (h : IsLocallySmoothRestriction L φ) (Z) : IsLocallySmoothRestriction L (rightLieDerivative₂ L Z φ) := fun x => by
  obtain ⟨F, h1, h2⟩ := h.rep x
  exact ⟨fun M => fderiv ℝ F M (M * Z.1), (h1.fderiv_right (m := ∞) (by simp)).clm_apply (by fun_prop),
    h2.mono fun y a => a.2.2 Z⟩
theorem fd2 {F : A → V} (h : ContDiff ℝ ∞ F) (u : A →L[ℝ] A) (M v : A) :
    fderiv ℝ (fun M => fderiv ℝ F M (u M)) M v = fderiv ℝ (fderiv ℝ F) M v (u M) + fderiv ℝ F M (u v) := by
  rw [fderiv_clm_apply ((h.fderiv_right (m := ∞) (by simp)).differentiable (by simp) _) u.differentiableAt]
  simp [add_comm]
theorem IsLocallySmoothRestriction.two (h : IsLocallySmoothRestriction L φ) (x) : ∃ (T : A →L[ℝ] V) (H : A →L[ℝ] A →L[ℝ] V), (∀ v w, H v w = H w v) ∧
    (∀ Z, UnitaryBaseChange.dL L Z φ x = T (Z.1 * L.r x)) ∧ (∀ Z, UnitaryBaseChange.rightLieDerivative₂ L Z φ x = T (L.r x * Z.1)) ∧ ∀ Z Z' : L.g,
    UnitaryBaseChange.dL L Z (UnitaryBaseChange.dL L Z' φ) x = H (Z.1 * L.r x) (Z'.1 * L.r x) + T (Z'.1 * (Z.1 * L.r x)) ∧
    UnitaryBaseChange.rightLieDerivative₂ L Z (UnitaryBaseChange.rightLieDerivative₂ L Z' φ) x = H (L.r x * Z.1) (L.r x * Z'.1) + T (L.r x * Z.1 * Z'.1) ∧
    UnitaryBaseChange.dL L Z (UnitaryBaseChange.rightLieDerivative₂ L Z' φ) x = H (Z.1 * L.r x) (L.r x * Z'.1) + T (Z.1 * L.r x * Z'.1) ∧
    UnitaryBaseChange.rightLieDerivative₂ L Z (UnitaryBaseChange.dL L Z' φ) x = H (L.r x * Z.1) (Z'.1 * L.r x) + T (Z'.1 * (L.r x * Z.1)) := by
  obtain ⟨F, h1, h2⟩ := h.rep x
  have h3 := h2.self_of_nhds
  have a := fun Z : L.g => (h1.fderiv_right (m := ∞) (by simp)).clm_apply (ContinuousLinearMap.mul ℝ A Z.1).contDiff
  have b := fun Z : L.g => (h1.fderiv_right (m := ∞) (by simp)).clm_apply ((ContinuousLinearMap.mul ℝ A).flip Z.1).contDiff
  refine ⟨fderiv ℝ F (L.r x), fderiv ℝ (fderiv ℝ F) (L.r x), fun v w =>
    (h1.contDiffAt.isSymmSndFDerivAt (by simp; skip)).eq v w, h3.2.1, h3.2.2, fun Z Z' => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact (cv (a Z') (h2.mono fun y a => a.2.1 Z') (by simp [L.ex_zero]) (cL Z x)).deriv.trans (fd2 h1 _ _ _)
  · exact (cv (b Z') (h2.mono fun y a => a.2.2 Z') (by simp [L.ex_zero]) (cR Z x)).deriv.trans (fd2 h1 _ _ _)
  · exact (cv (b Z') (h2.mono fun y a => a.2.2 Z') (by simp [L.ex_zero]) (cL Z x)).deriv.trans (fd2 h1 _ _ _)
  · exact (cv (a Z') (h2.mono fun y a => a.2.1 Z') (by simp [L.ex_zero]) (cR Z x)).deriv.trans (fd2 h1 _ _ _)
theorem IsLocallySmoothRestriction.dL_dR_comm (h : IsLocallySmoothRestriction L φ) (Z Z' x) : UnitaryBaseChange.dL L Z (UnitaryBaseChange.rightLieDerivative₂ L Z' φ) x = UnitaryBaseChange.rightLieDerivative₂ L Z' (UnitaryBaseChange.dL L Z φ) x := by
  obtain ⟨T, H, s, -, -, e⟩ := h.two x
  rw [(e Z Z').2.2.1, (e Z' Z).2.2.2, s, mul_assoc]
theorem IsLocallySmoothRestriction.dL_commutator₂ (h : IsLocallySmoothRestriction L φ) {I : Type} [Fintype I] {Z Z' : L.g} {c : I → ℝ} {W : I → L.g}
    (hW : Z.1 * Z'.1 - Z'.1 * Z.1 = ∑ a, c a • (W a).1) (x) :
    UnitaryBaseChange.dL L Z (UnitaryBaseChange.dL L Z' φ) x - UnitaryBaseChange.dL L Z' (UnitaryBaseChange.dL L Z φ) x = -∑ a, c a • UnitaryBaseChange.dL L (W a) φ x := by
  obtain ⟨T, H, s, l, -, e⟩ := h.two x
  rw [(e Z Z').1, (e Z' Z).1, s, add_sub_add_left_eq_sub, ← map_sub, ← mul_assoc, ← mul_assoc, ← sub_mul, ← neg_sub, hW]
  simp [l, Finset.sum_mul]
theorem IsLocallySmoothRestriction.dR_commutator (h : IsLocallySmoothRestriction L φ) {I : Type} [Fintype I] {Z Z' : L.g} {c : I → ℝ} {W : I → L.g}
    (hW : Z.1 * Z'.1 - Z'.1 * Z.1 = ∑ a, c a • (W a).1) (x) :
    UnitaryBaseChange.rightLieDerivative₂ L Z (UnitaryBaseChange.rightLieDerivative₂ L Z' φ) x - UnitaryBaseChange.rightLieDerivative₂ L Z' (UnitaryBaseChange.rightLieDerivative₂ L Z φ) x = ∑ a, c a • UnitaryBaseChange.rightLieDerivative₂ L (W a) φ x := by
  obtain ⟨T, H, s, -, l, e⟩ := h.two x
  rw [(e Z Z').2.1, (e Z' Z).2.1, s, add_sub_add_left_eq_sub, ← map_sub, mul_assoc, mul_assoc, ← mul_sub, hW]
  simp [l, Finset.mul_sum]
theorem IsLocallySmoothRestriction.dL_mul_left_eq_sum (h : IsLocallySmoothRestriction L φ) (k : G) {I : Type} [Fintype I] {Z : L.g} {c : I → ℝ} {W : I → L.g}
    (hW : Z.1 * L.r k = L.r k * ∑ a, c a • (W a).1) (x) :
    UnitaryBaseChange.dL L Z φ (k * x) = ∑ a, c a • UnitaryBaseChange.dL L (W a) (fun y => φ (k * y)) x := by
  obtain ⟨T, h1, h2, -⟩ := h.exT (k * x)
  have : ∀ a, UnitaryBaseChange.dL L (W a) (fun y => φ (k * y)) x = T (L.r k * ((W a).1 * L.r x)) := fun a =>
    (h1 (fun t => k * (L.ex (W a) t * x)) _ 0 (by simp [L.ex_zero]) (by simpa using (cL (W a) x).const_mul (L.r k))).deriv
  rw [h2, L.r.map_mul, ← mul_assoc, hW]; simp [this, Finset.sum_mul, Finset.mul_sum, mul_assoc]
theorem IsLocallySmoothRestriction.dR_mul_right_eq_sum (h : IsLocallySmoothRestriction L φ) (k : G) {I : Type} [Fintype I] {Z : L.g} {c : I → ℝ} {W : I → L.g}
    (hW : L.r k * Z.1 = (∑ a, c a • (W a).1) * L.r k) (x) :
    UnitaryBaseChange.rightLieDerivative₂ L Z φ (x * k) = ∑ a, c a • UnitaryBaseChange.rightLieDerivative₂ L (W a) (fun y => φ (y * k)) x := by
  obtain ⟨T, h1, -, h2⟩ := h.exT (x * k)
  have : ∀ a, UnitaryBaseChange.rightLieDerivative₂ L (W a) (fun y => φ (y * k)) x = T (L.r x * (W a).1 * L.r k) := fun a =>
    (h1 (fun t => x * L.ex (W a) t * k) _ 0 (by simp [L.ex_zero]) (by simpa using (cR (W a) x).mul_const (L.r k))).deriv
  rw [h2, L.r.map_mul, mul_assoc, hW]; simp [this, Finset.sum_mul, Finset.mul_sum, mul_assoc]
theorem dL_mul_right (Z : L.g) (g x : G) : dL L Z φ (x * g) = dL L Z (fun y => φ (y * g)) x := by simp [dL, mul_assoc]
theorem dR_mul_left (Z : L.g) (g x : G) : rightLieDerivative₂ L Z φ (g * x) = rightLieDerivative₂ L Z (fun y => φ (g * y)) x := by simp [rightLieDerivative₂, mul_assoc]
theorem ex_neg' (Z : L.g) (t : ℝ) : (L.ex Z t)⁻¹ = L.ex Z (-t) :=
  (eq_inv_of_mul_eq_one_left (by rw [← L.ex_add, neg_add_cancel, L.ex_zero])).symm
theorem dR_comp_inv (Z : L.g) (x : G) : rightLieDerivative₂ L Z (fun y => φ y⁻¹) x = -dL L Z φ x⁻¹ := by
  simp only [rightLieDerivative₂, dL, _root_.mul_inv_rev, ex_neg']
  simpa using deriv_comp_neg (fun t => φ (L.ex Z t * x⁻¹)) 0
theorem dL_comp_inv (Z : L.g) (x : G) : dL L Z (fun y => φ y⁻¹) x = -rightLieDerivative₂ L Z φ x⁻¹ := by
  simp only [rightLieDerivative₂, dL, _root_.mul_inv_rev, ex_neg']
  simpa using deriv_comp_neg (fun t => φ (x⁻¹ * L.ex Z t)) 0
end UnitaryBaseChange
