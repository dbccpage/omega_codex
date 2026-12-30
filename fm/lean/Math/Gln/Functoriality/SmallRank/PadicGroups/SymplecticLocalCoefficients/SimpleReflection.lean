import Gln.Functoriality.SmallRank.PadicGroups.SymplecticLocalCoefficients.TateIntegral
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.PadicGroups.SymplecticLocalCoefficients.PrincipalSeriesGamma
import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.SymplecticTransfer.WhittakerHeredity
import Gln.Functoriality.SmallRank.PadicGroups.SymplecticLocalCoefficients.CasselmanCriterion
section
open NumberField Matrix MeasureTheory MeasureTheory.Measure Filter Topology
open scoped ENNReal NNReal Classical Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficients₂
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp AdelicSymplecticBasics SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 SymplecticTransfer.GeometricLemmaDoubleCoset WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.FourierJacobiUniqueness LocalHarmonicAnalysis.CasselmanShalikaSymplectic
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
variable {κ φ : Fv F v → ℂ} {ψ : AddChar (Fv F v) Circle}
theorem integrable_of_eq_character_outside_ball (q : IsQuasiCharacter₃ κ) (b : BoundedOnBalls κ) (c : Continuous φ) {R : ℝ} (R0 : 0 < R) {d : ℂ}
    (H : ∀ x, R < ‖x‖ → φ x = up κ (-x⁻¹) * d) : Integrable φ (localFieldHaar v) := by
  have m := c.measurable
  have A : Integrable (fun x => if ‖x‖ ≤ R then φ x else 0) (localFieldHaar v) :=
    integrable_of_bounded_of_bounded_support (R := R) (Measurable.ite (meas_ball R) m measurable_const) (fun R' => (boundedOnBalls_of_continuous c R').imp
      fun C hC x hx => by
        split_ifs
        · exact hC x hx
        · simpa using (norm_nonneg _).trans (hC x hx)) fun x hx => if_neg hx.not_ge
  have B : Integrable (fun x => if ‖x‖ ≤ R then 0 else φ x) (localFieldHaar v) := by
    refine integrable_of_integrable_comp_inv (integrable_of_bounded_of_bounded_support (R := R⁻¹) ?_ (fun R' => ?_) fun x hx => ?_)
    · exact ((Complex.measurable_ofReal.comp measurable_norm).pow_const 2).inv.mul
        ((Measurable.ite (meas_ball R) measurable_const m).comp measurable_inv)
    · obtain ⟨C, hC⟩ := b R'
      refine ⟨‖d‖ * C, fun x hx => ?_⟩
      split_ifs with e
      · simpa using mul_nonneg (norm_nonneg d) ((norm_nonneg _).trans (hC x hx))
      have : (‖x‖ : ℂ) ≠ 0 := fun z => e (by simp at z; simp [z, R0.le])
      rw [H _ (not_le.1 e), inv_inv, show ((‖x‖ : ℂ) ^ 2)⁻¹ * (up κ (-x) * d) = d * κ (-x) by
        rw [up, norm_neg]; field_simp, norm_mul]
      gcongr; exact hC _ (by simpa using hx)
    · rw [if_pos (by rw [norm_inv]; exact (inv_lt_of_inv_lt₀ R0 hx).le), mul_zero]
  refine (A.add B).congr (.of_forall fun x => ?_)
  simp only [Pi.add_apply]; split_ifs <;> simp
theorem van {f : Fv F v → ℂ} {u c} (hc : c - 1 ≠ 0) (h : ∀ x, f (x + u) = c * f x) : ∫ x, f x ∂localFieldHaar v = 0 := by
  have := integral_add_right_eq_self (μ := localFieldHaar v) f u
  simp only [h, integral_const_mul] at this
  exact (mul_eq_zero.1 (show (c - 1) * _ = 0 by linear_combination this)).resolve_left hc
def G1 (ψ : AddChar (Fv F v) Circle) (κ : Fv F v → ℂ) (e : Fv F v) : ℂ := (‖e‖⁻¹ : ℝ) * κ (-e⁻¹) * LL ψ κ
theorem addCharValue_neg_inv (x) : (ee ψ (-x))⁻¹ = ee ψ x :=
  inv_eq_of_mul_eq_one_right (by rw [← addCharValue_add]; simp [ee])
section
variable (hc : Continuous ψ) (h1 : ψ ≠ 1) {e : Fv F v} (e0 : e ≠ 0) {S : AddSubgroup (Fv F v)}
  (su : e⁻¹ * u0 ψ ∈ S) (hφ : ∀ x, φ x = if x ∈ S then (ee ψ (e * x))⁻¹ else 0)
include h1 e0 su hφ
theorem sh (x) : φ (x + e⁻¹ * u0 ψ) = (ee ψ (u0 ψ))⁻¹ * φ x := by
  rw [hφ, hφ, S.add_mem_cancel_right su, mul_add, mul_inv_cancel_left₀ e0, addCharValue_add]
  split_ifs <;> simp [mul_comm]
theorem integral_vol1_eq_zero : ∫ x, φ x ∂localFieldHaar v = 0 := van (u0_ne h1) (sh h1 e0 su hφ)
variable (sk : ∀ x ∉ S, κ (x + e⁻¹ * u0 ψ) = κ x)
include sk
theorem int1 {y} (hy : y ∉ S) : ∫ r, κ (-r) * φ (y - r) ∂localFieldHaar v = 0 :=
  van (u := -(e⁻¹ * u0 ψ)) (u0_ne h1) fun r => by
    rw [show y - (r + -(e⁻¹ * u0 ψ)) = y - r + e⁻¹ * u0 ψ by ring, sh h1 e0 su hφ, neg_add, neg_neg]
    by_cases h : y - r ∈ S
    · rw [sk _ fun z => hy (by simpa using sub_mem h z)]; ring
    · simp [hφ, h]
include hc in
theorem int2 (q : IsQuasiCharacter₃ κ) (b : BoundedOnBalls κ) (m : MeasurableSet (S : Set (Fv F v))) {R : ℝ} (hR : ∀ x ∈ S, ‖x‖ ≤ R) :
    ∫ r, κ (-r) * φ (0 - r) ∂localFieldHaar v = G1 ψ κ e := by
  let k : Fv F v → ℂ := fun x => if e⁻¹ * x ∈ S then κ x else 0
  have i : Integrable k (localFieldHaar v) := integrable_of_bounded_of_bounded_support (R := ‖e‖ * R)
    (Measurable.ite (m.preimage (measurable_const_mul _)) q.meas measurable_const)
    (fun R' => (b R').imp fun C hC x hx => by
      simp only [k]; split_ifs
      · exact hC x hx
      · simpa using (norm_nonneg _).trans (hC x hx)) fun x hx => if_neg fun z => hx.not_ge (by
        have := hR _ z
        rwa [norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 e0)] at this)
  have : LL ψ κ = LL ψ k := by
    unfold LL; congr 2; funext x
    simp only [k, mul_add, S.add_mem_cancel_right su]
    split_ifs with h
    · rfl
    · have := sk _ h
      rw [← mul_add, q.mul, q.mul] at this
      rw [mul_left_cancel₀ (q.ne (inv_ne_zero e0)) this]; simp
  rw [G1, this, fourierFunctional_eq_fourierTransformAtOne hc h1 i, FourierTransformAtOne, mul_assoc, ← integral_const_mul, ← integral_comp_mul_left_local _ e0]
  congr 1; funext r
  simp only [hφ, k, zero_sub, neg_mem_iff, inv_mul_cancel_left₀ e0, mul_neg, addCharValue_neg_inv]
  split_ifs
  · rw [← mul_assoc, ← q.mul, neg_mul, inv_mul_cancel_left₀ e0]
  · simp
end
variable {n : ℕ} [NeZero n] {a b : SymplecticIndex₂ n}
abbrev LocalSymplecticGroup (v : Pl F) (n : ℕ) := Sp n (Fv F v)
abbrev BB (v : Pl F) (n : ℕ) := parabolicSp v (lB n)
def dd (g : LocalSymplecticGroup v n) (c : SymplecticIndex₂ n) : Fv F v := g.val c c
def BorelPrincipalSeries (μ : (SymplecticIndex₂ n → Fv F v) → ℂ) : Submodule ℂ (LocalSymplecticGroup v n → ℂ) where
  carrier := {f | FSmooth f ∧ ∀ p ∈ BB v n, ∀ g, f (p * g) = μ (dd p) * f g}
  zero_mem' := ⟨FSmooth.zero, fun _ _ _ => by simp⟩
  add_mem' x y := ⟨x.1.add y.1, fun p hp g => by simp only [Pi.add_apply, x.2 p hp, y.2 p hp, mul_add]⟩
  smul_mem' c _ x := ⟨x.1.smul c, fun p hp g => by simp only [Pi.smul_apply, x.2 p hp, smul_eq_mul, mul_left_comm]⟩
variable {μ μ' : (SymplecticIndex₂ n → Fv F v) → ℂ} {f : LocalSymplecticGroup v n → ℂ}
theorem rightTranslate_mem_borelPrincipalSeries (h : f ∈ BorelPrincipalSeries μ) (x) : rt x f ∈ BorelPrincipalSeries μ := ⟨h.1.rt x, fun p hp g => by simp only [rt, mul_assoc, h.2 p hp]⟩
theorem norm_mem_borelPrincipalSeries (h : f ∈ BorelPrincipalSeries μ) : (fun g => (‖f g‖ : ℂ)) ∈ BorelPrincipalSeries fun d => (‖μ d‖ : ℂ) :=
  ⟨smooth_iff_exists_open_subgroup.2 ⟨stab f, h.1, fun j hj => funext fun g => congrArg (fun z : ℂ => (‖z‖ : ℂ)) (congrFun hj g)⟩,
    fun p hp g => by simp [h.2 p hp]⟩
theorem diagonalPart_mul_of_mem_borel {g h : LocalSymplecticGroup v n} (x : g ∈ BB v n) (y : h ∈ BB v n) : dd (g * h) = dd g * dd h :=
  funext fun c => B_sum x y (by omega) (absurd rfl)
theorem N_B : BorelUnipotentSp n v ≤ BB v n := by rw [BorelUnipotentSp, ← weight_borelCocharacter]; exact uSp_le _
theorem diagonalPart_eq_one_of_unipotent {u} (h : u ∈ BorelUnipotentSp n v) : dd u = 1 := funext fun c => (mem_unipotentRadicalSp.1 h c c le_rfl).trans (one_apply_eq _)
theorem dd_swap_eq_inv {g : LocalSymplecticGroup v n} (x : g ∈ BB v n) (c) : dd g c.swap = (dd g c)⁻¹ := by
  have := congrFun (diagonalPart_mul_of_mem_borel (inv_mem x) x) c
  rw [inv_mul_cancel, Pi.mul_apply, dd, dd, symplectic_inv_apply, WhittakerFunctionals.symplecticSign_mul_self₂, one_mul] at this
  exact eq_inv_of_mul_eq_one_left (this.symm.trans (one_apply_eq _))
theorem sgS (h : a ≠ b) (c) : Sg (Sw h (1 : Fv F v)) c (τ h c) := fun j e =>
  norm_eq_zero.1 (((monomial_rootReflectionElement h).1 c j).trans (if_neg e))
theorem X_N (r : IsSimpleAffineRoot a b 0) (c : Fv F v) : SymplecticRootElement r.ne c ∈ BorelUnipotentSp n v := rootElement_mem_unipotentRadicalSp _ (indexPosition_lt_iff_borelWeight_lt.1 (by have := r.eq; omega)) _
theorem twin (r : IsSimpleAffineRoot a b 0) {p : LocalSymplecticGroup v n} (x : p ∈ BB v n) (z : p.val a b = 0) : p.val b.swap a.swap = 0 := by
  have := B_sum (a := a) (b := b) (inv_mem x) x (by have := r.eq; omega) fun _ => z
  rw [inv_mul_cancel, symplectic_inv_apply] at this
  simpa [one_apply_ne r.ne, symplecticSign_ne_zero, B_diag x] using this.symm
theorem cjB (r : IsSimpleAffineRoot a b 0) {s p : LocalSymplecticGroup v n} (hs : ∀ c, Sg s c (τ r.ne c)) (x : p ∈ BB v n) (z : p.val a b = 0) :
    s * p * s⁻¹ ∈ BB v n ∧ dd (s * p * s⁻¹) = dd p ∘ τ r.ne := by
  refine ⟨mem_B.2 fun i j l => (mon_ne hs _ _ _).2 ?_, funext fun c => ?_⟩
  · rcases r.τlt l with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact mem_B.1 x _ _ h
    · rwa [τ_a, τ_b]
    · rw [τ_swap, τ_swap, τ_a, τ_b]; exact twin r x z
  · rw [dd, monomial_conj_val hs, mul_right_comm, mul_inv_cancel₀ (hs c).ne, one_mul]; rfl
theorem slide (r : IsSimpleAffineRoot a b 0) {p : LocalSymplecticGroup v n} (x : p ∈ BB v n) (t) : ∃ p' ∈ BB v n, p'.val a b = 0 ∧ dd p' = dd p ∧
    SymplecticRootElement r.ne t * p = p' * SymplecticRootElement r.ne (dd p b / dd p a * t + p.val a b / dd p a) := by
  have X := fun c => N_B (X_N (v := v) r c)
  have D := fun c => diagonalPart_eq_one_of_unipotent (X_N (v := v) r c)
  have a0 : dd p a ≠ 0 := B_diag x a
  have e := diagonalPart_mul_of_mem_borel (X t) x
  rw [D, one_mul] at e
  refine ⟨SymplecticRootElement r.ne t * p * SymplecticRootElement r.ne (-(dd p b / dd p a * t + p.val a b / dd p a)), mul_mem (mul_mem (X _) x) (X _), ?_,
    by rw [diagonalPart_mul_of_mem_borel (mul_mem (X _) x) (X _), D, mul_one, e], by rw [mul_assoc, ← rootElement_Xr_map_add, neg_add_cancel, X_zero, mul_one]⟩
  rw [X_col, X_row, show (SymplecticRootElement r.ne t * p).val a a = dd p a from congrFun e a, show p.val b b = dd p b from rfl]
  field_simp; ring
end LocalCoefficients.SymplecticLocalCoefficients₂
end
end
section
open NumberField Matrix MeasureTheory MeasureTheory.Measure Filter Topology
open scoped ENNReal NNReal Classical Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficients₂
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp AdelicSymplecticBasics SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 SymplecticTransfer.GeometricLemmaDoubleCoset WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.FourierJacobiUniqueness LocalHarmonicAnalysis.CasselmanShalikaSymplectic
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
variable {κ : Fv F v → ℂ} {ψ : AddChar (Fv F v) Circle} {n : ℕ} [NeZero n] {a b : SymplecticIndex₂ n}
  {μ μ' μ'' : (SymplecticIndex₂ n → Fv F v) → ℂ} {f : LocalSymplecticGroup v n → ℂ}
abbrev wl (v : Pl F) (n : ℕ) : LocalSymplecticGroup v n := wSp n (Fv F v)
omit [NeZero n] in
theorem longWeylElement_apply (i j) : (wl v n).val i j = if j = i.swap then sg _ i else 0 := by
  rcases i with i | i <;> rcases j with j | j <;> simp [wl, wSp, sg, one_apply, eq_comm]
  split_ifs <;> simp
def swE (n : ℕ) : Equiv.Perm (SymplecticIndex₂ n) := Equiv.sumComm _ _
theorem Sg_wl_swE (c) : Sg (wl v n) c (swE n c) := fun j e => (longWeylElement_apply _ _).trans (if_neg e)
theorem longWeylElement_conj_apply (g : LocalSymplecticGroup v n) (i j) : (wl v n * g * (wl v n)⁻¹).val i j = (g⁻¹).val j i := by
  rw [monomial_conj_val Sg_wl_swE, symplectic_inv_apply, longWeylElement_apply, longWeylElement_apply, if_pos (by rfl), if_pos (by rfl), inv_eq_of_mul_eq_one_left (WhittakerFunctionals.symplecticSign_mul_self₂ j)]
  show _ * g.val i.swap j.swap * _ = _
  ring
theorem X_inv (h : a ≠ b) (c : Fv F v) : (SymplecticRootElement h c)⁻¹ = SymplecticRootElement h (-c) :=
  inv_eq_of_mul_eq_one_right (by rw [← rootElement_Xr_map_add, add_neg_cancel, X_zero])
theorem Xr_mul_wl_eq_wl_mul_Xr_neg (h : a ≠ b) (c : Fv F v) : SymplecticRootElement h.symm c * wl v n = wl v n * SymplecticRootElement h (-c) := by
  rw [← mul_inv_eq_iff_eq_mul.1 (show wl v n * SymplecticRootElement h (-c) * (wl v n)⁻¹ = SymplecticRootElement h.symm c from Subtype.ext (Matrix.ext fun i j => ?_))]
  rw [longWeylElement_conj_apply, X_inv, neg_neg, rootElement_Xr_val_apply, rootElement_Xr_val_apply]
  simp only [one_apply, and_comm, eq_comm (a := j), mul_comm (sg _ a)]
theorem eq_of_wl_mul_eq_BB_mul_wl_mul {u u' p : LocalSymplecticGroup v n} (h : u ∈ BorelUnipotentSp n v) (h' : u' ∈ BorelUnipotentSp n v) (hp : p ∈ BB v n)
    (e : wl v n * u = p * wl v n * u') : u = u' := by
  have e' : wl v n * (u * u'⁻¹) * (wl v n)⁻¹ = p := by rw [← mul_assoc, e]; group
  refine mul_inv_eq_one.1 (inv_eq_one.1 (Subtype.ext (Matrix.ext fun i j => ?_)))
  by_cases l : pp j < pp i
  · rw [← longWeylElement_conj_apply, e', mem_B.1 hp _ _ l]; exact (one_apply_ne (by rintro rfl; omega)).symm
  · exact mem_unipotentRadicalSp.1 (inv_mem (mul_mem h (inv_mem h'))) _ _ (indexPosition_le_iff_borelWeight_le.1 (not_lt.1 l))
def eN (ψ : AddChar (Fv F v) Circle) {k} (g : Sp k (Fv F v)) : ℂ := ψ (genericCharacterArg 2⁻¹ g)
theorem unipotentCharacter_mul₃ {k} {x y : Sp k (Fv F v)} (hx : x ∈ BorelUnipotentSp k v) (hy : y ∈ BorelUnipotentSp k v) : eN ψ (x * y) = eN ψ x * eN ψ y := by
  rw [eN, genericCharacterArg_mul _ hx hy, AddChar.map_add_eq_mul, Circle.coe_mul]; rfl
theorem unipotentCharacter_ne_zero₂ {k} (x : Sp k (Fv F v)) : eN ψ x ≠ 0 := Circle.coe_ne_zero _
theorem bigN (k) : GeometricLemmaDoubleCoset.Big (BorelUnipotentSp k v) := by
  have ex := SymplecticTransfer.G2.exh (φ := MonoidHom.id (Sp k (Fv F v))) IsClosedEmbedding.id (lB k)
  rw [show (localUnipotentRadicalSp v (lB k)).comap (MonoidHom.id _) = BorelUnipotentSp k v by rw [BorelUnipotentSp, ← weight_borelCocharacter]; rfl] at ex
  exact big_of (unipotentRadicalSp_closed _) ex
variable (ψ) in
def IsBigCellTestVector (μ : (SymplecticIndex₂ n → Fv F v) → ℂ) (J : Subgroup (LocalSymplecticGroup v n)) (f : LocalSymplecticGroup v n → ℂ) : Prop := f ∈ BorelPrincipalSeries μ ∧
  (∀ j ∈ J, ∀ g, eN ψ j * f (g * j) = f g) ∧ ∀ g, f g ≠ 0 → ∃ p ∈ BB v n, ∃ j ∈ J, g = p * wl v n * j
def Aν (ν : Measure (LocalSymplecticGroup v n)) (f : LocalSymplecticGroup v n → ℂ) (g : LocalSymplecticGroup v n) : ℂ := ∫ x, f (x * g) ∂ν
def IntegralOperatorIntertwines (ν : Measure (LocalSymplecticGroup v n)) (μ μ' : (SymplecticIndex₂ n → Fv F v) → ℂ) : Prop :=
  ∀ f ∈ BorelPrincipalSeries μ, (∀ g, Integrable (fun x => f (x * g)) ν) ∧ Aν ν f ∈ BorelPrincipalSeries μ'
abbrev nm (μ : (SymplecticIndex₂ n → Fv F v) → ℂ) (d : SymplecticIndex₂ n → Fv F v) : ℂ := ‖μ d‖
variable (ψ) in
structure SimpleReflectionIntegralStep (ν : Measure (LocalSymplecticGroup v n)) (μ μ' : (SymplecticIndex₂ n → Fv F v) → ℂ) (γ : ℂ) : Prop where
  op : IntegralOperatorIntertwines ν μ μ'
  opn : IntegralOperatorIntertwines ν (nm μ) (nm μ')
  testElement : EventuallyCompactOpen (BorelUnipotentSp n v) fun J => ∀ f, IsBigCellTestVector ψ μ J f → IsBigCellTestVector ψ μ' J (Aν ν f) ∧ Aν ν f (wl v n) = γ * f (wl v n)
theorem smooth_integralOperator (ν) (h : FSmooth f) : FSmooth (Aν ν f) := smooth_iff_exists_open_subgroup.2 ⟨stab f, h, fun j hj => funext fun g => by
  simp only [rt, Aν, ← mul_assoc]; congr 1; funext x; exact congrFun hj (x * g)⟩
theorem continuous_of_mem_borelPrincipalSeries (h : f ∈ BorelPrincipalSeries μ) : Continuous f := h.1.isLocallyConstant.continuous
def ν1 (h : a ≠ b) : Measure (LocalSymplecticGroup v n) := (localFieldHaar v).map fun t => Sw h 1 * SymplecticRootElement h t
instance (h : a ≠ b) : SFinite (ν1 (v := v) h) := by unfold ν1; infer_instance
theorem continuous_reflection_mul_rootElement (h : a ≠ b) : Continuous fun t : Fv F v => Sw h 1 * SymplecticRootElement h t := continuous_const.mul (continuous_rootElement_Xr h)
theorem A1 (h : a ≠ b) (c : Continuous f) (g) : Aν (ν1 h) f g = ∫ t, f (Sw h 1 * SymplecticRootElement h t * g) ∂localFieldHaar v :=
  integral_map (continuous_reflection_mul_rootElement h).aemeasurable (c.comp (continuous_mul_const g)).aestronglyMeasurable
theorem H_B (h : a ≠ b) {u : Fv F v} (hu : u ≠ 0) : CorootTorusElement h u ∈ BB v n := by
  obtain ⟨m, hm⟩ := exists_norm_zpow hu
  exact ((rep_H h hu).mon_d h (k := -m) (by simp [hm]) (by simp [hm])).B
section
variable (r : IsSimpleAffineRoot a b 0) (q : IsQuasiCharacter₃ κ) (bb : BoundedOnBalls κ) (hμ : ∀ u ≠ 0, μ (dd (CorootTorusElement r.ne u)) = up κ u)
  (hμ' : ∀ p ∈ BB v n, μ' (dd p) = μ (dd p ∘ τ r.ne) * ‖dd p a / dd p b‖)
include hμ in
theorem sXv (h : f ∈ BorelPrincipalSeries μ) {t : Fv F v} (t0 : t ≠ 0) (g) :
    f (Sw r.ne 1 * SymplecticRootElement r.ne t * g) = up κ (-t⁻¹) * f (SymplecticRootElement r.ne.symm t⁻¹ * g) := by
  have u0 : -t⁻¹ ≠ 0 := by simpa using t0
  rw [weylElement_mul_rootElement _ t0, reflection_conj_rootElement _ one_ne_zero, mul_assoc, h.2 _ (mul_mem (N_B (X_N r _)) (H_B _ u0)),
    diagonalPart_mul_of_mem_borel (N_B (X_N r _)) (H_B _ u0), diagonalPart_eq_one_of_unipotent (X_N r _), one_mul, hμ _ u0]
  simp
include q bb hμ hμ' in
theorem simple_reflection_operator_one_variable : IntegralOperatorIntertwines (ν1 r.ne) μ μ' := fun f h => by
  refine ⟨fun g => ?_, smooth_integralOperator _ h.1, fun p hp g => ?_⟩
  · have c := (continuous_of_mem_borelPrincipalSeries h).comp (continuous_mul_const g)
    refine (integrable_map_measure c.aestronglyMeasurable (continuous_reflection_mul_rootElement _).aemeasurable).2 ?_
    have : ∀ᶠ y in 𝓝 (0 : Fv F v), f (SymplecticRootElement r.ne.symm y * g) = f g := by
      have := (IsLocallyConstant.iff_eventually_eq _).1 ((h.1.rt g).isLocallyConstant.comp_continuous (continuous_rootElement_Xr r.ne.symm)) 0
      simpa [X_zero, rt] using this
    obtain ⟨ε, e0, H⟩ := Metric.eventually_nhds_iff.1 this
    refine integrable_of_eq_character_outside_ball q bb (c.comp (continuous_reflection_mul_rootElement _)) (inv_pos.2 e0) (d := f g) fun x hx => ?_
    have x0 : 0 < ‖x‖ := (inv_pos.2 e0).trans hx
    rw [← H (y := x⁻¹) (by simpa using inv_lt_of_inv_lt₀ e0 hx)]
    exact sXv r hμ h (norm_pos_iff.1 x0) g
  have e : ∀ t, f (Sw r.ne 1 * SymplecticRootElement r.ne t * (p * g)) = μ (dd p ∘ τ r.ne) *
      f (Sw r.ne 1 * SymplecticRootElement r.ne (dd p b / dd p a * t + p.val a b / dd p a) * g) := fun t => by
    obtain ⟨p', x, y, z, k⟩ := slide r hp t
    obtain ⟨c, d⟩ := cjB r (sgS r.ne) x y
    rw [← z, ← d, ← h.2 _ c, mul_assoc, ← mul_assoc _ p, k, z]; congr 1; group
  have a0 : dd p a ≠ 0 := B_diag hp a
  have b0 : dd p b ≠ 0 := B_diag hp b
  rw [A1 _ (continuous_of_mem_borelPrincipalSeries h), A1 _ (continuous_of_mem_borelPrincipalSeries h), hμ' p hp]
  simp only [e]
  rw [integral_const_mul, integral_comp_mul_left_local _ (div_ne_zero b0 a0)
    fun t => f (Sw r.ne 1 * SymplecticRootElement r.ne (t + p.val a b / dd p a) * g),
    integral_add_right_eq_self fun t => f (Sw r.ne 1 * SymplecticRootElement r.ne t * g), ← norm_inv, inv_div, mul_assoc]
def eR (v : Pl F) (a b : SymplecticIndex₂ n) : Fv F v := LocalHarmonicAnalysis.GelfandKazhdan.dd v n a * LocalHarmonicAnalysis.GelfandKazhdan.dd v n b * if b = a.swap then 1 else 2
theorem eR_ne_zero : eR v a b ≠ 0 := mul_ne_zero (mul_ne_zero (dd_ne_zero₂ _) (dd_ne_zero₂ _)) (by split_ifs <;> simp)
theorem eN_Xr_eq_ee (c : Fv F v) : eN ψ (SymplecticRootElement r.ne c) = ee ψ (eR v a b * c) := by
  have e := r.eq
  rw [eN, ee, SymplecticRootElement, genericArgument_rootElement _ (ρ_lt.2 (indexPosition_lt_iff_borelWeight_lt.1 (by omega))), if_pos (by simp only [LocalHarmonicAnalysis.CasselmanShalikaSymplectic.pp] at e; omega), eR]
  congr 2; split_ifs <;> field_simp
include q bb hμ hμ' in
theorem st1 (hc : Continuous ψ) (h1 : ψ ≠ 1) : SimpleReflectionIntegralStep ψ (ν1 r.ne) μ μ' (G1 ψ κ (eR v a b)) := by
  have O := simple_reflection_operator_one_variable r q bb hμ hμ'
  refine ⟨O, simple_reflection_operator_one_variable r (κ := fun x => (‖κ x‖ : ℂ)) ⟨fun x y => by simp [q.mul], by simp [q.one], by simp [q.zero],
    q.loc.imp fun δ h => ⟨h.1, h.2.1, fun u hu => by simp [h.2.2 u hu]⟩⟩ (fun R => (bb R).imp fun C h x hx => by simpa using h x hx)
    (fun u hu => by simp [nm, hμ u hu, up]) fun p hp => by simp [nm, hμ' p hp], ?_⟩
  obtain ⟨R, r1, r2⟩ := q.far ((eR v a b)⁻¹ * u0 ψ)
  refine (ev_sub (bigN n) ((isCompact_closedBall 0 R).image (continuous_rootElement_Xr r.ne)) (by
    rintro _ ⟨x, -, rfl⟩; exact X_N r x)).mono fun J hJ hR f ⟨h, hj, hs⟩ => ?_
  let S : AddSubgroup (Fv F v) :=
    { carrier := {x | SymplecticRootElement r.ne x ∈ J}
      add_mem' := fun x y => by simpa [rootElement_Xr_map_add] using mul_mem x y
      zero_mem' := by simpa [X_zero] using one_mem J
      neg_mem' := fun x => by simpa [← X_inv] using x }
  have sR : ∀ x, ‖x‖ ≤ R → x ∈ S := fun x hx => hR ⟨x, by simpa using hx, rfl⟩
  have sk : ∀ x ∉ S, κ (x + (eR v a b)⁻¹ * u0 ψ) = κ x := fun x hx => r2 x (not_le.1 fun z => hx (sR x z))
  let φ : Fv F v → ℂ := fun x => if x ∈ S then (ee ψ (eR v a b * x))⁻¹ else 0
  have hφ : ∀ x, f (wl v n * SymplecticRootElement r.ne x) = φ x * f (wl v n) := fun x => by
    simp only [φ]; split_ifs with e
    · rw [← hj _ e (wl v n), eN_Xr_eq_ee r, inv_mul_cancel_left₀ (addCharValue_ne_zero _ _)]
    · rw [zero_mul]; by_contra z
      obtain ⟨p, hp, j, j1, k⟩ := hs _ z
      exact e (show _ ∈ J from eq_of_wl_mul_eq_BB_mul_wl_mul (X_N r x) (hJ.1 j1) hp k ▸ j1)
  have Aw : ∀ y, Aν (ν1 r.ne) f (wl v n * SymplecticRootElement r.ne y) = (∫ t, κ (-t) * φ (y - t) ∂localFieldHaar v) * f (wl v n) := fun y => by
    rw [A1 _ (continuous_of_mem_borelPrincipalSeries h), int_inv, ← integral_mul_const]
    refine integral_congr_ae (ae0.mono fun t t0 => ?_)
    have : (‖t‖ : ℂ) ≠ 0 := by simpa using t0
    simp only []
    rw [sXv r hμ h (inv_ne_zero t0), ← mul_assoc _ (wl v n), Xr_mul_wl_eq_wl_mul_Xr_neg r.ne, mul_assoc (wl v n), ← rootElement_Xr_map_add, hφ, inv_inv, up, norm_neg,
      neg_add_eq_sub]
    field_simp
  have ej : ∀ j ∈ J, ∀ g, eN ψ j * Aν (ν1 r.ne) f (g * j) = Aν (ν1 r.ne) f g := fun j x g => by
    simp only [Aν, ← integral_const_mul, ← mul_assoc, hj j x]
  refine ⟨⟨(O f h).2, ej, fun g hg => ?_⟩, ?_⟩
  · obtain ⟨t, ht⟩ : ∃ t, f (Sw r.ne 1 * SymplecticRootElement r.ne t * g) ≠ 0 := by
      by_contra! z; exact hg (by simp [A1 _ (continuous_of_mem_borelPrincipalSeries h), z])
    obtain ⟨p, hp, j, j1, k⟩ := hs _ ht
    obtain ⟨p', x, y, -, k'⟩ := slide r hp 0
    generalize dd p b / dd p a * 0 + p.val a b / dd p a = y' at k'
    rw [X_zero, one_mul] at k'
    have si : ∀ c, Sg (Sw r.ne (1 : Fv F v))⁻¹ c (τ r.ne c) := fun c => by simpa only [τ_τ] using (sgS r.ne (τ r.ne c)).inv
    have c := mul_mem (inv_mem (N_B (X_N r t))) (cjB r si x y).1
    have e : g = ((SymplecticRootElement r.ne t)⁻¹ * ((Sw r.ne 1)⁻¹ * p' * (Sw r.ne 1)⁻¹⁻¹)) * ((Sw r.ne 1)⁻¹ * SymplecticRootElement r.ne y' * wl v n) * j := by
      rw [eq_inv_mul_of_mul_eq k, k']; group
    generalize (SymplecticRootElement r.ne t)⁻¹ * _ = p1 at c e
    have g1 : Aν (ν1 r.ne) f ((Sw r.ne 1)⁻¹ * SymplecticRootElement r.ne y' * wl v n) ≠ 0 := fun z => hg (by
      rw [e, mul_assoc, (O f h).2.2 _ c, ← mul_right_inj' (unipotentCharacter_ne_zero₂ (ψ := ψ) j), mul_left_comm, ej j j1, z]; simp)
    by_cases y0 : y' = 0
    · refine (g1 ?_).elim
      rw [A1 _ (continuous_of_mem_borelPrincipalSeries h), y0, X_zero, mul_one]
      simp only [← mul_assoc, reflection_conj_rootElement _ one_ne_zero, Xr_mul_wl_eq_wl_mul_Xr_neg r.ne, hφ, integral_mul_const]
      simp [integral_vol1_eq_zero h1 eR_ne_zero (sR _ r1) (φ := φ) fun _ => rfl]
    have u0 : -y'⁻¹ ≠ 0 := by simpa using y0
    have e1 : (Sw r.ne (1 : Fv F v))⁻¹ = CorootTorusElement r.ne (-1) * Sw r.ne 1 := (rep_S' _ one_ne_zero).ext
      ((rep_H _ (by simp)).mul r.ne (rep_S _ one_ne_zero)) (by simp)
    have e2 : (Sw r.ne 1)⁻¹ * SymplecticRootElement r.ne y' * wl v n = CorootTorusElement r.ne (-1) * (SymplecticRootElement r.ne (-y'⁻¹) * CorootTorusElement r.ne (-y'⁻¹)) *
        (wl v n * SymplecticRootElement r.ne (-y'⁻¹)) := by
      rw [e1, mul_assoc (CorootTorusElement _ _), weylElement_mul_rootElement _ y0, reflection_conj_rootElement _ one_ne_zero, ← Xr_mul_wl_eq_wl_mul_Xr_neg]; simp [mul_assoc]
    have c2 := mul_mem (H_B r.ne (u := -1) (by simp)) (mul_mem (N_B (X_N r (-y'⁻¹))) (H_B r.ne u0))
    refine ⟨_, mul_mem c c2, SymplecticRootElement r.ne (-y'⁻¹) * j, mul_mem (by_contra fun z => g1 ?_) j1, by rw [e, e2]; group⟩
    rw [e2, (O f h).2.2 _ c2, Aw, int1 h1 eR_ne_zero (sR _ r1) (fun _ => rfl) sk z]; simp
  · obtain ⟨R', hR'⟩ := (hJ.2.1.image (continuous_subtype_val.matrix_elem a b)).isBounded.exists_norm_le
    rw [← int2 hc h1 eR_ne_zero (sR _ r1) (φ := φ) (fun _ => rfl) sk q bb (hJ.meas.preimage (continuous_rootElement_Xr r.ne).measurable) (R := R')
      fun x hx => hR' x ⟨_, hx, by simp [rootElement_Xr_val_apply, one_apply_ne r.ne]⟩, ← Aw, X_zero, mul_one]
end
end LocalCoefficients.SymplecticLocalCoefficients₂
end
end
section
open NumberField Matrix MeasureTheory MeasureTheory.Measure Filter Topology
open scoped ENNReal NNReal Classical Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficients₂
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp AdelicSymplecticBasics SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 SymplecticTransfer.GeometricLemmaDoubleCoset WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.FourierJacobiUniqueness LocalHarmonicAnalysis.CasselmanShalikaSymplectic
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
variable {ψ : AddChar (Fv F v) Circle} {n : ℕ} [NeZero n] {a b : SymplecticIndex₂ n}
  {μ μ' μ'' : (SymplecticIndex₂ n → Fv F v) → ℂ} {f : LocalSymplecticGroup v n → ℂ} {ν ν' : Measure (LocalSymplecticGroup v n)} {γ γ' : ℂ}
theorem IntegralOperatorIntertwines.comp [SFinite ν] [SFinite ν'] (A : IntegralOperatorIntertwines ν μ μ') (A' : IntegralOperatorIntertwines ν (nm μ) (nm μ')) (B' : IntegralOperatorIntertwines ν' (nm μ') (nm μ''))
    (h : f ∈ BorelPrincipalSeries μ) : (∀ g, Integrable (fun x => f (x * g)) (ν ∗ₘ ν')) ∧ Aν (ν ∗ₘ ν') f = Aν ν' (Aν ν f) := by
  have c : ∀ g, Continuous fun x => f (x * g) := fun g => (continuous_of_mem_borelPrincipalSeries h).comp (continuous_mul_const g)
  have I : ∀ g, Integrable (fun p : LocalSymplecticGroup v n × LocalSymplecticGroup v n => f (p.1 * p.2 * g)) (ν.prod ν') := fun g => by
    refine (integrable_prod_iff' ((c g).comp continuous_mul).aestronglyMeasurable).2 ⟨.of_forall fun y => ?_, ?_⟩
    · simpa only [mul_assoc, Function.comp] using (A f h).1 (y * g)
    · have := ((B' _ (A' _ (norm_mem_borelPrincipalSeries h)).2).1 g).re
      simpa only [Aν, integral_complex_ofReal, RCLike.re_to_complex, Complex.ofReal_re, ← mul_assoc, Function.comp] using this
  refine ⟨fun g => (integrable_map_measure (c g).aestronglyMeasurable measurable_mul.aemeasurable).2 (I g), funext fun g => ?_⟩
  rw [Aν, mconv, integral_map measurable_mul.aemeasurable (c g).aestronglyMeasurable, integral_prod_symm _ (I g)]
  simp only [Aν, mul_assoc]
theorem normCharacter_idempotent : nm (nm μ) = nm μ := funext fun d => by simp [nm]
theorem SimpleReflectionIntegralStep.comp [SFinite ν] [SFinite ν'] (A : SimpleReflectionIntegralStep ψ ν μ μ' γ) (B : SimpleReflectionIntegralStep ψ ν' μ' μ'' γ') : SimpleReflectionIntegralStep ψ (ν ∗ₘ ν') μ μ'' (γ * γ') := by
  refine ⟨fun f h => ?_, fun f h => ?_, (A.testElement.and (bigN n) B.testElement).mono fun J _ k f h => ?_⟩
  · have := A.op.comp A.opn B.opn h
    exact ⟨this.1, this.2 ▸ (B.op _ (A.op f h).2).2⟩
  · have := A.opn.comp (μ'' := nm μ'') (by simpa only [normCharacter_idempotent] using A.opn) (by simpa only [normCharacter_idempotent] using B.opn) h
    exact ⟨this.1, this.2 ▸ (B.opn _ (A.opn f h).2).2⟩
  · rw [(A.op.comp A.opn B.opn h.1).2]
    exact ⟨(k.2 _ (k.1 f h).1).1, by rw [(k.2 _ (k.1 f h).1).2, (k.1 f h).2]; ring⟩
theorem IsBigCellTestVector.smul {J} (h : IsBigCellTestVector ψ μ J f) (c : ℂ) : IsBigCellTestVector ψ μ J (c • f) :=
  ⟨(BorelPrincipalSeries μ).smul_mem c h.1, fun j hj g => by rw [Pi.smul_apply, Pi.smul_apply, ← h.2.1 j hj g]; simp [mul_left_comm],
    fun g hg => h.2.2 g (right_ne_zero_of_mul hg)⟩
theorem st_dirac {t} (ht : t ∈ BB v n) : SimpleReflectionIntegralStep ψ (dirac t) μ μ (μ (dd t)) := by
  have e : ∀ μ, ∀ f ∈ BorelPrincipalSeries μ, Aν (dirac t) f = μ (dd t) • f := fun μ f h => funext fun g => by simp [Aν, h.2 t ht]
  have O : ∀ μ, IntegralOperatorIntertwines (dirac t) μ μ := fun μ f h => ⟨fun g => integrable_dirac (by simp), e μ f h ▸ (BorelPrincipalSeries μ).smul_mem _ h⟩
  exact ⟨O _, O _, (ev_mem (bigN n) (one_mem _)).mono fun J _ _ f h => by rw [e μ f h.1]; exact ⟨h.smul _, rfl⟩⟩
theorem SimpleReflectionIntegralStep.smul (A : SimpleReflectionIntegralStep ψ ν μ μ' γ) (c : ℝ≥0) : SimpleReflectionIntegralStep ψ (c • ν) μ μ' (c * γ) := by
  have e : ∀ f, Aν (c • ν) f = (c : ℂ) • Aν ν f := fun f => funext fun g => by simp [Aν, integral_smul_nnreal_measure, NNReal.smul_def]
  have O : ∀ μ μ', IntegralOperatorIntertwines ν μ μ' → IntegralOperatorIntertwines (c • ν) μ μ' := fun μ μ' O f h =>
    ⟨fun g => ((O f h).1 g).smul_measure_nnreal, e f ▸ (BorelPrincipalSeries μ').smul_mem _ (O f h).2⟩
  exact ⟨O _ _ A.op, O _ _ A.opn, A.testElement.mono fun J _ k f h => by
    rw [e]; exact ⟨(k f h).1.smul _, by simp [(k f h).2, mul_assoc]⟩⟩
theorem PB_congr_of_eq_on_BB (h : ∀ p ∈ BB v n, μ (dd p) = μ' (dd p)) : BorelPrincipalSeries μ = BorelPrincipalSeries μ' :=
  Submodule.ext fun f => and_congr_right' (forall₂_congr fun p hp => by rw [h p hp])
omit [NeZero n]
abbrev SymplecticFormMatrix (v : Pl F) (n : ℕ) := Matrix.J (Fin n) (Fv F v)
def SymmetricTransvectionMatrix (x y : SymplecticIndex₂ n → Fv F v) : Matrix (SymplecticIndex₂ n) (SymplecticIndex₂ n) (Fv F v) := 1 + vecMulVec (SymplecticFormMatrix v n *ᵥ x) y + vecMulVec (SymplecticFormMatrix v n *ᵥ y) x
theorem EM_comm (x y : SymplecticIndex₂ n → Fv F v) : SymmetricTransvectionMatrix x y = SymmetricTransvectionMatrix y x := add_right_comm _ _ _
theorem EM_smul (c : Fv F v) (x y : SymplecticIndex₂ n → Fv F v) : SymmetricTransvectionMatrix x (c • y) = SymmetricTransvectionMatrix (c • x) y := by
  simp [SymmetricTransvectionMatrix, mulVec_smul, vecMulVec_smul, smul_vecMulVec]
theorem EM_mul {x x' y : SymplecticIndex₂ n → Fv F v} (h : x ⬝ᵥ SymplecticFormMatrix v n *ᵥ y = 0) (h' : x' ⬝ᵥ SymplecticFormMatrix v n *ᵥ y = 0) :
    SymmetricTransvectionMatrix x y * SymmetricTransvectionMatrix x' y = SymmetricTransvectionMatrix (x + x' + ((x ⬝ᵥ SymplecticFormMatrix v n *ᵥ x') / 2) • y) y := by
  have k : y ⬝ᵥ SymplecticFormMatrix v n *ᵥ x' = 0 := by rw [symplecticForm_antisymm₅, h', neg_zero]
  simp only [SymmetricTransvectionMatrix, add_mul, mul_add, one_mul, mul_one, vecMulVec_mul_vecMulVec, h, k, symplecticForm_self_eq_zero, mulVec_add, mulVec_smul,
    add_vecMulVec, vecMulVec_add, smul_vecMulVec, vecMulVec_smul]
  module
theorem conj_symmetricTransvectionMatrix (g : LocalSymplecticGroup v n) (x y) : (g⁻¹).val * SymmetricTransvectionMatrix x y * g.val = SymmetricTransvectionMatrix (x ᵥ* g.val) (y ᵥ* g.val) := by
  have e : (g⁻¹).val * SymplecticFormMatrix v n = SymplecticFormMatrix v n * g.valᵀ := by
    have := congrArg ((g⁻¹).val * ·) (SymplecticGroup.mem_iff.1 g.2)
    simp only [← Matrix.mul_assoc, ← mul_val, inv_mul_cancel] at this
    rw [← this]; simp
  have e1 : (g⁻¹).val * g.val = 1 := by rw [← mul_val, inv_mul_cancel]; rfl
  simp only [SymmetricTransvectionMatrix, add_mul, mul_add, mul_one, e1, mul_vecMulVec, vecMulVec_mul, mulVec_mulVec, e, ← mulVec_transpose]
theorem dotProduct_symplecticFormMatrix_single (x : SymplecticIndex₂ n → Fv F v) (c : SymplecticIndex₂ n) : x ⬝ᵥ SymplecticFormMatrix v n *ᵥ Pi.single c 1 = sg _ c * x c.swap := by
  rw [symplecticForm_antisymm₅, single_dotProduct, J_vec]; ring
def TT (c : SymplecticIndex₂ n) (x : SymplecticIndex₂ n → Fv F v) : LocalSymplecticGroup v n :=
  ⟨SymmetricTransvectionMatrix (Function.update x c.swap 0) (Pi.single c 1), eichler _ _ (by rw [dotProduct_symplecticFormMatrix_single]; simp)⟩
theorem TT_val {c : SymplecticIndex₂ n} {x : SymplecticIndex₂ n → Fv F v} (h : x c.swap = 0) : (TT c x).val = SymmetricTransvectionMatrix x (Pi.single c 1) := by
  show SymmetricTransvectionMatrix (Function.update x c.swap 0) _ = _
  rw [← h, Function.update_eq_self]
theorem TT_cont (c : SymplecticIndex₂ n) : Continuous (TT (v := v) c) := continuous_induced_rng.2 (by
  have : Continuous fun x : SymplecticIndex₂ n → Fv F v => Function.update x c.swap 0 := continuous_id.update _ continuous_const
  have c2 : Continuous fun x : SymplecticIndex₂ n → Fv F v => SymmetricTransvectionMatrix x (Pi.single c 1) :=
    (continuous_const.add ((continuous_const.matrix_mulVec continuous_id).matrix_vecMulVec continuous_const)).add
      (continuous_const.matrix_vecMulVec continuous_id)
  exact c2.comp this)
theorem TT_mul {c : SymplecticIndex₂ n} {x x' : SymplecticIndex₂ n → Fv F v} (h : x c.swap = 0) (h' : x' c.swap = 0) :
    TT c x * TT c x' = TT c (x + x' + Pi.single c ((x ⬝ᵥ SymplecticFormMatrix v n *ᵥ x') / 2)) := Subtype.ext (by
  rw [mul_val, TT_val h, TT_val h', TT_val (by simp [h, h', swap_ne]), EM_mul (by rw [dotProduct_symplecticFormMatrix_single, h, mul_zero]) (by rw [dotProduct_symplecticFormMatrix_single, h', mul_zero]),
    ← Pi.single_smul', smul_eq_mul, mul_one])
theorem conj_symplecticTransvection (g : LocalSymplecticGroup v n) {c c' : SymplecticIndex₂ n} {x : SymplecticIndex₂ n → Fv F v} (h : x c.swap = 0) (h' : (x ᵥ* g.val) c'.swap = 0)
    (e : Pi.single c 1 ᵥ* g.val = Pi.single c' 1) : g⁻¹ * TT c x * g = TT c' (x ᵥ* g.val) :=
  Subtype.ext (by rw [mul_val, mul_val, TT_val h, TT_val h', conj_symmetricTransvectionMatrix, e])
theorem X_TT (h : a ≠ b) (c : Fv F v) :
    SymplecticRootElement h c = TT a.swap (Pi.single b (-sg _ a * if b = a.swap then c / 2 else c)) := Subtype.ext (by
  rw [TT_val (by simp [h])]
  show SymmetricTransvectionMatrix _ _ = _
  have : ∀ (a : SymplecticIndex₂ n) (c : Fv F v), Pi.single a c = c • (Pi.single a 1 : SymplecticIndex₂ n → Fv F v) := fun a c => by
    rw [← Pi.single_smul', smul_eq_mul, mul_one]
  rw [EM_comm, this a.swap, EM_smul, ← this])
def CoordinateLineMeasure (c : SymplecticIndex₂ n) : Measure (SymplecticIndex₂ n → Fv F v) := (localFieldHaar v).map fun t => Pi.single c t
def Lam (S : Finset (SymplecticIndex₂ n)) : Measure (SymplecticIndex₂ n → Fv F v) :=
  (Measure.pi fun _ : S => localFieldHaar v).map (Function.updateFinset (0 : SymplecticIndex₂ n → Fv F v) S)
instance (c : SymplecticIndex₂ n) : SFinite (CoordinateLineMeasure (v := v) c) := by unfold CoordinateLineMeasure; infer_instance
instance (S : Finset (SymplecticIndex₂ n)) : SFinite (Lam (v := v) S) := by unfold Lam; infer_instance
theorem m_single (c : SymplecticIndex₂ n) : Measurable fun t : Fv F v => (Pi.single c t : SymplecticIndex₂ n → Fv F v) :=
  (continuous_single (A := fun _ => Fv F v) c).measurable
theorem lintegral_coordinateLineMeasure (c : SymplecticIndex₂ n) {G : (SymplecticIndex₂ n → Fv F v) → ℝ≥0∞} (m : Measurable G) :
    ∫⁻ x, G x ∂CoordinateLineMeasure c = ∫⁻ t, G (Pi.single c t) ∂localFieldHaar v := lintegral_map m (m_single c)
theorem Lam_ae (S : Finset (SymplecticIndex₂ n)) : ∀ᵐ x ∂Lam (v := v) S, ∀ c ∉ S, x c = 0 :=
  (ae_map_iff measurable_updateFinset.aemeasurable (by
    simp only [Set.ofPred_forall]
    exact .iInter fun c => .iInter fun _ => measurableSet_eq_fun (measurable_pi_apply c) measurable_const)).2
    (.of_forall fun y c hc => by simp [Function.updateFinset, hc])
theorem Lam_insert {S : Finset (SymplecticIndex₂ n)} {c} (h : c ∉ S) : Lam (v := v) (insert c S) = CoordinateLineMeasure c ∗ Lam S :=
  Measure.ext_of_lintegral _ fun G m => by
    have := lmarginal_insert (μ := fun _ : SymplecticIndex₂ n => localFieldHaar v) G m h 0
    rw [lintegral_conv m, lintegral_coordinateLineMeasure _ (Measurable.lintegral_prod_right (f := fun x y => G (x + y)) (m.comp measurable_add)), Lam,
      lintegral_map m measurable_updateFinset]
    refine this.trans (lintegral_congr fun t => ?_)
    rw [lmarginal_update_of_notMem m h, Lam]
    refine Eq.trans (lintegral_congr fun y => congrArg G (funext fun i => ?_)) (lintegral_map (f := fun y => G (Pi.single c t + y))
      (m.comp (measurable_const_add _)) measurable_updateFinset).symm
    by_cases e : i = c
    · subst e; simp [Function.updateFinset, h]
    · simp [e]
theorem Lam_empty : Lam (v := v) (∅ : Finset (SymplecticIndex₂ n)) = dirac 0 := by
  rw [Lam, Measure.pi_of_empty]; exact (map_dirac' measurable_updateFinset _).trans (by simp)
theorem shear {G : Fv F v × Fv F v → ℝ≥0∞} (m : Measurable G) {β : Fv F v → Fv F v} (c : Continuous β) :
    ∫⁻ t, ∫⁻ z, G (z, t) ∂localFieldHaar v ∂localFieldHaar v = ∫⁻ z, ∫⁻ t, G (z + β t, -t) ∂localFieldHaar v ∂localFieldHaar v := by
  rw [lintegral_lintegral_swap (f := fun z t => G (z + β t, -t)) (m.comp (f := fun p : Fv F v × Fv F v => (p.1 + β p.2, -p.2)) (by fun_prop)).aemeasurable]
  exact ((lintegral_congr fun t => lintegral_add_right_eq_self (fun z => G (z, -t)) (β t)).trans
    (lintegral_neg_eq_self fun t => ∫⁻ z, G (z, t) ∂localFieldHaar v)).symm
end LocalCoefficients.SymplecticLocalCoefficients₂
end
end
section
open NumberField Matrix MeasureTheory MeasureTheory.Measure Filter Topology
open scoped ENNReal NNReal Classical Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficients₂
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp AdelicSymplecticBasics SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 SymplecticTransfer.GeometricLemmaDoubleCoset WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.FourierJacobiUniqueness LocalHarmonicAnalysis.CasselmanShalikaSymplectic
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
variable {ψ : AddChar (Fv F v) Circle} {n : ℕ} [NeZero n] {a b : SymplecticIndex₂ n} {j j' : Fin n}
theorem vecMul_eq_self_of_coords_eq_zero (h : a ≠ b) {g : LocalSymplecticGroup v n} {M} (r : Rep a b g M) {x : SymplecticIndex₂ n → Fv F v} (h1 : x a = 0) (h2 : x b = 0)
    (h3 : x a.swap = 0) (h4 : x b.swap = 0) : x ᵥ* g.val = x := by
  conv_rhs => rw [← vecMul_one x]
  funext k
  simp only [vecMul, dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases cas a b i with e | e | e | e | e
  all_goals try simp [e, h1, h2, h3, h4]
  rw [r, Φ_val h]; simp [e]
theorem lr (j : Fin n) : (.inl j : SymplecticIndex₂ n) ≠ .inr j := by simp
def wj (v : Pl F) (j : Fin n) : LocalSymplecticGroup v n := Sw (lr j) 1
def IndicesAbove (j : Fin n) : Finset (SymplecticIndex₂ n) := Finset.univ.filter fun c => (j : ℕ) < c.elim (↑) (↑)
def MM (j : Fin n) : Measure (LocalSymplecticGroup v n) := (Lam (IndicesAbove j) ∗ CoordinateLineMeasure (.inr j)).map fun x => wj v j * TT (.inr j) x
instance (j : Fin n) : SFinite (MM (v := v) j) := by unfold MM; infer_instance
theorem TT_symm {c d : SymplecticIndex₂ n} (h : d ≠ c.swap) (t : Fv F v) : TT c (Pi.single d t) = TT d (Pi.single c t) := Subtype.ext (by
  have : ∀ (a : SymplecticIndex₂ n) (c : Fv F v), Pi.single a c = c • (Pi.single a 1 : SymplecticIndex₂ n → Fv F v) := fun a c => by
    rw [← Pi.single_smul', smul_eq_mul, mul_one]
  rw [TT_val (by simp [h.symm]), TT_val (Pi.single_eq_of_ne (fun e => h (by simp [← e])) _), EM_comm, this d, EM_smul, ← this])
theorem om1 (x : SymplecticIndex₂ n → Fv F v) (c : SymplecticIndex₂ n) (t) : x ⬝ᵥ SymplecticFormMatrix v n *ᵥ Pi.single c t = sg _ c * x c.swap * t := by
  rw [symplecticForm_antisymm₅, single_dotProduct, J_vec]; ring
theorem om2 (x : SymplecticIndex₂ n → Fv F v) (c : SymplecticIndex₂ n) (t) : Pi.single c t ⬝ᵥ SymplecticFormMatrix v n *ᵥ x = -(sg _ c * x c.swap * t) := by
  rw [symplecticForm_antisymm₅, om1]
section
variable (h : (.inl j : SymplecticIndex₂ n) ≠ .inl j')
include h
theorem row_r (t : Fv F v) : Pi.single (.inr j') t ᵥ* ((Sw h 1)⁻¹ : LocalSymplecticGroup v n).val = Pi.single (.inr j) t := funext fun k => by
  have : j ≠ j' := fun e => h (by rw [e])
  rw [single_vecMul, rep_S' h one_ne_zero]
  rcases k with k | k <;> simp [Φ_val h, sg, Pi.single_apply, row]
  rintro rfl rfl; exact absurd rfl this
theorem row_l (t : Fv F v) : Pi.single (.inl j') t ᵥ* ((Sw h 1)⁻¹ : LocalSymplecticGroup v n).val = Pi.single (.inl j) t := funext fun k => by
  have : j' ≠ j := fun e => h (by rw [e])
  rw [single_vecMul, rep_S' h one_ne_zero]
  rcases k with k | k <;> simp [Φ_val h, sg, Pi.single_apply, row, this]
theorem Sw_conj_wj : Sw h 1 * wj v j' * (Sw h 1)⁻¹ = wj v j := by
  have x : ∀ c : Fv F v, (Sw h 1)⁻¹⁻¹ * SymplecticRootElement (lr j') c * (Sw h 1)⁻¹ = SymplecticRootElement (lr j) c := fun c => by
    rw [X_TT (lr j'), X_TT (lr j), Sum.swap_inl, conj_symplecticTransvection _ (c' := .inr j) (by simp) (by rw [row_r]; simp) (row_r h 1), row_r]; simp [sg]
  have y : ∀ c : Fv F v, (Sw h 1)⁻¹⁻¹ * SymplecticRootElement (lr j').symm c * (Sw h 1)⁻¹ = SymplecticRootElement (lr j).symm c := fun c => by
    rw [X_TT (lr j').symm, X_TT (lr j).symm, Sum.swap_inr, conj_symplecticTransvection _ (c' := .inl j) (by simp) (by rw [row_l]; simp) (row_l h 1), row_l]
    simp [sg]
  rw [wj, wj, Sw.eq_1 (lr j), Sw.eq_1 (lr j'), ← x, ← y]; group
omit h in
theorem row_w (t : Fv F v) : Pi.single (.inl j) t ᵥ* (wj v j).val = Pi.single (.inr j) t := funext fun k => by
  rw [single_vecMul, wj, rep_S (lr j) one_ne_zero]
  rcases k with k | k <;> simp [Φ_val (lr j), Pi.single_apply, row]
theorem weyl_unipotent_product_identity {x : SymplecticIndex₂ n → Fv F v} (x1 : x (.inl j) = 0) (x2 : x (.inl j') = 0) (x3 : x (.inr j) = 0) (x4 : x (.inr j') = 0)
    (t z t' : Fv F v) : Sw h 1 * SymplecticRootElement h t * (wj v j' * TT (.inr j') (x + Pi.single (.inr j') z) * ((Sw h 1)⁻¹ * SymplecticRootElement h t')) =
      wj v j * TT (.inr j) (Pi.single (.inr j') t + (x + (Pi.single (.inl j') (-t') +
        Pi.single (.inr j) (z + -(t * t') / 2)))) := by
  have : j ≠ j' := fun e => h (by rw [e])
  have this' := this.symm
  have e1 : (wj v j)⁻¹ * (Sw h 1 * SymplecticRootElement h t * (Sw h 1)⁻¹) * wj v j = TT (.inr j) (Pi.single (.inr j') t) := by
    rw [reflection_conj_rootElement h one_ne_zero, X_TT, Sum.swap_inl, conj_symplecticTransvection (wj v j) (x := Pi.single (.inl j) _) (c' := .inr j') (by simp [*]) (by rw [row_w]; simp)
      (vecMul_eq_self_of_coords_eq_zero (lr j) (rep_S _ one_ne_zero) (by simp) (by simp [*]) (by simp [*]) (by simp)), row_w, TT_symm (by simp)]
    simp [sg]
  have e2 : (Sw h 1)⁻¹⁻¹ * TT (.inr j') (x + Pi.single (.inr j') z) * (Sw h 1)⁻¹ = TT (.inr j) (x + Pi.single (.inr j) z) := by
    have : (x + Pi.single (.inr j') z) ᵥ* ((Sw h 1)⁻¹ : LocalSymplecticGroup v n).val = x + Pi.single (.inr j) z := by
      rw [add_vecMul, row_r, vecMul_eq_self_of_coords_eq_zero h (rep_S' h one_ne_zero) x1 x2 x3 x4]
    rw [conj_symplecticTransvection _ (c' := .inr j) (by simp [*]) (by simp [*]) (row_r h 1), this]
  have e3 : SymplecticRootElement h t' = TT (.inr j) (Pi.single (.inl j') (-t')) := by rw [X_TT]; simp [sg]
  have e4 : Sw h 1 * SymplecticRootElement h t * (wj v j' * TT (.inr j') (x + Pi.single (.inr j') z) * ((Sw h 1)⁻¹ * SymplecticRootElement h t')) = wj v j *
      ((wj v j)⁻¹ * (Sw h 1 * SymplecticRootElement h t * (Sw h 1)⁻¹) * wj v j * ((Sw h 1)⁻¹⁻¹ * TT (.inr j') (x + Pi.single (.inr j') z) *
        (Sw h 1)⁻¹) * SymplecticRootElement h t') := by rw [← Sw_conj_wj h]; group
  rw [e4, e1, e2, e3, TT_mul (by simp) (by simp [*]), TT_mul (by simp [*]) (by simp [*]), om1, om2]
  congr 2; funext k
  by_cases e : k = .inr j
  · subst e; simp [sg, *]
  · simp [e]; ring
end
theorem mA {X : Type} [Add X] [MeasurableSpace X] [MeasurableAdd₂ X] (ν : Measure X) [SFinite ν] {H : X → ℝ≥0∞}
    (m : Measurable H) : Measurable fun a => ∫⁻ y, H (a + y) ∂ν :=
  Measurable.lintegral_prod_right (f := fun x y => H (x + y)) (m.comp measurable_add)
theorem lintegral_coordinateLineMeasure_conv (c : SymplecticIndex₂ n) (ν : Measure (SymplecticIndex₂ n → Fv F v)) [SFinite ν] {H} (m : Measurable H) :
    ∫⁻ x, H x ∂(CoordinateLineMeasure c ∗ ν) = ∫⁻ t, ∫⁻ y, H (Pi.single c t + y) ∂ν ∂localFieldHaar v := by
  rw [lintegral_conv m, lintegral_coordinateLineMeasure _ (mA ν m)]
theorem map_mc {X : Type} [MeasurableSpace X] (m : Measure X) {φ : X → LocalSymplecticGroup v n} (hφ : Measurable φ) (ν : Measure (LocalSymplecticGroup v n))
    [SFinite ν] {H} (mH : Measurable H) : ∫⁻ x, H x ∂(m.map φ ∗ₘ ν) = ∫⁻ t, ∫⁻ y, H (φ t * y) ∂ν ∂m := by
  rw [lintegral_mconv mH, lintegral_map (Measurable.lintegral_prod_right (f := fun x y => H (x * y))
    (mH.comp measurable_mul)) hφ]
theorem measurable_mul_symplecticTransvection (w : LocalSymplecticGroup v n) (c : SymplecticIndex₂ n) : Measurable fun x => w * TT c x := (continuous_const.mul (TT_cont c)).measurable
theorem S_inv (h : a ≠ b) : CorootTorusElement h (-1) * Sw h 1 = (Sw h (1 : Fv F v))⁻¹ :=
  ((rep_H _ (by simp)).mul h (rep_S _ one_ne_zero)).ext (rep_S' _ one_ne_zero) (by simp)
theorem MM_succ_index (e : (j' : ℕ) = j + 1) (h : (.inl j : SymplecticIndex₂ n) ≠ .inl j') :
    MM (v := v) j = ν1 h ∗ₘ (MM j' ∗ₘ (dirac (CorootTorusElement h (-1)) ∗ₘ ν1 h)) := Measure.ext_of_lintegral _ fun G m => by
  have s : IndicesAbove j = insert (.inr j') (insert (.inl j') (IndicesAbove j')) := Finset.ext fun c => by
    rcases c with c | c <;> simp [IndicesAbove, Fin.ext_iff] <;> omega
  have mH : Measurable fun x => G (wj v j * TT (.inr j) x) := m.comp (measurable_mul_symplecticTransvection (wj v j) (.inr j))
  have sm := (continuous_reflection_mul_rootElement (v := v) h).measurable
  rw [MM, s, Lam_insert (by simp [IndicesAbove]), Lam_insert (by simp [IndicesAbove]), conv_comm (CoordinateLineMeasure (.inl j')), conv_assoc, conv_assoc,
    lintegral_map m (measurable_mul_symplecticTransvection _ _), lintegral_coordinateLineMeasure_conv _ _ mH, ν1, map_mc _ sm _ m]
  refine lintegral_congr fun t => ?_
  let ρ : Measure (LocalSymplecticGroup v n) := dirac (CorootTorusElement h (-1)) ∗ₘ (localFieldHaar v).map fun t => Sw h 1 * SymplecticRootElement h t
  let G1 : LocalSymplecticGroup v n → ℝ≥0∞ := fun y => G (Sw h 1 * SymplecticRootElement h t * y)
  let H2 : (SymplecticIndex₂ n → Fv F v) → ℝ≥0∞ := fun y => G (wj v j * TT (.inr j) (Pi.single (.inr j') t + y))
  let K : (SymplecticIndex₂ n → Fv F v) → ℝ≥0∞ := fun x => ∫⁻ y, G1 (wj v j' * TT (.inr j') x * y) ∂ρ
  have m1 : Measurable G1 := m.comp (measurable_const_mul _)
  have m2 : Measurable H2 := mH.comp (measurable_const_add _)
  have mK : Measurable K := (Measurable.lintegral_prod_right (f := fun x y => G1 (x * y)) (m1.comp measurable_mul)).comp (measurable_mul_symplecticTransvection _ _)
  show ∫⁻ y, H2 y ∂_ = ∫⁻ y, G1 y ∂(MM j' ∗ₘ ρ)
  rw [lintegral_conv m2, MM, map_mc _ (measurable_mul_symplecticTransvection _ _) _ m1]
  refine Eq.trans (lintegral_congr_ae ((Lam_ae _).mono fun x hx => ?_)) (lintegral_conv mK).symm
  have m3 : Measurable fun y => H2 (x + y) := m2.comp (measurable_const_add x)
  have m4 : Measurable fun y => K (x + y) := mK.comp (measurable_const_add x)
  beta_reduce
  rw [lintegral_coordinateLineMeasure_conv _ _ m3, lintegral_coordinateLineMeasure _ m4]
  have m5 : ∀ t', Measurable fun y => H2 (x + (Pi.single (.inl j' : SymplecticIndex₂ n) t' + y)) := fun t' => m3.comp (measurable_const_add _)
  simp only [lintegral_coordinateLineMeasure _ (m5 _)]
  have m8 : Measurable fun p : Fv F v × Fv F v => (Pi.single (.inl j' : SymplecticIndex₂ n) p.2 + Pi.single (.inr j : SymplecticIndex₂ n) p.1 : SymplecticIndex₂ n → Fv F v) :=
    ((m_single (.inl j')).comp measurable_snd).add ((m_single (.inr j)).comp measurable_fst)
  have m9 : Measurable fun p : Fv F v × Fv F v => H2 (x + (Pi.single (.inl j' : SymplecticIndex₂ n) p.2 + Pi.single (.inr j : SymplecticIndex₂ n) p.1)) :=
    m3.comp m8
  have := shear m9 (β := fun t' => -(t * t') / 2) ((continuous_const_mul t).neg.div_const _)
  simp only [] at this
  rw [this]
  refine lintegral_congr fun z => ?_
  have m6 : Measurable fun y => G1 (wj v j' * TT (.inr j') (x + Pi.single (.inr j') z) * y) := m1.comp (measurable_const_mul _)
  have m7 : Measurable fun t' => CorootTorusElement h (-1) * (Sw h 1 * SymplecticRootElement h t') := (measurable_const_mul _).comp sm
  have : ρ = (localFieldHaar v).map fun t' => CorootTorusElement h (-1) * (Sw h 1 * SymplecticRootElement h t') := by
    simp only [ρ]; rw [dirac_mconv, map_map (measurable_const_mul _) sm]; rfl
  simp only [K, this, lintegral_map m6 m7]
  refine lintegral_congr fun t' => ?_
  simp only [H2, G1]
  rw [← weyl_unipotent_product_identity h (hx _ (by simp [IndicesAbove, e])) (hx _ (by simp [IndicesAbove])) (hx _ (by simp [IndicesAbove, e])) (hx _ (by simp [IndicesAbove])),
    ← S_inv, mul_assoc (CorootTorusElement h _)]
theorem MM_last_index (e : (j : ℕ) + 1 = n) : MM (v := v) j = ‖(-2 : Fv F v)‖₊⁻¹ • ν1 (lr j) :=
  Measure.ext_of_lintegral _ fun G m => by
  have s : IndicesAbove j = ∅ := Finset.ext fun c => by
    rcases c with c | c <;> have := c.2 <;> simp [IndicesAbove] <;> omega
  have mH : Measurable fun x => G (wj v j * TT (.inr j) x) := m.comp (measurable_mul_symplecticTransvection (wj v j) (.inr j))
  have t0 : (-2 : Fv F v) ≠ 0 := by simp
  rw [MM, s, Lam_empty, dirac_zero_conv, lintegral_map m (measurable_mul_symplecticTransvection _ _), lintegral_coordinateLineMeasure _ mH, lintegral_smul_measure, ν1,
    lintegral_map m (continuous_reflection_mul_rootElement _).measurable]
  have := lintegral_comp_mul_left_local (localFieldHaar v) t0 fun z => G (Sw (lr j) 1 * SymplecticRootElement (lr j) z)
  refine Eq.trans (lintegral_congr fun z => ?_) (this.trans ?_)
  · rw [X_TT]; congr 4; simp [sg]; field_simp
  · rw [ENNReal.smul_def, smul_eq_mul, ← ENNReal.ofReal_coe_nnreal]; rfl
end LocalCoefficients.SymplecticLocalCoefficients₂
end
end
section
open NumberField Matrix MeasureTheory MeasureTheory.Measure Filter Topology
open scoped ENNReal NNReal Classical Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficients₂
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp AdelicSymplecticBasics SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 SymplecticTransfer.GeometricLemmaDoubleCoset WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.FourierJacobiUniqueness LocalHarmonicAnalysis.CasselmanShalikaSymplectic
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
variable {ψ : AddChar (Fv F v) Circle} {n : ℕ} [NeZero n] {j j' : Fin n} {κ : Fin n → Fv F v → ℂ} {θ θ' : Fv F v → ℂ}
def mu (κ : Fin n → Fv F v → ℂ) (d : SymplecticIndex₂ n → Fv F v) : ℂ := ∏ i, κ i (d (.inl i)) * (‖d (.inl i)‖ : ℂ) ^ (n - i)
def dn (θ : Fv F v → ℂ) (x : Fv F v) : ℂ := θ x * (‖x‖ : ℂ)⁻¹
theorem IsQuasiCharacter₃.dn (q : IsQuasiCharacter₃ θ) : IsQuasiCharacter₃ (dn θ) := by
  have := q.tw (-1)
  simp only [Complex.cpow_neg_one] at this
  exact this
theorem IsQuasiCharacter₃.mul' (q : IsQuasiCharacter₃ θ) (q' : IsQuasiCharacter₃ θ') : IsQuasiCharacter₃ (θ * θ') := ⟨fun x y => by simp only [Pi.mul_apply, q.mul, q'.mul]; ring,
  by simp [q.one, q'.one], by simp [q.zero], by
    obtain ⟨a, a0, a1, h⟩ := q.loc
    obtain ⟨b, b0, b1, h'⟩ := q'.loc
    exact ⟨min a b, lt_min a0 b0, (min_le_left _ _).trans_lt a1, fun u hu => by
      simp [h u (hu.trans (min_le_left _ _)), h' u (hu.trans (min_le_right _ _))]⟩⟩
theorem IsQuasiCharacter₃.inv2 (q : IsQuasiCharacter₃ θ) : IsQuasiCharacter₃ θ⁻¹ := q.inv'
theorem H_val {a b : SymplecticIndex₂ n} (h : a ≠ b) {u : Fv F v} (hu : u ≠ 0) : (CorootTorusElement h u).val = Φ a b !![u, 0; 0, u⁻¹] := rep_H h hu
theorem prod_eq_mul_mul_prod_erase_erase {M : Type} [CommMonoid M] (h : j ≠ j') (f : Fin n → M) :
    ∏ i, f i = f j * f j' * ∏ i ∈ (Finset.univ.erase j).erase j', f i := by
  rw [mul_assoc, Finset.mul_prod_erase _ f (by simp [h.symm]), Finset.mul_prod_erase _ f (by simp)]
section
variable (e : (j' : ℕ) = j + 1)
include e
theorem isRoot_short : IsSimpleAffineRoot (.inl j : SymplecticIndex₂ n) (.inl j') 0 := .inl ⟨rfl, by simp [LocalHarmonicAnalysis.CasselmanShalikaSymplectic.pp, ρ_l, e]⟩
theorem mu_H (q : ∀ i, IsQuasiCharacter₃ (κ i)) (u) (hu : u ≠ 0) : mu κ (dd (CorootTorusElement (isRoot_short e).ne u)) = up (dn (κ j * (κ j')⁻¹)) u := by
  have h : j ≠ j' := fun z => by simp [z] at e
  have : (‖u‖ : ℂ) ≠ 0 := by simpa using hu
  have := j'.2
  rw [mu, prod_eq_mul_mul_prod_erase_erase h, Finset.prod_eq_one fun i hi => by
    simp only [Finset.mem_erase] at hi
    simp [dd, H_val _ hu, Φ_val (isRoot_short e).ne, hi, (q i).one], show n - j = n - j' + 1 by omega]
  simp [dd, H_val _ hu, Φ_val (isRoot_short e).ne, h.symm, up, dn, (q _).inv, pow_succ]
  field_simp
theorem st_s (hc : Continuous ψ) (h1 : ψ ≠ 1) (q : ∀ i, IsQuasiCharacter₃ (κ i)) (b : BoundedOnBalls (dn (κ j * (κ j')⁻¹))) :
    SimpleReflectionIntegralStep ψ (ν1 (isRoot_short e).ne) (mu κ) (mu (κ ∘ Equiv.swap j j')) (G1 ψ (dn (κ j * (κ j')⁻¹)) (eR v (.inl j) (.inl j'))) := by
  have h : j ≠ j' := fun z => by simp [z] at e
  refine st1 (isRoot_short e) ((q j).mul' (q j').inv2).dn b (mu_H e q) (fun p hp => ?_) hc h1
  have a : (‖dd p (.inl j)‖ : ℂ) ≠ 0 := by simpa [dd] using B_diag hp _
  have b : (‖dd p (.inl j')‖ : ℂ) ≠ 0 := by simpa [dd] using B_diag hp _
  have := j'.2
  rw [mu, mu, prod_eq_mul_mul_prod_erase_erase h, prod_eq_mul_mul_prod_erase_erase h, Finset.prod_congr rfl (g := fun i => κ i ((dd p ∘ τ (isRoot_short e).ne) (.inl i)) *
    (‖(dd p ∘ τ (isRoot_short e).ne) (.inl i)‖ : ℂ) ^ (n - i)) fun i hi => by
      simp only [Finset.mem_erase] at hi
      simp [τ_apply, τf, hi, Equiv.swap_apply_of_ne_of_ne], show n - j = n - j' + 1 by omega]
  simp only [Function.comp, τ_a, τ_b, Equiv.swap_apply_left, Equiv.swap_apply_right, pow_succ, norm_div]
  push_cast; field_simp
end
theorem isRoot_long (e : (j : ℕ) + 1 = n) : IsSimpleAffineRoot (.inl j : SymplecticIndex₂ n) (.inr j) 0 := .inl ⟨rfl, by simp [LocalHarmonicAnalysis.CasselmanShalikaSymplectic.pp, ρ_l, ρ_r]; omega⟩
theorem st_l (e : (j : ℕ) + 1 = n) (hc : Continuous ψ) (h1 : ψ ≠ 1) (q : ∀ i, IsQuasiCharacter₃ (κ i)) (b : BoundedOnBalls (dn (κ j))) :
    SimpleReflectionIntegralStep ψ (ν1 (lr j)) (mu κ) (mu (Function.update κ j (κ j)⁻¹)) (G1 ψ (dn (κ j)) (eR v (.inl j) (.inr j))) := by
  have e1 : n - j = 1 := by omega
  refine st1 (isRoot_long e) (q j).dn b (fun u hu => ?_) (fun p hp => ?_) hc h1
  · have : (‖u‖ : ℂ) ≠ 0 := by simpa using hu
    rw [mu, Fintype.prod_eq_single j fun i hi => by simp [dd, H_val _ hu, Φ_val (isRoot_long e).ne, hi, (q i).one], e1]
    simp [dd, H_val _ hu, Φ_val (isRoot_long e).ne, up, dn]
    field_simp
  · have a : (‖dd p (.inl j)‖ : ℂ) ≠ 0 := by simpa [dd] using B_diag hp _
    rw [mu, mu, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      Finset.prod_congr rfl (g := fun i => κ i ((dd p ∘ τ (isRoot_long e).ne) (.inl i)) *
      (‖(dd p ∘ τ (isRoot_long e).ne) (.inl i)‖ : ℂ) ^ (n - i)) fun i hi => by
        simp only [Finset.mem_erase] at hi
        simp [τ_apply, τf, hi], e1]
    simp only [Function.comp, τ_a, show dd p (.inr j) = _ from dd_swap_eq_inv hp (.inl j), (q j).inv, Function.update_self,
      Pi.inv_apply, norm_div, norm_inv]
    push_cast; field_simp
variable (ψ) in
def TateIntegralProduct (κ : Fin n → Fv F v → ℂ) (j : Fin n) (θ : Fv F v → ℂ) : ℂ :=
  LL ψ (dn θ) * ∏ i ∈ Finset.Ioi j, LL ψ (dn (θ * (κ i)⁻¹)) * LL ψ (dn (θ * κ i))
theorem qc_up (q : ∀ i, IsQuasiCharacter₃ (κ i)) (q' : IsQuasiCharacter₃ θ) (i) : IsQuasiCharacter₃ (Function.update κ j θ i) := by
  by_cases e : i = j <;> simp [e, q, q']
theorem chain (hc : Continuous ψ) (h1 : ψ ≠ 1) (k : ℕ) : ∀ (j : Fin n) (κ : Fin n → Fv F v → ℂ), j + k + 1 = n → (∀ i, IsQuasiCharacter₃ (κ i)) →
    ∃ (c : ℂ) (a : Fv F v), c ≠ 0 ∧ a ≠ 0 ∧ ∀ θ, IsQuasiCharacter₃ θ → BoundedOnBalls (dn θ) → (∀ i, j < i → BoundedOnBalls (dn (θ * (κ i)⁻¹)) ∧ BoundedOnBalls (dn (θ * κ i))) →
      SimpleReflectionIntegralStep ψ (MM j) (mu (Function.update κ j θ)) (mu (Function.update κ j θ⁻¹)) (c * θ a * TateIntegralProduct ψ κ j θ) := by
  induction k with
  | zero =>
    intro j κ e q
    have e0 := eR_ne_zero (v := v) (a := .inl j) (b := .inr j)
    refine ⟨(‖(-2 : Fv F v)‖₊⁻¹ : ℝ≥0), -(eR v (.inl j) (.inr j))⁻¹, by simp, by simpa using e0, fun θ t b _ => ?_⟩
    have := (st_l e hc h1 (qc_up (j := j) q t) (by simpa using b)).smul ‖(-2 : Fv F v)‖₊⁻¹
    rw [Function.update_idem, Function.update_self, ← MM_last_index e] at this
    convert this using 1
    have : (‖eR v (.inl j) (.inr j)‖ : ℂ) ≠ 0 := by simpa using e0
    rw [TateIntegralProduct, show Finset.Ioi j = ∅ from Finset.eq_empty_of_forall_notMem fun i hi => by
      have := i.2; rw [Finset.mem_Ioi, Fin.lt_def] at hi; omega, G1, dn.eq_1 _ (-_)]
    simp; field_simp
  | succ k ih =>
    intro j κ e q
    obtain ⟨j', e'⟩ : ∃ j' : Fin n, (j' : ℕ) = j + 1 := ⟨⟨j + 1, by omega⟩, rfl⟩
    have h : j ≠ j' := fun z => by simp [z] at e'
    have l : j < j' := by rw [Fin.lt_def]; omega
    obtain ⟨c, a, c0, a0, H⟩ := ih j' (κ ∘ Equiv.swap j j') (by omega) fun i => q _
    have e0 := eR_ne_zero (v := v) (a := .inl j) (b := .inl j')
    have sw : ∀ i, j' < i → Equiv.swap j j' i = i := fun i hi => Equiv.swap_apply_of_ne_of_ne (l.trans hi).ne' hi.ne'
    refine ⟨c * κ j' (-1), a * -1 * (-(eR v (.inl j) (.inl j'))⁻¹) ^ 2, mul_ne_zero c0 ((q _).ne (by simp)), by simp [a0, e0],
      fun θ t b B => ?_⟩
    have u : ∀ θ, Function.update κ j θ ∘ Equiv.swap j j' = Function.update (κ ∘ Equiv.swap j j') j' θ := fun θ => by
      rw [Function.update_comp_equiv]; simp
    have q2 := qc_up (j := j') (κ := κ ∘ Equiv.swap j j') (fun i => q _) t.inv2
    have A := st_s e' hc h1 (qc_up (j := j) q t) (by simpa [h.symm] using (B j' l).1)
    have D := st_s e' hc h1 q2 (by simpa [h, mul_comm] using (B j' l).2)
    rw [u] at A
    have := A.comp ((H θ t b fun i hi => by simpa [sw i hi] using B i (l.trans hi)).comp
      ((st_dirac (H_B (isRoot_short e').ne (u := -1) (by simp))).comp D))
    rw [← MM_succ_index e', mu_H e' q2 _ (by simp), ← u, Function.comp_assoc, ← Equiv.Perm.coe_mul, Equiv.swap_mul_self] at this
    convert this using 1
    · rfl
    have : (‖eR v (.inl j) (.inl j')‖ : ℂ) ≠ 0 := by simpa using e0
    have := (q j').ne (x := -(eR v (.inl j) (.inl j'))⁻¹) (by simpa using e0)
    rw [TateIntegralProduct, TateIntegralProduct, show Finset.Ioi j = insert j' (Finset.Ioi j') from Finset.ext fun i => by
      simp only [Finset.mem_Ioi, Finset.mem_insert, Fin.lt_def, Fin.ext_iff]; omega, Finset.prod_insert (by simp), Finset.prod_congr rfl (s₁ := Finset.Ioi j')
      (f := fun i => LL ψ (dn (θ * ((κ ∘ Equiv.swap j j') i)⁻¹)) * LL ψ (dn (θ * (κ ∘ Equiv.swap j j') i)))
      (g := fun i => LL ψ (dn (θ * (κ i)⁻¹)) * LL ψ (dn (θ * κ i))) fun i hi => by simp [sw i (by simpa using hi)]]
    simp only [G1, up, dn.eq_1 _ (-_), sq, t.mul, Function.comp, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Function.update_self, Function.update_of_ne h.symm, inv_inv, mul_comm (κ j') θ, Pi.mul_apply, Pi.inv_apply]
    simp; field_simp
    rw [mul_div_cancel_right₀ _ (by simpa using this)]
end LocalCoefficients.SymplecticLocalCoefficients₂
end
end
section
open NumberField Matrix MeasureTheory MeasureTheory.Measure Filter Topology
open scoped ENNReal NNReal Classical Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficients₂
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp AdelicSymplecticBasics SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 SymplecticTransfer.GeometricLemmaDoubleCoset WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.FourierJacobiUniqueness LocalHarmonicAnalysis.CasselmanShalikaSymplectic
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
variable {n : ℕ}
instance nz1 : NeZero (1 + n) := ⟨by omega⟩
def j0 (n : ℕ) : Fin (1 + n) := ⟨0, by omega⟩
abbrev il (n : ℕ) : SymplecticIndex₂ (1 + n) := .inl (j0 n)
abbrev ir (n : ℕ) : SymplecticIndex₂ (1 + n) := .inr (j0 n)
theorem wq (c : SymplecticIndex₂ (1 + n)) : wtL (maximalParabolicCocharacter 1 n) c = if c = il n then 1 else if c = ir n then -1 else 0 := by
  rcases c with c | c <;> simp only [wtL, maximalParabolicCocharacter, j0, Fin.ext_iff, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] <;>
    split_ifs <;> simp_all [j0]
theorem TT_e (x : SymplecticIndex₂ (1 + n) → Fv F v) (h : x (il n) = 0) (a b) : (TT (ir n) x).val a b = (1 : Matrix _ _ (Fv F v)) a b +
    (if b = ir n then -sg _ a * x a.swap else 0) + if a = il n then -x b else 0 := by
  rw [TT_val h]
  simp only [SymmetricTransvectionMatrix, Matrix.add_apply, vecMulVec_apply, J_vec, Pi.single_apply, swap_eq (a := a), Sum.swap_inr]
  congr 1
  · split_ifs <;> simp
  · split_ifs with e <;> simp [e, sg]
theorem TT_up (c : SymplecticIndex₂ n) (x : SymplecticIndex₂ n → Fv F v) : TT c x = TT c (Function.update x c.swap 0) := Subtype.ext (by simp [TT])
theorem TT_N (x : SymplecticIndex₂ (1 + n) → Fv F v) : TT (ir n) x ∈ MaximalParabolicRadical₂ v 1 n := mem_uSp.2 fun a b e => by
  rw [TT_up, TT_e _ (by simp)]
  rw [wq, wq] at e
  by_cases h : b = ir n <;> by_cases h' : a = il n <;> by_cases k : a = ir n <;> by_cases k' : b = il n <;> simp_all
  subst k; simp
def co (u : LocalSymplecticGroup v (1 + n)) (c : SymplecticIndex₂ (1 + n)) : Fv F v :=
  if c = il n then 0 else if c = ir n then -u.val (il n) c / 2 else -u.val (il n) c
theorem co_cont : Continuous (co (v := v) (n := n)) := continuous_pi fun c => by
  have : Continuous fun u : LocalSymplecticGroup v (1 + n) => u.val (il n) c := continuous_subtype_val.matrix_elem _ _
  unfold co; split_ifs
  exacts [continuous_const, this.neg.div_const _, this.neg]
theorem co_TT {x : SymplecticIndex₂ (1 + n) → Fv F v} (h : x (il n) = 0) : co (TT (ir n) x) = x := funext fun c => by
  rw [co, TT_e _ h]
  split_ifs with a b <;> simp_all [sg, one_apply, eq_comm (a := il n)]
theorem TT_co {u} (h : u ∈ MaximalParabolicRadical₂ v 1 n) : TT (ir n) (co u) = u := by
  have r : ∀ b, (TT (ir n) (co u)).val (il n) b = u.val (il n) b := fun b => by
    rw [TT_e _ (if_pos rfl), co, co]
    by_cases k : b = il n
    · subst k; simp [mem_uSp.1 h _ _ le_rfl]
    · split_ifs <;> simp_all [sg, one_apply, eq_comm (a := il n)]
      show -(-u.val (il n) (ir n) / 2) + _ = _; ring
  have m := mul_mem (TT_N (co u)) (inv_mem h)
  have s : Sg (TT (ir n) (co u) * u⁻¹) (il n) (il n) := fun b hb => by
    rw [mul_val, mul_apply]; simp only [r]
    rw [← mul_apply, ← mul_val, mul_inv_cancel]; exact one_apply_ne hb.symm
  refine mul_inv_eq_one.1 (Subtype.ext (Matrix.ext fun a b => ?_))
  by_cases e : wtL (maximalParabolicCocharacter 1 n) a ≤ wtL (maximalParabolicCocharacter 1 n) b
  · exact mem_uSp.1 m a b e
  have : a ≠ b := by rintro rfl; simp at e
  refine Eq.trans ?_ (one_apply_ne this).symm
  by_cases k : a = il n
  · exact k ▸ s b (k ▸ this.symm)
  have : b = ir n := by rw [wq, wq] at e; split_ifs at e <;> simp_all
  subst this
  exact by_contra fun z => this (s.col z)
theorem Lam_inv {k} {S : Finset (SymplecticIndex₂ k)} {x : SymplecticIndex₂ k → Fv F v} (h : ∀ c ∉ S, x c = 0) {G} (m : Measurable G) :
    ∫⁻ y, G (x + y) ∂Lam S = ∫⁻ y, G y ∂Lam S := by
  refine (lintegral_map (f := fun y => G (x + y)) (m.comp (measurable_const_add _)) measurable_updateFinset).trans
    (Eq.trans ?_ (lintegral_map m measurable_updateFinset).symm)
  rw [← lintegral_add_left_eq_self (fun y => G (Function.updateFinset 0 S y)) fun c : S => x c]
  refine lintegral_congr fun y => congrArg G (funext fun c => ?_)
  by_cases e : c ∈ S <;> simp [Function.updateFinset, e, h]
instance UnipotentRadical_locallyCompactSpace₂ : LocallyCompactSpace (MaximalParabolicRadical₂ v 1 n) := locallyCompactSpace_closed_subgroup (uSp_closed _)
theorem unipotentMeasure_isHaarMeasure_and_normalized : (dN v 1 n).IsHaarMeasure ∧ dN v 1 n {u | u.1 ∈ Kv (1 + n) v} = 1 :=
  normalizedHaar_spec_of_isCompact_isOpen (B := {g : MaximalParabolicRadical₂ v 1 n | g.1 ∈ Kv _ v}) ((uSp_closed _).isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_integralSp)
    (isOpen_Kv.preimage continuous_subtype_val) ⟨1, one_mem (Kv _ v)⟩
instance dN_haar : (dN v 1 n).IsHaarMeasure := unipotentMeasure_isHaarMeasure_and_normalized.1
theorem nSS {c} : c ∉ IndicesAbove (j0 n) ↔ c = il n ∨ c = ir n := by 
  rw [IndicesAbove, Finset.mem_filter]
  rcases c with c | c <;> simp [j0]
theorem TT_l {u} (hu : u ∈ MaximalParabolicRadical₂ v 1 n) {x : SymplecticIndex₂ (1 + n) → Fv F v} (x1 : x (il n) = 0) (z) :
    u * TT (ir n) (x + Pi.single (ir n) z) = TT (ir n) (Function.update (co u) (ir n) 0 + x +
      Pi.single (ir n) (z + (co u (ir n) + (co u ⬝ᵥ SymplecticFormMatrix v _ *ᵥ x) / 2))) := by
  have x0 : co u (il n) = 0 := if_pos rfl
  rw [← congrArg (· * _) (TT_co hu), TT_mul x0 (by simp [x1]), mulVec_add, dotProduct_add, om1, show co u (ir n).swap = 0 from x0]
  congr 1; funext c
  by_cases e : c = ir n
  · subst e; simp; ring
  · simp [e]
attribute [local irreducible] TT in
theorem exists_MM_eq_smul_map_dN : ∃ c : ℝ≥0, c ≠ 0 ∧ MM (j0 n) = c • (dN v 1 n).map fun u => wj v (j0 n) * u.1 := by
  let φ : (SymplecticIndex₂ (1 + n) → Fv F v) → MaximalParabolicRadical₂ v 1 n := fun x => ⟨_, TT_N x⟩
  have φm : Measurable φ := ((TT_cont _).subtype_mk _).measurable
  let m : Measure (MaximalParabolicRadical₂ v 1 n) := (Lam (IndicesAbove (j0 n)) ∗ CoordinateLineMeasure (ir n)).map φ
  have em : m = (Measure.pi fun _ : ↥(insert (ir n) (IndicesAbove (j0 n))) => localFieldHaar v).map (φ ∘ Function.updateFinset (0 : SymplecticIndex₂ _ → Fv F v) _) := by
    refine Eq.trans ?_ (map_map φm measurable_updateFinset)
    show _ = (Lam _).map φ
    rw [Lam_insert (nSS.2 (.inr rfl)), conv_comm]
  have : IsFiniteMeasureOnCompacts m := ⟨fun K hK => by
    rw [em, map_apply (φm.comp measurable_updateFinset) hK.measurableSet]
    refine (measure_mono fun y hy => ?_).trans_lt (hK.image (f := fun u (c : ↥(insert (ir n) (IndicesAbove (j0 n)))) => co u.1 c)
      (continuous_pi fun c => (continuous_apply _).comp (co_cont.comp continuous_subtype_val))).measure_lt_top
    refine ⟨_, hy, funext fun c => ?_⟩
    simp only [Function.comp, φ]
    rw [co_TT (by simp [Function.updateFinset, nSS.2])]; simp [Function.updateFinset]⟩
  have : IsMulLeftInvariant m := ⟨fun u => Measure.ext_of_lintegral _ fun G mG => by
    have m1 : Measurable fun y => G (u * y) := mG.comp (measurable_const_mul u)
    have m2 : Measurable fun y => G (u * φ y) := m1.comp φm
    have m3 : Measurable fun y => G (φ y) := mG.comp φm
    have x0 : co u.1 (il n) = 0 := if_pos rfl
    rw [lintegral_map mG (measurable_const_mul u), lintegral_map m1 φm, lintegral_map mG φm, lintegral_conv m2,
      lintegral_conv m3, ← Lam_inv (x := Function.update (co u.1) (ir n) 0) (fun c hc => by
        rcases nSS.1 hc with rfl | rfl <;> simp [x0]) (mA _ m3)]
    refine lintegral_congr_ae ((Lam_ae _).mono fun x hx => ?_)
    have x1 := hx _ (nSS.2 (.inl rfl))
    have m4 : Measurable fun y => G (u * φ (x + y)) := m2.comp (measurable_const_add _)
    have m5 : Measurable fun y => G (φ (Function.update (co u.1) (ir n) 0 + x + y)) := m3.comp (measurable_const_add _)
    beta_reduce
    rw [lintegral_coordinateLineMeasure _ m4, lintegral_coordinateLineMeasure _ m5]
    have := lintegral_add_right_eq_self (μ := localFieldHaar v)
      (fun z : Fv F v => G (φ (Function.update (co u.1) (ir n) 0 + x + Pi.single (ir n : SymplecticIndex₂ _) z)))
      (co u.1 (ir n) + (co u.1 ⬝ᵥ SymplecticFormMatrix v _ *ᵥ x) / 2)
    rw [← this]
    exact lintegral_congr fun z => congrArg G (Subtype.ext (TT_l u.2 x1 z))⟩
  have e := isMulLeftInvariant_eq_smul m (dN v 1 n)
  refine ⟨m.haarScalarFactor (dN v 1 n), fun z => ?_, ?_⟩
  rotate_left
  · rw [← Measure.map_smul, ← e, map_map (by fun_prop) φm]; rfl
    all_goals exact (by first | assumption | fun_prop | measurability | exact Measurable.aemeasurable (by first | assumption | fun_prop | measurability | solve_by_elim) | exact Continuous.aestronglyMeasurable (by first | assumption | fun_prop) | (apply MeasureTheory.MemLp.aestronglyMeasurable; assumption) | (apply Measurable.aemeasurable; first | (apply MeasurableEmbedding.measurable; assumption) | (apply MeasureTheory.MeasurePreserving.measurable; assumption) | (apply Continuous.measurable; first | assumption | fun_prop)) | (apply MeasureTheory.Integrable.aestronglyMeasurable; assumption) | apply MeasureTheory.Lp.aestronglyMeasurable | solve_by_elim)
  · rw [z, zero_smul, em, map_eq_zero_iff (φm.comp measurable_updateFinset).aemeasurable] at e
    exact NeZero.ne _ e
end LocalCoefficients.SymplecticLocalCoefficients₂
end
end
section
open NumberField Matrix MeasureTheory MeasureTheory.Measure Filter Topology
open scoped ENNReal NNReal Classical Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficients₂
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp AdelicSymplecticBasics SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 SymplecticTransfer.GeometricLemmaDoubleCoset WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.FourierJacobiUniqueness LocalHarmonicAnalysis.CasselmanShalikaSymplectic
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
variable {ψ : AddChar (Fv F v) Circle} {n : ℕ} [NeZero n] {κ : Fin n → Fv F v → ℂ}
theorem mu_mul (q : ∀ i, IsQuasiCharacter₃ (κ i)) (d d') : mu κ (d * d') = mu κ d * mu κ d' := by
  simp only [mu, ← Finset.prod_mul_distrib, Pi.mul_apply, (q _).mul, norm_mul, Complex.ofReal_mul, mul_pow]
  exact Finset.prod_congr rfl fun i _ => by ring
theorem mu_one (q : ∀ i, IsQuasiCharacter₃ (κ i)) : mu κ 1 = 1 := by simp [mu, (q _).one]
theorem mu_ev (q : ∀ i, IsQuasiCharacter₃ (κ i)) : ∀ᶠ g in 𝓝 (1 : LocalSymplecticGroup v n), mu κ (dd g) = 1 := by
  have : ∀ i, ∀ᶠ g in 𝓝 (1 : LocalSymplecticGroup v n), κ i (dd g (.inl i)) * (‖dd g (.inl i)‖ : ℂ) ^ (n - i) = 1 := fun i => by
    obtain ⟨δ, d0, d1, H⟩ := (q i).loc
    have c : Continuous fun g : LocalSymplecticGroup v n => ‖dd g (.inl i) - 1‖ := ((continuous_subtype_val.matrix_elem _ _).sub continuous_const).norm
    filter_upwards [(c.tendsto' 1 0 (by simp [dd])).eventually (ge_mem_nhds d0)] with g hg
    simp [H _ hg, norm_one_of (hg.trans_lt d1)]
  exact (eventually_all.2 this).mono fun g h => Finset.prod_eq_one fun i _ => h i
def BorelCharacterRep (q : ∀ i, IsQuasiCharacter₃ (κ i)) : Representation ℂ (BB v n) ℂ where
  toFun p := mu κ (dd p.1) • LinearMap.id
  map_one' := by rw [show dd (1 : BB v n).1 = 1 from diagonalPart_eq_one_of_unipotent (one_mem _), mu_one q]; ext; simp
  map_mul' p p' := by rw [show dd (p * p').1 = _ from diagonalPart_mul_of_mem_borel p.2 p'.2, mu_mul q]; ext; simp [mul_comm]
theorem smooth_EB (q : ∀ i, IsQuasiCharacter₃ (κ i)) : Smooth (BorelCharacterRep q) := LocalHarmonicAnalysis.Jac.smooth_iff.2 fun y =>
  ((continuous_subtype_val.tendsto' 1 1 rfl).eventually (mu_ev q)).mono fun p h => by simp [BorelCharacterRep, h]
theorem mem_PB_iff_mem_compactInduction (q : ∀ i, IsQuasiCharacter₃ (κ i)) {f} : f ∈ BorelPrincipalSeries (mu κ) ↔ f ∈ compactInductionSubmodule (BorelCharacterRep q) Set.univ :=
  ⟨fun h => ⟨h.1, fun p g => h.2 p.1 p.2 g, ⟨Kv n v, isCompact_integralSp, fun g _ => by
    obtain ⟨p, a, k, b, rfl⟩ := SymplecticTransfer.G4.iwasawa_decomposition_parabolicSp₂ (lB n) g
    exact Set.mul_mem_mul a b⟩, fun _ _ => trivial⟩, fun h => ⟨h.1, fun p hp g => h.2.1 ⟨p, hp⟩ g⟩⟩
theorem big_open : IsOpen ((BB v n : Set (LocalSymplecticGroup v n)) * {wl v n} * (BorelUnipotentSp n v : Set (LocalSymplecticGroup v n))) := isOpen_iff_mem_nhds.2 fun g hg => by
  obtain ⟨p, hp, u, hu, rfl⟩ := mem_Z.1 hg
  have t : Tendsto (fun x => u * (x⁻¹ * (p * wl v n * u)) * u⁻¹) (𝓝 (p * wl v n * u)) (𝓝 1) :=
    ((continuous_const.mul (continuous_inv.mul continuous_const)).mul continuous_const).tendsto' _ _
      (by simp only [Pi.mul_apply, inv_mul_cancel, mul_one, mul_inv_cancel])
  filter_upwards [t.eventually (I_open.mem_nhds (one_mem _))] with x hx
  obtain ⟨y, y1, -, l, -, l1, e⟩ := fact hx
  refine mem_Z.2 ⟨p * (wl v n * l⁻¹ * (wl v n)⁻¹), mul_mem hp (mem_B.2 fun i j k => ?_), y⁻¹ * u, mul_mem (inv_mem y1) hu, ?_⟩
  · rw [longWeylElement_conj_apply, inv_inv]; exact l1 _ _ k
  · rw [show l = _ from (inv_mul_eq_of_eq_mul e).symm]; group
theorem cells0 : ∃ (N : ℕ) (x : Fin N → LocalSymplecticGroup v n), Cells (BB v n) (BorelUnipotentSp n v) (Fin.cons (wl v n) x : Fin (N + 1) → _) ∧ ∀ j, IsSignedPermutation v (x j) := by
  obtain ⟨N0, x0, C, mw⟩ := exists_cells_parabolicSp (v := v) (lB n)
  obtain ⟨N, x, a, b, c, d⟩ := order_cells (parabolicSp_closed (v := v) (lB n)) (unipotentRadicalSp_closed (wtB n)) (Finset.univ.image x0) _
    big_open (fun p hp q hq g hg => by
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_Z.1 hg
      exact mem_Z.2 ⟨_, mul_mem hp ha, _, mul_mem hb hq, by group⟩) fun g _ =>
      let ⟨j, h⟩ := C.cov g; ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ j), h⟩
  refine ⟨N, x, ⟨fun i j => ?_, fun g => ?_, fun j => ?_⟩, fun j => ?_⟩
  · refine Fin.cases (Fin.cases (absurd rfl) (fun j _ h => (a j).2 ?_) j) (fun i => Fin.cases (fun _ => (a i).2)
      (fun j h => b i j fun e => h (e ▸ rfl)) j) i
    rw [Fin.cons_zero, Fin.cons_succ] at h
    rw [doubleCoset_eq_of_mem₂ h]; exact self_mem_doubleCoset₂ _
  · by_cases h : g ∈ (BB v n : Set (LocalSymplecticGroup v n)) * {wl v n} * (BorelUnipotentSp n v : Set (LocalSymplecticGroup v n))
    · exact ⟨0, h⟩
    · exact let ⟨j, h⟩ := c g h; ⟨j.succ, h⟩
  · cases j with
    | zero => simp [OO]
    | succ j =>
      convert d j using 1
      ext g; simp [OO, Fin.exists_fin_succ]
  · obtain ⟨i, -, e⟩ := Finset.mem_image.1 (a j).1
    exact e ▸ mw i
theorem rodier_exists_testVector (hc : Continuous ψ) (h1 : ψ ≠ 1) (q : ∀ i, IsQuasiCharacter₃ (κ i)) :
    (EventuallyCompactOpen (BorelUnipotentSp n v) fun J => ∃ f, IsBigCellTestVector ψ (mu κ) J f ∧ f (wl v n) ≠ 0) ∧ ∀ (A : Submodule ℂ (LocalSymplecticGroup v n → ℂ)) (l : (LocalSymplecticGroup v n → ℂ) →ₗ[ℂ] ℂ),
      A ≤ BorelPrincipalSeries (mu κ) → IsRightInvariantSpace A → (∀ u ∈ BorelUnipotentSp n v, ∀ a ∈ A, eN ψ u * l (rt u a) = l a) → ∀ a ∈ A, l a ≠ 0 →
      EventuallyCompactOpen (BorelUnipotentSp n v) fun J => ∃ f ∈ A, IsBigCellTestVector ψ (mu κ) J f ∧ l f ≠ 0 := by
  have cV : IsClosed (BorelUnipotentSp n v : Set (LocalSymplecticGroup v n)) := unipotentRadicalSp_closed _
  have hB := bigN (v := v) n
  obtain ⟨k, hκ, eκ⟩ : ∃ k, WhittakerFunctionals.Ch (BorelUnipotentSp n v) k ∧ ∀ a ∈ BorelUnipotentSp n v, k a = eN ψ a := by
    obtain ⟨m, hm⟩ := exists_Kvc ((((LocalHarmonicAnalysis.GelfandKazhdan.char_lc hc).comp_continuous (continuous_genericCharacterArg 2⁻¹)).eventually_eq (1 : LocalSymplecticGroup v n)))
    exact exists_smoothCharacter_extension _ (fun a ha b hb => unipotentCharacter_mul₃ ha hb) _ (Kvc_open m) fun a _ ha => by simpa [eN] using hm _ ha
  obtain ⟨N, x, C, mw⟩ := cells0 (v := v) (n := n)
  have cW : IsClosed ((BorelUnipotentSp n v ⊓ Pw (BB v n) (wl v n) : Subgroup _) : Set (LocalSymplecticGroup v n)) :=
    cV.inter ((parabolicSp_closed _).preimage (f := fun x => wl v n * x * (wl v n)⁻¹) (by fun_prop))
  obtain ⟨ν, hν⟩ := exists_haarMeasure_of_closed_subgroup cV hB
  obtain ⟨ν₁, hν₁⟩ := exists_haarMeasure_of_closed_subgroup cW (hB.sub cW inf_le_left)
  have S : Setup (BB v n) (BorelUnipotentSp n v) ν ν₁ k (Fin.cons (wl v n) x : Fin (N + 1) → _) 0 := ⟨hB, hν, hν₁, hκ, parabolicSp_closed _, cV, C⟩
  have hb : ∀ j ≠ 0, Bad (BorelUnipotentSp n v) k (BorelCharacterRep q) ((Fin.cons (wl v n) x : Fin (N + 1) → _) j) := fun j => Fin.cases (absurd rfl) (fun j hj => by
    rcases good_bad h1 (doubledWeight_swap (lB n)) Sg_wl_swE (fun a b e => by
      rw [weight_borelCocharacter, ← indexPosition_le_iff_borelWeight_le]; have := indexPosition_swap a; have := indexPosition_swap b
      simp only [LocalHarmonicAnalysis.CasselmanShalikaSymplectic.pp, Fin.le_def, swE, Equiv.sumComm_apply] at *; omega) (mw j) with h | ⟨r, hr, a, b⟩
    · exact (C.ne j.succ 0 hj (mem_Z.2 ⟨_, mem_parabolicSp.2 h, 1, one_mem _, by simp⟩)).elim
    · have a' : x j * r * (x j)⁻¹ ∈ BorelUnipotentSp n v := mem_unipotentRadicalSp.2 (weight_borelCocharacter (n := n) ▸ a)
      exact ⟨r, hr, N_B a', by ext; simp [BorelCharacterRep, diagonalPart_eq_one_of_unipotent a', mu_one q], by rw [eκ r hr]; simpa [eN, Circle.coe_eq_one] using b⟩) j
  have one : ∀ r ∈ BorelUnipotentSp n v ⊓ Pw (BB v n) (wl v n), r = 1 := fun r hr => eq_of_wl_mul_eq_BB_mul_wl_mul hr.1 (one_mem _) hr.2 (by simp)
  have := hν.fin
  have core : ∀ a ∈ BorelPrincipalSeries (mu κ), EventuallyCompactOpen (BorelUnipotentSp n v) fun J => ∃ f, IsBigCellTestVector ψ (mu κ) J f ∧ f (wl v n) = TwistedAverage ν k J .id a (wl v n) ∧
      ∃ (s : Finset (ℂ × (LocalSymplecticGroup v n → ℂ))) (r : _ → LocalSymplecticGroup v n) (c : _ → ℂ), (∀ m ∈ s, r m ∈ J) ∧ ∑ m ∈ s, c m = (ν.real J : ℝ) ∧
        f = ∑ m ∈ s, c m • k (r m) • rt (r m) a := fun a ha => by
    obtain ⟨a1, h1, b, hb', rfl⟩ := S.split hb ((mem_PB_iff_mem_compactInduction q).1 ha)
    refine (((C.cell 0).supp hB S.cP cV h1).and hB (eventually_II_eq_zero_of_mem_WK hB hν hκ hb')).mono fun J hJ ⟨s1, z⟩ => ?_
    obtain ⟨s, r, c, e1, e2, e3⟩ := exists_finite_sum_twisted_average ha.1 hκ.lc ν J hJ.2.1
    have e4 : TwistedAverage ν k J .id (a1 + b) = _ := funext (e3 .id)
    refine ⟨TwistedAverage ν k J .id (a1 + b), ⟨?_, fun j hj g => by rw [← eκ j (hJ.1 hj)]; exact char_mul_II_mul_right hν hκ hJ hj _ _ g,
      fun g hg => ?_⟩, rfl, s, r, c, e1, e2, e4⟩
    · rw [e4]; exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (rightTranslate_mem_borelPrincipalSeries ha _))
    rw [twistedAverage_add hν hκ hJ _ h1.1.isLocallyConstant (mem_compactInduction_univ_of_mem_WK hb').1.isLocallyConstant, z, add_zero] at hg
    obtain ⟨y, hy, y0⟩ : ∃ y ∈ J, a1 (g * y) ≠ 0 := by
      by_contra! H; exact hg (setIntegral_eq_zero_of_forall_eq_zero fun y hy => by simp [H y hy])
    obtain ⟨p, hp, u, hu, e⟩ := mem_Z.1 ((h1.2.2.2 _ y0).resolve_left (by simp [OO]))
    rw [e, mul_assoc, h1.2.1 ⟨p, hp⟩] at y0
    obtain ⟨r, hr, j, hj, rfl⟩ := s1 u hu fun z => y0 ((congrArg _ z).trans (map_zero _))
    rw [one r hr, one_mul] at e
    exact ⟨p, hp, j * y⁻¹, mul_mem hj (inv_mem hy), by rw [← mul_assoc]; exact eq_mul_inv_of_mul_eq e⟩
  refine ⟨?_, fun A l le ri hl a ha l0 => (core a (le ha)).mono fun J hJ ⟨f, t, _, s, r, c, e1, e2, e3⟩ => ⟨f, ?_, t, ?_⟩⟩
  · obtain ⟨f, a, b⟩ := S.nonvan (smooth_EB q) (fun s hs => let ⟨m, h⟩ := exists_Kvc hs; ⟨_, Kvc_open m, Kvc_compact m, h⟩)
      (lam := .id) (fun r hr h y => by
        obtain rfl := one r ⟨hr, h⟩
        simp [hκ.one, BorelCharacterRep, diagonalPart_eq_one_of_unipotent (one_mem _), mu_one q]) (y := 1) one_ne_zero
    exact (core f ((mem_PB_iff_mem_compactInduction q).2 a)).mono fun J hJ ⟨g, t, e, _⟩ => ⟨g, t, e ▸ b J hJ⟩
  · rw [e3]; exact A.sum_mem fun m _ => A.smul_mem _ (A.smul_mem _ (ri _ _ ha))
  · rw [e3, _root_.map_sum, Finset.sum_congr rfl (g := fun m => c m * l a) fun m hm => by
      rw [map_smul, map_smul, eκ _ (hJ.1 (e1 m hm)), smul_eq_mul, smul_eq_mul, hl _ (hJ.1 (e1 m hm)) a ha], ← Finset.sum_mul, e2]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 (hν.real_pos hJ).ne') l0
theorem IsBigCellTestVector.uniq {μ J} {f f' : LocalSymplecticGroup v n → ℂ} (hJ : J ≤ BorelUnipotentSp n v) (h : IsBigCellTestVector ψ μ J f) (h' : IsBigCellTestVector ψ μ J f') :
    f' (wl v n) • f = f (wl v n) • f' := funext fun g => by
  by_cases e : ∃ p ∈ BB v n, ∃ j ∈ J, g = p * wl v n * j
  · obtain ⟨p, hp, j, hj, rfl⟩ := e
    refine mul_left_cancel₀ (unipotentCharacter_ne_zero₂ (ψ := ψ) j) ?_
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (eN ψ j), h.2.1 j hj, h'.2.1 j hj, h.1.2 p hp, h'.1.2 p hp]; ring
  · simp [not_not.1 fun z => e (h.2.2 g z), not_not.1 fun z => e (h'.2.2 g z)]
end LocalCoefficients.SymplecticLocalCoefficients₂
end
end
section
open NumberField Matrix MeasureTheory MeasureTheory.Measure Filter Topology
open scoped ENNReal NNReal Classical Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficients₂
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp AdelicSymplecticBasics SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 SymplecticTransfer.GeometricLemmaDoubleCoset WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.FourierJacobiUniqueness LocalHarmonicAnalysis.CasselmanShalikaSymplectic LocalCoefficients.SymplecticLocalCoefficient
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
variable {ψ : AddChar (Fv F v) Circle} {n : ℕ} [NeZero n] {a : GLv (Fin 1) v} {h h' : LocalSymplecticGroup v n} {l : LocalSymplecticGroup v (1 + n)}
abbrev w1 (v : Pl F) (n : ℕ) : LocalSymplecticGroup v (1 + n) := wj v (j0 n)
theorem iS_mul (h h' : LocalSymplecticGroup v n) : iS 1 (h * h') = iS 1 h * iS 1 h' := lev_uniq lev_iS (by simpa using lev_mul lev_iS lev_iS)
theorem index_eq_left_or_right_or_embed (c : SymplecticIndex₂ (1 + n)) : c = il n ∨ c = ir n ∨ ∃ x, c = eS 1 n x := by
  by_cases a : c = il n
  · exact .inl a
  by_cases b : c = ir n
  · exact .inr (.inl b)
  · exact .inr (.inr (let ⟨x, e⟩ := (lev_lamQ_zero_eS.2 c).1 (by simp [SymplecticLocalCoefficients₂.wq, a, b]); ⟨x, e.symm⟩))
theorem weight_embedIndex_eq_zero (x : SymplecticIndex₂ n) : wtL (maximalParabolicCocharacter 1 n) (eS 1 n x) = 0 := (lev_lamQ_zero_eS.2 _).2 ⟨x, rfl⟩
theorem e_ne (x : SymplecticIndex₂ n) : eS 1 n x ≠ il n ∧ eS 1 n x ≠ ir n := by
  have := weight_embedIndex_eq_zero x
  rw [SymplecticLocalCoefficients₂.wq] at this
  constructor <;> intro e <;> simp [e] at this
theorem position_embedding_eq_sub_one (x : SymplecticIndex₂ n) : LocalHarmonicAnalysis.CasselmanShalikaSymplectic.pp (eS 1 n x) = LocalHarmonicAnalysis.CasselmanShalikaSymplectic.pp x - 1 := by
  rcases x with x | x <;> have := x.2 <;> simp [LocalHarmonicAnalysis.CasselmanShalikaSymplectic.pp, eS, ρ_l, ρ_r] <;> omega
theorem w_τ (c : SymplecticIndex₂ (1 + n)) : τ (lr (j0 n)) c = if c = il n then ir n else if c = ir n then il n else c := by
  simp only [τ_apply, τf]; split_ifs <;> simp_all
theorem w_e (x : SymplecticIndex₂ n) : τ (lr (j0 n)) (eS 1 n x) = eS 1 n x ∧ (w1 v n).val (eS 1 n x) (eS 1 n x) = 1 := by
  refine ⟨by simp [w_τ, e_ne], ?_⟩
  rw [w1, wj, rep_S _ one_ne_zero, Φ_val (lr _)]; simp [e_ne]
theorem weight_reflection_eq_neg (c) : wtL (maximalParabolicCocharacter 1 n) (τ (lr (j0 n)) c) = -wtL (maximalParabolicCocharacter 1 n) c := by
  rcases index_eq_left_or_right_or_embed c with rfl | rfl | ⟨x, rfl⟩
  · simp [w_τ, SymplecticLocalCoefficients₂.wq]
  · simp [w_τ, SymplecticLocalCoefficients₂.wq]
  · simp [w_τ, e_ne, weight_embedIndex_eq_zero]
theorem weylElement_signedPermutation (c) : Sg (w1 v n) c (τ (lr (j0 n)) c) := sgS _ c
theorem lev_d (k : Lev a h l) : l.val (il n) (il n) = a.val.det := (k.2.1 0 0).trans (det_fin_one _).symm
theorem lev_w (k : Lev a h l) : Lev a⁻¹ h (w1 v n * l * (w1 v n)⁻¹) := by
  refine ⟨mem_leviSp.2 fun x y e => (mon_ne weylElement_signedPermutation _ _ _).2 (mem_leviSp.1 k.1 _ _ (by rw [weight_reflection_eq_neg, weight_reflection_eq_neg]; omega)), fun i j => ?_,
    fun x y => ?_⟩
  · rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    show (_ * _ * _ : LocalSymplecticGroup v (1 + n)).val (il n) (il n) = _
    rw [monomial_conj_val weylElement_signedPermutation, mul_right_comm, mul_inv_cancel₀ (weylElement_signedPermutation _).ne, one_mul, τ_a]; exact lev_m k 0 0
  · show (_ * _ * _ : LocalSymplecticGroup v (1 + n)).val (eS 1 n x) (eS 1 n y) = _
    rw [monomial_conj_val weylElement_signedPermutation, (w_e (v := v) x).1, (w_e (v := v) y).1, (w_e x).2, (w_e y).2, inv_one, one_mul, mul_one]; exact k.2.2 x y
theorem w_iS (h : LocalSymplecticGroup v n) : w1 v n * iS 1 h = iS 1 h * w1 v n :=
  mul_inv_eq_iff_eq_mul.1 (lev_uniq (lev_w lev_iS) (by simpa using lev_iS))
theorem lev_B (k : Lev a h l) : l ∈ BB v (1 + n) ↔ h ∈ BB v n := by
  refine ⟨fun b => mem_B.2 fun x y e => (k.2.2 x y).symm.trans (mem_B.1 b (eS 1 n x) (eS 1 n y) (by rw [position_embedding_eq_sub_one, position_embedding_eq_sub_one]; omega)),
    fun b => mem_B.2 fun x y e => ?_⟩
  by_cases c : wtL (maximalParabolicCocharacter 1 n) x = wtL (maximalParabolicCocharacter 1 n) y
  · rcases index_eq_left_or_right_or_embed x with rfl | rfl | ⟨x, rfl⟩ <;> rcases index_eq_left_or_right_or_embed y with rfl | rfl | ⟨y, rfl⟩ <;>
      (try simp only [weight_embedIndex_eq_zero] at c) <;> (try simp [SymplecticLocalCoefficients₂.wq] at c) <;> try simp at e
    exact (k.2.2 x y).trans (mem_B.1 b x y (by rw [position_embedding_eq_sub_one, position_embedding_eq_sub_one] at e; omega))
  · exact mem_leviSp.1 k.1 _ _ c
theorem longWeylElement_succ_eq_mul : wl v (1 + n) = w1 v n * iS 1 (wl v n) := Subtype.ext (Matrix.ext fun x y => by
  have o : ∀ c, c = il n ∨ c = ir n → ∀ d, (iS 1 (wl v n)).val c d = (1 : Matrix _ _ (Fv F v)) c d ∧
      (iS 1 (wl v n)).val d c = (1 : Matrix _ _ (Fv F v)) d c := fun c hc d => by
    have : c ∉ Set.range (AutomorphicRepresentationsGL.Sp.ee (Fin.natAddOrderEmb 1 : Fin n ↪o Fin (1 + n))) := by
      rintro ⟨x, rfl⟩; exact hc.elim (e_ne x).1 (e_ne x).2
    exact ⟨LocalHarmonicAnalysis.RodierWhittakerHeredity.jSp_o _ _ (.inl this), LocalHarmonicAnalysis.RodierWhittakerHeredity.jSp_o _ _ (.inr this)⟩
  rw [(weylElement_signedPermutation x).row, longWeylElement_apply]
  rcases index_eq_left_or_right_or_embed x with rfl | rfl | ⟨x, rfl⟩
  · rw [τ_a, (o _ (.inr rfl) y).1, w1, wj, rep_S _ one_ne_zero, Φ_val (lr _)]; simp [sg, one_apply, eq_comm]; rfl
  · rw [τ_b, (o _ (.inl rfl) y).1, w1, wj, rep_S _ one_ne_zero, Φ_val (lr _)]; simp [sg, one_apply, eq_comm]; rfl
  rw [(w_e (v := v) x).1, (w_e x).2, one_mul]
  rcases index_eq_left_or_right_or_embed y with rfl | rfl | ⟨y, rfl⟩
  · rw [(o _ (.inl rfl) _).2, one_apply_ne (e_ne x).1, if_neg fun e => (e_ne x).2 (swap_eq.1 e.symm)]
  · rw [(o _ (.inr rfl) _).2, one_apply_ne (e_ne x).2, if_neg fun e => (e_ne x).1 (swap_eq.1 e.symm)]
  · rw [show (iS 1 (wl v n)).val (eS 1 n x) (eS 1 n y) = _ from lev_iS.2.2 x y, longWeylElement_apply]
    rcases x with x | x <;> rcases y with y | y <;> simp [eS, sg])
theorem w_N {u} (hu : u ∈ MaximalParabolicRadical₂ v 1 n) : w1 v n * u * (w1 v n)⁻¹ ∈ localUnipotentRadicalSp v (-maximalParabolicCocharacter 1 n) := mem_uSp.2 fun a b e =>
  mon_one weylElement_signedPermutation (mem_uSp.1 hu _ _ (by rwa [weight_reflection_eq_neg, weight_reflection_eq_neg, ← SymplecticLocalCoefficient.wtL_neg, ← SymplecticLocalCoefficient.wtL_neg]))
theorem w_inj {p u u' : LocalSymplecticGroup v (1 + n)} (hp : p ∈ SymplecticParabolicOfBlocks v 1 n) (hu : u ∈ MaximalParabolicRadical₂ v 1 n) (hu' : u' ∈ MaximalParabolicRadical₂ v 1 n)
    (e : w1 v n * u = p * w1 v n * u') : u = u' := by
  have := InducedWhittakerFunctional.opp (w_N (mul_mem hu (inv_mem hu'))) (by rw [← mul_assoc, e]; simpa using hp)
  rwa [mul_inv_eq_one, mul_eq_left, mul_inv_eq_one] at this
theorem exists_eq_embedding_of_mem_unipotent_levi {u} (hu : u ∈ BorelUnipotentSp (1 + n) v) (hm : u ∈ MaximalParabolicLevi v 1 n) : ∃ h ∈ BorelUnipotentSp n v, u = iS 1 h ∧ eN ψ u = eN ψ h := by
  let q : InducedWhittakerFunctional.SymplecticParabolicBlock v 1 n := ⟨u, leviSp_le _ hm⟩
  have L : Lev (InducedWhittakerFunctional.pr q).1 (InducedWhittakerFunctional.pr q).2 u := (InducedWhittakerFunctional.lev_iff (l := q)).2 ⟨hm, rfl⟩
  have t := InducedWhittakerFunctional.pr_unipotent_of_mem_NS (l := q) hu
  refine ⟨_, t.2, lev_uniq (eq_one_of_unitriangular_fin_one t.1 ▸ L) lev_iS, ?_⟩
  rw [eN, InducedWhittakerFunctional.arg_lev (l := q) hm, eq_one_of_unitriangular_fin_one t.1]; simp [supA, eN]
theorem iS_N (hh : h ∈ BorelUnipotentSp n v) : iS 1 h ∈ BorelUnipotentSp (1 + n) v ∧ eN ψ (iS 1 h) = eN ψ h := by
  obtain ⟨h', -, e, e'⟩ := exists_eq_embedding_of_mem_unipotent_levi (ψ := ψ) (LocalHarmonicAnalysis.RodierWhittakerHeredity.jSp_N _ hh) (lev_iS (h := h)).1
  refine ⟨LocalHarmonicAnalysis.RodierWhittakerHeredity.jSp_N _ hh, e'.trans (congrArg _ (Subtype.ext (Matrix.ext fun x y => ?_)))⟩
  rw [← (lev_iS (m := 1)).2.2, ← e]; exact lev_iS.2.2 x y
theorem w_W : LongWeylElementProperties v 1 n (w1 v n)⁻¹ := by
  refine ⟨fun u hu => by simpa using w_N hu, fun u hu => mem_uSp.2 fun a b e => ?_, fun u hu hm => ?_⟩
  · rw [inv_inv]; exact mon_one weylElement_signedPermutation (mem_uSp.1 hu _ _ (by rwa [SymplecticLocalCoefficient.wtL_neg, SymplecticLocalCoefficient.wtL_neg, weight_reflection_eq_neg, weight_reflection_eq_neg, neg_neg, neg_neg]))
  · obtain ⟨h, -, rfl, -⟩ := exists_eq_embedding_of_mem_unipotent_levi (ψ := 1) hu hm
    rw [inv_inv, w_iS, mul_inv_cancel_right]; exact ⟨hu, rfl⟩
def cn (θ : Fv F v → ℂ) (κ : Fin n → Fv F v → ℂ) : Fin (1 + n) → Fv F v → ℂ := Fin.addCases (fun _ => θ) κ
variable {θ : Fv F v → ℂ} {κ : Fin n → Fv F v → ℂ} {Φ : LocalSymplecticGroup v (1 + n) → ℂ} {J : Subgroup (LocalSymplecticGroup v (1 + n))}
theorem mu_lev (k : Lev a h l) : mu (cn θ κ) (dd l) = θ a.val.det * (‖a.val.det‖ : ℂ) ^ (1 + n) * mu κ (dd h) := by
  rw [mu, Fin.prod_univ_add, Fin.prod_univ_one, mu, ← lev_d k]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [show dd l (.inl (Fin.natAdd 1 i)) = dd h (.inl i) from k.2.2 (.inl i) (.inl i), cn, Fin.addCases_right,
    Fin.val_natAdd, Nat.add_sub_add_left]
def sl (Φ : LocalSymplecticGroup v (1 + n) → ℂ) (g : LocalSymplecticGroup v (1 + n)) (h : LocalSymplecticGroup v n) : ℂ := Φ (iS 1 h * g)
theorem sl_iS (h : LocalSymplecticGroup v n) (g) : sl Φ (iS 1 h * g) = rt h (sl Φ g) := funext fun x => by simp [sl, rt, iS_mul, mul_assoc]
section
variable (t : IsQuasiCharacter₃ θ) (q : ∀ i, IsQuasiCharacter₃ (κ i)) (hΦ : Φ ∈ BorelPrincipalSeries (mu (cn θ κ)))
include t q hΦ
theorem sl_N {u} (hu : u ∈ MaximalParabolicRadical₂ v 1 n) (g) : sl Φ (u * g) = sl Φ g := funext fun x => by
  have := InducedWhittakerFunctional.N_le (u_conj (leviSp_le _ (lev_iS (h := x)).1) hu)
  rw [sl, show iS 1 x * (u * g) = iS 1 x * u * (iS 1 x)⁻¹ * (iS 1 x * g) by group, hΦ.2 _ (N_B this), diagonalPart_eq_one_of_unipotent this,
    mu_one fun i => by induction i using Fin.addCases <;> simp [cn, t, q], one_mul]; rfl
theorem sl_lev (k : Lev a h l) (g) : sl Φ (l * g) = (θ a.val.det * (‖a.val.det‖ : ℂ) ^ (1 + n)) • rt h (sl Φ g) := funext fun x => by
  have e : iS 1 x * l = iG n a * iS 1 (x * h) := lev_uniq (by simpa using lev_mul lev_iS k) (isLevi_leviElement a (x * h))
  rw [sl, ← mul_assoc, e, mul_assoc, hΦ.2 _ ((lev_B lev_one_iG).2 (one_mem _)), mu_lev lev_one_iG, diagonalPart_eq_one_of_unipotent (one_mem _), mu_one q, mul_one]
  rfl
theorem slice_mem_borelPrincipalSeries (g) : sl Φ g ∈ BorelPrincipalSeries (mu κ) := ⟨smooth_of_eventually_rightTranslate_eq (by
    have : Tendsto (fun j : LocalSymplecticGroup v n => g⁻¹ * iS 1 j * g) (𝓝 1) (𝓝 1) :=
      ((continuous_const.mul iS_cont).mul continuous_const).tendsto' _ _ (by simp [iS_one])
    filter_upwards [this.eventually (hΦ.1.mem_nhds (rightTranslate_one₃ Φ))] with j hj
    funext x; simpa [rt, sl, iS_mul, mul_assoc] using congrFun hj (iS 1 x * g)), fun p hp x => by
  rw [sl, iS_mul, mul_assoc, hΦ.2 _ ((lev_B lev_iS).2 hp), mu_lev lev_iS]; simp [t.one, sl]⟩
end
def iH (v : Pl F) (n : ℕ) [NeZero n] : LocalSymplecticGroup v n →* LocalSymplecticGroup v (1 + n) := MonoidHom.mk' (iS 1) iS_mul
theorem IsBigCellTestVector.dec (hJ : J ≤ BorelUnipotentSp (1 + n) v) {μ} (T : IsBigCellTestVector ψ μ J Φ) {x} (hx : Φ x ≠ 0) : ∃ b ∈ BB v (1 + n), ∃ j ∈ J, ∃ h ∈ BorelUnipotentSp n v,
    pj (maximalParabolicCocharacter 1 n) j = iS 1 h ∧ x = b * iS 1 (wl v n * h) * w1 v n * ((pj (maximalParabolicCocharacter 1 n) j)⁻¹ * j) := by
  obtain ⟨b, hb, j, hj, rfl⟩ := T.2.2 x hx
  obtain ⟨h, a, e, -⟩ := exists_eq_embedding_of_mem_unipotent_levi (ψ := ψ) (InducedWhittakerFunctional.pj_lamQ_mem_NS (hJ hj)) (leviProjection_mem_leviSp (InducedWhittakerFunctional.V_le (hJ hj)))
  refine ⟨b, hb, j, hj, h, a, e, ?_⟩
  rw [longWeylElement_succ_eq_mul, mul_assoc b (iS 1 _), ← w_iS, e, iS_mul]; group
theorem B_P : BB v (1 + n) ≤ SymplecticParabolicOfBlocks v 1 n := fun g h => mem_parabolicSp.2 fun a b e => mem_B.1 h a b
  (indexPosition_lt_iff_borelWeight_lt.2 (not_le.1 fun c => (InducedWhittakerFunctional.wt_mono b a c).not_gt e))
theorem IsBigCellTestVector.sl (t : IsQuasiCharacter₃ θ) (q : ∀ i, IsQuasiCharacter₃ (κ i)) (hJ : J ≤ BorelUnipotentSp (1 + n) v) (T : IsBigCellTestVector ψ (mu (cn θ κ)) J Φ) :
    IsBigCellTestVector ψ (mu κ) (J.comap (iH v n) ⊓ BorelUnipotentSp n v) (sl Φ (w1 v n)) ∧ sl Φ (w1 v n) (wl v n) = Φ (wl v (1 + n)) := by
  refine ⟨⟨slice_mem_borelPrincipalSeries t q T.1 _, fun j hj g => ?_, fun g hg => ?_⟩, by rw [longWeylElement_succ_eq_mul, w_iS]; rfl⟩
  · rw [SymplecticLocalCoefficients₂.sl, iS_mul, mul_assoc, ← w_iS, ← mul_assoc, ← (iS_N hj.2).2]; exact T.2.1 _ hj.1 _
  · obtain ⟨b, hb, j, hj, h, a, e, k⟩ := T.dec hJ hg
    have n1 := w_inj (p := (iS 1 g)⁻¹ * (b * iS 1 (wl v n * h))) (mul_mem (inv_mem (leviSp_le _ lev_iS.1))
      (mul_mem (B_P hb) (leviSp_le _ lev_iS.1))) (one_mem _) (pj_inv_mul_mem_uSp (InducedWhittakerFunctional.V_le (hJ hj))) (by
        rw [mul_one, mul_assoc, mul_assoc, ← mul_assoc (b * _), ← k, inv_mul_cancel_left])
    rw [← n1, mul_one, mul_left_inj] at k
    refine ⟨g * (wl v n * h)⁻¹, (lev_B lev_iS).1 ?_, h, ⟨?_, a⟩, by group⟩
    · rw [show iS 1 (g * (wl v n * h)⁻¹) = b from (map_mul_inv (iH v n) _ _).trans (mul_inv_eq_of_eq_mul k)]; exact hb
    · show iS 1 h ∈ J
      rw [← e, inv_mul_eq_one.1 n1.symm]; exact hj
end LocalCoefficients.SymplecticLocalCoefficients₂
end
end
section
open NumberField Matrix MeasureTheory MeasureTheory.Measure Filter Topology
open scoped ENNReal NNReal Classical Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficients₂
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp AdelicSymplecticBasics SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 SymplecticTransfer.GeometricLemmaDoubleCoset WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.FourierJacobiUniqueness LocalHarmonicAnalysis.CasselmanShalikaSymplectic LocalCoefficients.SymplecticLocalCoefficient
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
variable {ψ : AddChar (Fv F v) Circle} {n : ℕ} [NeZero n] {a : GLv (Fin 1) v} {h h' : LocalSymplecticGroup v n} {l : LocalSymplecticGroup v (1 + n)}
  {θ χ : Fv F v → ℂ} {κ : Fin n → Fv F v → ℂ} {Φ f : LocalSymplecticGroup v (1 + n) → ℂ} {J : Subgroup (LocalSymplecticGroup v (1 + n))}
  {A 𝒲 : Submodule ℂ (LocalSymplecticGroup v n → ℂ)} {T : (LocalSymplecticGroup v n → ℂ) →ₗ[ℂ] (LocalSymplecticGroup v n → ℂ)} {ρ : Rp (GLv (Fin 1) v)}
theorem PB_fixed_vectors_finiteDimensional {μ} (m : ℕ) : ∃ Z : Submodule ℂ (LocalSymplecticGroup v n → ℂ), FiniteDimensional ℂ Z ∧
    ∀ f ∈ BorelPrincipalSeries μ, (∀ j ∈ Kvc n v m, rt j f = f) → f ∈ Z := by
  obtain ⟨S, -, hS⟩ := cover_cosets (Kvc_open (n := n) (v := v) m) isCompact_integralSp
  let Z : Submodule ℂ (LocalSymplecticGroup v n → ℂ) := BorelPrincipalSeries μ ⊓ ⨅ j ∈ Kvc n v m, LinearMap.eqLocus (rtL j) LinearMap.id
  have mz : ∀ f, f ∈ Z ↔ f ∈ BorelPrincipalSeries μ ∧ ∀ j ∈ Kvc n v m, rt j f = f := fun f => by simp [Z]
  refine ⟨Z, FiniteDimensional.of_injective (LinearMap.funLeft ℂ ℂ (Subtype.val : S → _) ∘ₗ Z.subtype)
    ((injective_iff_map_eq_zero _).2 fun f e => Subtype.ext (funext fun g => ?_)), fun f a b => (mz f).2 ⟨a, b⟩⟩
  obtain ⟨p, a, k, b, rfl⟩ := SymplecticTransfer.G4.iwasawa_decomposition_parabolicSp₂ (lB n) g
  obtain ⟨s, c, d⟩ := hS k b
  have := congrFun (((mz _).1 f.2).2 _ d) s
  rw [rt, mul_inv_cancel_left, show f.1 s = 0 from congrFun e ⟨s, c⟩] at this
  rw [((mz _).1 f.2).1.2 p a, this, mul_zero]; rfl
theorem dt_iS_eq_one (h : LocalSymplecticGroup v n) : dt (iS 1 h) = 1 := by rw [dt_eq_norm_det_of_levi lev_iS]; simp
theorem inv1 (φ : LocalSymplecticGroup v (1 + n) → ℂ) (h : LocalSymplecticGroup v n) (g) :
    ∫ u, φ (iS 1 h * (w1 v n * u.1 * g)) ∂dN v 1 n = ∫ u, φ (w1 v n * u.1 * (iS 1 h * g)) ∂dN v 1 n := by
  have := integral_conj_dN (leviSp_le _ (lev_iS (m := 1) (h := h)).1) fun x => φ (iS 1 h * (w1 v n * x * g))
  rw [dt_iS_eq_one] at this
  simp only [one_pow, Complex.ofReal_one, one_mul] at this
  rw [← this]; congr 1; funext u; congr 1
  rw [← mul_assoc, ← mul_assoc, ← w_iS]; group
theorem integral_unipotent_eq_integral_average (hs : FSmooth f) (hi : ∀ g, Integrable (fun u : MaximalParabolicRadical₂ v 1 n => f (w1 v n * u.1 * g)) (dN v 1 n)) {g m}
    (hm : ∀ j ∈ Kvc n v m, rt (g⁻¹ * iS 1 j * g) f = f) (h) :
    Integrable (fun u : MaximalParabolicRadical₂ v 1 n => eK (Kvc n v m) (sl f (w1 v n * u.1 * g)) h) (dN v 1 n) ∧
    ∫ u, sl f (w1 v n * u.1 * g) h ∂dN v 1 n = ∫ u, eK (Kvc n v m) (sl f (w1 v n * u.1 * g)) h ∂dN v 1 n := by
  have : CompactSpace (Kvc n v m) := isCompact_iff_compactSpace.1 (Kvc_compact m)
  have he : ∀ (θ : ℂ → ℂ), ∀ j ∈ Kvc n v m, ∫ u, θ (sl f (w1 v n * u.1 * g) (h * j)) ∂dN v 1 n =
      ∫ u, θ (sl f (w1 v n * u.1 * g) h) ∂dN v 1 n := fun θ j hj => by
    simp only [sl]
    rw [iS_mul]
    simp only [mul_assoc (iS 1 h)]
    rw [inv1 fun x => θ (f (iS 1 h * x))]
    congr 1; funext u; rw [← congrFun (hm j hj) (iS 1 h * (_ * _ * g))]; simp [rt, mul_assoc]
  have ct : Continuous fun p : Kvc n v m × MaximalParabolicRadical₂ v 1 n => sl f (w1 v n * p.2.1 * g) (h * p.1) := by
    have c1 : Continuous fun p : Kvc n v m × MaximalParabolicRadical₂ v 1 n => iS 1 (h * p.1.1) :=
      iS_cont.comp (continuous_const.mul (continuous_subtype_val.comp continuous_fst))
    have c2 : Continuous fun p : Kvc n v m × MaximalParabolicRadical₂ v 1 n => w1 v n * p.2.1 * g :=
      (continuous_const.mul (continuous_subtype_val.comp continuous_snd)).mul continuous_const
    exact hs.isLocallyConstant.continuous.comp (c1.mul c2)
  have i : Integrable (fun p : Kvc n v m × MaximalParabolicRadical₂ v 1 n => sl f (w1 v n * p.2.1 * g) (h * p.1)) ((normalizedHaar (Kvc n v m) Set.univ).prod (dN v 1 n)) :=
    (integrable_prod_iff ct.aestronglyMeasurable).2 ⟨.of_forall fun j => by
      refine (integrable_conj_parabolic (inv_mem (leviSp_le _ (lev_iS (m := 1) (h := h * j.1)).1))
        (φ := fun x => f (w1 v n * x * (iS 1 (h * j.1) * g))) (hi _)).congr (.of_forall fun u => congrArg f ?_)
      show _ = iS 1 (h * j.1) * (_ * _ * _)
      rw [← mul_assoc (iS 1 _), ← mul_assoc (iS 1 _), ← w_iS]; group, by
      refine (integrable_const (∫ u, ‖sl f (w1 v n * u.1 * g) h‖ ∂dN v 1 n)).congr (.of_forall fun j => ?_)
      have := he (fun c => (‖c‖ : ℝ)) j j.2
      rw [integral_complex_ofReal, integral_complex_ofReal] at this
      exact (Complex.ofReal_injective this).symm⟩
  refine ⟨i.integral_prod_right, ?_⟩
  rw [show ∫ u, eK (Kvc n v m) (sl f (w1 v n * u.1 * g)) h ∂dN v 1 n = _ from (integral_integral_swap
    (f := fun (j : Kvc n v m) (u : MaximalParabolicRadical₂ v 1 n) => sl f (w1 v n * u.1 * g) (h * j)) i).symm]
  simp [fun j : Kvc n v m => he (fun c => c) j j.2]
variable (ψ κ A T 𝒲) in
structure IsPrincipalSeriesWhittakerMap : Prop where
  q : ∀ i, IsQuasiCharacter₃ (κ i)
  le : A ≤ BorelPrincipalSeries (mu κ)
  ri : IsRightInvariantSpace A
  mp : A.map T = 𝒲
  eq : ∀ g, ∀ f ∈ A, T (rt g f) = rt g (T f)
  wm : IsWhittakerModel₂ ψ 𝒲
def fS (T : (LocalSymplecticGroup v n → ℂ) →ₗ[ℂ] (LocalSymplecticGroup v n → ℂ)) (Φ : LocalSymplecticGroup v (1 + n) → ℂ) (g : LocalSymplecticGroup v (1 + n)) : ℂ := T (sl Φ g) 1
theorem smooth_inducedSection (hs : FSmooth Φ) : FSmooth (fS T Φ) := smooth_iff_exists_open_subgroup.2 ⟨stab Φ, hs, fun j hj => funext fun g => by
  rw [rt, fS, fS]; refine congrArg (T · 1) (funext fun x => ?_); simpa [sl, rt, mul_assoc] using congrFun hj (iS 1 x * g)⟩
section
variable (D : IsPrincipalSeriesWhittakerMap ψ κ A 𝒲 T)
include D
theorem IsPrincipalSeriesWhittakerMap.mem {x} (hx : x ∈ A) : T x ∈ 𝒲 := D.mp ▸ Submodule.mem_map_of_mem hx
theorem IsPrincipalSeriesWhittakerMap.eK {x} (hx : x ∈ A) (m) : T (eK (Kvc n v m) x) 1 = eK (Kvc n v m) (T x) 1 := by
  have : CompactSpace (Kvc n v m) := isCompact_iff_compactSpace.1 (Kvc_compact m)
  obtain ⟨s, r, c, -, e⟩ := quad (G := Kvc n v m) _ ((isLocallyConstant_rt_of_fSmooth (D.le hx).1).comp_continuous continuous_subtype_val)
    (normalizedHaar (Kvc n v m) Set.univ) _ isCompact_univ
  rw [show WhittakerFunctionals.eK (Kvc n v m) x = ∑ y ∈ s, c y • rt (r y).1 x from funext fun g => by simpa [rt, WhittakerFunctionals.eK] using e fun f => f g]
  have := e fun f => T f 1
  simp only [Function.comp, D.eq _ x hx] at this
  simpa [D.eq _ x hx, WhittakerFunctionals.eK, rt] using this.symm
variable (S : ∀ g, sl Φ g ∈ A)
include S
theorem sl_fS (g) : sl (fS T Φ) g = T (sl Φ g) := funext fun h => by rw [sl, fS, sl_iS, D.eq _ _ (S g), rt, one_mul]
theorem fS_U (hh : h ∈ BorelUnipotentSp n v) (g) : eN ψ h * fS T Φ (iS 1 h * g) = fS T Φ g := by
  have := D.wm.2 _ (D.mem (S g)) h hh 1
  rw [mul_one] at this
  rw [show fS T Φ (iS 1 h * g) = _ from congrFun (sl_fS D S g) h, this, eN, mul_inv_cancel_left₀ (Circle.coe_ne_zero _), fS]
theorem exch (hΦ : Φ ∈ BorelPrincipalSeries (mu (cn θ κ))) (hi : ∀ g, Integrable (fun u : MaximalParabolicRadical₂ v 1 n => Φ (w1 v n * u.1 * g)) (dN v 1 n))
    (hf : ∀ g, Integrable (fun u : MaximalParabolicRadical₂ v 1 n => fS T Φ (w1 v n * u.1 * g)) (dN v 1 n)) {Φ' : LocalSymplecticGroup v (1 + n) → ℂ} {c : ℂ} {θ'} (t : IsQuasiCharacter₃ θ')
    (hΦ' : Φ' ∈ BorelPrincipalSeries (mu (cn θ' κ))) (e : ∀ g, Φ' g = c * ∫ u, Φ (w1 v n * u.1 * g) ∂dN v 1 n) (g) :
    fS T Φ' g = c * ∫ u, fS T Φ (w1 v n * u.1 * g) ∂dN v 1 n := by
  have tt : Tendsto (fun j : LocalSymplecticGroup v n => g⁻¹ * iS 1 j * g) (𝓝 1) (𝓝 1) :=
    ((continuous_const.mul iS_cont).mul continuous_const).tendsto' _ _ (by simp [iS_one])
  obtain ⟨m, hm⟩ := exists_Kvc ((tt.eventually (hΦ.1.mem_nhds (rightTranslate_one₃ _))).and ((tt.eventually
    ((smooth_inducedSection (T := T) hΦ.1).mem_nhds (rightTranslate_one₃ _))).and (tt.eventually (hΦ'.1.mem_nhds (rightTranslate_one₃ _)))))
  have : CompactSpace (Kvc n v m) := isCompact_iff_compactSpace.1 (Kvc_compact m)
  obtain ⟨Z, zf, hZ⟩ := PB_fixed_vectors_finiteDimensional (v := v) (μ := mu κ) m
  obtain ⟨s, z, -, b⟩ := fd_pts Z
  have a1 := integral_unipotent_eq_integral_average hΦ.1 hi fun j hj => (hm j hj).1
  have a2 := integral_unipotent_eq_integral_average (smooth_inducedSection hΦ.1) hf (fun j hj => (hm j hj).2.1) 1
  have m1 : sl Φ' g ∈ Z := hZ _ (slice_mem_borelPrincipalSeries t D.q hΦ' g) fun j hj => funext fun x => by
    simpa [rt, sl, iS_mul, mul_assoc] using congrFun (hm j hj).2.2 (iS 1 x * g)
  have m2 : ∀ y, WhittakerFunctionals.eK (Kvc n v m) (sl Φ y) ∈ Z := fun y => hZ _ (D.le (compactAverage_mem_of_smooth D.ri (S y) (D.le (S y)).1)) fun j hj => translate_eK_of_mem _ hj
  have e1 : ∀ y, fS T Φ y = sl (fS T Φ) y 1 := fun y => by rw [sl, iS_one, one_mul]
  simp only [e1 (_ * _ * g)]
  rw [a2.2, fS, b _ m1, _root_.map_sum, Finset.sum_apply]
  simp only [sl_fS D S, ← D.eK (S _)]
  rw [integral_congr_ae (g := fun u : MaximalParabolicRadical₂ v 1 n => ∑ p ∈ s, WhittakerFunctionals.eK (Kvc n v m) (sl Φ (w1 v n * u.1 * g)) p * T (z p) 1)
    (.of_forall fun u => (congrArg (T · 1) (b _ (m2 _))).trans (by simp [_root_.map_sum, Finset.sum_apply])),
    integral_finsetSum _ fun p _ => (a1 p).1.mul_const _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_mul_const, ← (a1 p).2, map_smul, sl, e, ← inv1, Pi.smul_apply, smul_eq_mul, mul_assoc]; rfl
end
theorem sec_of (hρ : Ch ρ χ) {w : LocalSymplecticGroup v (1 + n)} {z : ℂ} (s : FSmooth f) (N : ∀ u ∈ MaximalParabolicRadical₂ v 1 n, ∀ g, f (u * g) = f g)
    (H : ∀ g, ∃ W ∈ 𝒲, ∀ (a : GLv (Fin 1) v) (h : LocalSymplecticGroup v n) l, AutomorphicRepresentationsGL.Sp.Lev a h l → f (w * l * w⁻¹ * g) = (‖a.val.det‖ : ℂ) ^ z * (χ a.val.det * W h)) :
    f ∈ Sec ψ ρ 𝒲 w z := ⟨s, N, fun g => let ⟨W, a, b⟩ := H g
  ⟨_, Submodule.subset_span ⟨fun g => 1 * χ g.val.det, hρ.wh.2 ⟨1, rfl⟩, W, a, rfl⟩, fun a h l L => by simpa using b a h l L⟩⟩
theorem w0_dec : ∃ (a0 : GLv (Fin 1) v) (h0 hu : LocalSymplecticGroup v n) (z : LocalSymplecticGroup v (1 + n)), AutomorphicRepresentationsGL.Sp.Lev a0 h0 z ∧ h0 ∈ BB v n ∧ hu ∈ BorelUnipotentSp n v ∧
    (∀ h, iS 1 h * z = z * iS 1 h) ∧ (w0 v 1 n)⁻¹ = iS 1 hu * z * w1 v n ∧
    ∀ (a : GLv (Fin 1) v) (h : LocalSymplecticGroup v n) l, AutomorphicRepresentationsGL.Sp.Lev a h l → AutomorphicRepresentationsGL.Sp.Lev a⁻¹ (hu⁻¹ * h * hu) (w0 v 1 n * l * (w0 v 1 n)⁻¹) := by
  obtain ⟨z, z1, z2, u, u1, u2, e⟩ := LocalCoefficients.w0u F v 1 n _ _ w_W (LocalCoefficients.longWeylElement_holds F v 1 n)
  obtain ⟨hu, a, k, -⟩ := exists_eq_embedding_of_mem_unipotent_levi (ψ := 1) (inv_mem u1) (inv_mem u2)
  have c : ∀ l ∈ MaximalParabolicLevi v 1 n, l * z⁻¹ = z⁻¹ * l := fun l hl => by rw [mul_inv_eq_iff_eq_mul, mul_assoc, ← z2 l hl]; simp
  have L := lev_of (inv_mem z1)
  refine ⟨_, _, hu, z⁻¹, L, (lev_B L).1 (borel (inv_mem z1) fun x hx hm => by rwa [mul_assoc, c x hm, inv_mul_cancel_left]), a,
    fun h => c _ lev_iS.1, by rw [e, ← k]; group, fun a h l L => ?_⟩
  have L1 := lev_mul (lev_mul (lev_inv (lev_iS (h := hu))) L) (lev_iS (h := hu))
  have L2 := lev_w (isLevi_leviElement a⁻¹ (hu⁻¹ * h * hu))
  rw [inv_inv] at L2
  have := lev_uniq (by simpa using L1) L2
  rw [show w0 v 1 n * l * (w0 v 1 n)⁻¹ = (w1 v n)⁻¹ * z * ((iS 1 hu)⁻¹ * l * iS 1 hu * z⁻¹) * w1 v n by rw [e, ← k]; group,
    c _ L1.1, this]
  simpa [mul_assoc] using isLevi_leviElement a⁻¹ (hu⁻¹ * h * hu)
end LocalCoefficients.SymplecticLocalCoefficients₂
end
end
section
open NumberField Matrix MeasureTheory MeasureTheory.Measure Filter Topology
open scoped ENNReal NNReal Classical Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalCoefficients.SymplecticLocalCoefficients₂
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Sp AdelicSymplecticBasics SymplecticTransfer SymplecticTransfer.G1 SymplecticTransfer.G2 SymplecticTransfer.G4 SymplecticTransfer.GeometricLemmaDoubleCoset WhittakerFunctionals LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.FourierJacobiUniqueness LocalHarmonicAnalysis.CasselmanShalikaSymplectic LocalCoefficients.SymplecticLocalCoefficient
open AutomorphicComparison (Rp GLv)
variable {F : Type} [Field F] [NumberField F] {v : Pl F}
variable {ψ : AddChar (Fv F v) Circle} {n : ℕ} [NeZero n] {a0 : GLv (Fin 1) v} {h0 hu φ1 : LocalSymplecticGroup v n} {z : LocalSymplecticGroup v (1 + n)}
  {θ χ : Fv F v → ℂ} {κ : Fin n → Fv F v → ℂ} {Φ f : LocalSymplecticGroup v (1 + n) → ℂ} {J : Subgroup (LocalSymplecticGroup v (1 + n))}
  {A 𝒲 : Submodule ℂ (LocalSymplecticGroup v n → ℂ)} {T : (LocalSymplecticGroup v n → ℂ) →ₗ[ℂ] (LocalSymplecticGroup v n → ℂ)} {ρ : Rp (GLv (Fin 1) v)} {φ : LocalSymplecticGroup v n → ℂ}
attribute [local irreducible] AutomorphicRepresentationsGL.Sp.w0
theorem IsBigCellTestVector.ne {μ} {J : Subgroup (LocalSymplecticGroup v n)} (h : IsBigCellTestVector ψ μ J φ) (h0 : φ ≠ 0) : φ (wl v n) ≠ 0 := fun e => h0 (funext fun g => by_contra fun c => by
  obtain ⟨p, hp, j, hj, rfl⟩ := h.2.2 g c
  have := h.2.1 j hj (p * wl v n)
  rw [h.1.2 p hp, e, mul_zero] at this
  exact mul_ne_zero (unipotentCharacter_ne_zero₂ j) c this)
theorem CO_H (hJ : GeometricLemmaDoubleCoset.IsCompactOpenIn (BorelUnipotentSp (1 + n) v) J) : GeometricLemmaDoubleCoset.IsCompactOpenIn (BorelUnipotentSp n v) (J.comap (iH v n) ⊓ BorelUnipotentSp n v) := by
  obtain ⟨a, b, U, hU, c⟩ := hJ
  refine ⟨inf_le_right, (isClosedEmbedding_symplectic_val.isCompact_preimage (b.image (f := fun g => g.val.submatrix (eS 1 n) (eS 1 n))
    (continuous_subtype_val.matrix_submatrix _ _))).of_isClosed_subset ((b.isClosed.preimage iS_cont).inter (unipotentRadicalSp_closed _))
    fun h hh => ⟨_, hh.1, Matrix.ext fun x y => lev_iS.2.2 x y⟩, _, (iS_cont.tendsto' 1 1 iS_one) hU,
    fun x hx hx' => ⟨c _ hx (LocalHarmonicAnalysis.RodierWhittakerHeredity.jSp_N _ hx'), hx'⟩⟩
def UnipotentProjectionSet (J : Subgroup (LocalSymplecticGroup v (1 + n))) : Set (MaximalParabolicRadical₂ v 1 n) := {u | u.1 ∈ (fun j : LocalSymplecticGroup v (1 + n) => (G4.pj (maximalParabolicCocharacter 1 n) j)⁻¹ * j) '' J}
theorem isCompact_SJ (hJ : GeometricLemmaDoubleCoset.IsCompactOpenIn (BorelUnipotentSp (1 + n) v) J) : IsCompact (UnipotentProjectionSet J) := (uSp_closed _).isClosedEmbedding_subtypeVal.isCompact_preimage
  (hJ.2.1.image_of_continuousOn ((continuousOn_leviProjection.mono fun j hj => InducedWhittakerFunctional.V_le (hJ.1 hj)).inv.mul continuousOn_id))
theorem measure_SJ_ne_zero (hJ : GeometricLemmaDoubleCoset.IsCompactOpenIn (BorelUnipotentSp (1 + n) v) J) : (dN v 1 n).real (UnipotentProjectionSet J) ≠ 0 := by
  obtain ⟨U, hU, c⟩ := hJ.2.2
  refine ENNReal.toReal_ne_zero.2 ⟨(measure_pos_of_mem_nhds _ (x := 1) (Filter.mem_of_superset
    (continuous_subtype_val.continuousAt.preimage_mem_nhds hU) fun y hy => show y ∈ UnipotentProjectionSet J from ⟨y.1, c _ hy (InducedWhittakerFunctional.N_le y.2), ?_⟩)).ne',
    (isCompact_SJ hJ).measure_lt_top.ne⟩
  simp [pj_eq_one_of_mem_uSp y.2]
variable (ψ κ a0 h0 hu) in
def c0 (θ : Fv F v → ℂ) : ℂ := (eN ψ hu)⁻¹ * (θ a0.val.det * (‖a0.val.det‖ : ℂ) ^ (1 + n) * mu κ (dd h0))
variable (a0 h0 hu z) in
def LongWeylDecomposition : Prop := AutomorphicRepresentationsGL.Sp.Lev a0 h0 z ∧ h0 ∈ BB v n ∧ hu ∈ BorelUnipotentSp n v ∧ (∀ h, iS 1 h * z = z * iS 1 h) ∧ (w0 v 1 n)⁻¹ = iS 1 hu * z * w1 v n ∧
    ∀ (a : GLv (Fin 1) v) (h : LocalSymplecticGroup v n) l, AutomorphicRepresentationsGL.Sp.Lev a h l → AutomorphicRepresentationsGL.Sp.Lev a⁻¹ (hu⁻¹ * h * hu) (w0 v 1 n * l * (w0 v 1 n)⁻¹)
section
variable (D : IsPrincipalSeriesWhittakerMap ψ κ A 𝒲 T) (t : IsQuasiCharacter₃ θ) (hJ : GeometricLemmaDoubleCoset.IsCompactOpenIn (BorelUnipotentSp (1 + n) v) J) (X : IsBigCellTestVector ψ (mu (cn θ κ)) J Φ)
include X in
theorem sl_j {j} (hj : j ∈ J) (g) : sl Φ (g * j) = (eN ψ j)⁻¹ • sl Φ g := funext fun h => by
  rw [Pi.smul_apply, sl, sl, ← X.2.1 j hj (_ * g), smul_eq_mul, inv_mul_cancel_left₀ (unipotentCharacter_ne_zero₂ j), mul_assoc]
include hJ X in
theorem sl_supp {g} (hg : sl Φ g ≠ 0) : ∃ p ∈ SymplecticParabolicOfBlocks v 1 n, ∃ j ∈ J, ∃ h ∈ BorelUnipotentSp n v, pj (maximalParabolicCocharacter 1 n) j = iS 1 h ∧
    g = p * w1 v n * ((pj (maximalParabolicCocharacter 1 n) j)⁻¹ * j) := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hg
  obtain ⟨b, hb, j, hj, h, a, e, k⟩ := X.dec hJ.1 hx
  exact ⟨(iS 1 x)⁻¹ * (b * iS 1 (wl v n * h)), mul_mem (inv_mem (leviSp_le _ lev_iS.1)) (mul_mem (B_P hb) (leviSp_le _ lev_iS.1)),
    j, hj, h, a, e, by rw [eq_inv_mul_of_mul_eq k]; simp only [mul_assoc]⟩
variable (hφ : φ ∈ A) (Y : IsBigCellTestVector ψ (mu κ) (J.comap (iH v n) ⊓ BorelUnipotentSp n v) φ) (φ0 : φ (wl v n) ≠ 0)
include D t hJ X hφ Y φ0
theorem sl_w : sl Φ (w1 v n) = (Φ (wl v (1 + n)) / φ (wl v n)) • φ := by
  obtain ⟨a, b⟩ := X.sl t D.q hJ.1
  rw [div_eq_inv_mul, mul_smul, ← b, Y.uniq inf_le_right a, inv_smul_smul₀ φ0]
theorem slA (g) : sl Φ g ∈ A := by
  by_cases e : sl Φ g = 0
  · exact e ▸ zero_mem _
  obtain ⟨p, hp, j, hj, h, -, k, rfl⟩ := sl_supp hJ X e
  have m : p * (iS 1 h)⁻¹ ∈ SymplecticParabolicOfBlocks v 1 n := mul_mem hp (inv_mem (leviSp_le _ lev_iS.1))
  rw [k, show p * w1 v n * ((iS 1 h)⁻¹ * j) = p * (iS 1 h)⁻¹ * (pj (maximalParabolicCocharacter 1 n) (p * (iS 1 h)⁻¹))⁻¹ *
      (pj (maximalParabolicCocharacter 1 n) (p * (iS 1 h)⁻¹) * w1 v n) * j by
    have : w1 v n * (iS 1 h)⁻¹ = (iS 1 h)⁻¹ * w1 v n := by rw [mul_inv_eq_iff_eq_mul, mul_assoc, w_iS, inv_mul_cancel_left]
    rw [mul_assoc p, ← mul_assoc (w1 v n), this]; group,
    sl_j X hj, sl_N t D.q X.1 (mul_leviProjection_inv_mem_radical m), sl_lev t D.q X.1 (lev_of (leviProjection_mem_leviSp m)), sl_w D t hJ X hφ Y φ0]
  exact A.smul_mem _ (A.smul_mem _ (D.ri _ _ (A.smul_mem _ hφ)))
theorem f_w : fS T Φ (w1 v n) = Φ (wl v (1 + n)) * (T φ 1 / φ (wl v n)) := by
  rw [fS, sl_w D t hJ X hφ Y φ0, map_smul, Pi.smul_apply, smul_eq_mul]; ring
omit hφ Y φ0
variable (S : ∀ g, sl Φ g ∈ A) (W : LongWeylDecomposition a0 h0 hu z)
include S
theorem integral_section_eq_mul_volume : ∫ u, fS T Φ (w1 v n * u.1) * eN ψ u.1 ∂dN v 1 n = fS T Φ (w1 v n) * (dN v 1 n).real (UnipotentProjectionSet J) := by
  rw [integral_congr_ae (g := (UnipotentProjectionSet J).indicator fun _ => fS T Φ (w1 v n)) (.of_forall fun u => ?_),
    integral_indicator_const _ (isCompact_SJ hJ).measurableSet, Complex.real_smul, mul_comm]
  by_cases e : u ∈ UnipotentProjectionSet J
  · obtain ⟨j, hj, k⟩ := id e
    obtain ⟨h, a, b, -⟩ := exists_eq_embedding_of_mem_unipotent_levi (ψ := ψ) (InducedWhittakerFunctional.pj_lamQ_mem_NS (hJ.1 hj)) (leviProjection_mem_leviSp (InducedWhittakerFunctional.V_le (hJ.1 hj)))
    have i : iS 1 h⁻¹ = (iS 1 h)⁻¹ := map_inv (iH v n) h
    simp only [Set.indicator_of_mem e, ← k, b, ← i]
    rw [unipotentCharacter_mul₃ (iS_N (ψ := ψ) (inv_mem a)).1 (hJ.1 hj), (iS_N (inv_mem a)).2, ← fS_U D S (inv_mem a) (w1 v n), ← mul_assoc (w1 v n), w_iS, fS,
      sl_j X hj, map_smul, fS, Pi.smul_apply, smul_eq_mul]
    field_simp [unipotentCharacter_ne_zero₂ (ψ := ψ) j]
  · simp only [Set.indicator_of_notMem e]
    refine mul_eq_zero_of_left (by_contra fun c => e ?_) _
    obtain ⟨p, hp, j, hj, -, -, -, k⟩ := sl_supp hJ X (g := w1 v n * u.1) fun z => c (by simp [fS, z])
    exact ⟨j, hj, (w_inj hp u.2 (pj_inv_mul_mem_uSp (InducedWhittakerFunctional.V_le (hJ.1 hj))) k).symm⟩
include W
omit hJ in
theorem f_w0 (x) : fS T Φ ((w0 v 1 n)⁻¹ * x) = c0 ψ a0 h0 hu κ θ * fS T Φ (w1 v n * x) := by
  have : sl Φ (z * (w1 v n * x)) = mu (cn θ κ) (dd z) • sl Φ (w1 v n * x) := funext fun h => by
    rw [sl, ← mul_assoc, W.2.2.2.1, mul_assoc, X.1.2 _ ((lev_B W.1).2 W.2.1)]; rfl
  rw [W.2.2.2.2.1, mul_assoc, mul_assoc, c0, mul_assoc, eq_inv_mul_iff_mul_eq₀ (unipotentCharacter_ne_zero₂ _), fS_U D S W.2.2.1, fS, this, mu_lev W.1,
    map_smul]; rfl
theorem f_WF {I Λ} (L : IsWF ψ I Λ) (hf : fS T Φ ∈ I) :
    Λ (fS T Φ) = c0 ψ a0 h0 hu κ θ * (fS T Φ (w1 v n) * (dN v 1 n).real (UnipotentProjectionSet J)) := by
  rw [(L _ hf).2 ⟨_, isCompact_SJ hJ, fun g hg => ?_⟩, ← integral_section_eq_mul_volume D t hJ X S, ← integral_const_mul]
  · simp only [f_w0 D t X S W, mul_assoc]; rfl
  obtain ⟨p, hp, j, hj, -, -, -, k⟩ := sl_supp hJ X (g := g) fun z => hg (by simp [fS, z])
  exact ⟨p * (iS 1 hu * z)⁻¹, mul_mem hp (inv_mem (leviSp_le _ (mul_mem lev_iS.1 W.1.1))), ⟨_, pj_inv_mul_mem_uSp (InducedWhittakerFunctional.V_le (hJ.1 hj))⟩,
    ⟨j, hj, rfl⟩, by rw [k, W.2.2.2.2.1]; group⟩
end
def tw (χ : Fv F v → ℂ) (s : ℂ) (x : Fv F v) : ℂ := χ x * (‖x‖ : ℂ) ^ s
theorem f_lev (D : IsPrincipalSeriesWhittakerMap ψ κ A 𝒲 T) (t : IsQuasiCharacter₃ θ) (X : Φ ∈ BorelPrincipalSeries (mu (cn θ κ))) (S : ∀ g, sl Φ g ∈ A) {a h l} (L : AutomorphicRepresentationsGL.Sp.Lev a h l) (g) :
    fS T Φ (l * g) = θ a.val.det * (‖a.val.det‖ : ℂ) ^ (1 + n) * T (sl Φ g) h := by
  rw [fS, sl_lev t D.q X L, map_smul, D.eq _ _ (S g)]; simp [rt]
theorem lc_eq (D : IsPrincipalSeriesWhittakerMap ψ κ A 𝒲 T) (W : LongWeylDecomposition a0 h0 hu z) (E : LcDat ψ ρ 𝒲) (q : IsQuasiCharacter₃ χ) (hρ : Ch ρ χ) {s : ℂ} (I : IntertwiningAndJacquetConvergeAt ψ ρ 𝒲 s) {c : ℝ≥0}
    (c1 : c ≠ 0) (hc : MM (j0 n) = c • (dN v 1 n).map fun u => w1 v n * u.1) {Γ : ℂ} (Γ0 : Γ ≠ 0)
    (H : SimpleReflectionIntegralStep ψ (MM (j0 n)) (mu (cn (tw χ s) κ)) (mu (cn (tw χ s)⁻¹ κ)) Γ) :
    lcoef ψ ρ 𝒲 s * (c0 ψ a0 h0 hu κ (tw χ s)⁻¹ * Γ) = c := by
  have t : IsQuasiCharacter₃ (tw χ s) := q.tw s
  obtain ⟨a, ha, a1⟩ : ∃ a ∈ A, T a 1 ≠ 0 := by
    obtain ⟨_, h, e⟩ := (Submodule.ne_bot_iff _).1 D.wm.1.2.1
    obtain ⟨a, ha, rfl⟩ : _ ∈ A.map T := D.mp ▸ h
    obtain ⟨g, hg⟩ := Function.ne_iff.1 e
    exact ⟨rt g a, D.ri _ _ ha, by simpa [D.eq _ _ ha, rt] using hg⟩
  obtain ⟨J0, j0', RH⟩ := (rodier_exists_testVector E.cont E.ne D.q).2 A (LinearMap.proj 1 ∘ₗ T) D.le D.ri (fun u hu x hx => by
    have := D.wm.2 _ (D.mem hx) u hu 1
    simp only [mul_one] at this
    simp [D.eq _ _ hx, rt, this, eN]) a ha a1
  obtain ⟨J, hJ, ⟨⟨Φ, X, Φ0⟩, hA⟩, sub⟩ := (((rodier_exists_testVector (κ := cn (tw χ s) κ) E.cont E.ne fun i => by
    induction i using Fin.addCases <;> simp [cn, t, D.q]).1.and (bigN _) H.testElement).and (bigN _)
    (ev_sub (bigN _) (j0'.2.1.image (iS_cont (m := 1))) (by rintro _ ⟨x, hx, rfl⟩; exact LocalHarmonicAnalysis.RodierWhittakerHeredity.jSp_N _ (j0'.1 hx)))).ex
  obtain ⟨φ, hφ, Y, l0⟩ := RH _ (CO_H hJ) fun x hx => ⟨sub ⟨x, hx, rfl⟩, j0'.1 hx⟩
  have φ0 := Y.ne (by rintro rfl; simp at l0)
  obtain ⟨X', e'⟩ := hA Φ X
  have S := slA D t hJ X hφ Y φ0
  have S' := slA D t.inv2 hJ X' hφ Y φ0
  have nz : ∀ a : GLv (Fin 1) v, (‖a.val.det‖ : ℂ) ≠ 0 := fun a => Complex.ofReal_ne_zero.2 (det_pos a).ne'
  have cz : ∀ θ, IsQuasiCharacter₃ θ → c0 ψ a0 h0 hu κ θ ≠ 0 := fun θ t => mul_ne_zero (inv_ne_zero (unipotentCharacter_ne_zero₂ _)) (mul_ne_zero (mul_ne_zero
    (t.ne a0.det_ne_zero) (pow_ne_zero _ (nz _))) (left_ne_zero_of_mul_eq_one (b := mu κ (dd h0⁻¹)) (by
      rw [← mu_mul D.q, ← diagonalPart_mul_of_mem_borel W.2.1 (inv_mem W.2.1), mul_inv_cancel, diagonalPart_eq_one_of_unipotent (one_mem _), mu_one D.q])))
  have f1 : fS T Φ ∈ InducedSectionsIdentity ψ ρ 𝒲 s := sec_of hρ (smooth_inducedSection X.1.1) (fun u hu g => by rw [fS, sl_N t D.q X.1 hu, fS]) fun g =>
    ⟨_, D.mem (S g), fun a h l L => by
      rw [one_mul, inv_one, mul_one, f_lev D t X.1 S L, tw, show s + ((n : ℂ) + ((1 : ℕ) + 1) / 2) = s + (1 + n : ℕ) by push_cast; ring,
        Complex.cpow_add _ _ (nz a), Complex.cpow_natCast]; ring⟩
  have f2 : fS T (Aν (MM (j0 n)) Φ) ∈ InducedSectionsLongWeyl ψ ρ 𝒲 s := sec_of hρ (smooth_inducedSection X'.1.1) (fun u hu g => by rw [fS, sl_N t.inv2 D.q X'.1 hu, fS])
    fun g => ⟨_, 𝒲.smul_mem (eN ψ hu) (D.wm.1.1 hu _ (D.mem (S' g))), fun a h l L => by
      have := D.wm.2 _ (D.mem (S' g)) _ W.2.2.1 (hu⁻¹ * h * hu)
      rw [← mul_assoc, mul_inv_cancel_left] at this
      rw [f_lev D t.inv2 X'.1 S' (W.2.2.2.2.2 a h l L), show s - ((n : ℂ) + ((1 : ℕ) + 1) / 2) = s - (1 + n : ℕ) by push_cast; ring,
        Complex.cpow_sub _ _ (nz a), Complex.cpow_natCast, Pi.smul_apply, rt, this, coe_units_inv, det_nonsing_inv,
        Ring.inverse_eq_inv', Pi.inv_apply, t.inv, inv_inv, tw, eN]
      simp; field_simp⟩
  have m : Measurable fun u : MaximalParabolicRadical₂ v 1 n => w1 v n * u.1 := (continuous_const.mul continuous_subtype_val).measurable
  have ct : ∀ g, Continuous fun x => Φ (x * g) := fun g => (continuous_of_mem_borelPrincipalSeries X.1).comp (continuous_mul_const g)
  have ex := exch D S X.1 (fun g => by
      have := (H.op Φ X.1).1 g
      rw [hc, ENNReal.smul_def, integrable_smul_measure (by simpa using c1) (by simp),
        integrable_map_measure (ct g).aestronglyMeasurable m.aemeasurable] at this
      exact this) (fun g => by
      have := ((I _ f1).1 g).const_mul (c0 ψ a0 h0 hu κ (tw χ s))⁻¹
      simpa only [mul_assoc, f_w0 D t X S W, inv_mul_cancel_left₀ (cz _ t)] using this) t.inv2 X'.1 (c := c) fun g => by
      rw [Aν, hc, integral_smul_nnreal_measure, integral_map m.aemeasurable (ct g).aestronglyMeasurable]; simp [NNReal.smul_def]
  have c2 : (c : ℂ) ≠ 0 := by simpa using c1
  have iw : intertwiningIntegral (fS T Φ) = (c0 ψ a0 h0 hu κ (tw χ s) / c) • fS T (Aν (MM (j0 n)) Φ) := funext fun g => by
    simp only [intertwiningIntegral, mul_assoc, f_w0 D t X S W, integral_const_mul, Pi.smul_apply, smul_eq_mul]
    rw [ex]; simp only [mul_assoc]; field_simp
  obtain ⟨Λ, L⟩ := (induced_whittaker_functional_unique F v 1 n ψ ρ 𝒲 E (s + (n + ((1 : ℕ) + 1) / 2))).1.1
  obtain ⟨Λ', L'⟩ := (induced_whittaker_functional_unique F v 1 n ψ ρ 𝒲 E (s - (n + ((1 : ℕ) + 1) / 2))).2.1
  have v1 := f_WF D t hJ X S W L f1
  have v2 := f_WF D t.inv2 hJ X' S' W L' f2
  rw [f_w D t hJ X hφ Y φ0] at v1
  rw [f_w D t.inv2 hJ X' hφ Y φ0, e'] at v2
  have V : ((dN v 1 n).real (UnipotentProjectionSet J) : ℂ) ≠ 0 := by simpa using measure_SJ_ne_zero hJ
  have l1 : T φ 1 ≠ 0 := l0
  have := cz _ t
  have := cz _ t.inv2
  have k := (((lcAt E I).2 ⟨Λ', L', _, f1, by rw [iw, map_smul, v2]; simp [*]⟩).1 _).2 rfl Λ Λ' L L' _ f1
  rw [iw, map_smul, v1, v2, smul_eq_mul] at k
  field_simp at k
  linear_combination -k
end LocalCoefficients.SymplecticLocalCoefficients₂
end
end
