import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.FormalGroup.Stalk
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ThetaFunctions
noncomputable section
open Matrix Filter Topology Set
open scoped ComplexOrder
namespace ArtinSoluble.Z.K.ResidueDiscFormalGroup
set_option linter.unusedSectionVars false
variable {J J' : Type} [Fintype J] [Fintype J'] [DecidableEq J] [DecidableEq J'] {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]}
  {L L' : Submodule ℤ (J → ℂ)} {L₁ : Submodule ℤ (J' → ℂ)} {H : Matrix J J ℂ} {θ F G : (J → ℂ) → ℂ} {x y : J → ℂ} {δ : ℂ}

def dd (G : (J → ℂ) → ℂ) : J → ℂ := fun b => fderiv ℂ G 0 (Pi.single b 1)
def jac (f : J → (J → ℂ) → ℂ) : ℂ := (of fun a => dd (f a)).det

theorem fderiv_eq (G : (J → ℂ) → ℂ) (v) : fderiv ℂ G 0 v = dd G ⬝ᵥ v := by
  conv_lhs => rw [pi_eq_sum_univ' v]
  simp [dd, dotProduct, mul_comm]
@[simp] theorem differential_const_eq_zero : dd (fun _ : J → ℂ => δ) = 0 := by ext; simp [dd]
@[simp] theorem differential_sub_const : dd (fun z => G z - δ) = dd G := by ext; simp [dd, fderiv_sub_const]
theorem differentialAtZero_add (h : At ι L 0 F) (k : At ι L 0 G) : dd (fun z => F z + G z) = dd F + dd G := by ext; simp [dd, fderiv_fun_add h.diff k.diff]
theorem differentialAtZero_sub (h : At ι L 0 F) (k : At ι L 0 G) : dd (fun z => F z - G z) = dd F - dd G := by ext; simp [dd, fderiv_fun_sub h.diff k.diff]
theorem differentialAtZero_mul (h : At ι L 0 F) (k : At ι L 0 G) : dd (fun z => F z * G z) = F 0 • dd G + G 0 • dd F := by ext; simp [dd, fderiv_fun_mul h.diff k.diff]
theorem differentialAtZero_const_mul (h : At ι L 0 G) : dd (fun z => δ * G z) = δ • dd G := by ext; simp [dd, fderiv_const_mul h.diff]
theorem differentialAtZero_sum {α : Type} {s : Finset α} {f : α → (J → ℂ) → ℂ} (h : ∀ i, At ι L 0 (f i)) : dd (fun z => ∑ i ∈ s, f i z) = ∑ i ∈ s, dd (f i) := by
  ext; simp [dd, fderiv_fun_sum fun i (_ : i ∈ s) => (h i).diff]
theorem differentialAtZero_comp_linearMap (h : At ι L 0 G) (A : (J' → ℂ) →ₗ[ℂ] J → ℂ) (b) : dd (fun z => G (A z)) b = dd G ⬝ᵥ A (Pi.single b 1) := by
  have : HasFDerivAt G (fderiv ℂ G 0) (A.toContinuousLinearMap 0) := by simpa using h.diff.hasFDerivAt
  exact (congrArg (· (Pi.single b 1)) (this.comp 0 A.toContinuousLinearMap.hasFDerivAt).fderiv).trans (fderiv_eq G _)
theorem jac_comp {t : J → (J → ℂ) → ℂ} (h : ∀ a, At ι L 0 (t a)) (A : Module.End ℂ (J → ℂ)) : jac (fun a z => t a (A z)) = A.det * jac t := by
  rw [mul_comm, ← LinearMap.det_toMatrix', jac, jac, ← det_mul]
  congr 1; ext a b; simp [differentialAtZero_comp_linearMap (h a), mul_apply, dotProduct]

theorem differential_eq_vecMul_of_sum {g t : J → (J → ℂ) → ℂ} (hg : ∀ a, At ι L 0 (g a)) (ht : ∀ a, At ι L 0 (t a)) (z : ∀ a, t a 0 = 0)
    (e : ∀ z, G z - G 0 = ∑ a, g a z * t a z) : dd G = (g · 0) ᵥ* of fun a => dd (t a) := by
  rw [← differential_sub_const (δ := G 0), funext e, differentialAtZero_sum fun a => (hg a).mul (ht a)]
  ext; simp [differentialAtZero_mul (hg _) (ht _), z, vecMul, dotProduct]

variable [Gd ι L]

variable (ι L) in
structure Par where
  t : J → (J → ℂ) → ℂ
  reg : ∀ a, At ι L 0 (t a)
  zero : ∀ a, t a 0 = 0
  ne : jac t ≠ 0
  zeros : ∀ z, (∀ a, t a z = 0) → z ∈ L
  span : ∀ {G}, At ι L 0 G → ∃ g : J → _, (∀ a, At ι L 0 (g a)) ∧ ∀ z, G z - G 0 = ∑ a, g a z * t a z
  disc : ∃ c : Chart ι L, 0 ∈ c.tube ∧ ∀ x ∈ c.tube, (∀ a, ‖ι (t a x)‖ < 1) → x ∈ conn ι L

theorem nonempty_par : Nonempty (Par ι L) := by
  classical
  obtain ⟨c, t, c0, ht, li, span⟩ := (facts ι L).params
  have sp := span c subset_rfl subset_rfl c0
  let s a z := if z ∈ c.gen then t a z else 1
  have reg a : At ι L 0 (s a) := at_ite (F := fun _ => 1) (ht a).1 c0 fun _ _ _ => rfl
  have g0 := c.tube_subset_gen c0
  have zeros z (h : ∀ a, s a z = 0) : z ∈ L := of_not_not fun n => by
    have hz : z ∈ c.gen := of_not_not fun k => n (by rw [show z = 0 from funext fun a => by simpa [s, k] using h a]; simp)
    obtain ⟨θ, m, n0, e⟩ := c.pol.separate (z := 0) (w := z) (by simpa)
    obtain ⟨a, i, a0, -⟩ := exists_scale (ι := ι) (c.pol.nsmul four_ne_zero) m zero_tors n0
    obtain ⟨g, -, k⟩ := sp _ ⟨4, _, i, fun _ _ => rfl⟩
    simp only [s, if_pos hz] at h
    exact g0 (by simpa [h, e, a0, n0] using (k z hz).symm)
  refine ⟨s, reg, by simp [s, g0, ht], fun e => ?_, zeros, fun {G} ⟨per, b, b0, d⟩ => ?_, c, c0, fun x hx h G hG => ?_⟩
  · have d a : dd (s a) = dd (t a) := by
      unfold dd; rw [EventuallyEq.fderiv_eq (f := t a) (mem_of_superset (c.isAff.isOpen.mem_nhds g0) fun z hz => if_pos hz)]
    obtain ⟨v, n, e⟩ := exists_vecMul_eq_zero_iff.2 e
    refine n (funext (Fintype.linearIndependent_iff.1 li v (ContinuousLinearMap.ext fun w => ?_)))
    have := congrArg (· ⬝ᵥ w) e
    simp only [← dotProduct_mulVec, d] at this
    simpa [fderiv_eq, dotProduct, mulVec] using this
  · have m0 : 0 ∈ (b.mul c).tube := by simp [b0, c0]
    obtain ⟨g, hg, e⟩ := span _ (by simp) (by simp) m0 G (d.left c).isFn
    have (v : J → ℂ) (h : ¬ ∀ a, v a = 0) : ∃ w : J → ℂ, ∑ a, w a * v a = 1 :=
      (not_forall.1 h).elim fun a h => ⟨Pi.single a (v a)⁻¹, by simp [Pi.single_apply, h]⟩
    choose! w hw using this
    refine ⟨_, fun a => at_ite (F := fun z => (G z - G 0) * w (s · z) a) (hg a) m0 fun z l hl => by simp only [per z l hl, (reg _).1 z l hl], fun z => ?_⟩
    split_ifs with hz
    · simp [e z hz, s, ((b.gen_mul c).le hz).2]
    by_cases h : ∀ a, s a z = 0
    · simp [per.eq (x := z) (y := 0) (by simpa using zeros z h)]
    · simp only [mul_assoc, ← Finset.mul_sum, hw _ h, mul_one]
  · obtain ⟨u, per, fn, one, m⟩ := hG.denom c0
    obtain ⟨g, hg, e⟩ := sp u fn
    refine (at_of_fn fn hx per).of_mul (unit_of_sub ?_ one) (at_of_fn m hx ((at_of_fn fn c0 per).mul hG).1) hG.1
    rw [e x (c.tube_subset_gen hx), add_sub_cancel_left]
    exact sum_lt fun a _ => (mul_le ((hg a).norm_le hx)).trans_lt (by simpa [s, c.tube_subset_gen hx] using h a)

variable (ι L) in
def par : Par ι L := nonempty_par.some

variable (ι L) in
def vol : ℝ := ‖ι (jac (par ι L).t)‖
theorem vol_pos : 0 < vol ι L := by simpa [vol] using (par ι L).ne

theorem Par.matrix (T : Par ι L) {f : J → (J → ℂ) → ℂ} (h : ∀ a, At ι L 0 (f a)) : ∃ g : (J → ℂ) → Matrix J J ℂ,
    (∀ a b, At ι L 0 (g · a b)) ∧ (∀ z, g z *ᵥ (T.t · z) = fun a => f a z - f a 0) ∧ jac f = (g 0).det * jac T.t := by
  choose g hg e using fun a => T.span (h a)
  refine ⟨fun z => of (g · · z), hg, fun z => funext fun a => (e a z).symm, ?_⟩
  rw [jac, jac, ← det_mul]
  exact congrArg det (funext fun a => differential_eq_vecMul_of_sum (hg a) T.reg T.zero (e a))

theorem jac_le {f : J → (J → ℂ) → ℂ} (h : ∀ a, At ι L 0 (f a)) : ‖ι (jac f)‖ ≤ vol ι L := by
  obtain ⟨g, hg, -, e⟩ := (par ι L).matrix h
  exact e ▸ mul_le (at_det hg).le

theorem exists_fitting (A : Module.End ℂ (J → ℂ)) (hA : ∀ l ∈ L, A l ∈ L) :
    ∃ h, At ι L 0 h ∧ h 0 = A.det ∧ ∀ y, A y ∈ L → y ∉ L → h y = 0 := by
  have T := par ι L
  obtain ⟨g, hg, e, j⟩ := T.matrix fun a => (T.reg a).pull A hA
  refine ⟨_, at_det hg, mul_right_cancel₀ T.ne (by rw [← j, jac_comp T.reg]), fun y hy n =>
    exists_mulVec_eq_zero_iff.1 ⟨_, fun z => n (T.zeros y (congrFun z)), (e y).trans (funext fun a => sub_eq_zero.2 ((T.reg a).1.eq (by simpa)))⟩⟩

end ArtinSoluble.Z.K.ResidueDiscFormalGroup
