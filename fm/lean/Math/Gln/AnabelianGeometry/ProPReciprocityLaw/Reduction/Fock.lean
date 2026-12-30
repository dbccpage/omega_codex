import Gln.AnabelianGeometry.ProPReciprocityLaw.Reduction.Rosati
import Gln.AnabelianGeometry.ProPReciprocityLaw.Reduction.Theta
import Gln.AnabelianGeometry.TeichmullerForms.Theta.Holomorphic.Fourier

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Reduction.Fock
open Matrix Family Rosati
open Forms.Siegel (e e_add)

section weyl
variable {d d' : ℕ} (B B' : Matrix (Fin d) (Fin d) ℚ) (a b : Fin d → ℝ) (f f' : (Fin d → ℝ) → ℂ)

def toReal : (Fin d → ℚ) →+ Fin d → ℝ := .mk' (fun x i => x i) fun x y => by ext; simp

theorem toReal_apply (x : Fin d → ℚ) (i : Fin d) : toReal x i = x i := rfl

theorem toReal_mulVec (α : Matrix (Fin d') (Fin d) ℚ) (x : Fin d → ℚ) :
    toReal (α *ᵥ x) = α.map (Rat.castHom ℝ) *ᵥ toReal x :=
  funext ((Rat.castHom ℝ).map_mulVec α x)

def phase : ℂ := e ((a ⬝ᵥ B.map (Rat.castHom ℝ) *ᵥ b : ℝ) / 2)

theorem phase_toReal (a b : Fin d → ℚ) : phase B (toReal a) (toReal b) = e (a ⬝ᵥ B *ᵥ b / 2 : ℚ) := by
  rw [phase, ← toReal_mulVec]
  simp [dotProduct, toReal_apply]

def weyl : Module.End ℂ ((Fin d → ℝ) → ℂ) where
  toFun f x := phase B a x * f (x + a)
  map_add' _ _ := funext fun _ => mul_add ..
  map_smul' _ _ := funext fun _ => mul_left_comm ..

theorem weyl_apply (x : Fin d → ℝ) : weyl B a f x = phase B a x * f (x + a) := rfl

@[simp] theorem weyl_zero : weyl B 0 f = f := by ext; simp [weyl_apply, phase]

@[simp] theorem weyl_apply_zero : weyl B a f 0 = f a := by simp [weyl_apply, phase]

theorem weyl_weyl : weyl B a (weyl B b f) = phase B b a • weyl B (a + b) f := by
  ext x
  simp only [weyl_apply, phase, Pi.smul_apply, smul_eq_mul, mulVec_add, dotProduct_add, add_dotProduct,
    Complex.ofReal_add, add_div, e_add, add_assoc]
  ring

theorem weyl_one : weyl 0 a 1 = 1 := by ext; simp [weyl_apply, phase]

theorem weyl_mul : weyl (B + B') a (f * f') = weyl B a f * weyl B' a f' := by
  ext x
  simp only [weyl_apply, phase, Pi.mul_apply, Matrix.map_add _ (map_add (Rat.castHom ℝ)), add_mulVec,
    dotProduct_add, Complex.ofReal_add, add_div, e_add]
  ring

theorem weyl_prod {κ : Type} (s : Finset κ) (f : κ → (Fin d → ℝ) → ℂ) :
    weyl (s.card • B) a (∏ i ∈ s, f i) = ∏ i ∈ s, weyl B a (f i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using weyl_one a
  | cons i s _ ih => rw [Finset.card_cons, succ_nsmul', Finset.prod_cons, weyl_mul, ih, Finset.prod_cons]

theorem weyl_pow (k : ℕ) : weyl (k • B) a (f ^ k) = weyl B a f ^ k := by
  simpa using weyl_prod B a (.range k) fun _ => f

def pullback (α : Matrix (Fin d) (Fin d') ℚ) (f : (Fin d → ℝ) → ℂ) (x : Fin d' → ℝ) : ℂ :=
  f (α.map (Rat.castHom ℝ) *ᵥ x)

theorem pullback_toReal (α : Matrix (Fin d) (Fin d') ℚ) (x : Fin d' → ℚ) :
    pullback α f (toReal x) = f (toReal (α *ᵥ x)) := by rw [toReal_mulVec, pullback]

theorem weyl_pullback (α : Matrix (Fin d) (Fin d') ℚ) (a : Fin d' → ℝ) :
    weyl (αᵀ * B * α) a (pullback α f) = pullback α (weyl B (α.map (Rat.castHom ℝ) *ᵥ a) f) := by
  ext x
  simp only [weyl_apply, phase, pullback, Matrix.map_mul, transpose_map, ← mulVec_mulVec, mulVec_add,
    dotProduct_mulVec a, vecMul_transpose]

def IsInvariant (N : ℕ) (f : (Fin d → ℝ) → ℂ) : Prop :=
  ∀ n : Fin d → ℤ, weyl B (toReal (N • Int.cast ∘ n)) f = f

variable {B f}

theorem IsInvariant.of_dvd {N M : ℕ} (h : IsInvariant B N f) (hM : N ∣ M) : IsInvariant B M f := fun n => by
  obtain ⟨k, rfl⟩ := hM
  refine .trans (congrArg (fun a => weyl B (toReal a) f) ?_) (h (k • n))
  ext
  simp [mul_assoc]

theorem IsInvariant.pullback {N M : ℕ} (h : IsInvariant B N f) {α : Matrix (Fin d) (Fin d') ℚ}
    (hα : ∀ n : Fin d' → ℤ, ∃ m : Fin d → ℤ, M • α *ᵥ (Int.cast ∘ n) = Int.cast ∘ m) :
    IsInvariant (αᵀ * B * α) (N * M) (pullback α f) := fun n => by
  obtain ⟨m, hm⟩ := hα n
  rw [weyl_pullback, ← toReal_mulVec, mulVec_smul, mul_smul, hm, h]

end weyl

variable {g g' : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ}
  {B B' : Matrix (Fin (g + g)) (Fin (g + g)) ℚ} {f f' : (Fin (g + g) → ℝ) → ℂ}

variable (Ω) in
def IsComplexLine (L : ℂ → Fin (g + g) → ℝ) : Prop :=
  Continuous L ∧ ∃ v : Fin g → ℂ, ∀ t, periods Ω *ᵥ (fun i => (L t i : ℂ)) = t • v

variable (Ω B) in
def sections : Submodule ℂ ((Fin (g + g) → ℝ) → ℂ) where
  carrier := {f | Continuous f ∧ ∀ L, IsComplexLine Ω L → ∀ a, DifferentiableAt ℂ (fun t => weyl B a f (L t)) 0}
  zero_mem' := ⟨continuous_zero, by simp⟩
  add_mem' h h' := ⟨h.1.add h'.1, fun L hL a => by rw [map_add]; exact (h.2 L hL a).add (h'.2 L hL a)⟩
  smul_mem' c _ h := ⟨h.1.const_smul c, fun L hL a => by rw [map_smul]; exact (h.2 L hL a).const_mul c⟩

instance instGradedMonoidMatrixFinHAddNatRatForallForallRealComplexSubmoduleSections : SetLike.GradedMonoid (sections Ω) where
  one_mem := ⟨continuous_one, by simp [weyl_one]⟩
  mul_mem _ _ _ _ h h' := ⟨h.1.mul h'.1, fun L hL a => by rw [weyl_mul]; exact (h.2 L hL a).mul (h'.2 L hL a)⟩

theorem weyl_mem_sections (h : f ∈ sections Ω B) (b : Fin (g + g) → ℝ) : weyl B b f ∈ sections Ω B := by
  refine ⟨Continuous.mul (by unfold phase; fun_prop) (h.1.comp (by fun_prop)), fun L hL a => ?_⟩
  rw [weyl_weyl]
  exact (h.2 L hL _).const_mul _

theorem pullback_mem_sections (h : f ∈ sections Ω B) {α} (hα : IsRationalHom Ω' Ω α) :
    pullback α f ∈ sections Ω' (αᵀ * B * α) := by
  obtain ⟨A, hA⟩ := hα
  refine ⟨h.1.comp (by fun_prop), fun L ⟨hL, v, hv⟩ a => ?_⟩
  rw [weyl_pullback]
  refine h.2 (α.map (Rat.castHom ℝ) *ᵥ L ·) ⟨by fun_prop, A *ᵥ v, fun t => ?_⟩ _
  rw [← mulVec_smul, ← hv, mulVec_mulVec, ← hA, ← mulVec_mulVec]
  congr 1
  ext
  simp [mulVec, dotProduct]

theorem theta_mem_sections (hΩ : IsPeriodMatrix Ω) : theta Ω ∈ sections Ω (riemannForm ℚ g) := by
  refine ⟨continuous_theta hΩ, fun L ⟨hL, v, hv⟩ x => ?_⟩
  let a (x : Fin (g + g) → ℝ) (i : Fin g) : ℂ := x (Fin.castAdd g i)
  let z (x : Fin (g + g) → ℝ) := periods Ω *ᵥ fun i => (x i : ℂ)
  have key (y) : weyl (riemannForm ℚ g) x (theta Ω) y =
      e ((a x ⬝ᵥ z x + (a y + a x + a x) ⬝ᵥ z y) / 2) * riemannTheta Ω (z y + z x) := by
    have h₁ : a x ⬝ᵥ Ω *ᵥ a y = a y ⬝ᵥ Ω *ᵥ a x := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hΩ.1, dotProduct_comm]
    have h₂ : (x ⬝ᵥ riemannForm ℝ g *ᵥ y : ℝ) = a x ⬝ᵥ z y - a y ⬝ᵥ z x := by
      simp only [z, periods_mulVec, dotProduct_add]
      rw [h₁, add_sub_add_left_eq_sub, dotProduct_riemannForm_mulVec]
      simp [a, dotProduct, mul_comm]
    have h₃ : a (y + x) = a y + a x := by ext; simp [a]
    have h₄ : z (y + x) = z y + z x := by simp only [z, ← mulVec_add]; simp [Pi.add_def]
    rw [weyl_apply, show theta Ω (y + x) = Complex.exp (_ * a (y + x) ⬝ᵥ z (y + x)) * riemannTheta Ω (z (y + x))
      from theta_eq_exp_mul_riemannTheta hΩ.1 _, phase, map_riemannForm, h₂, h₃, h₄, ← mul_assoc, e, e,
      ← Complex.exp_add]
    simp only [add_dotProduct, dotProduct_add]
    ring_nf
  have hc : Continuous fun t => (a (L t) + a x + a x) ⬝ᵥ v := by fun_prop
  have hd : DifferentiableAt ℂ (fun t => t * (a (L t) + a x + a x) ⬝ᵥ v) 0 :=
    (hasDerivAt_iff_tendsto_slope.2 <| hc.continuousWithinAt.tendsto.congr' <|
      eventually_nhdsWithin_of_forall fun t (ht : t ≠ 0) => by simp [slope, ht]).differentiableAt
  simp only [key, show ∀ t, z (L t) = t • v from hv, dotProduct_smul]
  exact (((hd.const_add _).div_const 2).const_mul _).cexp.mul
    ((differentiable_riemannTheta hΩ _).comp 0 (by fun_prop))

def rotate {R : Type} [Neg R] (y : Fin g ⊕ Fin g → R) : Fin (g + g) → R :=
  Fin.append (fun i => -y (.inr i)) fun i => y (.inl i)

@[simp] theorem rotate_castAdd {R : Type} [Neg R] (y : Fin g ⊕ Fin g → R) (i : Fin g) :
    rotate y (Fin.castAdd g i) = -y (.inr i) := Fin.append_left ..

@[simp] theorem rotate_addNat {R : Type} [Neg R] (y : Fin g ⊕ Fin g → R) (i : Fin g) :
    rotate y (i.addNat g) = y (.inl i) := by rw [← Fin.natAdd_eq_addNat, rotate, Fin.append_right]

open Forms.Theta.Holomorphic in
theorem mem_span_weyl_theta (hΩ : IsPeriodMatrix Ω) {N : ℕ} [NeZero N] (h : f ∈ sections Ω (riemannForm ℚ g))
    (hN : IsInvariant (riemannForm ℚ g) N f) :
    f ∈ Submodule.span ℂ (Set.range fun a => weyl (riemannForm ℚ g) (toReal a) (theta Ω)) := by
  let R := LinearMap.funLeft ℂ ℂ (rotate (g := g) (R := ℝ))
  have hR : Function.Injective R := LinearMap.funLeft_injective_of_surjective _ _ _ fun x =>
    ⟨Sum.elim (fun i => x (Fin.natAdd g i)) fun i => -x (Fin.castAdd g i), funext <| Fin.addCases (by simp) (by simp)⟩
  have hc : Continuous (rotate (g := g) (R := ℝ)) :=
    continuous_pi <| Fin.addCases (by simp; fun_prop) (by simp; fun_prop)
  have hw (a f) : weylReal a (R f) = R (weyl (riemannForm ℚ g) (rotate a) f) := by
    refine funext fun x => congrArg₂ (e · * f ·) ?_ (funext <| Fin.addCases (by simp [add_comm]) (by simp))
    rw [map_riemannForm, dotProduct_riemannForm_mulVec]
    simp [Forms.Siegel.pairing, mul_comm, neg_add_eq_sub]
  have hθ : Forms.Siegel.realTheta Ω = R (theta Ω) := funext fun x =>
    .trans (congrArg _ (by ext (i | i) <;> simp)) (theta_eq_realTheta Ω _).symm
  obtain rfl | h₀ := eq_or_ne f 0
  · exact zero_mem _
  rw [← Submodule.apply_mem_span_image_iff_mem_span hR]
  refine Submodule.span_mono ?_ (Fourier.mem_thetaSpan (N := N) (f := R f)
    (Forms.Siegel.Theta.isPositive_of_posDef hΩ.2) (h.1.comp hc) (fun n => ?_) ((map_ne_zero_iff R hR).2 h₀)
    fun u a => ?_).2
  · rintro _ ⟨a, rfl⟩
    refine ⟨_, ⟨rotate a, rfl⟩, ?_⟩
    simp only [hθ, hw]
    congr 3
    exact funext <| Fin.addCases (by simp [toReal_apply]) (by simp [toReal_apply])
  · refine (hw _ _).trans (congrArg R (.trans ?_ (hN (rotate n))))
    congr 2
    exact funext <| Fin.addCases (by simp [toReal_apply]) (by simp [toReal_apply])
  · rw [hw]
    refine h.2 (fun t => rotate (line (Fourier.graph Ω u) t))
      ⟨by fun_prop, fun i => -Complex.I * (Ω.map Complex.im *ᵥ u) i, fun t => funext fun i => ?_⟩ _
    simp only [periods_mulVec, Fourier.line_graph]
    apply Complex.ext <;> simp [mulVec, dotProduct, Finset.mul_sum, mul_left_comm _ t.re]

end MainClauses.AnabelianReciprocity.ProP.Reduction.Fock
