import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Endomorphisms.Squares

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Comparison.Endomorphisms
open Matrix Complex MumfordTateTateForms MumfordTateTateForms.LG LevelRing.Q Pointwise

variable {g : ℕ} {O : Subring ℂ} {P η M M' : HalfPeriodMatrix g} {f f' : Fn g} {φ B : Mx g ℤ} {a : Mat ℂ g}

variable (P M) in
def thetaSpace : Submodule ℂ (Fn g) where
  carrier := {f | IsEntireWithFactor P M f}
  zero_mem' := ⟨differentiable_const _, by simp⟩
  add_mem' h h' := ⟨h.1.add h'.1, fun m v => by simp only [Pi.add_apply, h.2, h'.2, mul_add]⟩
  smul_mem' c _ h := ⟨h.1.const_smul c, fun m v => by simp only [Pi.smul_apply, h.2, mul_smul_comm]⟩

variable (O) in
def pullback (α : (Fin g → ℂ) → Fin g → ℂ) : Fn g →ₐ[O] Fn g :=
  AlgHom.pi fun v => Pi.evalAlgHom O (fun _ => ℂ) (α v)

@[simp] theorem pullback_apply (α) (f : Fn g) (v) : pullback O α f v = f (α v) := rfl

variable (O P M f) in
def IsIntegralTheta : Prop := ∃ s : Set (Fn g), s.Finite ∧ f ∈ Submodule.span O s ∧
  ∀ h ∈ s, IsEntireWithFactor P M h ∧ h ^ 4 ∈ Submodule.span O (pullback O (fun v => v + v) '' s)

namespace IsIntegralTheta

theorem ty (h : IsIntegralTheta O P M f) : IsEntireWithFactor P M f :=
  have ⟨_, _, hf, hs⟩ := h
  (Submodule.span_le (p := (thetaSpace P M).restrictScalars O)).2 (fun h hh => (hs h hh).1) hf

theorem of_pow (h : IsEntireWithFactor P M f) (h₂ : ∀ v, f (v + v) = f v ^ 4) : IsIntegralTheta O P M f :=
  ⟨{f}, Set.finite_singleton f, Submodule.subset_span rfl, by
    rintro f rfl
    exact ⟨h, Submodule.subset_span ⟨f, rfl, funext h₂⟩⟩⟩

theorem mul (h : IsIntegralTheta O P M f) (h' : IsIntegralTheta O P M' f') :
    IsIntegralTheta O P (M + M') (f * f') := by
  obtain ⟨s, hs, hf, H⟩ := h
  obtain ⟨s', hs', hf', H'⟩ := h'
  refine ⟨s * s', hs.mul hs', Submodule.span_mul_span O s s' ▸ Submodule.mul_mem_mul hf hf', ?_⟩
  rintro _ ⟨u, hu, u', hu', rfl⟩
  refine ⟨(H u hu).1.mul (H' u' hu').1, ?_⟩
  rw [Set.image_mul, ← Submodule.span_mul_span, mul_pow]
  exact Submodule.mul_mem_mul (H u hu).2 (H' u' hu').2

theorem comp (h : IsIntegralTheta O P M f) (hφ : P * cm φ = a * P) :
    IsIntegralTheta O P (aᵀ * M * cm φ) fun v => f (a *ᵥ v) := by
  obtain ⟨s, hs, hf, H⟩ := h
  let T := (pullback O (a *ᵥ ·)).toLinearMap
  refine ⟨T '' s, hs.image _, Submodule.apply_mem_span_image_of_mem_span T hf, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  refine ⟨(H u hu).1.pull hφ, Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span T (H u hu).2)⟩
  rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
  exact ⟨_, ⟨w, hw, rfl⟩, funext fun v => congrArg w (mulVec_add ..)⟩

theorem gaussian {S : Mat ℂ g} (hS : Sᵀ = S) :
    IsIntegralTheta O P (S * P) fun v => exp (S *ᵥ v ⬝ᵥ v / 2) := by
  refine of_pow ⟨by simp only [mulVec, dotProduct]; fun_prop, fun m v => ?_⟩ fun v => ?_
  · rw [show zc (4 • m) = zc (2 • m) + zc (2 • m) by ext; simp [zc]; ring, ← mulVec_mulVec, mulVec_add P,
      ← exp_add]
    generalize P *ᵥ zc (2 • m) = w
    have : S *ᵥ v ⬝ᵥ w = S *ᵥ w ⬝ᵥ v := by rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hS]
    simp only [mulVec_add, add_dotProduct, dotProduct_add, this]
    ring_nf
  · simp only [← exp_nat_mul, mulVec_add, add_dotProduct, dotProduct_add]
    ring_nf

theorem exists_complement (h : IsIntegralTheta O P η f) (h₀ : f 0 = 1) (hη : FactorMatrixRelation P η (StandardAlternatingMatrix₂ ℤ g))
    (hφ : P * cm φ = a * P) :
    ∃ (N : ℕ) (u : Fn g), u 0 = 1 ∧ IsIntegralTheta O P (N • η - aᵀ * η * cm φ) u := by
  obtain ⟨R, _, -, hR, adjoint⟩ := hη.inv
  let W : AddSubmonoid (Mx g ℤ) :=
    { carrier := {B | ∃ M u, FactorMatrixRelation P M B ∧ IsIntegralTheta O P M u ∧ u 0 = 1}
      zero_mem' := ⟨0, 1, by simp [FactorMatrixRelation], of_pow ⟨differentiable_const _, by simp⟩ (by simp), rfl⟩
      add_mem' := fun ⟨_, _, hM, hu, h₀⟩ ⟨_, _, hM', hu', h₀'⟩ =>
        ⟨_, _, hM.add hM', hu.mul hu', by simp [h₀, h₀']⟩ }
  obtain ⟨N, M, u, hM, hu, u₀⟩ := exists_nsmul_sub_pullback_mem (R := ComplexLinearIntegralMatrices P) (W := W) ⟨η, f, hη, h, h₀⟩
    (fun _ ⟨_, _, hM, hu, h₀⟩ _ ⟨_, hα⟩ => ⟨_, _, hM.pull hα, hu.comp hα, by simpa using h₀⟩)
    ⟨a, hφ⟩ ⟨_, adjoint φ a hφ⟩
  obtain ⟨D, hD, symm⟩ : ∃ D, D = N • η - (M + aᵀ * η * cm φ) ∧ Dᵀ * P = Pᵀ * D := by
    refine ⟨_, rfl, .symm ?_⟩
    rw [transpose_sub, Matrix.mul_sub, Matrix.sub_mul, sub_eq_sub_iff_sub_eq_sub, hM.add (hη.pull hφ),
      ← Nat.cast_smul_eq_nsmul ℂ, hη.nat N, sub_add_cancel, nsmul_eq_mul']
  have eq : (D * R)ᵀ * P = D := by
    rw [transpose_mul, Matrix.mul_assoc, symm, ← Matrix.mul_assoc, ← transpose_mul, hR, transpose_one,
      Matrix.one_mul]
  have := hu.mul <| gaussian (S := (D * R)ᵀ) <| by
    conv_lhs => rw [transpose_transpose, ← eq, Matrix.mul_assoc, hR, mul_one]
  rw [eq, show M + D = N • η - aᵀ * η * cm φ by rw [hD]; abel] at this
  exact ⟨N, _, by simp [u₀], this⟩

end IsIntegralTheta

def integrals (f : Fn g) (v : Fin g → ℂ) : Fin (g + g) → ℂ := Fin.append (f v • v) fun k => pd k f v

theorem analyticAt_integrals {v : Fin g → ℂ} (hf : AnalyticAt ℂ f v) (i : Fin (g + g)) :
    AnalyticAt ℂ (integrals f · i) v := by
  induction i using Fin.addCases with
  | left k =>
    simp only [integrals, Fin.append_left]
    exact hf.mul ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) k).analyticAt v)
  | right k =>
    simp only [integrals, Fin.append_right]
    exact ((ContinuousLinearMap.apply ℂ ℂ (Pi.single k 1 : Fin g → ℂ)).analyticAt _).comp hf.fderiv

theorem integrals_add (h : IsEntireWithFactor P η f) (m : Fin (g + g) → ℤ) (v : Fin g → ℂ) :
    integrals f (v + P *ᵥ zc (4 • m)) = exp (η *ᵥ zc (4 • m) ⬝ᵥ (v + P *ᵥ zc (2 • m))) •
      (integrals f v + f v • Fin.append (P *ᵥ zc (4 • m)) (η *ᵥ zc (4 • m))) := by
  have H := h.2 m
  generalize P *ᵥ zc (4 • m) = w, η *ᵥ zc (4 • m) = c, P *ᵥ zc (2 • m) = w' at H
  ext i
  induction i using Fin.addCases with
  | left k =>
    simp only [integrals, Pi.smul_apply, Pi.add_apply, Fin.append_left, H, smul_eq_mul]
    ring
  | right k =>
    let L := (dotProductBilin ℂ ℂ c).toContinuousLinearMap
    have hL : HasFDerivAt (fun v => c ⬝ᵥ (v + w')) L v := (hasFDerivAt_comp_add_right w').2 L.hasFDerivAt
    simp only [integrals, Pi.smul_apply, Pi.add_apply, Fin.append_right, pd]
    rw [← fderiv_comp_add_right, funext H, (hL.cexp.fun_mul (h.1 v).hasFDerivAt).fderiv]
    simp [L]
    ring

theorem hasType_pullback_integrals (h : IsEntireWithFactor P η f) (hf : ∀ v, AnalyticAt ℂ f v) (hφ : P * cm φ = a * P) {D : Mx g ℂ}
    (hD : ∀ x, D *ᵥ Fin.append (P *ᵥ x) (η *ᵥ x) = Fin.append (P *ᵥ cm φ *ᵥ x) (η *ᵥ cm φ *ᵥ x))
    (i : Fin (g + g)) : IsEntireWithFactor P (aᵀ * η * cm φ + η) fun v =>
      f v * integrals f (a *ᵥ v) i - f (a *ᵥ v) * (D *ᵥ integrals f v) i := by
  have ha : Differentiable ℂ (a *ᵥ ·) := a.mulVecLin.toContinuousLinearMap.differentiable
  have hi (j) : Differentiable ℂ (integrals f · j) := fun v => (analyticAt_integrals (hf v) j).differentiableAt
  have hs : Differentiable ℂ fun v => ∑ j, D i j * integrals f v j := .fun_sum fun j _ => (hi j).const_mul _
  refine ⟨(h.1.mul ((hi i).comp ha)).sub ((h.1.comp ha).mul hs), fun m v => ?_⟩
  have cast (k : ℕ) : cm φ *ᵥ zc (k • m) = zc (k • φ *ᵥ m) := by
    rw [← mulVec_smul]
    exact funext fun j => ((Int.castRingHom ℂ).map_mulVec φ _ j).symm
  have image (k : ℕ) : a *ᵥ (v + P *ᵥ zc (k • m)) = a *ᵥ v + P *ᵥ zc (k • φ *ᵥ m) := by
    rw [mulVec_add, mulVec_mulVec, ← hφ, ← mulVec_mulVec, cast]
  dsimp only
  rw [add_mulVec, add_dotProduct, exp_add, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_transpose,
    ← dotProduct_mulVec, image, image, integrals_add h, integrals_add h, h.2, h.2, mulVec_smul D, mulVec_add D,
    mulVec_smul D, hD, cast]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

end MainClauses.AnabelianReciprocity.ProP.Comparison.Endomorphisms
