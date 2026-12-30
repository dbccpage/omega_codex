import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RiemannExistence.Basic

namespace AbsoluteGrothendieck.RiemannExistenceFunctionRing.FunctionRingProperties
open Polynomial Filter Topology AbsoluteGrothendieck.RiemannExistenceFunctionRing
noncomputable section

variable {G : Type} [Group G] {m : ℕ} (a : Fin m → ℂ) (g : Fin m → G)

theorem one_add_norm_pow_le_pow (u : ℂ) {k l : ℕ} (h : k ≤ l) : (1 + ‖u‖) ^ k ≤ (1 + ‖u‖) ^ l :=
  pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg u)) h

def rows : Subalgebra ℂ (ℂ → G → ℂ) where
  carrier := {f | Row a g f}
  mul_mem' := by
    rintro f f' ⟨h1, k, C, h2⟩ ⟨h1', k', C', h2'⟩
    refine ⟨fun u0 h0 x => ((h1 u0 h0 x).mul (h1' u0 h0 x)).congr (Eventually.of_forall fun u => ?_),
      k + k', C * C', fun u hu x => ?_⟩
    · simp only [Pi.mul_apply]; split_ifs <;> rfl
    · simp only [Pi.mul_apply, norm_mul]
      calc _ ≤ (C * (1 + ‖u‖) ^ k) * (C' * (1 + ‖u‖) ^ k') :=
            mul_le_mul (h2 u hu x) (h2' u hu x) (norm_nonneg _) ((norm_nonneg _).trans (h2 u hu x))
        _ = _ := by ring
  add_mem' := by
    rintro f f' ⟨h1, k, C, h2⟩ ⟨h1', k', C', h2'⟩
    refine ⟨fun u0 h0 x => ((h1 u0 h0 x).add (h1' u0 h0 x)).congr (Eventually.of_forall fun u => ?_),
      k + k', |C| + |C'|, fun u hu x => ?_⟩
    · simp only [Pi.add_apply]; split_ifs <;> rfl
    · simp only [Pi.add_apply]
      have e1 : C * (1 + ‖u‖) ^ k ≤ |C| * (1 + ‖u‖) ^ (k + k') :=
        mul_le_mul (le_abs_self C) (one_add_norm_pow_le_pow u (Nat.le_add_right _ _)) (by positivity) (abs_nonneg _)
      have e2 : C' * (1 + ‖u‖) ^ k' ≤ |C'| * (1 + ‖u‖) ^ (k + k') :=
        mul_le_mul (le_abs_self C') (one_add_norm_pow_le_pow u (Nat.le_add_left _ _)) (by positivity) (abs_nonneg _)
      have := h2 u hu x
      have := h2' u hu x
      have := norm_add_le (f u x) (f' u x)
      linarith
  algebraMap_mem' := fun c => ⟨fun u0 _ x => (analyticAt_const (v := c)).congr (Eventually.of_forall fun u => by
      show c = if u.re ≤ u0.re then c else c
      rw [ite_self]), 0, ‖c‖, fun u _ x => by
      show ‖c‖ ≤ _
      rw [pow_zero, mul_one]⟩

def res : (ℂ → G → ℂ) →ₐ[ℂ] ({u : ℂ // u ∉ Set.range a} → G → ℂ) where
  toFun f := fun u => f u.1
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

def RowFunctionRing : Subalgebra ℂ ({u : ℂ // u ∉ Set.range a} → G → ℂ) := (rows a g).map (res a)

theorem mem_functionRing_iff {F : {u : ℂ // u ∉ Set.range a} → G → ℂ} :
    F ∈ RowFunctionRing a g ↔ ∃ f : ℂ → G → ℂ, Row a g f ∧ ∀ u : {u : ℂ // u ∉ Set.range a}, F u = f u.1 :=
  ⟨fun ⟨f, hf, e⟩ => ⟨f, hf, fun u => (congrFun e u).symm⟩, fun ⟨f, hf, e⟩ => ⟨f, hf, funext fun u => (e u).symm⟩⟩

theorem tr_mem (δ : G) (F : RowFunctionRing a g) : (fun u x => F.1 u (x * δ)) ∈ RowFunctionRing a g := by
  obtain ⟨f, ⟨h1, k, C, h2⟩, e⟩ := (mem_functionRing_iff a g).1 F.2
  refine (mem_functionRing_iff a g).2 ⟨fun u x => f u (x * δ), ⟨fun u0 h0 x => ?_, k, C, fun u hu x => h2 u hu _⟩,
    fun u => funext fun x => congrFun (e u) _⟩
  simpa only [mul_assoc] using h1 u0 h0 (x * δ)

def tr1 (δ : G) : RowFunctionRing a g ≃ₐ[ℂ] RowFunctionRing a g where
  toFun F := ⟨_, tr_mem a g δ F⟩
  invFun F := ⟨_, tr_mem a g δ⁻¹ F⟩
  left_inv F := Subtype.ext (funext fun u => funext fun x => by simp)
  right_inv F := Subtype.ext (funext fun u => funext fun x => by simp)
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

def rho : G →* (RowFunctionRing a g ≃ₐ[ℂ] RowFunctionRing a g) where
  toFun := tr1 a g
  map_one' := AlgEquiv.ext fun F => Subtype.ext (funext fun u => funext fun x => congrArg (F.1 u) (mul_one x))
  map_mul' δ δ' := AlgEquiv.ext fun F =>
    Subtype.ext (funext fun u => funext fun x => congrArg (F.1 u) (mul_assoc x δ δ').symm)

def xx : RowFunctionRing a g := ⟨fun u _ => u.1, (mem_functionRing_iff a g).2 ⟨fun u _ => u, ⟨fun u0 _ x => (analyticAt_id (𝕜 := ℂ) (z := u0)).congr
  (Eventually.of_forall fun u => by simp only [ite_self, id]), 1, 1, fun u _ _ => by
    rw [pow_one, one_mul]; exact le_add_of_nonneg_left zero_le_one⟩, fun _ => rfl⟩⟩

def rowEval (u : {u : ℂ // u ∉ Set.range a}) (x : G) : RowFunctionRing a g →ₐ[ℂ] ℂ where
  toFun F := F.1 u x
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem aeval_coordinate_apply (r : ℂ[X]) (u : {u : ℂ // u ∉ Set.range a}) (x : G) : (aeval (xx a g) r).1 u x = r.eval u.1 := by
  have := aeval_algHom_apply (rowEval a g u x) (xx a g) r
  rw [← coe_aeval_eq_eval]
  exact this.symm

end
end AbsoluteGrothendieck.RiemannExistenceFunctionRing.FunctionRingProperties
