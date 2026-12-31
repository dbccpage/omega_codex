import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesAutomorphy.GradedOperators

noncomputable section
namespace GeneralLinearForms.Link.VarietiesAutomorphy
open GaussianVarieties GaussianVarieties.Weil GaussianCohomology Filter Topology GaussianFoundations.Laurent RamanujanBound Finset CategoryTheory MonoidalCategory CartesianMonoidalCategory Super Theory.Curve

section
open H
variable {C : Type*} [Category C] [CartesianMonoidalCategory C] {E V W X Y : C} {T : Super E} (z : T.Presymmetry) {f f' : X ⟶ Y}

def Keeps₂ (f f' : X ⟶ Y) : Prop := ∀ y, z.act (T.pull f y) = T.pull f' (z.act y)
def Scales₂ (f f' : X ⟶ Y) : Prop := z.act (T.graph f) = z.scale Y • T.graph f'

variable {z}

theorem Scales₂.tensor {g : V ⟶ W} (a : Scales₂ z f f') (b : z.Scales g) : Scales₂ z (f ⊗ₘ g) (f' ⊗ₘ g) := by
  rw [Scales₂, graph_tensor, graph_tensor, z.act_exchange, z.act_box, a, b, map_smul, map_smul, smul_mul_smul_comm, map_smul, z.scale_tensor]

theorem Scales₂.keeps (h : Scales₂ z f f') (a : z.Scales (𝟙 X)) (b : z.Scales (𝟙 Y)) : Keeps₂ z f f' := fun y => of_injective <| ext_chi fun x => by
  have e (f : X ⟶ Y) (x y) : T.chi (T.graph f * (T.pull (fst ..) x * T.pull (snd ..) y)) = T.chi (x * T.pull f y) := by rw [← T.chi_int, mul_left_comm, T.int_mul, int_graph]
  simp only [← (of_comm x _).eq, H.chi, LinearMap.comp_apply, even_of_mul, mul_comm _ x.even]
  obtain ⟨x, k⟩ := a.dot.1 x.even
  have := (Presymmetry.Scales.dot (z := z) (X := X ⊗ Y) (by simpa using a.tensor b)).2 (T.graph f) (T.pull (fst ..) x * T.pull (snd ..) y)
  rw [h, z.act_box, smul_mul_assoc, map_smul, e, e, z.scale_tensor, mul_comm (z.scale X), mul_assoc, ← a.dot.2] at this
  exact k ▸ (mul_left_cancel₀ (z.scale_ne Y) this).symm

theorem symmetry_pullback_comm (z : T.Symmetry) (a : T.H Y) (h : Keeps₂ z.toPresymmetry f f') (k : Keeps₂ z.toPresymmetry (f ▷ E) (f' ▷ E)) : z.onH (H.pull f a) = H.pull f' (z.onH a) :=
  H.ext (h _) fun _ x i p => by simpa [Symmetry.odd_onH] using congr(T.pull (lift x p) $(k (odd (fst ..) i (snd ..) a)))

end

section
variable {F R : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [IsHard (lin R)] [AlgClosed R] {γ : Germs F R} {W X Y : Obj}
  {σ : Qbar ≃+* Qbar} {t : ℝ} {φ : F →ₒ[Qbar] F}

def Conjugate (σ : Qbar ≃+* Qbar) (f f' : X ⟶ Y) : Prop := ∀ v w : X.Pt, Conj σ v w → Conj σ (v.map f.map) (w.map f'.map)

theorem Conjugate.graph {f f' : X ⟶ Y} (b : Conjugate σ f f') : Conjugate σ (lift (𝟙 X) f) (lift (𝟙 X) f') := by
  rintro v w h (i | i) j
  · have : Conjugate σ (lift (𝟙 X) f ≫ fst ..) (lift (𝟙 X) f' ≫ fst ..) := by rw [lift_fst, lift_fst]; exact fun _ _ h => h
    rw [← (isBlock_fst X Y).val i j j rfl]; exact this v w h i j
  · have : Conjugate σ (lift (𝟙 X) f ≫ snd ..) (lift (𝟙 X) f' ≫ snd ..) := by rwa [lift_snd, lift_snd]
    rw [← (isBlock_snd X Y).val i j j rfl]; exact this v w h i j

variable [IsHard (lin F)] [AlgClosed F] [γ.HasModels] (h : γ.IsSymmetry σ t φ) [X.Moving] [Y.Moving] {f f' : X ⟶ Y}

theorem move_graph₂ (r : Conjugate σ f f') : move h (Λ.push (lift (𝟙 X) f).map 1) = t ^ Y.dim • Λ.push (lift (𝟙 X) f').map 1 := by
  obtain ⟨p, cont, zero, eq⟩ := power_eq γ (lift (𝟙 X) f) (X.dim_tensor Y).symm
  obtain ⟨p', cont', zero', eq'⟩ := power_eq γ (lift (𝟙 X) f') (X.dim_tensor Y).symm
  have cycle := cl_marks γ f
  have cycle' := cl_marks γ f'
  have e (c : ℝ) : Problem.move (α := Unit) σ t φ ((·, 1) '' marks f c) = (·, 1) '' marks f' (t * c) := by
    have one : φ ∘ (1 : Unit → F) = 1 := funext fun _ => map_one φ
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨_, ⟨_, ⟨v, s, a, b, rfl⟩, rfl⟩, rfl⟩
      obtain ⟨w, k⟩ := exists_conj σ v
      exact ⟨_, ⟨w, t • s, smul_nonneg h.pos.le a, by simpa [← mul_sum, h.pos], rfl⟩, Prod.ext ((r.graph v w k).move s).symm one.symm⟩
    · rintro _ ⟨_, ⟨w, s, a, b, rfl⟩, rfl⟩
      obtain ⟨v, k⟩ := exists_conj σ.symm w
      exact ⟨_, ⟨_, ⟨v, t⁻¹ • s, smul_nonneg (inv_pos.2 h.pos).le a, by simpa [← mul_sum, inv_mul_lt_iff₀ h.pos], rfl⟩, rfl⟩,
        Prod.ext (((r.graph v w fun i j => by simp [k i j]).move _).trans (congrArg _ (smul_inv_smul₀ h.pos.ne' s))) one⟩
  have : move h (p 0) = t ^ Y.dim • p' (t * 0) := Set.EqOn.closure (s := .Ioi 0) (f := (move h <| p ·)) (g := fun c => t ^ Y.dim • p' (t * c)) (fun c (o : 0 < c) => by
    have := move_cl (X := (X ⊗ Y).var) h (cycle c o).1
    rw [e, (cycle c o).2, (cycle' _ (mul_pos h.pos o)).2, eq c o, eq' _ (mul_pos h.pos o), map_sub, move_one, sub_right_inj, map_smul, mul_pow, mul_comm, mul_smul] at this
    exact smul_right_injective _ (pow_pos o _).ne' this) ((move h).continuous_of_finiteDimensional.comp cont) (by fun_prop) (by simp)
  rw [← zero, ← zero', map_smul, this, mul_zero, smul_comm]

variable (c : ∀ x, φ (γ.const x) = γ.const x)

theorem Conjugate.scales (r : Conjugate σ f f') : Scales₂ (presymmetry h c) f f' := by
  have a (f : X ⟶ Y) : (scaledCurve γ).real (Λ.push (lift (𝟙 X) f).map 1) = (super γ).graph f :=
    (congrArg (scaledCurve γ).real (push_graph γ f 1)).trans (show (scaledCurve γ).real ((scaled γ).pull (fst X Y) 1 * (scaled γ).pull _ ((scaled γ).Δ Y)) = _ by simp [Super.graph])
  obtain ⟨x, x', a, a', b⟩ : ∃ x x', (scaledCurve γ).real x = (super γ).graph f ∧ (scaledCurve γ).real x' = (super γ).graph f' ∧ act h x = t ^ Y.dim • x' :=
    ⟨_, _, a f, a f', move_graph₂ h r⟩
  rw [Scales₂, ← a, ← a']; exact (complexifiedAct_real ..).trans (by rw [b, map_smul, ← Complex.coe_smul, Complex.ofReal_pow]; rfl)

theorem Conjugate.onH (r : Conjugate σ f f') (y) : (symmetry h c).onH (H.pull f y) = H.pull f' ((symmetry h c).onH y) :=
  have x := rational_id.scales (X := X) h c; have y' := rational_id.scales (X := Y) h c; have e := scales_fixed h c (𝟙 E) (fun _ => rfl) fun _ => rfl
  symmetry_pullback_comm (symmetry h c) y ((r.scales h c).keeps x y') (tensorHom_id f E ▸ tensorHom_id f' E ▸ ((r.scales h c).tensor e).keeps (by simpa using x.tensor e) (by simpa using y'.tensor e))

end

open Setting Ground
variable [Ground] {P : Factor}

theorem s_move : St_move := fun P M f a => by
  have k (z) (f' : obj P ⟶ obj P) (b : IsLin (obj P).e (M.map (gal z)) f'.map) : ac P z * pl f = pl f' * ac P z := LinearMap.ext <|
    Conjugate.onH (acts.symm z) (acts.const z) fun v w h i j => by
      have := a.linear
      change w.eval (f'.map.ring _) = gal z (v.eval (f.map.ring _))
      rw [a.val, b.val]
      simp only [map_sum, map_smul, smul_eq_mul, map_mul, Matrix.map_apply]
      exact sum_congr rfl fun s _ => congrArg _ (h i s)
  exact ⟨map_mem_degree_of_commute (z := (.ofAdd 1, 1)) (Real.one_lt_exp_iff.2 one_pos) (k _ f (by rw [gal_flow]; exact a)), k⟩

end GeneralLinearForms.Link.VarietiesAutomorphy
