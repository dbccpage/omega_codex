import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Hodge.Superharmonic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Index
open Matrix Filter Topology Family ProP.Count Hodge
open scoped Kronecker

namespace Hodge

section covering
variable {D : ℕ} {Γ X : Type} [Group Γ] [TopologicalSpace X] [MulAction Γ X] (W : Covering D Γ X)

def enlarge {D' : ℕ} (h : D ≤ D') : Covering D' Γ X :=
  { W with
    card_le := W.card_le.trans h
    norm_le := fun a ha => (W.norm_le a ha).trans (pow_le_pow_right₀ one_le_two h)
    le_norm_sub := fun a ha b hb hab =>
      (inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two h)).trans (W.le_norm_sub a ha b hb hab)
    exists_finset := fun z => (W.exists_finset z).imp fun _ hF => ⟨hF.1.trans h, hF.2⟩ }

theorem eventually_mem_thick (x : X) : ∀ᶠ D' in atTop, ∀ h : D ≤ D', x ∈ (enlarge W h).thick := by
  have large : Tendsto (fun D' : ℕ => (2 : ℝ) ^ (D' + 2)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 2)
  filter_upwards [large.eventually_ge_atTop ‖(W.proj x).val‖, W.punctures.eventually_all.2 fun a ha =>
    large.inv_tendsto_atTop.eventually_le_const
      (norm_sub_pos_iff.2 (ne_of_mem_of_not_mem ha (W.proj x).2).symm)] with D' h₁ h₂ _
  exact ⟨h₁, h₂⟩

theorem le_of_superharmonic (harnack : HarnackInequality) {L : ℝ} {u : X → ℝ} (pos : ∀ x, 0 < u x)
    (inv : ∀ (γ : Γ) x, u (γ • x) = u x)
    (h : ∀ z R s, W.IsDisc z R s → IsAlmostSuperharmonic L 0 (u ∘ s) z R) (x y : X) : u x ≤ u y := by
  obtain ⟨C, hC⟩ := harnack L
  have lim : Tendsto (fun D' : ℕ => (1 + (D' : ℝ)⁻¹) * u y) atTop (𝓝 (u y)) := by
    simpa using ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1).mul_const (u y)
  refine ge_of_tendsto lim ?_
  filter_upwards [eventually_ge_atTop D, eventually_ge_atTop 2, eventually_mem_thick W x,
    eventually_mem_thick W y] with D' hD two hx hy
  exact hC D' Γ X (enlarge W hD) u two pos inv (fun z R s hs => ⟨(h z R s hs).1,
    (h z R s hs).2.trans (mul_le_mul_of_nonneg_right (by simp) (pos _).le)⟩) x (hx hD) y (hy hD)

end covering

variable {g : ℕ} {Ω Ω' : Mat g ℂ}

def tensorNorm (Ω Ω' : Mat g ℂ) : ℝ :=
  ((hodgeForm Ω)⁻¹ * hodgeForm Ω' * (hodgeForm Ω)⁻¹ * hodgeForm Ω').trace

theorem tensorNorm_lt (h : IsPeriodMatrix Ω) (h' : IsPeriodMatrix Ω') (ne : Ω' ≠ Ω) :
    tensorNorm Ω Ω < tensorNorm Ω Ω' := by
  have hH := posDef_hodgeForm h
  have hH' := posDef_hodgeForm h'
  have ne := sub_ne_zero.2 (mt ((hodgeFormLaws g Ω' h').2.2 Ω h).1 ne)
  have swap : (hodgeForm Ω * (hodgeForm Ω')⁻¹).trace = (hodgeForm Ω' * (hodgeForm Ω)⁻¹).trace := by
    rw [trace_mul_comm, trace_mul_comm (hodgeForm Ω'), inv_hodgeForm h, inv_hodgeForm h']
    simp only [neg_mul, mul_assoc, riemannForm_mul_hodgeForm h, riemannForm_mul_hodgeForm h',
      trace_neg]
    rw [trace_mul_comm]
  have h₁ := trace_form_pos hH.inv hH.inv ne
  have h₂ := trace_form_pos hH.inv hH'.inv ne
  rw [show (hodgeForm Ω' - hodgeForm Ω)ᵀ = _ from hH'.1.sub hH.1] at h₁ h₂
  let _ := hH.isUnit.invertible
  let _ := hH'.isUnit.invertible
  rw [tensorNorm, tensorNorm, trace_mul_comm _ (hodgeForm Ω')]
  simp only [sub_mul, mul_sub, trace_sub, ← mul_assoc, mul_inv_of_invertible, inv_mul_of_invertible,
    one_mul, inv_mul_cancel_right_of_invertible, mul_inv_cancel_right_of_invertible] at h₁ h₂ ⊢
  linarith

theorem tensorNorm_eq {Ω'' : Mat g ℂ} {γ : Mat (g + g) ℝ} (h : IsPeriodMatrix Ω)
    (fix : γᵀ * hodgeForm Ω * γ = hodgeForm Ω) (move : γᵀ * hodgeForm Ω'' * γ = hodgeForm Ω') :
    tensorNorm Ω Ω'' = tensorNorm Ω Ω' := by
  have inv : (hodgeForm Ω)⁻¹ = γ * ((hodgeForm Ω)⁻¹ * γᵀ) := inv_eq_left_inv <| by
    rw [mul_assoc, mul_eq_one_comm, mul_assoc _ γᵀ, mul_assoc, fix,
      nonsing_inv_mul _ (posDef_hodgeForm h).det_pos.ne'.isUnit]
  rw [tensorNorm, inv, tensorNorm, ← move]
  simp only [mul_assoc]
  rw [trace_mul_comm γ]
  simp only [mul_assoc]

theorem exists_gram_eq_tensorNorm [NeZero g] (h : IsPeriodMatrix Ω) :
    ∃ M : Matrix ((Fin (g + g) × Fin (g + g)) × Unit) (Fin 1) ℝ, Function.Injective M.mulVec ∧
      ∀ Ω', IsPeriodMatrix Ω' →
        (Mᵀ * blockDiagonal (fun _ : Unit => hodgeForm Ω' ⊗ₖ hodgeForm Ω') * M).det =
          tensorNorm Ω Ω' := by
  have hK := (posDef_hodgeForm h).inv
  refine ⟨of fun a _ => vec (hodgeForm Ω)⁻¹ a.1, fun x y e => funext fun i => ?_, fun Ω' h' => ?_⟩
  · simpa [mulVec, dotProduct, hK.diag_pos.ne', Subsingleton.elim i 0] using congrFun e ((0, 0), ())
  have := vec_kronecker_vec (A := hodgeForm Ω') (B := hodgeForm Ω') (X := (hodgeForm Ω)⁻¹)
    (posDef_hodgeForm h').1
  rw [show (hodgeForm Ω)⁻¹ᵀ = _ from hK.1] at this
  rw [tensorNorm, ← this, Matrix.mul_assoc]
  simp [mul_apply, dotProduct, mulVec, Fintype.sum_prod_type]

end Hodge

theorem rigidity_of (harnack : HarnackInequality) : Rigidity := by
  intro g n D Γ X _ _ V x i fix y
  obtain rfl | _ := eq_zero_or_neZero g
  · exact Subsingleton.elim _ _
  have h (y) := V.isPeriodMatrix y i
  obtain ⟨ε, L, hε, super⟩ := gramSuperharmonic g Unit
  obtain ⟨M, hM, gram⟩ := exists_gram_eq_tensorNorm (h x)
  have pos (y) : 0 < tensorNorm (V.period x i) (V.period y i) := gram _ (h y) ▸
    gram_pos (posDef_blockDiagonal fun _ =>
      (posDef_hodgeForm (h y)).kronecker (posDef_hodgeForm (h y))) hM
  have law (γ : Γ) (y y') := ((hodgeFormLaws g _ (h y)).2.2 _ (h y')).2 _ (V.symplectic γ γ.2 i)
  have := le_of_superharmonic V.toCovering harnack (L := L) (fun y => Real.rpow_pos_of_pos (pos y) (-ε))
    (fun γ y => by rw [tensorNorm_eq (h x) (law γ x x (fix γ γ.2)) (law γ _ _ (V.isHom γ y i))])
    (fun z R s hs => by
      simpa only [gram _ (h _), Function.comp_def] using super z R (fun w _ => V.period (s w) i) 1 M
        hs.1 (fun _ _ _ => h _) (fun _ => V.differentiableOn z R s hs i) hM) x y
  by_contra ne
  exact this.not_gt (Real.rpow_lt_rpow_of_neg (pos x) (tensorNorm_lt (h x) (h y) ne) (by linarith))

end MainClauses.AnabelianReciprocity.ProP.Index
