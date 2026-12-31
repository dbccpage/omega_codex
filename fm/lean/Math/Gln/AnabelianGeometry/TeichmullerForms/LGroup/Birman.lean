import Gln.AnabelianGeometry.TeichmullerForms.LGroup.PointPushing.Injectivity
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Zieschang.Main

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup
open Function SurfaceGroup

open Push

variable {g n : ℕ}

theorem exists_push (γ : SurfaceGroup g n) : ∃ f ∈ PureAut g (n + 1), f (c (.last n)) = c (.last n) ∧
    ∀ x, fillLast (f x) = γ * fillLast x * γ⁻¹ := by
  obtain ⟨w, rfl⟩ := fill_surjective (n.le_add_right 1) γ
  exact ⟨pushHom w, pushHom_mem w, pushHom_apply_τ w, map_pushHom _ fill_τ w⟩

theorem eq_conj_of_fill_eq (hyp : 2 < 2 * g + n) {f : MulAut (SurfaceGroup g (n + 1))}
    (hf : f ∈ PureAut g (n + 1)) (hc : f (c (.last n)) = c (.last n)) (h : ∀ x, fillLast (f x) = fillLast x) :
    ∃ k : ℤ, f = MulAut.conj (c (.last n) ^ k) := by
  obtain ⟨γ, hγ, e⟩ := pointPushing_lemma1 hyp (β := hatAut f) (mem_lastInertia_iff (by simp [τ, hc]))
    (Completion.ext (by simp [h])) fun x => by
      obtain ⟨γ, w, e⟩ := mem_crossings.1
        (Zieschang.conj_mem_crossings hf (p := push x) (mem_crossings.2 ⟨1, gen x, by simp⟩))
      exact ⟨η γ, η w, by simpa using congr(hatAut $e)⟩
  have e (w) : η (f w) = γ * η w * γ⁻¹ := by simpa using congr($e (η w))
  obtain ⟨k, rfl⟩ := exists_eq_zpow hyp hγ fun w => ⟨_, e w⟩
  exact ⟨k, MulEquiv.ext fun w => η_injective (by rw [e, MulAut.conj_apply]; simp [τ])⟩

theorem Push.pushes_induction {P : Aut (ProSurface g (n + 1)) → Prop} {p} (hp : p ∈ pushes g n)
    (hP : IsClosed {p | P p}) (h : ∀ f ∈ BraidGroup g (n.le_add_right 1), P (hatAut f)) : P p :=
  closure_minimal (Set.forall_mem_image.2 h) hP hp

theorem Push.proPush_mem (w : ProSurface g (n + 1)) : proPush w ∈ pushes g n :=
  denseRange_η.induction_on w ((Subgroup.isClosed_topologicalClosure _).preimage proPush.2) fun w =>
    subset_closure ⟨pushHom w, ⟨pushHom_mem w, _, map_pushHom _ fill_τ w⟩, (proPush_η w).symm⟩

theorem Push.exists_eq_proPush (hyp : 2 < 2 * g + n) {p} (hp : p ∈ pushes g n) :
    ∃ z : _ × _, inn z.1 * proPush z.2 = p := by
  refine pushes_induction (P := (· ∈ Set.range fun z : _ × _ => inn z.1 * proPush z.2)) hp
    (isCompact_range (by fun_prop)).isClosed fun f ⟨hf, γ, hγ⟩ => ?_
  obtain ⟨d, hd⟩ := isConj_iff.1 (hf (.last n))
  obtain ⟨w, rfl⟩ := fill_surjective (n.le_add_right 1) γ
  obtain ⟨k, hk⟩ := eq_conj_of_fill_eq hyp (f := MulAut.conj d⁻¹ * f * pushHom (w⁻¹ * d))
    (mul_mem (mul_mem (fun _ => isConj_iff.2 ⟨d⁻¹, rfl⟩) hf) (pushHom_mem _))
    (by rw [MulAut.mul_apply, ← τ, pushHom_apply_τ]; simp [τ, ← hd, mul_assoc])
    fun x => by
      simp only [MulAut.mul_apply, MulAut.conj_apply, map_mul fillLast, hγ, map_pushHom _ fill_τ]
      simp [mul_assoc]
  refine ⟨(η (d * c (.last n) ^ k), η (d⁻¹ * w)), ?_⟩
  simp only [← hatAut_conj, proPush_η, map_mul MulAut.conj, ← hk]
  simp [mul_assoc]

theorem exists_mem_pushes (γ : ProSurface g n) : ∃ p ∈ pushes g n, p (η (c (.last n))) = η (c (.last n)) ∧
    ∀ x, hat fillLast (p x) = γ * hat fillLast x * γ⁻¹ := by
  obtain ⟨w, rfl⟩ := hat_surjective (fill_surjective (n.le_add_right 1)) γ
  exact ⟨proPush w, proPush_mem w, proPush_apply_τ w, fill_proPush w⟩

theorem exists_conj_of_mem_pushes {p} (hp : p ∈ pushes g n) : IsConj (η (c (.last n))) (p (η (c (.last n)))) :=
  isConj_iff.2 <| pushes_induction (P := fun p => p (η τ) ∈ Set.range fun γ => γ * η τ * γ⁻¹) hp
    ((isCompact_range (by fun_prop)).isClosed.preimage (Aut.continuous_apply _)) fun f hf => by
      simpa [τ] using η.map_isConj (hf.1 (.last n))

theorem eq_innerAut_of_fillLast_eq (hyp : 2 < 2 * g + n) {β : Aut (ProSurface g (n + 1))}
    (hβ : ∀ p ∈ pushes g n, β * p * β⁻¹ ∈ pushes g n) (hc : β '' inertia g (.last n) = inertia g (.last n))
    (h : ∀ x, hat fillLast (β x) = hat fillLast x) : ∃ γ ∈ inertia g (.last n), β = inn γ := by
  refine pointPushing_lemma1 hyp (fun w => (Set.ext_iff.1 hc _).symm.trans (EquivLike.injective β).mem_set_image)
    h fun x => ?_
  obtain ⟨z, hz⟩ := exists_eq_proPush hyp (hβ _ (proPush_mem (η (gen x))))
  exact ⟨z.1, z.2, by simp [hz]⟩

theorem IsStep.mem_pushes (hyp : 2 < 2 * g + n) {γ : ProSurface g n} {β} (h : IsStep (inn γ) β) :
    β ∈ pushes g n := by
  obtain ⟨d, hd⟩ := h.last
  obtain ⟨p, hp, ht, hf⟩ := exists_mem_pushes (γ⁻¹ * hat fillLast d)
  have hi : inn d⁻¹ ∈ pushes g n := innerAut_mem_braids _ _
  obtain ⟨δ, -, e⟩ := eq_innerAut_of_fillLast_eq hyp (β := inn d⁻¹ * β * p)
    (fun q hq => by
      simpa only [mul_assoc, mul_inv_rev] using
        mul_mem (mul_mem hi ((h.normalises _).2 (mul_mem (mul_mem hp hq) (inv_mem hp)))) (inv_mem hi))
    (by
      rw [Set.image_congr (g := inn d⁻¹ ∘ β) fun w hw => by simp [apply_of_mem_lastInertia ht hw],
        Set.image_comp, hd, Set.image_image]
      simp [mul_assoc])
    fun x => by simp [h.fill_apply, hf, mul_assoc]
  rw [← mul_mem_cancel_left hi, ← mul_mem_cancel_right hp, e]
  exact innerAut_mem_braids _ _

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup
