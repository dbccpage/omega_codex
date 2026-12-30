import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.Completion.Density

namespace AbsoluteGrothendieck.KummerClassesFrobenius
open Polynomial
variable {q : ℕ} [Fact q.Prime]
namespace KummerCompletion

theorem ext_hom {k : Type} [Field k] (j f : k →+* ℂ_[q]) (hj : DenseRange j) (h : ∀ c : k, ‖f c‖ = ‖j c‖) :
    ∃ g : ℂ_[q] →+* ℂ_[q], (∀ x : ℂ_[q], ‖g x‖ = ‖x‖) ∧ ∀ c : k, g (j c) = f c := by
  letI : NormedField k := NormedField.induced k ℂ_[q] j j.injective
  have h1 : Isometry j := AddMonoidHomClass.isometry_of_norm j fun _ : k => rfl
  have h2 : Isometry f := AddMonoidHomClass.isometry_of_norm f h
  let g : ℂ_[q] →+* ℂ_[q] := IsDenseInducing.extendRingHom h1.isUniformInducing hj h2.uniformContinuous
  have hg : ∀ c : k, g (j c) = f c := fun c : k =>
    IsDenseInducing.extend_eq (h1.isUniformInducing.isDenseInducing hj) h2.continuous c
  have hc : Continuous g :=
    (uniformContinuous_uniformly_extend h1.isUniformInducing hj h2.uniformContinuous).continuous
  refine ⟨g, fun x : ℂ_[q] => ?_, hg⟩
  refine hj.induction_on x (isClosed_eq hc.norm continuous_norm) fun c : k => ?_
  rw [hg, h]

theorem ext_aut {k : Type} [Field k] (j : k →+* ℂ_[q]) (hj : DenseRange j) (τ : k ≃+* k)
    (h : ∀ c : k, ‖j (τ c)‖ = ‖j c‖) :
    ∃ g : RingAut ℂ_[q], (∀ x : ℂ_[q], ‖g x‖ = ‖x‖) ∧ ∀ c : k, g (j c) = j (τ c) := by
  obtain ⟨g, h1, h2⟩ := ext_hom j (j.comp τ.toRingHom) hj h
  have hi : Isometry g := AddMonoidHomClass.isometry_of_norm g h1
  have hs : Function.Surjective g := fun x : ℂ_[q] =>
    hj.induction_on (p := fun x : ℂ_[q] => x ∈ Set.range g) x hi.isClosedEmbedding.isClosed_range
      fun c : k => ⟨j (τ.symm c), by rw [h2]; simp⟩
  exact ⟨RingEquiv.ofBijective g ⟨g.injective, hs⟩, h1, h2⟩

theorem res_fun {k : Type} [Field k] [CharZero k] [IsAlgClosed k] (j : k →+* ℂ_[q])
    (hk : Algebra.IsAlgebraic ℚ k) (g : RingAut ℂ_[q]) (c : k) : ∃ d : k, j d = g (j c) :=
  mem_range j (fun r : ℚ => by simp)
    ((hk.isAlgebraic c).algHom (g.toRingHom.comp j).toRatAlgHom)

theorem res_aut {k : Type} [Field k] [CharZero k] [IsAlgClosed k] (j : k →+* ℂ_[q])
    (hk : Algebra.IsAlgebraic ℚ k) (g : RingAut ℂ_[q]) : ∃ τ : k ≃+* k, ∀ c : k, g (j c) = j (τ c) := by
  choose a ha using res_fun j hk g
  choose b hb using res_fun j hk g.symm
  refine ⟨⟨⟨a, b, fun c : k => j.injective ?_, fun c : k => j.injective ?_⟩, fun c d : k => j.injective ?_,
    fun c d : k => j.injective ?_⟩, fun c : k => (ha c).symm⟩
  · rw [hb, ha]; exact g.symm_apply_apply _
  · rw [ha, hb]; exact g.apply_symm_apply _
  · simp only [ha, map_mul]
  · simp only [ha, map_add]
end KummerCompletion

theorem ext (q : ℕ) [Fact q.Prime] : ExtensionStatement q := fun _ _ _ _ j =>
  ⟨KummerCompletion.dense j, KummerCompletion.ext_aut j (KummerCompletion.dense j), KummerCompletion.res_aut j⟩

end AbsoluteGrothendieck.KummerClassesFrobenius
