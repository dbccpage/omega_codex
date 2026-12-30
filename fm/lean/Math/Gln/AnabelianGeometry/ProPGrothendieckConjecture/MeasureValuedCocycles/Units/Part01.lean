import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.TestFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open NumberField
private theorem h1_main {B G : Type*} [CommRing B] [Group G] [Fintype G] [MulSemiringAction G B] (I J : Ideal B)
    (hQ : ∀ Q : Ideal B, Q.IsMaximal → Q.inertia G = ⊥) (hJ : ∀ a ∈ I, ∑ h : G, h • a ∈ J) : I ≤ J := by
  classical
  have H : ∀ s : Finset G, 1 ∉ s → ∃ φ : G → B, (∀ a ∈ I, ∑ h : G, φ h * h • a ∈ J) ∧ (∀ g ∈ s, φ g = 0) ∧ φ 1 = 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun _ => ⟨fun _ => 1, by simpa using hJ, by simp, rfl⟩
    | insert g s _ ih =>
      intro h1
      rw [Finset.mem_insert, not_or] at h1
      obtain ⟨φ, p1, p2, p3⟩ := ih h1.2
      let T : Ideal B :=
        { carrier := {x | ∃ φ : G → B, (∀ a ∈ I, ∑ h : G, φ h * h • a ∈ J) ∧ (∀ k ∈ insert g s, φ k = 0) ∧ φ 1 = x}
          zero_mem' := ⟨0, by simp, by simp, rfl⟩
          add_mem' := by
            rintro _ _ ⟨φ, a1, a2, rfl⟩ ⟨ψ, b1, b2, rfl⟩
            refine ⟨φ + ψ, fun a ha => ?_, fun g hg => by simp [a2 g hg, b2 g hg], rfl⟩
            simpa [add_mul, Finset.sum_add_distrib] using add_mem (a1 a ha) (b1 a ha)
          smul_mem' := by
            rintro c _ ⟨φ, a1, a2, rfl⟩
            refine ⟨c • φ, fun a ha => ?_, fun g hg => by simp [a2 g hg], rfl⟩
            simpa [mul_assoc, Finset.mul_sum] using J.mul_mem_left c (a1 a ha) }
      by_contra hT
      have hT' : T ≠ ⊤ := fun h => hT (show (1 : B) ∈ T from h ▸ Submodule.mem_top)
      obtain ⟨Q, hQm, hTQ⟩ := Ideal.exists_le_maximal T hT'
      have : g ∈ Q.inertia G := fun b => hTQ ⟨fun h => φ h * (g • b - h • b), fun a ha => by
        convert sub_mem (J.mul_mem_left (g • b) (p1 a ha)) (p1 _ (I.mul_mem_left b ha)) using 1
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [smul_mul']; ring, fun h hh => by
        rcases Finset.mem_insert.1 hh with rfl | hh
        · simp
        · simp [p2 h hh], by simp [p3]⟩
      rw [hQ Q hQm, Subgroup.mem_bot] at this
      exact h1.1 this.symm
  obtain ⟨φ, p1, p2, p3⟩ := H (Finset.univ.erase 1) (by simp)
  intro a ha
  have := p1 a ha
  rw [Finset.sum_eq_single 1 (fun g _ hg => by rw [p2 g (by simp [hg]), zero_mul]) (by simp)] at this
  simpa [p3] using this

theorem thH1 : H1 := by
  intro F L _ _ _ _ _ _ hQ I hI
  refine ⟨I.comap (algebraMap _ _), le_antisymm (h1_main (G := L ≃ₐ[F] L) I _ hQ fun a ha => ?_) Ideal.map_comap_le⟩
  obtain ⟨b, hb⟩ := Algebra.IsInvariant.isInvariant (A := 𝓞 F) (G := L ≃ₐ[F] L) (∑ h : L ≃ₐ[F] L, h • a) fun g => by
    rw [Finset.smul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h => by simp [mul_smul]
  rw [← hb]
  refine Ideal.mem_map_of_mem _ ?_
  rw [Ideal.mem_comap, hb]
  exact I.sum_mem fun h _ => hI h a ha
end ProPGrothendieck.MeasureValuedCocycles
