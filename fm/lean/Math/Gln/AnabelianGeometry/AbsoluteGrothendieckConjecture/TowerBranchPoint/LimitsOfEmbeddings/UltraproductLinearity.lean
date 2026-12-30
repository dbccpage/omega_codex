import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.LimitsOfEmbeddings.BoundedUltraproduct

namespace AbsoluteGrothendieck.W82.Ff
open Filter Topology
noncomputable section
set_option autoImplicit false
variable {CC : Type} [NormedField CC] (𝒰 : Ultrafilter ℕ)

theorem boundedSequence_coe_sum {m : ℕ} (F : Fin m → ffB (CC := CC) 𝒰) (N : ℕ) :
    ((∑ j, F j : ffB (CC := CC) 𝒰) : ℕ → CC) N = ∑ j, (F j : ℕ → CC) N := by
  have h1 := map_sum (ffB (CC := CC) 𝒰).subtype F Finset.univ
  simp only [Subring.coe_subtype] at h1
  rw [h1, Finset.sum_apply]

theorem ultraproductRingHomClass_lin {K : Type} [Ring K] (φ : ℕ → (K →+* CC))
    (hb : ∀ a, ∃ C : ℝ, ∀ᶠ N in (𝒰 : Filter ℕ), ‖φ N a‖ ≤ C) {m : ℕ} (c : Fin m → CC) (a : Fin m → K) (l : CC)
    (h : Tendsto (fun N => ∑ j, c j * φ N (a j)) 𝒰 (𝓝 l)) :
    ∑ j, constantSequenceHom 𝒰 (c j) * ultraproductRingHomClass 𝒰 φ hb (a j) = constantSequenceHom 𝒰 l := by
  let F : Fin m → ffB (CC := CC) 𝒰 := fun j =>
    (Pi.constRingHom ℕ CC).codRestrict (ffB 𝒰) (fun c => (show (Pi.constRingHom ℕ CC) c ∈ ffB (CC := CC) 𝒰 from
      ⟨‖c‖, Eventually.of_forall fun _ => le_rfl⟩)) (c j) *
      (RingHom.pi φ).codRestrict (ffB 𝒰) (fun a => hb a) (a j)
  have e1 : ∑ j, constantSequenceHom 𝒰 (c j) * ultraproductRingHomClass 𝒰 φ hb (a j) = Ideal.Quotient.mk _ (∑ j, F j) := by
    rw [map_sum]
    rfl
  rw [e1]
  refine Ideal.Quotient.eq.mpr ?_
  change Tendsto (fun N => ‖((∑ j, F j : ffB (CC := CC) 𝒰) : ℕ → CC) N - l‖) _ _
  simp only [boundedSequence_coe_sum]
  exact (tendsto_iff_norm_sub_tendsto_zero).mp h

end
end AbsoluteGrothendieck.W82.Ff
