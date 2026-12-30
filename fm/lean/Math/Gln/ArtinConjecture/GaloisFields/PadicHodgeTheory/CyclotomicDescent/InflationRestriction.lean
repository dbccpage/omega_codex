import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.Cocycles
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology
namespace ArtinGaloisProofs.thm4
noncomputable section

theorem mem_smul_top_pi {S : Type} [CommRing S] {d : ℕ} (I : Ideal S) (m : Fin d → S) :
    m ∈ I • (⊤ : Submodule S (Fin d → S)) ↔ ∀ i, m i ∈ I := by
  constructor
  · intro h
    refine Submodule.smul_induction_on (p := fun m : Fin d → S => ∀ i, m i ∈ I) h (fun r hr n _ i => ?_)
      (fun x y hx hy i => ?_)
    · simp only [Pi.smul_apply, smul_eq_mul]; exact I.mul_mem_right _ hr
    · simp only [Pi.add_apply]; exact I.add_mem (hx i) (hy i)
  · intro h
    classical
    rw [pi_eq_sum_univ m]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (h i) Submodule.mem_top

section Abs
variable {p : ℕ} [Fact p.Prime] {U V : Type} [AddCommGroup U] [AddCommGroup V]

theorem ker_abs (H G'' : Subgroup (Γ p)) (hle : G'' ≤ H) (j : U →+ V) (hj : Function.Injective j)
    (ρT : Γ p → U → U) (ρV : Γ p → V → V) (hc : ∀ g u, j (ρT g u) = ρV g (j u))
    (H0 : ∀ w, (∀ g ∈ G'', ρV g w - w ∈ Set.range j) → w ∈ Set.range j)
    (y : Γ p → U) (w : V) (hw : ∀ g ∈ H, j (y g) = ρV g w - w) : ∃ v, ∀ g ∈ H, y g = ρT g v - v := by
  obtain ⟨v, rfl⟩ := H0 w (fun g hg => ⟨y g, hw g (hle hg)⟩)
  exact ⟨v, fun g hg => hj (by rw [hw g hg, map_sub, hc])⟩

theorem infl_abs (H G'' : Subgroup (Γ p)) (hle : G'' ≤ H) (hN : G''.Normal) (j : U →+ V)
    (ρV : Γ p → V →+ V) (hstab : ∀ g u, ρV g (j u) ∈ Set.range j)
    (H0 : ∀ w, (∀ g ∈ G'', ρV g w - w ∈ Set.range j) → w ∈ Set.range j)
    (z : Γ p → V) (hz : ∀ g ∈ H, ∀ h ∈ H, z (g * h) = z g + ρV g (z h))
    (hz'' : ∀ g ∈ G'', z g ∈ Set.range j) : ∀ g ∈ H, z g ∈ Set.range j := by
  intro g hg
  apply H0
  intro h' hh'
  have hh : g⁻¹ * h' * g ∈ G'' := by simpa using hN.conj_mem h' hh' g⁻¹
  have e1 := hz h' (hle hh') g hg
  have e2 := hz g hg (g⁻¹ * h' * g) (hle hh)
  rw [show g * (g⁻¹ * h' * g) = h' * g by group] at e2
  have h3 : z h' + ρV h' (z g) = z g + ρV g (z (g⁻¹ * h' * g)) := e1.symm.trans e2
  obtain ⟨u1, hu1⟩ := hz'' _ hh
  obtain ⟨u2, hu2⟩ := hstab g u1
  obtain ⟨u3, hu3⟩ := hz'' _ hh'
  refine ⟨u2 - u3, ?_⟩
  rw [map_sub, hu2, hu3, hu1, sub_eq_sub_iff_add_eq_add]
  rw [add_comm (ρV h' (z g)), h3, add_comm]
end Abs

end
end ArtinGaloisProofs.thm4
