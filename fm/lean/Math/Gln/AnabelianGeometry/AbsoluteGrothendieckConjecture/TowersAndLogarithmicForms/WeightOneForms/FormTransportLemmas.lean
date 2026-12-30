import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.WeightOneForms.PointTransport

namespace AbsoluteGrothendieck.CrossedProductTowers.OM
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem gaussField_ev_mono {g : ℕ} {G : GaussField₂ p g} {Q1 Q2 : G.De → Prop} (h : G.HoldsOnOpenGaussSubgroup Q1) (h' : ∀ τ, Q1 τ → Q2 τ) :
    G.HoldsOnOpenGaussSubgroup Q2 := by
  obtain ⟨S, hS, hQ⟩ := h
  exact ⟨S, hS, fun τ hτ => h' τ (hQ τ hτ)⟩

theorem sum_mul_io_one_matrix {g : ℕ} (G : GaussField₂ p g) (v : Fin g → G.CC) (l : Fin g) :
    ∑ k, v k * G.io ((1 : Matrix (Fin g) (Fin g) ℂ_[p]) l k) = v l := by
  simp only [Matrix.one_apply, apply_ite G.io, map_one, map_zero, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem isLogDerivations_conj_semilinearAut {g : ℕ} {G : GaussField₂ p g} {γ : G.CC ≃+* G.CC} (h : IsIsometricSemilinearAut G γ) {L : Subfield G.CC} {x0 : G.CC}
    {F : Polynomial G.CC} (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F) {D : Fin g → G.CC → G.CC}
    (hD : isLogDerivations (G.ext hL) D) : isLogDerivations (G.ext (genOver_map_semilinearAut h hL)) fun i a => γ (D i (γ.symm a)) := by
  change ∀ i : Fin g, (∀ a ∈ L, D i a ∈ L) ∧ (∀ a ∈ L, ∀ b ∈ L, D i (a + b) = D i a + D i b) ∧
    (∀ a ∈ L, ∀ b ∈ L, D i (a * b) = a * D i b + b * D i a) ∧ (∀ a ∈ G.C', D i a = 0) ∧
    (∀ j, D i (G.θ j) = if i = j then G.θ j else 0) ∧ ∃ M : ℝ, ∀ a ∈ G.FF, ‖a‖ ≤ 1 → ‖D i a‖ ≤ M at hD
  have hm : ∀ a, a ∈ L.map γ.toRingHom ↔ γ.symm a ∈ L := fun a => by
    rw [Subfield.mem_map]
    refine ⟨?_, fun ha => ⟨_, ha, γ.apply_symm_apply a⟩⟩
    rintro ⟨b, hb, rfl⟩
    rwa [show γ.toRingHom b = γ b from rfl, γ.symm_apply_apply]
  obtain ⟨σ, hn, -, hθ⟩ := h
  have hθ' : ∀ j, γ.symm (G.θ j) = G.θ j := fun j => by
    apply γ.injective; rw [γ.apply_symm_apply, hθ]
  change ∀ i : Fin g, (∀ a ∈ L.map γ.toRingHom, γ (D i (γ.symm a)) ∈ L.map γ.toRingHom) ∧
    (∀ a ∈ L.map γ.toRingHom, ∀ b ∈ L.map γ.toRingHom, γ (D i (γ.symm (a + b))) = γ (D i (γ.symm a)) + γ (D i (γ.symm b))) ∧
    (∀ a ∈ L.map γ.toRingHom, ∀ b ∈ L.map γ.toRingHom, γ (D i (γ.symm (a * b))) = a * γ (D i (γ.symm b)) + b * γ (D i (γ.symm a))) ∧
    (∀ a ∈ G.C', γ (D i (γ.symm a)) = 0) ∧
    (∀ j, γ (D i (γ.symm (G.θ j))) = if i = j then G.θ j else 0) ∧
    ∃ M : ℝ, ∀ a ∈ G.FF, ‖a‖ ≤ 1 → ‖γ (D i (γ.symm a))‖ ≤ M
  intro i
  obtain ⟨d1, d2, d3, d4, d5, M, d6⟩ := hD i
  refine ⟨fun a ha => ?_, fun a ha b hb => ?_, fun a ha b hb => ?_, fun a ha => ?_, fun j => ?_, M, fun a ha h1 => ?_⟩
  · rw [hm, γ.symm_apply_apply]; exact d1 _ ((hm a).1 ha)
  · rw [map_add, d2 _ ((hm a).1 ha) _ ((hm b).1 hb), map_add]
  · rw [map_mul, d3 _ ((hm a).1 ha) _ ((hm b).1 hb), map_add, map_mul, map_mul, γ.apply_symm_apply,
      γ.apply_symm_apply]
  · rw [d4 _ (isometricSemilinearAut_mem_constants (isIsometricSemilinearAut_symm ⟨σ, hn, by assumption, hθ⟩) a ha), map_zero]
  · rw [hθ', d5]
    split_ifs
    · exact hθ j
    · exact map_zero γ
  · rw [hn]
    refine d6 _ (isometricSemilinearAut_mem_FF (isIsometricSemilinearAut_symm ⟨σ, hn, by assumption, hθ⟩) a ha) ?_
    have := hn (γ.symm a)
    rw [γ.apply_symm_apply] at this
    rw [← this]; exact h1

end
end AbsoluteGrothendieck.CrossedProductTowers.OM
