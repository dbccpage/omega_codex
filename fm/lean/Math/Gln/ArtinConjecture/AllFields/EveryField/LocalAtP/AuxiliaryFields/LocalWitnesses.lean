import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.AuxiliaryFields.Defs
open ArtinSoluble ArtinAllFields.Gal Filter
open scoped Classical
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.AuxiliaryFields
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime]

theorem sigma_ne_zero_of_eps_eq {D : Setting p} (x : D.K.G) (e : (eps p x : ℤ_[p]) = 1 + p ^ D.a) : D.K.σ x ≠ 0 := by
  have e : (D.K.ε x : ℤ_[p]) = 1 + D.K.q * 1 := e.trans (by simp [Setting.q_eq])
  have k : _ = 1 + D.K.q * D.K.dε x :=
    Classical.epsilon_spec (p := fun c => (D.K.ε x : ℤ_[p]) = 1 + D.K.q * c) ⟨1, e⟩
  have := mul_left_cancel₀ (by simp [Setting.q_eq, NeZero.ne p]) (add_left_cancel (k.symm.trans e))
  show PadicInt.toZMod (D.K.dε x) ≠ 0
  rw [this, map_one]
  exact one_ne_zero

theorem mem_K_of_D {D₁ D' : Setting p} (hD : ∃ h : D₁.IsExt D'.F, D' = D₁.extend h) {w : Place p}
    (hw : w ∈ pPlaces p) {x : 𝔾 p} (hx : x ∈ w.D) (hF : x ∈ D₁.F) : x ∈ D'.K.G := by
  obtain ⟨h, -⟩ := hD
  obtain ⟨g, -, rfl⟩ := D₁.B.exists_place hw
  obtain ⟨s, rfl⟩ := D₁.B.mem_D.1 hx
  exact D'.L_le_K (D'.split hw ⟨hx, h.split g s hF⟩)

end ArtinAllFields.EF.LocalAtP.AuxiliaryFields
