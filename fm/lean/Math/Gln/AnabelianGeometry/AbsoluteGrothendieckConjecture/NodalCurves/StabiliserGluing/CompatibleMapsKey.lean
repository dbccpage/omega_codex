import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.StabiliserGluing.Uniqueness

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ E E' : Type} [Group Γ] [Group E] [Group E'] {π : E →* Γ} {π' : E' →* Γ} {k n : ℕ}

structure ex_Dat (G : CuspidalGraphOfGroups π.ker k n) (B : Subgroup E) (A : Fin (G.r + 1) → Subgroup E)
    (Θ : ∀ v : Fin (G.r + 1), A v →* E')
    (ψ : π.ker →* π'.ker) : Prop where
  ker : π.ker ≤ B
  le : ∀ v : Fin (G.r + 1), A v ≤ B
  dec : ∀ (v : Fin (G.r + 1)) (x : E), x ∈ B → ∃ (f : π.ker) (γ : A v), x = f * γ
  mem : ∀ (v : Fin (G.r + 1)) (a : π.ker), a ∈ G.D v → (a : E) ∈ A v
  ovr : ∀ (v : Fin (G.r + 1)) (γ : A v), π' (Θ v γ) = π γ
  res : ∀ (v : Fin (G.r + 1)) (a : π.ker) (γ : A v), (γ : E) = a → Θ v γ = ψ a
  edge₄ : ∀ (e : Fin k) (x : E), x ∈ B → ∃ (f : π.ker) (γ : A (G.vt e)) (η : A (G.vo e)), x = f * γ ∧
    (η : E) = (G.t e : E)⁻¹ * γ * G.t e ∧ Θ _ γ = ψ (G.t e) * Θ _ η * (ψ (G.t e) : E')⁻¹

variable {G : CuspidalGraphOfGroups π.ker k n} {B : Subgroup E} {A : Fin (G.r + 1) → Subgroup E} {Θ : ∀ v : Fin (G.r + 1), A v →* E'}
  {ψ : π.ker →* π'.ker}

def ex_Y (Θ : ∀ v : Fin (G.r + 1), A v →* E') (ψ : π.ker →* π'.ker) (v : Fin (G.r + 1)) (x : E) (y : E') : Prop :=
  ∃ (f : π.ker) (γ : A v), x = f * γ ∧ y = ψ f * Θ v γ

theorem ex_Y_uniq (h : ex_Dat G B A Θ ψ) {v : Fin (G.r + 1)} {x : E} {y y1 : E'} (h0 : ex_Y Θ ψ v x y)
    (h1 : ex_Y Θ ψ v x y1) : y = y1 := by
  obtain ⟨f, γ, e0, rfl⟩ := h0
  obtain ⟨f1, γ1, e1, rfl⟩ := h1
  have h2 := h.res v (f1⁻¹ * f) (γ1 * γ⁻¹) (by
    change (γ1 : E) * (γ : E)⁻¹ = (f1 : E)⁻¹ * f
    rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← e1, e0, mul_inv_cancel_right])
  rw [map_mul, map_inv, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv] at h2
  rw [mul_inv_eq_iff_eq_mul.1 h2]; group

theorem ex_Y_ex (h : ex_Dat G B A Θ ψ) (v : Fin (G.r + 1)) (x : B) : ∃ y : E', ex_Y Θ ψ v x y := by
  obtain ⟨f, γ, e0⟩ := h.dec v x x.2
  exact ⟨_, f, γ, e0, rfl⟩

theorem ex_Y_pi (h : ex_Dat G B A Θ ψ) {v : Fin (G.r + 1)} {x : E} {y : E'} (h0 : ex_Y Θ ψ v x y) :
    π' y = π x := by
  obtain ⟨f, γ, rfl, rfl⟩ := h0
  rw [map_mul, map_mul, h.ovr, (ψ f).2, f.2]

theorem ex_Y_D (h : ex_Dat G B A Θ ψ) {v : Fin (G.r + 1)} {x : E} {y : E'} (h0 : ex_Y Θ ψ v x y) {d : π.ker}
    (hd : d ∈ G.D v) : (ψ (MulAut.conjNormal x d) : E') = y * ψ d * y⁻¹ := by
  obtain ⟨f, γ, rfl, rfl⟩ := h0
  have h1 := h.res v d ⟨d, h.mem v d hd⟩ rfl
  have h2 := h.res v (MulAut.conjNormal (γ : E) d) (γ * ⟨d, h.mem v d hd⟩ * γ⁻¹) rfl
  have h3 : MulAut.conjNormal ((f : E) * γ) d = f * MulAut.conjNormal (γ : E) d * f⁻¹ := by
    rw [map_mul]; rfl
  rw [map_mul, map_mul, map_inv, h1] at h2
  rw [h3, map_mul, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, ← h2]; group

theorem ex_Y_t (h : ex_Dat G B A Θ ψ) {e : Fin k} {x : E} (hx : x ∈ B) {y y1 : E'} (h0 : ex_Y Θ ψ (G.vt e) x y)
    (h1 : ex_Y Θ ψ (G.vo e) x y1) : (ψ (MulAut.conjNormal x (G.t e)) : E') = y * ψ (G.t e) * y1⁻¹ := by
  obtain ⟨f, γ, η, e0, e1, e2⟩ := h.edge₄ e x hx
  have hγ : (γ : E) = G.t e * η * (G.t e : E)⁻¹ := by rw [e1]; group
  have a0 := ex_Y_uniq h h0 ⟨f, γ, e0, rfl⟩
  have a1 := ex_Y_uniq h h1 ⟨f * G.t e * (MulAut.conjNormal (η : E) (G.t e))⁻¹, η, by
    rw [e0, hγ, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, MulAut.conjNormal_apply]; group, rfl⟩
  have h3 : MulAut.conjNormal x (G.t e) =
      f * G.t e * (f * G.t e * (MulAut.conjNormal (η : E) (G.t e))⁻¹)⁻¹ := Subtype.ext (by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, MulAut.conjNormal_apply]
    rw [e0, hγ]; group)
  rw [h3, a0, a1, e2, map_mul ψ (f * G.t e), map_inv, map_mul ψ f, Subgroup.coe_mul, Subgroup.coe_mul,
    Subgroup.coe_inv]
  group

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
