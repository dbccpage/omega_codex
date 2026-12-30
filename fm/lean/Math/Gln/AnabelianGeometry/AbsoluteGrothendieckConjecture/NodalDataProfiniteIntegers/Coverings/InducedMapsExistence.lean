import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.Coverings.MapToWreathProduct

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open Topology Filter
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag CuspidalGraphOfGroups)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups PresAll)
noncomputable section
variable {F Q : Type} [Group F] [Group Q] {k n : ℕ} {G : CuspidalGraphOfGroups F k n} {π : F →* Q} {V K : Type} (X : coveringWithSections G π V K)
  {P : Type} [Group P] {Φ : V → F → P} {s : K → P}

theorem induced_wreathProd_maps_compatible (hR : ∀ e : Fin k, G.t e * G.y (Sum.inl (e, false)) * (G.t e)⁻¹ * G.y (Sum.inl (e, true)) = 1)
    (hm : ∀ u : V, ∀ a ∈ X.E u, ∀ b ∈ X.E u, Φ u (a * b) = Φ u a * Φ u b)
    (C : ∀ v : Fin (G.r + 1), G.D v →* wreathProd₂ Q P) (a : Fin k → Q → P)
    (hC : ∀ (v : Fin (G.r + 1)) (d : G.D v), (C v d).r = π d ∧
      ∀ (u : V) (f : F), X.pv u = v → (X.fv u)⁻¹ * f ∈ G.D v →
        (C v d).a (π f) = Φ u (X.ρ v (π f) * d * (X.ρ v (π (f * d)))⁻¹))
    (ha : ∀ e : K, ∀ τ ∈ X.L e, a (X.pe e) (π τ) =
      Φ (X.vt e) (X.ρ (G.vt (X.pe e)) (π τ) * τ⁻¹) * s e * Φ (X.vo e) ((X.T e)⁻¹ * τ * G.t (X.pe e) *
        (X.ρ (G.vo (X.pe e)) (π ((X.T e)⁻¹ * τ * G.t (X.pe e))))⁻¹)) :
    G.Cmp C fun e => ⟨a e, π (G.t e)⟩ := by
  intro e
  let y0 : G.D (G.vo e) := G.yD (Sum.inl (e, false))
  let y1 : G.D (G.vt e) := G.yD (Sum.inl (e, true))
  have r0 : G.t e * y0 = (G.c e)⁻¹ * G.t e := by
    rw [← mul_inv_eq_iff_eq_mul, ← mul_eq_one_iff_eq_inv]
    exact hR e
  have r1 : ((y1⁻¹ : G.D (G.vt e)) : F) = (G.c e)⁻¹ := rfl
  have h0 : (y0 : F) ∈ G.D (G.vo e) := y0.2
  suffices h : (⟨a e, π (G.t e)⟩ : wreathProd₂ Q P) * C (G.vo e) y0 = C (G.vt e) y1⁻¹ * ⟨a e, π (G.t e)⟩ by
    change _ * C (G.vo e) y0 * _ * C (G.vt e) y1 = 1
    rw [h, map_inv]
    group
  ext x
  · obtain ⟨e', rfl, τ, hτ, rfl⟩ := X.l3 e x
    have hτ2 := X.l2 e' τ hτ
    obtain ⟨m1, m2⟩ := X.l1 e' τ hτ
    obtain ⟨m3, m4⟩ := X.l1 e' _ hτ2
    have e1 : π τ * π (G.t (X.pe e')) = π ((X.T e')⁻¹ * τ * G.t (X.pe e')) := by simp [X.hT]
    have e2 : (X.T e')⁻¹ * τ * G.t (X.pe e') * y0 = (X.T e')⁻¹ * (τ * (G.c (X.pe e'))⁻¹) * G.t (X.pe e') := by
      rw [mul_assoc, r0]; group
    rw [wreathProd_mul_left, wreathProd_mul_left, (hC _ y1⁻¹).1, r1, ← map_mul π τ (G.c _)⁻¹]
    dsimp only
    have n1 := (covering_vertex_eq_and_section_mem X (X.ht e') m1).2
    have n2 := (covering_vertex_eq_and_section_mem X (X.ho e') m2).2
    have t1 := covering_vertexMap_mul_of_quotients X hm (X.ht e') (f := X.ρ (G.vt (X.pe e')) (π τ) * (G.c (X.pe e'))⁻¹)
      (c := X.ρ (G.vt (X.pe e')) (π τ) * τ⁻¹) (by rw [← mul_assoc]; exact mul_mem n1 (y1⁻¹).2)
      (covering_vertex_eq_and_section_mem X (X.ht e') m3).2 m3 (by simp [X.hρ]) (X.hρ _ _) rfl rfl (by group)
    have t2 := covering_vertexMap_mul_of_quotients X hm (X.ho e') (f' := X.ρ (G.vo (X.pe e')) (π ((X.T e')⁻¹ * τ * G.t (X.pe e'))) * y0)
      (a := (X.T e')⁻¹ * τ * G.t (X.pe e') * (X.ρ (G.vo (X.pe e')) (π ((X.T e')⁻¹ * τ * G.t (X.pe e'))))⁻¹) m4
      (by rw [← mul_assoc]; exact mul_mem n2 h0)
      (covering_vertex_eq_and_section_mem X (X.ho e') m4).2 (by rw [← e2, map_mul, map_mul _ (X.ρ _ _), X.hρ])
      (by rw [X.hρ, ← e2, map_mul, X.hρ, ← map_mul]) (by rw [← e2]; group) rfl rfl
    rw [e1, ha e' τ hτ, ha e' _ hτ2, (hC _ y0).2 _ _ (X.ho e') m2, (hC _ y1⁻¹).2 _ _ (X.ht e') m1, r1, e2,
      ← t1, ← t2]
    simp only [mul_assoc]
  · rw [wreathProd_mul_right, wreathProd_mul_right, (hC _ y0).1, (hC _ y1⁻¹).1, r1, ← map_mul, ← map_mul, r0]

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
