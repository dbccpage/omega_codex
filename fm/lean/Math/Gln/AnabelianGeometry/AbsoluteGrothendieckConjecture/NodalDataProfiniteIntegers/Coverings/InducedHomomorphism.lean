import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.Coverings.InducedMapsExistence

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open Topology Filter
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag CuspidalGraphOfGroups)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups PresAll)
noncomputable section
variable {F Q : Type} [Group F] [Group Q] {k n : ℕ} {G : CuspidalGraphOfGroups F k n} {π : F →* Q} {V K : Type} (X : coveringWithSections G π V K)
  {P : Type} [Group P] {Φ : V → F → P} {s : K → P}

theorem exists_induced_hom_of_covering [TopologicalSpace F] [IsTopologicalGroup F] [Finite Q] [Finite P] (hG : PresAll G)
    (hR : ∀ e : Fin k, G.t e * G.y (Sum.inl (e, false)) * (G.t e)⁻¹ * G.y (Sum.inl (e, true)) = 1)
    (hπ : IsLocallyConstant π)
    (hm : ∀ u : V, ∀ a ∈ X.E u, ∀ b ∈ X.E u, Φ u (a * b) = Φ u a * Φ u b)
    (h1 : ∀ u : V, ∀ᶠ a in 𝓝 (1 : F), a ∈ X.E u → Φ u a = 1)
    (hc : ∀ e : K, ∀ τ ∈ X.L e, ∀ τ' ∈ X.L e, π τ = π τ' →
      Φ (X.vt e) (τ * τ'⁻¹) * s e = s e * Φ (X.vo e) ((X.T e)⁻¹ * (τ * τ'⁻¹) * X.T e)) :
    ∃ (ψ : F → P) (q : V → P), IsLocallyConstant ψ ∧ (∀ a b : F, π a = 1 → ψ (a * b) = ψ a * ψ b) ∧
      (∀ u : V, ∀ g ∈ X.E u, ψ g = q u * Φ u g * (q u)⁻¹) ∧
      ∀ e : K, ψ (X.T e) = q (X.vt e) * s e * (q (X.vo e))⁻¹ := by
  choose C c1 hC using exists_vertex_hom_wreathProd X hπ hm h1
  obtain ⟨a, ha⟩ := exists_edge_component_wreathProd X hm hc
  obtain ⟨⟨Ψ, q⟩, ⟨p1, p2, p3⟩, -⟩ := hG _ C _ c1 (induced_wreathProd_maps_compatible X hR hm C a hC ha)
  dsimp only at p1 p2 p3
  obtain ⟨s1, s2, s3⟩ := compatible_and_over_restrict hR π hπ
  have rh : ∀ w : wreathProd₂ Q P, wreathProdRightHom w = w.r := fun w => rfl
  obtain ⟨u1, u2⟩ := induced_hom_unique_up_to_conj hG _ _ s1 s2 π (wreathProdRightHom.comp Ψ) _ (fun v => (q v).r) hπ (p1.comp wreathProdRightHom) s3
    ⟨fun v d => by simpa [rh, (hC v d).1] using congrArg wreathProd₂.r (p3.1 v d),
      fun e => by simpa [rh] using congrArg wreathProd₂.r (p3.2 e)⟩
  have hr : ∀ g : F, (Ψ g).r = π g := fun g => by simpa [rh, p2] using (u1 g).symm
  have hq : ∀ v : Fin (G.r + 1), (q v).r = 1 := fun v => by simpa [p2] using (u2 v).symm
  have hΨ : ∀ a b : F, (Ψ (a * b)).a 1 = (Ψ a).a 1 * (Ψ b).a (π a) := fun a b => by simp [hr]
  let Z : Fin (G.r + 1) → V → F → P := fun v u f => (Ψ f).a 1 * (q v).a (π f) * Φ u (X.ρ v (π f) * f⁻¹)
  have z1 : ∀ (v : Fin (G.r + 1)) (u : V) (f : F), X.pv u = v → (X.fv u)⁻¹ * f ∈ G.D v →
      Z v u f = Z (X.pv u) u (X.fv u) := by
    rintro _ u f rfl hf
    obtain ⟨d, rfl⟩ : ∃ d : G.D (X.pv u), f = X.fv u * d := ⟨⟨_, hf⟩, by simp⟩
    have h0 : (X.fv u)⁻¹ * X.fv u ∈ G.D (X.pv u) := by simp
    have t := covering_vertexMap_mul_of_quotients X hm rfl (f := X.ρ _ (π (X.fv u)) * d) (by rw [← mul_assoc]; exact mul_mem (covering_vertex_eq_and_section_mem X rfl h0).2 d.2)
      (covering_vertex_eq_and_section_mem X rfl hf).2 hf (by simp [X.hρ]) (X.hρ _ _) rfl rfl
      (show X.ρ (X.pv u) (π (X.fv u)) * (X.fv u)⁻¹ = _ by group)
    simp only [Z]
    rw [hΨ, p3.1, wreathProd_mul_left, wreathProd_mul_left, wreathProd_inv_left, wreathProd_mul_right, hq, (hC _ d).1, mul_one, (hC _ d).2 u _ rfl h0, ← t]
    simp [mul_assoc]
  have o1 : ∀ u : V, Φ u 1 = 1 := fun u => (h1 u).self_of_nhds (one_mem _)
  refine ⟨fun g => (Ψ g).a 1, fun u => Z (X.pv u) u (X.fv u), p1.comp fun w => w.a 1,
    fun a b h => (hΨ a b).trans (by rw [h]), fun u g hg => ?_, fun e => ?_⟩
  · obtain ⟨g1, g2⟩ := (X.hE u g).1 hg
    have h0 : (X.fv u)⁻¹ * X.fv u ∈ G.D (X.pv u) := by simp
    rw [mul_assoc] at g2
    have e := z1 _ u _ rfl g2
    have e' : π (g * X.fv u) = π (X.fv u) := by rw [map_mul, g1, one_mul]
    have t := covering_vertexMap_mul_of_quotients X hm rfl (covering_vertex_eq_and_section_mem X rfl h0).2 g2 h0 ((X.hρ _ _).trans e'.symm) e' rfl
      (show g = _ by group) rfl
    dsimp only
    rw [eq_mul_inv_iff_mul_eq]
    conv_rhs => rw [← e]
    simp only [Z]
    rw [hΨ, g1, e', ← t]
    simp [mul_assoc]
  · obtain ⟨τ, hτ⟩ := X.l5 e
    obtain ⟨m1, m2⟩ := X.l1 e τ hτ
    have e1 : π τ * π (G.t (X.pe e)) = π ((X.T e)⁻¹ * τ * G.t (X.pe e)) := by simp [X.hT]
    have t := covering_vertexMap_mul_of_quotients X hm (X.ho e) m2 (covering_vertex_eq_and_section_mem X (X.ho e) m2).2 m2 (X.hρ _ _).symm (X.hρ _ _) rfl rfl
      (mul_inv_cancel _).symm
    have e2 := hΨ τ (G.t (X.pe e))
    rw [show τ * G.t (X.pe e) = X.T e * ((X.T e)⁻¹ * τ * G.t (X.pe e)) by group, hΨ, X.hT, p3.2,
      wreathProd_mul_left, wreathProd_mul_left, wreathProd_inv_left, wreathProd_mul_right, hq, hq] at e2
    simp only [mul_one, one_mul, inv_one] at e2
    rw [ha e τ hτ, e1] at e2
    rw [o1, mul_eq_one_iff_eq_inv] at t
    dsimp only
    rw [← z1 _ _ _ (X.ht e) m1, ← z1 _ _ _ (X.ho e) m2, eq_mul_inv_of_mul_eq e2, t]
    simp only [Z]
    group

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
