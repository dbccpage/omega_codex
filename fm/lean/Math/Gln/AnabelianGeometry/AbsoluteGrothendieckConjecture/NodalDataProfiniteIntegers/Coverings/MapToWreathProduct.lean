import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.Coverings.InducedMapsUniqueness

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open Topology Filter
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag CuspidalGraphOfGroups)
noncomputable section
variable {F Q : Type} [Group F] [Group Q] {k n : ℕ} {G : CuspidalGraphOfGroups F k n} {π : F →* Q} {V K : Type} (X : coveringWithSections G π V K)
  {P : Type} [Group P] {Φ : V → F → P} {s : K → P}

theorem covering_vertexMap_mul_of_quotients (hm : ∀ u : V, ∀ a ∈ X.E u, ∀ b ∈ X.E u, Φ u (a * b) = Φ u a * Φ u b)
    {v : Fin (G.r + 1)} {u : V} (hv : X.pv u = v) {f f' f'' a b c : F} (h : (X.fv u)⁻¹ * f ∈ G.D v)
    (h' : (X.fv u)⁻¹ * f' ∈ G.D v) (h'' : (X.fv u)⁻¹ * f'' ∈ G.D v) (e : π f = π f') (e' : π f' = π f'')
    (ha : a = f * f'⁻¹) (hb : b = f' * f''⁻¹) (hc : c = f * f''⁻¹) : Φ u a * Φ u b = Φ u c := by
  rw [ha, hb, hc, ← hm u _ (mul_inv_mem_covering_vertexGroup X hv h h' e) _ (mul_inv_mem_covering_vertexGroup X hv h' h'' e')]
  congr 1
  group

theorem exists_vertex_hom_wreathProd [TopologicalSpace F] [IsTopologicalGroup F] [Finite Q] (hπ : IsLocallyConstant π)
    (hm : ∀ u : V, ∀ a ∈ X.E u, ∀ b ∈ X.E u, Φ u (a * b) = Φ u a * Φ u b)
    (h1 : ∀ u : V, ∀ᶠ a in 𝓝 (1 : F), a ∈ X.E u → Φ u a = 1) (v : Fin (G.r + 1)) :
    ∃ C : G.D v →* wreathProd₂ Q P, IsLocallyConstant C ∧ ∀ d : G.D v, (C d).r = π d ∧
      ∀ (u : V) (f : F), X.pv u = v → (X.fv u)⁻¹ * f ∈ G.D v →
        (C d).a (π f) = Φ u (X.ρ v (π f) * d * (X.ρ v (π (f * d)))⁻¹) := by
  have k : ∀ (x : Q) (d : G.D v), (X.fv (X.w v x))⁻¹ * (X.ρ v x * d) ∈ G.D v := fun x d => by
    rw [← mul_assoc]; exact mul_mem (X.hi v x) d.2
  have k' : ∀ (x : Q) (d : G.D v), π (X.ρ v x * d) = x * π d := fun x d => by rw [map_mul, X.hρ]
  obtain ⟨C, c1, c2⟩ := exists_induced_hom_wreathProd (G.D v).subtype continuous_subtype_val π hπ (X.ρ v) (fun x => X.E (X.w v x))
    (fun x => Φ (X.w v x)) (fun x => hm _)
    (fun x d => by
      have k2 := (covering_vertex_eq_and_section_mem X (X.hw v x) (k x d)).2
      rw [k'] at k2
      exact mul_inv_mem_covering_vertexGroup X (X.hw v x) (k x d) k2 ((k' x d).trans (X.hρ _ _).symm))
    (fun x d => by
      have k2 := (covering_vertex_eq_and_section_mem X (X.hw v x) (k x d)).1
      rw [k'] at k2
      exact ⟨congrArg X.E k2, congrArg Φ k2⟩) fun x => h1 _
  refine ⟨C, c1, fun d => ⟨(c2 d).1, fun u f hu hf => ?_⟩⟩
  rw [(c2 d).2, (covering_vertex_eq_and_section_mem X hu hf).1, map_mul]
  rfl

theorem exists_edge_component_wreathProd (hm : ∀ u : V, ∀ a ∈ X.E u, ∀ b ∈ X.E u, Φ u (a * b) = Φ u a * Φ u b)
    (hc : ∀ e : K, ∀ τ ∈ X.L e, ∀ τ' ∈ X.L e, π τ = π τ' →
      Φ (X.vt e) (τ * τ'⁻¹) * s e = s e * Φ (X.vo e) ((X.T e)⁻¹ * (τ * τ'⁻¹) * X.T e)) :
    ∃ a : Fin k → Q → P, ∀ e : K, ∀ τ ∈ X.L e, a (X.pe e) (π τ) =
      Φ (X.vt e) (X.ρ (G.vt (X.pe e)) (π τ) * τ⁻¹) * s e * Φ (X.vo e) ((X.T e)⁻¹ * τ * G.t (X.pe e) *
        (X.ρ (G.vo (X.pe e)) (π ((X.T e)⁻¹ * τ * G.t (X.pe e))))⁻¹) := by
  choose E hE τ hτ hx using X.l3
  refine ⟨fun e x => Φ (X.vt (E e x)) (X.ρ (G.vt (X.pe (E e x))) (π (τ e x)) * (τ e x)⁻¹) * s (E e x) *
    Φ (X.vo (E e x)) ((X.T (E e x))⁻¹ * τ e x * G.t (X.pe (E e x)) *
        (X.ρ (G.vo (X.pe (E e x))) (π ((X.T (E e x))⁻¹ * τ e x * G.t (X.pe (E e x)))))⁻¹), fun e σ hσ => ?_⟩
  have e1 := X.l4 _ e (hE (X.pe e) (π σ)) _ (hτ _ _) σ hσ (hx _ _)
  have e2 := hτ (X.pe e) (π σ)
  have e3 := hx (X.pe e) (π σ)
  dsimp only
  generalize τ (X.pe e) (π σ) = σ' at e2 e3
  rw [e1] at e2 ⊢
  have e4 : π ((X.T e)⁻¹ * σ' * G.t (X.pe e)) = π ((X.T e)⁻¹ * σ * G.t (X.pe e)) := by simp [e3]
  rw [e3, e4, ← covering_vertexMap_mul_of_quotients X hm (X.ht e) (covering_vertex_eq_and_section_mem X (X.ht e) (X.l1 e σ hσ).1).2 (X.l1 e σ hσ).1 (X.l1 e σ' e2).1
    (X.hρ _ _) e3.symm rfl rfl rfl, mul_assoc _ _ (s e), hc e σ hσ σ' e2 e3.symm, mul_assoc, mul_assoc,
    covering_vertexMap_mul_of_quotients X hm (X.ho e) (X.l1 e σ hσ).2 (X.l1 e σ' e2).2 (covering_vertex_eq_and_section_mem X (X.ho e) (X.l1 e σ hσ).2).2 e4.symm
      (e4.trans (X.hρ _ _).symm) (by group) rfl rfl]
  simp only [mul_assoc]

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
