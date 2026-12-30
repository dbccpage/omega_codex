import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.Coverings.TreeConnected

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open Topology Filter
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag CuspidalGraphOfGroups)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups PresAll)
noncomputable section
variable {F Q : Type} [Group F] [Group Q] {k n : ℕ}

structure coveringWithSections (G : CuspidalGraphOfGroups F k n) (π : F →* Q) (V K : Type) where
  pv : V → Fin (G.r + 1)
  fv : V → F
  E : V → Subgroup F
  pe : K → Fin k
  vt : K → V
  vo : K → V
  T : K → F
  L : K → Set F
  w : Fin (G.r + 1) → Q → V
  ρ : Fin (G.r + 1) → Q → F
  hE : ∀ (u : V) (g : F), g ∈ E u ↔ π g = 1 ∧ (fv u)⁻¹ * g * fv u ∈ G.D (pv u)
  hw : ∀ (v : Fin (G.r + 1)) (x : Q), pv (w v x) = v
  hρ : ∀ (v : Fin (G.r + 1)) (x : Q), π (ρ v x) = x
  hi : ∀ (v : Fin (G.r + 1)) (x : Q), (fv (w v x))⁻¹ * ρ v x ∈ G.D v
  hu : ∀ (u : V) (f : F), (fv u)⁻¹ * f ∈ G.D (pv u) → w (pv u) (π f) = u
  ht : ∀ e : K, pv (vt e) = G.vt (pe e)
  ho : ∀ e : K, pv (vo e) = G.vo (pe e)
  hT : ∀ e : K, π (T e) = 1
  l1 : ∀ e : K, ∀ τ ∈ L e, (fv (vt e))⁻¹ * τ ∈ G.D (G.vt (pe e)) ∧
    (fv (vo e))⁻¹ * ((T e)⁻¹ * τ * G.t (pe e)) ∈ G.D (G.vo (pe e))
  l2 : ∀ e : K, ∀ τ ∈ L e, τ * (G.c (pe e))⁻¹ ∈ L e
  l3 : ∀ (e : Fin k) (x : Q), ∃ e' : K, pe e' = e ∧ ∃ τ ∈ L e', π τ = x
  l4 : ∀ e e' : K, pe e = pe e' → ∀ τ ∈ L e, ∀ τ' ∈ L e', π τ = π τ' → e = e'
  l5 : ∀ e : K, (L e).Nonempty

variable {G : CuspidalGraphOfGroups F k n} {π : F →* Q} {V K : Type} (X : coveringWithSections G π V K)

theorem mul_inv_mem_covering_vertexGroup {v : Fin (G.r + 1)} {u : V} (hv : X.pv u = v) {f f' : F} (h : (X.fv u)⁻¹ * f ∈ G.D v)
    (h' : (X.fv u)⁻¹ * f' ∈ G.D v) (e : π f = π f') : f * f'⁻¹ ∈ X.E u := by
  subst hv
  refine (X.hE u _).2 ⟨by rw [map_mul, map_inv, e, mul_inv_cancel], ?_⟩
  simpa [mul_assoc] using mul_mem h (inv_mem h')

theorem covering_vertex_eq_and_section_mem {v : Fin (G.r + 1)} {u : V} (hv : X.pv u = v) {f : F} (h : (X.fv u)⁻¹ * f ∈ G.D v) :
    X.w v (π f) = u ∧ (X.fv u)⁻¹ * X.ρ v (π f) ∈ G.D v := by
  subst hv
  have k := X.hi (X.pv u) (π f)
  rw [X.hu u f h] at k
  exact ⟨X.hu u f h, k⟩

theorem induced_maps_covering_unique [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [TotallyDisconnectedSpace F]
    (hG : PresAll G)
    (hR : ∀ e : Fin k, G.t e * G.y (Sum.inl (e, false)) * (G.t e)⁻¹ * G.y (Sum.inl (e, true)) = 1)
    (hπ : IsLocallyConstant π) {P : Type} [Group P] [Finite P] (ψ ψ' : F → P) (r : V → P) (u0 : V)
    (hm : ∀ a b : F, π a = 1 → π b = 1 → ψ (a * b) = ψ a * ψ b)
    (hm' : ∀ a b : F, π a = 1 → π b = 1 → ψ' (a * b) = ψ' a * ψ' b)
    (h1 : ∀ᶠ a in 𝓝 (1 : F), π a = 1 → ψ a = 1) (h1' : ∀ᶠ a in 𝓝 (1 : F), π a = 1 → ψ' a = 1)
    (hv : ∀ u : V, ∀ g ∈ X.E u, ψ' g = r u * ψ g * (r u)⁻¹)
    (he : ∀ e : K, ψ' (X.T e) = r (X.vt e) * ψ (X.T e) * (r (X.vo e))⁻¹) (h0 : r u0 = 1) :
    (∀ g : F, π g = 1 → ψ' g = ψ g) ∧ ∀ u : V, r u = 1 := by
  let b : Fin (G.r + 1) → F → P := fun v f =>
    ψ' (f * (X.ρ v (π f))⁻¹) * r (X.w v (π f)) * (ψ (f * (X.ρ v (π f))⁻¹))⁻¹
  have key : ∀ (v : Fin (G.r + 1)) (u : V) (f g f' : F), X.pv u = v → (X.fv u)⁻¹ * f ∈ G.D v → π g = 1 →
      f' = g * f → b v f' = ψ' g * r u * (ψ g)⁻¹ := by
    rintro v u f g _ hv' hf hg rfl
    obtain ⟨e1, e2⟩ := covering_vertex_eq_and_section_mem X hv' hf
    have e3 := mul_inv_mem_covering_vertexGroup X hv' hf e2 (X.hρ _ _).symm
    have e4 := ((X.hE _ _).1 e3).1
    simp only [b, map_mul, hg, one_mul]
    rw [e1, mul_assoc g, hm _ _ hg e4, hm' _ _ hg e4, hv u _ e3]
    group
  have hg : ∀ (v : Fin (G.r + 1)) (f : F), π (f * (X.ρ v (π f))⁻¹) = 1 := fun v f => by simp [X.hρ]
  have hc := invariant_function_on_tree_const hG hR b (by
      filter_upwards [h1, h1', eventually_eq_one_of_isLocallyConstant π hπ] with m m1 m2 m3 v f
      rw [key v _ _ (m * (f * (X.ρ v (π f))⁻¹)) _ (X.hw v (π f)) (X.hi v (π f)) (by rw [map_mul, m3, hg, one_mul])
        (by group), hm _ _ m3 (hg v f), hm' _ _ m3 (hg v f), m1 m3, m2 m3, one_mul, one_mul])
    (fun v f d hd => key v _ (X.ρ v (π f) * d) _ _ (X.hw v (π f))
      (by rw [← mul_assoc]; exact mul_mem (X.hi v _) hd) (hg v f) (by group))
    (fun e f => by
      obtain ⟨e', rfl, τ, hτ, e1⟩ := X.l3 e (π f)
      have g1 : π (f * τ⁻¹) = 1 := by simp [e1]
      rw [key _ _ τ (f * τ⁻¹) f (X.ht e') (X.l1 e' τ hτ).1 g1 (by group),
        key _ _ _ (f * τ⁻¹ * X.T e') _ (X.ho e') (X.l1 e' τ hτ).2 (by rw [map_mul, g1, X.hT, one_mul]) (by group),
        hm _ _ g1 (X.hT e'), hm' _ _ g1 (X.hT e'), he]
      group)
  have k2 : ∀ (u : V) (g : F), π g = 1 → ψ' g * r u * (ψ g)⁻¹ = b 0 1 := fun u g hg => by
    rw [← hc (X.pv u) (g * X.fv u)]
    exact (key _ u (X.fv u) g _ rfl (by simp) hg rfl).symm
  have o1 : ψ 1 = 1 := h1.self_of_nhds (map_one π)
  have o2 : ψ' 1 = 1 := h1'.self_of_nhds (map_one π)
  have k3 : b 0 1 = 1 := by rw [← k2 u0 1 (map_one π), o1, o2, h0]; simp
  refine ⟨fun g hg => ?_, fun u => ?_⟩
  · have := k2 u0 g hg
    rwa [k3, h0, mul_one, mul_inv_eq_one] at this
  · simpa [k3, o1, o2] using k2 u 1 (map_one π)

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
