import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.FunctorialityStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.NormalisersFlags

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
noncomputable section

theorem exists_equiv_of_rel_total_unique {A B : Type} (R : A → B → Prop) (h1 : ∀ a : A, ∃ b : B, R a b) (h2 : ∀ b : B, ∃ a : A, R a b)
    (u1 : ∀ (a : A) (b b' : B), R a b → R a b' → b = b') (u2 : ∀ (a a' : A) (b : B), R a b → R a' b → a = a') :
    ∃ e : A ≃ B, ∀ a : A, R a (e a) := by
  choose f hf using h1
  choose g hg using h2
  exact ⟨⟨f, g, fun a => u2 _ _ _ (hg _) (hf a), fun b => u1 _ _ _ (hf _) (hg b)⟩, hf⟩

variable {F F' : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] {k n k' n' : ℕ}

def mapsOntoConjugate (φ : F ≃* F') (g : F') (A : Subgroup F) (B : Subgroup F') : Prop :=
  ∀ d : F, d ∈ A ↔ g⁻¹ * φ d * g ∈ B

def flagsCorrespond (G : CuspidalGraphOfGroups F k n) (G' : CuspidalGraphOfGroups F' k' n') (φ : F ≃* F') (b : GraphFlag k n) (b' : GraphFlag k' n') : Prop :=
  ∃ g : F', mapsOntoConjugate φ g (G.D (G.vx b)) (G'.D (G'.vx b')) ∧ Cyc (g⁻¹ * φ (G.y b) * g) = Cyc (G'.y b')

omit [TopologicalSpace F] [IsTopologicalGroup F] [TopologicalSpace F'] [IsTopologicalGroup F'] in
theorem mapsOntoConjugate_symm {φ : F ≃* F'} {g : F'} {A : Subgroup F} {B : Subgroup F'} (h : mapsOntoConjugate φ g A B) :
    mapsOntoConjugate φ.symm (φ.symm g⁻¹) B A := by
  intro d
  rw [h]
  simp only [map_mul, map_inv, MulEquiv.apply_symm_apply]
  rw [show g⁻¹ * (g⁻¹⁻¹ * d * g⁻¹) * g = d by group]

omit [TopologicalSpace F] [IsTopologicalGroup F] [TopologicalSpace F'] [IsTopologicalGroup F'] in
theorem mapsOntoConjugate_mul {φ : F ≃* F'} {g s : F'} {A : Subgroup F} {B : Subgroup F'} (h : mapsOntoConjugate φ g A B) (hs : s ∈ B) :
    mapsOntoConjugate φ (g * s) A B := by
  intro d
  rw [h, show (g * s)⁻¹ * φ d * (g * s) = s⁻¹ * (g⁻¹ * φ d * g) * s by group,
    Subgroup.mul_mem_cancel_right _ hs, Subgroup.mul_mem_cancel_left _ (inv_mem hs)]

omit [TopologicalSpace F] [IsTopologicalGroup F] in
theorem mapsOntoConjugate_vertex_unique {G' : CuspidalGraphOfGroups F' k' n'} (hR : G'.Rig) {φ : F ≃* F'} {g g' : F'} {A : Subgroup F}
    {w w' : Fin (G'.r + 1)} (h : mapsOntoConjugate φ g A (G'.D w)) (h' : mapsOntoConjugate φ g' A (G'.D w')) :
    w = w' ∧ g⁻¹ * g' ∈ G'.D w' := by
  refine hR.1 w w' _ fun d hd => ?_
  have h1 := (h' _).1 ((mapsOntoConjugate_symm h d).1 hd)
  simp only [map_mul, map_inv, MulEquiv.apply_symm_apply] at h1
  rwa [show (g⁻¹ * g')⁻¹ * d * (g⁻¹ * g') = g'⁻¹ * (g⁻¹⁻¹ * d * g⁻¹) * g' by group]

omit [TopologicalSpace F'] [IsTopologicalGroup F'] in
theorem exists_mapsOntoConjugate_vertex {G : CuspidalGraphOfGroups F k n} {G' : CuspidalGraphOfGroups F' k' n'} (hR : G.Rig) {φ : F ≃* F'}
    (h1 : ∀ v : Fin (G.r + 1), ∃ (w : Fin (G'.r + 1)) (f : F'), ∀ d ∈ G.D v, f⁻¹ * φ d * f ∈ G'.D w)
    (h2 : ∀ w : Fin (G'.r + 1), ∃ (v : Fin (G.r + 1)) (f : F), ∀ d ∈ G'.D w, f⁻¹ * φ.symm d * f ∈ G.D v)
    (v : Fin (G.r + 1)) : ∃ (w : Fin (G'.r + 1)) (g : F'), mapsOntoConjugate φ g (G.D v) (G'.D w) := by
  obtain ⟨w, f, hf⟩ := h1 v
  obtain ⟨v', f', hf'⟩ := h2 w
  have key : ∀ d : F, f⁻¹ * φ d * f ∈ G'.D w → (φ.symm f * f')⁻¹ * d * (φ.symm f * f') ∈ G.D v' := by
    intro d hd
    have h3 := hf' _ hd
    simp only [map_mul, map_inv, MulEquiv.symm_apply_apply] at h3
    rwa [show (φ.symm f * f')⁻¹ * d * (φ.symm f * f') = f'⁻¹ * ((φ.symm f)⁻¹ * d * φ.symm f) * f' by group]
  obtain ⟨rfl, hs⟩ := hR.1 v v' _ fun d hd => key d (hf d hd)
  refine ⟨w, f, fun d => ⟨hf d, fun hd => ?_⟩⟩
  have h3 := key d hd
  rwa [Subgroup.mul_mem_cancel_right _ hs, Subgroup.mul_mem_cancel_left _ (inv_mem hs)] at h3

theorem flagsCorrespond_symm {G : CuspidalGraphOfGroups F k n} {G' : CuspidalGraphOfGroups F' k' n'} {φ : F ≃* F'} (hs : Continuous φ.symm)
    {b : GraphFlag k n} {b' : GraphFlag k' n'} (h : flagsCorrespond G G' φ b b') : flagsCorrespond G' G φ.symm b' b := by
  obtain ⟨g, h1, h2⟩ := h
  refine ⟨_, mapsOntoConjugate_symm h1, ?_⟩
  have h3 := cyc_conj_eq_cyc_conj g h2
  rw [show g * (g⁻¹ * φ (G.y b) * g) * g⁻¹ = φ (G.y b) by group] at h3
  have h4 := grp_map_mem (φ.symm : F' →* F) hs (h3 ▸ grp_self _ : φ (G.y b) ∈ Cyc (g * G'.y b' * g⁻¹))
  have h5 := grp_map_mem (φ.symm : F' →* F) hs (h3.symm ▸ grp_self _ : g * G'.y b' * g⁻¹ ∈ Cyc (φ (G.y b)))
  simp only [MonoidHom.coe_coe, map_mul, map_inv, MulEquiv.symm_apply_apply, inv_inv] at h4 h5 ⊢
  exact le_antisymm (grp_le_of_mem h5) (grp_le_of_mem h4)

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
