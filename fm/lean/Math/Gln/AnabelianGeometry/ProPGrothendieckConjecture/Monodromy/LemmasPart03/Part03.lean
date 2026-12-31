import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart03.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Complements.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.MatrixLogarithm.SubfieldBasis
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part05.Lemmas.Part10

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.E
open Filter Topology Function Module ProPGrothendieck.MotivicMarkedExtensions ProPGrothendieck.MotivicMarkedExtensions.T1 ProPGrothendieck.MotivicMarkedExtensions.T1.K ProPGrothendieck.MotivicMarkedExtensions.T1.K.M
open ProPGrothendieck.MeasureValuedCocycles (Pf)
variable {p : ℕ} [Fact p.Prime] {K κ P E : Type} [Field K] [Field κ] [Algebra K κ] [Group P] [TopologicalSpace P] [Group E] {j : P →* E} {π : E →* (κ ≃ₐ[K] κ)}
theorem aux_of_isLayerAction {O : OpenSubgroup P} {e H η α} (h : IsLayerAction (p := p) j (O := O) e (H := H) η) (o : η.HasEigenvalue α) : IsLayerEigenvalue j O e α :=
  o.exists_hasEigenvector.elim fun l o => ⟨l, h.1.le l.2, fun w => o.2 (Subtype.ext w), fun x y w => (h.2 l x y w).symm.trans (congrArg (·.1 y) o.apply_eq_smul)⟩
variable [Pf P]
theorem fd_fin (h : (∃ g, IsSurfaceGroupOfGenus P g) ∨ IsProPSurfaceGroup₃ p P) (O : OpenSubgroup P) : Module.Finite ℂ_[p] (additiveMapsSubmodule p (∅ : Set O)) := by
  obtain ⟨g, a, b, d⟩ : ∃ (g : ℕ) (a b : Fin g → P), ∀ V : Subgroup P, IsClosed (V : Set P) → (∀ i, Sum.elim a b i ∈ V) → ∀ y, y ∈ V := h.elim (fun ⟨g, _, a, b, h⟩ => ⟨g, a, b, fun V c m => k_gen h V c (fun i => m (.inl i)) (fun i => m (.inr i)) (·.elim0)⟩) fun ⟨r, g, a, b, s⟩ =>
    let S : CuspidalExtension.ProPSurfaceGroup p g 0 P := ⟨a, b, Fin.elim0, r, by simpa [CuspidalExtension.rel, rel] using s.2.1, fun D _ _ o x y z r => by simpa [funext_iff] using s.2.2 D o x y (by simpa [CuspidalExtension.rel, rel] using r)⟩
    ⟨g, a, b, fun V o m y => o.closure_subset_iff.2 ((Subgroup.closure_le V).2 (by rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, -⟩); exacts [m (.inl i), m (.inr i), i.elim0])) (S.dense y)⟩
  obtain ⟨G, g1, g2, g3⟩ := VirtuallySolubleAction.exists_finite_topological_generators d O.isOpen
  have := g1.to_subtype
  exact .of_injective (LinearMap.funLeft ℂ_[p] ℂ_[p] (fun z : G => (⟨z, g2 z.2⟩ : O)) ∘ₗ Submodule.subtype _) ((injective_iff_map_eq_zero _).2 fun l o => Subtype.ext (funext fun y => (Subgroup.mem_map_iff_mem Subtype.val_injective).1
    (g3 ((MonoidHom.mk' (fun y : O.toSubgroup => Multiplicative.ofAdd (l.1 y)) l.2.2.1).ker.map O.toSubgroup.subtype) (O.isClosed.isClosedMap_subtype_val _ (isClosed_singleton.preimage l.2.1)) (fun z w => ⟨⟨z, g2 w⟩, congrFun o ⟨z, w⟩, rfl⟩) y.2)))
theorem fd_ne (h : (∃ g, IsSurfaceGroupOfGenus P g) ∨ IsProPSurfaceGroup₃ p P) (O : OpenSubgroup P) : Nontrivial (additiveMapsSubmodule p (∅ : Set O)) := by
  obtain ⟨g, a, b, s⟩ : ∃ (g : ℕ) (a b : Fin g → P), IsProPSurfaceGroup p a b := h.elim (fun ⟨g, u, a, b, h⟩ => ⟨g, a, b, isProPSurfaceGroup_of_presentation h u p⟩) (·.2)
  obtain ⟨l, c, u, -⟩ := FinitelyGeneratedFields.et_ex s 1 1
  have := O.toSubgroup.quotient_finite_of_isOpen O.isOpen
  obtain ⟨n, n0, -, m⟩ := O.toSubgroup.exists_pow_mem_of_index_ne_zero O.toSubgroup.index_ne_zero_of_finite (a ⟨0, two_pos.trans_le s.1⟩)
  exact ⟨⟨fun y => zC p (l y).toAdd, continuous_and_injective_zC.1.comp (c.comp continuous_subtype_val), by simp, nofun⟩, 0, fun e => n0.ne' (by simpa [u] using congrArg (·.1 ⟨_, m⟩) e)⟩
variable [TopologicalSpace E] [Pf E] (x : IsGaloisExtensionByGroup j π)
include x
theorem fd_ac (O : OpenSubgroup P) {S : Set E} (s : S ∈ 𝓝 1) : ∃ (U : OpenSubgroup E) (η : U.toSubgroup →* End ℂ_[p] (additiveMapsSubmodule p (∅ : Set O))), ↑U ⊆ S ∧ (∀ e, π e.1 = 1 → η e = 1) ∧ (∀ e, IsLayerAction j e.1 (η e)) ∧ ∀ l y, Continuous fun e => (η e l).1 y := by
  obtain ⟨N, Δ, _, H, ϖ, η, h1, h2, h3, -, h5⟩ := k_dat (p := p) x O
  obtain rfl : H = additiveMapsSubmodule p ∅ := SetLike.coe_injective (h3.trans (m_hc O))
  have ej := (x.1.isClosedEmbedding x.2.1).isInducing
  obtain ⟨B, b1, b2⟩ := ej.isOpen_iff.1 O.isOpen
  obtain ⟨U, u⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 (inter_mem s (inter_mem ((isOpen_layer_stabilizer x O N h1).mem_nhds N.one_mem) (b1.mem_nhds (by simpa using b2.ge O.one_mem)))))
  replace u := u.trans interior_subset
  refine ⟨U.toOpenSubgroup, η.comp ((QuotientGroup.mk' Δ).comp (Subgroup.inclusion fun e m => (u m).2.1)), fun e m => (u m).1, fun e o => (congrArg η ((QuotientGroup.eq_one_iff _).2 ((h2 _).2 ((x.2.2.2.2.le o).elim fun q w =>
    ⟨⟨q, b2.le (show j q ∈ B from w ▸ (u e.2).2.2)⟩, w⟩)))).trans η.map_one, fun e => ⟨rfl, h5 ⟨_, (u e.2).2.1⟩⟩, fun l y => ?_⟩
  choose c hc using fun e : U.toSubgroup => (h1 _).1 (inv_mem (u e.2).2.1) y
  exact (l.2.1.comp ((ej.comp .subtypeVal).continuous_iff.2 (.congr (by fun_prop) fun e => (hc e).symm))).congr fun e => (h5 ⟨_, (u e.2).2.1⟩ l _ y (by rw [hc]; group)).symm
end ProPGrothendieck.MonodromyTensorLemmas.E
