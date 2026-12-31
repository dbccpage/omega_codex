import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.NodalDataFieldStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.PadicPowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.InertiaExtension.Conjugation

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {F F' : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] [CompactSpace F'] [T2Space F']

theorem as_symm_cont (φ : F ≃* F') (hφ : Continuous φ) : Continuous φ.symm :=
  Continuous.continuous_symm_of_equiv_compact_to_t2 (f := φ.toEquiv) hφ

theorem as_max (φ : F ≃* F') (hφ : Continuous φ) {c : F} (h : MaxCyc c) : MaxCyc (φ c) := by
  have hs := as_symm_cont φ hφ
  refine ⟨fun h1 => h.1 (φ.injective (h1.trans (map_one φ).symm)), fun c' hc => ?_⟩
  have h1 := grp_map_mem (φ.symm : F' →* F) hs (hc (grp_self _))
  simp only [MonoidHom.coe_coe, MulEquiv.symm_apply_apply] at h1
  have h2 := grp_map_mem (φ : F →* F') hφ (h.2 _ (grp_le_of_mem h1) (grp_self _))
  simp only [MonoidHom.coe_coe, MulEquiv.apply_symm_apply] at h2
  exact grp_le_of_mem h2

theorem as_mk_symm {n : ℕ} {x : Fin n → F} {x' : Fin n → F'} {φ : F ≃* F'} (hφ : Continuous φ) {u : ℤ_[p]ˣ}
    (h : MkBy p x x' φ u) : MkBy p x' x φ.symm (u⁻¹ : ℤ_[p]ˣ) := by
  intro j
  obtain ⟨f, hf⟩ := h j
  have h1 := padicPower_conj (φ.symm f) (padicPower_map (φ.symm : F' →* F) (as_symm_cont φ hφ) (padicPower_symm hf))
  refine ⟨(φ.symm f)⁻¹, ?_⟩
  simp only [MonoidHom.coe_coe, map_mul, map_inv, MulEquiv.symm_apply_apply] at h1
  rw [inv_inv]
  rwa [show φ.symm f * ((φ.symm f)⁻¹ * x j * φ.symm f) * (φ.symm f)⁻¹ = x j by group] at h1

theorem as_cusp {n : ℕ} {x : Fin n → F} {x' : Fin n → F'} {φ : F ≃* F'} (hφ : Continuous φ) {u : ℤ_[p]}
    (h : MkBy p x x' φ u) {z : F} (hz : z ∈ Cusp x) : φ z ∈ Cusp x' := by
  obtain ⟨j, t, ht⟩ := hz
  obtain ⟨f, hf⟩ := h j
  refine ⟨j, φ t * f, grp_le_of_mem ?_ (grp_map_mem (φ : F →* F') hφ ht)⟩
  have := conj_mem_cyc_conj_of_mem₂ (φ t * f) (power_mem_aux hf)
  simp only [MonoidHom.coe_coe, map_mul, map_inv]
  rwa [show φ t * f * (f⁻¹ * φ (x j) * f) * (φ t * f)⁻¹ = φ t * φ (x j) * (φ t)⁻¹ by group] at this
end

section
variable {Γ Γ' : Subgroup (padicAbsGaloisGroup p)} {E E' : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] [T2Space E] [T2Space E'] {π : E →* Γ} {π' : E' →* Γ'}
  [CompactSpace π.ker] [CompactSpace π'.ker]

theorem as_cont (Θ : E ≃* E') (φ : π.ker ≃* π'.ker) (hΘ : Continuous Θ) (h : ∀ y : π.ker, (φ y : E') = Θ y) :
    Continuous φ :=
  continuous_induced_rng.2 ((hΘ.comp continuous_subtype_val).congr fun y => (h y).symm)

theorem finO_map_of_compatible (Θ : E ≃* E') (φ : π.ker ≃* π'.ker) (hφ : Continuous φ) (h : ∀ y : π.ker, (φ y : E') = Θ y)
    {c : π.ker} (hc : HasFiniteConjClassOrbit π c) : HasFiniteConjClassOrbit π' (φ c) := by
  classical
  obtain ⟨S, hS⟩ := hc
  refine ⟨S.image φ, fun γ c' hc' => ?_⟩
  obtain ⟨z, hz, hcc⟩ := hS (Θ.symm γ) (φ.symm c') (Θ.injective (by
    rw [← h, MulEquiv.apply_symm_apply, hc', h]; simp))
  refine ⟨φ z, Finset.mem_image_of_mem _ hz, ?_⟩
  have := ProPTreeDecomposition.DoubleActionExtension.conjCyc_map₂ (φ : π.ker →* π'.ker) hφ hcc
  simpa using this

theorem as_node {n k k' : ℕ} {x : Fin n → π.ker} {x' : Fin n → π'.ker} {c : Fin k → π.ker} {c' : Fin k' → π'.ker}
    (Θ : E ≃* E') (φ : π.ker ≃* π'.ker) (hφ : Continuous φ) (h : ∀ y : π.ker, (φ y : E') = Θ y) {u : ℤ_[p]ˣ}
    (hM : MkBy p x x' φ u) (hN : Nodes π x c) (hN' : Nodes π' x' c') (e : Fin k) (hc : MaxCyc (c e))
    (hx : c e ∉ Cusp x) : ∃ e' : Fin k', ConjCyc (c' e') (φ (c e)) := by
  refine (hN' _ (as_max φ hφ hc) fun h1 => hx ?_).1
    (finO_map_of_compatible Θ φ hφ h ((hN _ hc hx).2 ⟨e, conjCyc_refl₂ _⟩))
  simpa using as_cusp (as_symm_cont φ hφ) (as_mk_symm hφ hM) h1
end

theorem as_fun (h0 : GraphOfGroupsFunctoriality p) : FunAuxiliaryStatement p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x Γ' E' _ _ _ _ _ _ π' g' α' β' x' k k' G G' Θ φ u hH hH' hG hN hG' hN' hΘ h hM
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  have : CompactSpace π'.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π' hH'.2.1
  have hφ := as_cont Θ φ hΘ h
  have hs := as_symm_cont φ hφ
  refine h0 hp _ g n α β x _ g' α' β' x' k k' G G' φ u hH.2.2.2.1 hH.2.2.2.2.1 hH'.2.2.2.2.1 hG hG' hφ hM
    (fun e => as_node Θ φ hφ h hM hN hN' e (hG.2.1.1 e).1 (hG.2.1.1 e).2) fun e' => ?_
  obtain ⟨e, he⟩ := as_node Θ.symm φ.symm hs (fun y => Θ.injective (by
    rw [← h, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply])) (as_mk_symm hφ hM) hN' hN e'
    (hG'.2.1.1 e').1 (hG'.2.1.1 e').2
  refine ⟨e, conjCyc_symm₂ ?_⟩
  simpa using ProPTreeDecomposition.DoubleActionExtension.conjCyc_map₂ (φ : π.ker →* π'.ker) hφ he

theorem as_act (h0 : FunAuxiliaryStatement p) (hp : p ≠ 2) {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g n k : ℕ}
    {α β : Fin g → π.ker} {x : Fin n → π.ker} {G : CuspidalGraphOfGroups π.ker k n} (hH : Hyp p π α β x) (hG : G.Good p x g)
    (hN : Nodes π x G.c) (e : E) :
    ∃ I : CuspidalGraphOfGroups.Iso G G, Legs I ∧ G.NatBy p G (MulAut.conjNormal e) (chE π e) I := by
  refine h0 hp Γ E π g n α β x Γ E π g α β x k k G G (MulAut.conj e) (MulAut.conjNormal e)
    (padicCyclotomicChar (π e : padicAbsGaloisGroup p)) hH hH hG hN hG hN
    ((continuous_const.mul continuous_id).mul continuous_const) (fun y => rfl) fun j => ?_
  obtain ⟨u, hu, hu1, h⟩ := hH.2.2.2.2.2.1 j
  obtain ⟨t, ht⟩ := h e
  refine ⟨t, u, hu, hu1, ?_⟩
  have : MulAut.conjNormal e (x j) = _ := Subtype.ext ht
  rw [this]
  group

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
