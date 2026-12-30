import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.NodalIntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroupLocalTheorem.OpenSubgroupType.FreeProfiniteGroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.ProfinitePowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.VertexGroupPresentation.FiniteQuotientsDensity

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem.ProfiniteSurfaceGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (Gens)
open AbsoluteGrothendieck.ProfiniteNodalTheorem.VertexGroupPresentation₂ (map_surfaceRelator₂)
open AbsoluteGrothendieck.NodalCurveGraphOfGroups (ProfiniteInt₂ PwA eq_one_of_mem_all_openNormal profinitePow_map profinitePow_conj)
noncomputable section

variable {F D : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D]
  [TotallyDisconnectedSpace D] {g n : ℕ}

theorem exists_continuous_hom_of_rel_eq_one {α β : Fin g → F} {x : Fin n → F} (h : PreAll α β x) {a b : Fin g → D} {ξ : Fin n → D}
    (hr : rel a b ξ = 1) : ∃ ψ : F →* D, Continuous ψ ∧ (∀ i : Fin g, ψ (α i) = a i) ∧ (∀ i : Fin g, ψ (β i) = b i) ∧
      ∀ c : Fin n, ψ (x c) = ξ c := by
  let T : Set (F × D) := Set.range (fun i => (α i, a i)) ∪ Set.range (fun i => (β i, b i)) ∪
    Set.range (fun c => (x c, ξ c))
  let H : Subgroup (F × D) := (Subgroup.closure T).topologicalClosure
  have hH : IsClosed (H : Set (F × D)) := Subgroup.isClosed_topologicalClosure _
  have hT : ∀ u ∈ T, u ∈ H := fun u hu => Subgroup.le_topologicalClosure _ (Subgroup.subset_closure hu)
  have m1 : ∀ i, (α i, a i) ∈ H := fun i => hT _ (Or.inl (Or.inl ⟨i, rfl⟩))
  have m2 : ∀ i, (β i, b i) ∈ H := fun i => hT _ (Or.inl (Or.inr ⟨i, rfl⟩))
  have m3 : ∀ c, (x c, ξ c) ∈ H := fun c => hT _ (Or.inr ⟨c, rfl⟩)
  have hex : ∀ f : F, ∃ d : D, (f, d) ∈ H := fun f => by
    obtain ⟨u, hu, e⟩ := ProfiniteSurfaceLocalTheorem.OpenSubgroupType.mem_closed_subgroup_of_generators_mem₂ h (H.map (MonoidHom.fst F D))
      (hH.isCompact.image continuous_fst).isClosed (fun i => ⟨_, m1 i, rfl⟩) (fun i => ⟨_, m2 i, rfl⟩)
      (fun c => ⟨_, m3 c, rfl⟩) f
    exact ⟨u.2, e ▸ hu⟩
  have h1 : ∀ d : D, ((1 : F), d) ∈ H → d = 1 := fun d hd => eq_one_of_mem_all_openNormal fun N hN ho => by
    have : Finite (D ⧸ N) := Subgroup.quotient_finite_of_isOpen _ ho
    have : DiscreteTopology (D ⧸ N) := QuotientGroup.discreteTopology ho
    let π := QuotientGroup.mk' N
    obtain ⟨t, ⟨t1, t2, t3, t4⟩, -⟩ := h.2 (D ⧸ N) (fun i => π (a i)) (fun i => π (b i)) (fun c => π (ξ c))
      ((map_surfaceRelator₂ π a b ξ).symm.trans (by rw [hr, map_one]))
    have hle : H ≤ (t.comp (MonoidHom.fst F D)).eqLocus (π.comp (MonoidHom.snd F D)) :=
      Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 (by
        rintro u ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨c, rfl⟩)
        exacts [t2 i, t3 i, t4 c]))
        (isClosed_eq (t1.continuous.comp continuous_fst) (QuotientGroup.continuous_mk.comp continuous_snd))
    have e : t 1 = π d := hle hd
    rw [map_one] at e
    exact (QuotientGroup.eq_one_iff d).1 e.symm
  have huq : ∀ (f : F) (d d' : D), (f, d) ∈ H → (f, d') ∈ H → d = d' := fun f d d' k k' => by
    have := mul_mem k (inv_mem k')
    rw [Prod.inv_mk, Prod.mk_mul_mk, mul_inv_cancel] at this
    exact mul_inv_eq_one.1 (h1 _ this)
  choose s hs using hex
  refine ⟨MonoidHom.mk' s fun u v => huq _ _ _ (hs _) (mul_mem (hs u) (hs v)), ?_, fun i => huq _ _ _ (hs _) (m1 i),
    fun i => huq _ _ _ (hs _) (m2 i), fun c => huq _ _ _ (hs _) (m3 c)⟩
  show Continuous s
  rw [continuous_iff_isClosed]
  intro A hA
  have := ((hH.inter (hA.preimage continuous_snd)).isCompact.image continuous_fst).isClosed
  convert this using 1
  ext f
  exact ⟨fun k => ⟨(f, s f), ⟨hs f, k⟩, rfl⟩, fun ⟨u, ⟨k, k2⟩, e⟩ => by
    subst e
    show s u.1 ∈ A
    rw [huq _ _ _ (hs u.1) k]
    exact k2⟩

theorem exists_gens_pwA_conj {α β α' β' : Fin g → F} {x x' : Fin n → F} (h : PreAll α β x) (h' : PreAll α' β' x') {u : ProfiniteInt₂}
    (hu : ∀ c : Fin n, ∃ f : F, PwA (x c) u (f⁻¹ * x' c * f)) {a b : Fin g → D} {ξ : Fin n → D} (hG : Gens a b ξ) :
    ∃ (a' b' : Fin g → D) (ξ' : Fin n → D), Gens a' b' ξ' ∧ ∀ c : Fin n, ∃ d : D, PwA (ξ c) u (d⁻¹ * ξ' c * d) := by
  obtain ⟨ψ, hc, e1, e2, e3⟩ := exists_continuous_hom_of_rel_eq_one h hG.1
  have hs : (⊤ : Subgroup D) ≤ ψ.range := hG.2 ▸ Subgroup.topologicalClosure_minimal _
    ((Subgroup.closure_le _).2 (by
      rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨c, rfl⟩)
      exacts [⟨_, e1 i⟩, ⟨_, e2 i⟩, ⟨_, e3 c⟩])) (isCompact_range hc).isClosed
  refine ⟨fun i => ψ (α' i), fun i => ψ (β' i), fun c => ψ (x' c),
    ⟨(map_surfaceRelator₂ ψ α' β' x').symm.trans (by rw [h'.1, map_one]), eq_top_iff.2 fun d hd => ?_⟩, fun c => ?_⟩
  · obtain ⟨f, rfl⟩ := hs hd
    let T : Set D := Set.range (fun i => ψ (α' i)) ∪ Set.range (fun i => ψ (β' i)) ∪ Set.range fun c => ψ (x' c)
    have hT : ∀ v ∈ T, v ∈ (Subgroup.closure T).topologicalClosure := fun v hv =>
      Subgroup.le_topologicalClosure _ (Subgroup.subset_closure hv)
    exact ProfiniteSurfaceLocalTheorem.OpenSubgroupType.mem_closed_subgroup_of_generators_mem₂ h' (Subgroup.comap ψ (Subgroup.closure T).topologicalClosure)
      ((Subgroup.isClosed_topologicalClosure (Subgroup.closure T)).preimage hc)
      (fun i => hT _ (Or.inl (Or.inl ⟨i, rfl⟩))) (fun i => hT _ (Or.inl (Or.inr ⟨i, rfl⟩)))
      (fun i => hT _ (Or.inr ⟨i, rfl⟩)) f
  · obtain ⟨f, hf⟩ := hu c
    have := profinitePow_map ψ hc hf
    rw [e3, map_mul, map_mul, map_inv] at this
    exact ⟨ψ f, this⟩

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem.ProfiniteSurfaceGroups
