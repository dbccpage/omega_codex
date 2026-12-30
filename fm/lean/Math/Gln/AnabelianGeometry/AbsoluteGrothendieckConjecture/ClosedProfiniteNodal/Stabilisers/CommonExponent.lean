import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.NodalDataIntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.GraphFunctoriality.ConstantExponent

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
open AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups Legs MapsVertexAndFlagGroups)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F F' : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F]
  [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] [CompactSpace F'] [T2Space F']
  [TotallyDisconnectedSpace F'] {k k' n : ℕ} {G : CuspidalGraphOfGroups F k n} {G' : CuspidalGraphOfGroups F' k' n} {x : Fin n → F} {x' : Fin n → F'}

theorem exists_common_unit_exponent_at_flags {φ : F ≃* F'} {I : CuspidalGraphOfGroups.Iso G G'} (hk : 0 < k) (hS : HasHyperbolicVertexGroups G x) (hS' : HasHyperbolicVertexGroups G' x')
    (hR : IsRigidProfiniteGraph G) (hR' : IsRigidProfiniteGraph G') (hC : G.Conn p) (hnv : ∀ v : Fin (G.r + 1), 1 ≤ G.nv v) (hφ : Continuous φ)
    (hN : MapsVertexAndFlagGroups G G' φ I) : ∃ u : ProfiniteInt₂ˣ, PreservesVertexGroupsAndFlagPowers G G' φ u I := by
  classical
  obtain ⟨f, hf, hd⟩ := hN
  choose d hd hc using hd
  choose μ hμ using fun b : GraphFlag k n => exists_profinitePow_of_mem_procyclic (hc b ▸ grp_self _ :
    (f (G.vx b) * d b)⁻¹ * φ (G.y b) * (f (G.vx b) * d b) ∈ Cyc (G'.y (I.τ b)))
  obtain ⟨u, hu⟩ := exists_unit_profinitePow_of_procyclic_eq (hR'.2.2.2.2.2 _) (hc (Sum.inl (⟨0, hk⟩, true)))
  have hleg : μ (Sum.inl (⟨0, hk⟩, true)) = u := hR'.2.2.2.2.2 _ _ _ _ (hμ _) hu
  have hedge : ∀ a : Fin k × Bool, a.2 = false → μ (flip (Sum.inl a)) = μ (Sum.inl a) := by
    intro a ha
    obtain ⟨t, ht⟩ := st_flip hS a
    have h2 := hμ (flip (Sum.inl a))
    have h1 := hμ (Sum.inl a)
    have h5 := hc (flip (Sum.inl a))
    rw [I.hfl] at h2 h5
    rcases hτ : I.τ (Sum.inl a) with a' | j
    · rw [hτ] at h1 h2 h5
      obtain ⟨t', ht'⟩ := st_flip hS' a'
      have h3 := profinitePow_conj t' (profinitePow_inv_base h1)
      rw [← ht', show ∀ s : F', t' * (s⁻¹ * φ (G.y (Sum.inl a)) * s)⁻¹ * t'⁻¹ =
        (φ t * s * t'⁻¹)⁻¹ * φ (G.y (flip (Sum.inl a))) * (φ t * s * t'⁻¹) from fun s => by
          rw [ht, map_mul, map_mul, map_inv, map_inv]; group] at h3
      exact st_exp_uniq hS' hR' h5 h2 h3
    · have h3 := I.hfl (Sum.inl a)
      rw [hτ] at h3
      have h4 := I.τ.injective (h3.trans hτ.symm)
      obtain ⟨e, s⟩ := a
      subst ha
      simp [MarkedGraphOfGroups.flip] at h4
  have hv : ∀ b1 b2 : GraphFlag k n, G.vx b2 = G.vx b1 → μ b1 = μ b2 := by
    intro b1 b2 h
    refine flag_exponent_eq_of_same_vertex hS hS' hR hR'
      ((MulAut.conj (f (G.vx b1))⁻¹).toMonoidHom.comp φ.toMonoidHom)
      ((continuous_const.mul hφ).mul continuous_const) I.τ (G.vx b1) (I.σ (G.vx b1))
      (fun a ha => by simpa using (hf _ a).1 ha) (fun b hb => hb ▸ I.hvx b) μ (fun b hb => ?_) rfl h
    rw [← hb]
    refine ⟨d b, hd b, ?_⟩
    simpa [mul_assoc] using hμ b
  choose fl hfl using fun v : Fin (G.r + 1) => (⟨_, (G.ev v ⟨0, hnv v⟩).2⟩ : ∃ b : GraphFlag k n, G.vx b = v)
  have hm : ∀ b : GraphFlag k n, μ (fl (G.vx b)) = μ b := fun b => (hv b _ (hfl _)).symm
  have hall : ∀ b : GraphFlag k n, μ b = u := by
    intro b
    have h := hC (fun v _ => if μ (fl v) = u then (1 : ZMod p) else 0)
      (fun _ => IsLocallyConstant.const _) (fun _ _ _ _ => rfl) (fun e _ => by
        have h1 : μ (Sum.inl (e, true)) = μ (Sum.inl (e, false)) := hedge (e, false) rfl
        simp only [CuspidalGraphOfGroups.vo, CuspidalGraphOfGroups.vt, hm, h1]) (G.vx b) (G.vx (Sum.inl (⟨0, hk⟩, true))) 1 1
    simp only [hm, hleg, if_true] at h
    by_contra h1
    rw [if_neg h1] at h
    exact zero_ne_one h
  exact ⟨u, f, hf, fun b => ⟨d b, hd b, hall b ▸ hμ b⟩⟩

theorem st_core {φ : F ≃* F'} (hn : n = 0) (hk : 0 < k) (hS : HasHyperbolicVertexGroups G x) (hS' : HasHyperbolicVertexGroups G' x') (hR : IsRigidProfiniteGraph G) (hR' : IsRigidProfiniteGraph G')
    (hC : G.Conn p) (hnv : ∀ v : Fin (G.r + 1), 1 ≤ G.nv v) (hφ : Continuous φ)
    (he : ∀ e : Fin k, ∃ e' : Fin k', ConjCyc (G'.c e') (φ (G.c e)))
    (he' : ∀ e' : Fin k', ∃ e : Fin k, ConjCyc (G'.c e') (φ (G.c e)))
    (hv : ∀ v : Fin (G.r + 1), ∃ (w : Fin (G'.r + 1)) (f : F'), ∀ d ∈ G.D v, f⁻¹ * φ d * f ∈ G'.D w)
    (hv' : ∀ w : Fin (G'.r + 1), ∃ (v : Fin (G.r + 1)) (f : F), ∀ d ∈ G'.D w, f⁻¹ * φ.symm d * f ∈ G.D v) :
    ∃ (u : ProfiniteInt₂ˣ) (I : CuspidalGraphOfGroups.Iso G G'), Legs I ∧ PreservesVertexGroupsAndFlagPowers G G' φ u I := by
  obtain ⟨I, hL, hN⟩ := exists_graphIso_of_vertexGroups_conj₂ (u := 1) hS hS' hR hR' hφ (fun j => absurd j.pos (by omega)) he he' hv hv'
  obtain ⟨u, hu⟩ := exists_common_unit_exponent_at_flags hk hS hS' hR hR' hC hnv hφ hN
  exact ⟨u, I, hL, hu⟩
end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
