import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.GraphFunctoriality.GraphBijection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.GraphFunctoriality.VertexExponentFlip

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups Legs MapsVertexAndFlagGroups)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F F' : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [T2Space F] [TotallyDisconnectedSpace F]
  [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] [CompactSpace F'] [T2Space F']
  [TotallyDisconnectedSpace F'] {k k' n : ℕ} {G : CuspidalGraphOfGroups F k n} {G' : CuspidalGraphOfGroups F' k' n} {x : Fin n → F} {x' : Fin n → F'}

theorem flag_exponent_constant {φ : F ≃* F'} {u : ProfiniteInt₂} {I : CuspidalGraphOfGroups.Iso G G'} (hn : 1 ≤ n) (hS : HasHyperbolicVertexGroups G x) (hS' : HasHyperbolicVertexGroups G' x')
    (hR : IsRigidProfiniteGraph G) (hR' : IsRigidProfiniteGraph G') (hC : G.Conn p) (hnv : ∀ v : Fin (G.r + 1), 1 ≤ G.nv v) (hφ : Continuous φ)
    (hmk : MkA x x' φ u) (hL : Legs I) (hN : MapsVertexAndFlagGroups G G' φ I) : PreservesVertexGroupsAndFlagPowers G G' φ u I := by
  classical
  obtain ⟨f, hf, hd⟩ := hN
  choose d hd hc using hd
  choose μ hμ using fun b : GraphFlag k n => exists_profinitePow_of_mem_procyclic (hc b ▸ grp_self _ :
    (f (G.vx b) * d b)⁻¹ * φ (G.y b) * (f (G.vx b) * d b) ∈ Cyc (G'.y (I.τ b)))
  have hleg : ∀ j : Fin n, μ (Sum.inr j) = u := by
    intro j
    obtain ⟨s, hs⟩ := hmk j
    obtain ⟨a, ha⟩ := isConj_iff.1 (hS.2.2 j)
    obtain ⟨a', ha'⟩ := isConj_iff.1 (hS'.2.2 j)
    have h1 := profinitePow_conj a'⁻¹ hs
    rw [← ha, ← ha', map_mul, map_mul, map_inv,
      show a'⁻¹ * (a' * G'.y (Sum.inr j) * a'⁻¹) * a'⁻¹⁻¹ = G'.y (Sum.inr j) by group,
      show a'⁻¹ * (s⁻¹ * (φ a * φ (G.y (Sum.inr j)) * (φ a)⁻¹) * s) * a'⁻¹⁻¹ =
        ((φ a)⁻¹ * s * a')⁻¹ * φ (G.y (Sum.inr j)) * ((φ a)⁻¹ * s * a') by group] at h1
    have h2 := hμ (Sum.inr j)
    have h3 := hc (Sum.inr j)
    rw [hL j] at h2 h3
    exact st_exp_uniq hS' hR' h3 h2 h1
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
        simp only [CuspidalGraphOfGroups.vo, CuspidalGraphOfGroups.vt, hm, h1]) (G.vx b) (G.vx (Sum.inr ⟨0, hn⟩)) 1 1
    simp only [hm, hleg, if_true] at h
    by_contra h1
    rw [if_neg h1] at h
    exact zero_ne_one h
  exact ⟨f, hf, fun b => ⟨d b, hd b, hall b ▸ hμ b⟩⟩

theorem st_core {φ : F ≃* F'} {u : ProfiniteInt₂ˣ} (hn : 1 ≤ n) (hS : HasHyperbolicVertexGroups G x) (hS' : HasHyperbolicVertexGroups G' x') (hR : IsRigidProfiniteGraph G) (hR' : IsRigidProfiniteGraph G')
    (hC : G.Conn p) (hnv : ∀ v : Fin (G.r + 1), 1 ≤ G.nv v) (hφ : Continuous φ) (hMk : MkA x x' φ u)
    (he : ∀ e : Fin k, ∃ e' : Fin k', ConjCyc (G'.c e') (φ (G.c e)))
    (he' : ∀ e' : Fin k', ∃ e : Fin k, ConjCyc (G'.c e') (φ (G.c e)))
    (hv : ∀ v : Fin (G.r + 1), ∃ (w : Fin (G'.r + 1)) (f : F'), ∀ d ∈ G.D v, f⁻¹ * φ d * f ∈ G'.D w)
    (hv' : ∀ w : Fin (G'.r + 1), ∃ (v : Fin (G.r + 1)) (f : F), ∀ d ∈ G'.D w, f⁻¹ * φ.symm d * f ∈ G.D v) :
    ∃ I : CuspidalGraphOfGroups.Iso G G', Legs I ∧ PreservesVertexGroupsAndFlagPowers G G' φ u I := by
  obtain ⟨I, hL, hN⟩ := exists_graphIso_of_vertexGroups_conj₂ hS hS' hR hR' hφ hMk he he' hv hv'
  exact ⟨I, hL, flag_exponent_constant hn hS hS' hR hR' hC hnv hφ hMk hL hN⟩
end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
