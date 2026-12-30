import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.LevelGraphIdentification.FlagSystems
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.LevelIdentification.LocalFlags

namespace AbsoluteGrothendieck.ClosedGroupLevels.Id
end AbsoluteGrothendieck.ClosedGroupLevels.Id

namespace AbsoluteGrothendieck.ClosedGroupLevels.Id
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.ClosedGroupLevels.Ba
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality (self_mem_procyclic procyclic_le_of_isClosed₄ procyclic_map_of_continuous procyclic_cuspElement_eq_inf cu_mem_of_isOpen)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* Γ} {n : ℕ} {x : Fin n → π.ker} {N N' : Subgroup π.ker}

variable (π x N N') in
def Sys {Φ ι : Type} (vx : Φ → ι) (A : ι → Subgroup π.ker) (X : Φ → Subgroup π.ker) : Prop :=
  (∀ v : ι, A v ∈ LevelVertices₂ π x N') ∧ (∀ φ : Φ, X φ ∈ LevelFlags₂ π x N' ∧ X φ ≤ A (vx φ) ∧ Im p N (X φ) ≠ Op p N) ∧
  ∀ Y ∈ LevelFlags₂ π x N', ∀ W ∈ LevelVertices₂ π x N', Y ≤ W → Im p N Y ≠ Op p N →
    ∃! φ : Φ, ∃ u ∈ N, Y = cj u (X φ) ∧ W = cj u (A (vx φ))
variable {Φ ι : Type} {vx : Φ → ι} {A : ι → Subgroup π.ker} {X : Φ → Subgroup π.ker}
theorem id_edges [Finite Φ] (c : Cx π x N N') (h : Sys π x N N' vx A X) :
    ∃ (k : ℕ) (e : Fin k × Bool ≃ {φ : Φ // X φ ∈ LevelEdges₂ π x N'}), ∀ i : Fin k, ∃ u ∈ N,
      X (e (i, true)) = cj u (X (e (i, false))) ∧ cj u (A (vx (e (i, false)))) ≠ A (vx (e (i, true))) := by
  obtain ⟨s0, s1, s2⟩ := h
  refine id_invol (fun a b : {φ : Φ // X φ ∈ LevelEdges₂ π x N'} =>
    ∃ u ∈ N, X a = cj u (X b) ∧ cj u (A (vx b)) ≠ A (vx a)) (fun a => ?_) ?_ ?_
  · obtain ⟨W, ⟨w1, w2, w3⟩, wu⟩ := c.existsUnique_other_levelVertex₂ a.2 (s0 _) (s1 a).2.1
    obtain ⟨φ, ⟨u, hu, e1, e2⟩, hφ⟩ := s2 _ (s1 a).1 W w1 w2 (s1 a).2.2
    refine ⟨⟨φ, ?_⟩, ⟨u, hu, e1, e2 ▸ w3⟩, ?_⟩
    · have := c.conj_mem_levelEdges_of_pair (inv_mem hu) a.2
      rwa [e1, cj_inv_cj₂] at this
    · rintro b ⟨t, ht, e3, e4⟩
      exact Subtype.ext (hφ _ ⟨t, ht, e3, (wu _ ⟨c.conj_mem_levelVertices_of_pair ht (s0 _), e3 ▸ cj_le_cj_iff.2 (s1 b).2.1, e4⟩).symm⟩)
  · rintro a b ⟨u, hu, e1, e2⟩
    refine ⟨u⁻¹, inv_mem hu, by rw [e1, cj_inv_cj₂], fun h => e2 ?_⟩
    rw [← h, cj_cj_inv₂]
  · rintro a ⟨u, hu, e1, e2⟩
    exact e2 (mem_normaliser_iff_conj_eq.1 (c.dead _ (s1 a).1 _ (s0 _) (s1 a).2.1 (s1 a).2.2 ⟨hu, mem_normaliser_iff_conj_eq.2 e1.symm⟩))
theorem id_legs {m : ℕ} (c : Cx π x N N') (h : Sys π x N N' vx A X) (C : Fin m → Subgroup π.ker)
    (h1 : ∀ j : Fin m, C j ∈ LevelCusps₂ π x N' ∧ Im p N (C j) ≠ Op p N)
    (h2 : ∀ Y ∈ LevelCusps₂ π x N', ∃ j : Fin m, ∃ u ∈ N, Y = cj u (C j))
    (h3 : ∀ j j' : Fin m, ∀ u ∈ N, C j' = cj u (C j) → j = j') :
    ∃ e : Fin m ≃ {φ : Φ // ¬ X φ ∈ LevelEdges₂ π x N'}, ∀ j : Fin m, ∃ u ∈ N, C j = cj u (X (e j)) := by
  obtain ⟨s0, s1, s2⟩ := h
  have key : ∀ j : Fin m, ∃ φ : {φ : Φ // ¬ X φ ∈ LevelEdges₂ π x N'}, (∃ u ∈ N, C j = cj u (X φ)) ∧
      ∀ ψ : Φ, (∃ u ∈ N, C j = cj u (X ψ)) → ψ = φ := fun j => by
    obtain ⟨V, v1, v2, v3⟩ := c.cu1 _ (h1 j).1
    obtain ⟨φ, ⟨u, hu, e1, -⟩, hφ⟩ := s2 _ (Or.inr (h1 j).1) V v1 v2 (h1 j).2
    refine ⟨⟨φ, fun hE => ?_⟩, ⟨u, hu, e1⟩, ?_⟩
    · exact Set.disjoint_left.1 c.dis (e1 ▸ c.conj_mem_levelEdges_of_pair hu hE) (h1 j).1
    · rintro ψ ⟨t, ht, e3⟩
      exact hφ _ ⟨t, ht, e3, (v3 _ (c.conj_mem_levelVertices_of_pair ht (s0 _)) (e3 ▸ cj_le_cj_iff.2 (s1 ψ).2.1)).symm⟩
  choose f f1 f2 using key
  refine ⟨Equiv.ofBijective f ⟨fun j j' e => ?_, fun φ => ?_⟩, f1⟩
  · obtain ⟨u, hu, e1⟩ := f1 j
    obtain ⟨t, ht, e2⟩ := f1 j'
    exact h3 j j' (t * u⁻¹) (mul_mem ht (inv_mem hu)) (by rw [e1, e2, cj_mul_left, cj_inv_cj₂, e])
  · obtain ⟨j, u, hu, e⟩ := h2 _ ((s1 φ).1.resolve_left φ.2)
    exact ⟨j, Subtype.ext (f2 j φ ⟨u⁻¹, inv_mem hu, by rw [e, cj_inv_cj₂]⟩).symm⟩
theorem id_sys {a : ℕ} {A : Fin a → Subgroup π.ker} (c : Cx π x N N')
    (hA : IsConjugacyRepresentatives {V' : Subgroup π.ker | HasNontrivialFlagStabiliser π x N N' V'} N A) {al : Fin a → ℕ}
    (X : ∀ v : Fin a, Fin (al v) → Subgroup π.ker)
    (h1 : ∀ (v : Fin a) (i : Fin (al v)), X v i ∈ LevelFlags₂ π x N' ∧ X v i ≤ A v ∧ Im p N (X v i) ≠ Op p N)
    (h2 : ∀ v : Fin a, ∀ Y ∈ LevelFlags₂ π x N', Y ≤ A v → Im p N Y ≠ Op p N →
      ∃! i : Fin (al v), ∃ s ∈ N ⊓ nz (A v), Y = cj s (X v i)) :
    Sys π x N N' (Sigma.fst : (Σ v : Fin a, Fin (al v)) → Fin a) A fun φ => X φ.1 φ.2 := by
  refine ⟨fun v => (hA.1 v).1, fun φ => h1 _ _, fun Y hY W hW hle hi => ?_⟩
  obtain ⟨v, ⟨u, hu, rfl⟩, hv⟩ := hA.2 W ⟨hW, Y, hY, hle, hi⟩
  obtain ⟨i, ⟨s, hs, e⟩, hi⟩ := h2 v (cj u⁻¹ Y) (c.conj_mem_levelFlags_of_pair (inv_mem hu) hY)
    (by rw [← cj_le_cj_iff (f := u), cj_cj_inv₂]; exact hle) (id_Im_ne (inv_mem hu) hi)
  refine ⟨⟨v, i⟩, ⟨u * s, mul_mem hu hs.1, by rw [cj_mul_left, ← e, cj_cj_inv₂], by rw [cj_mul_left, mem_normaliser_iff_conj_eq.1 hs.2]⟩, ?_⟩
  rintro ⟨w, j⟩ ⟨t, ht, e1, e2⟩
  obtain rfl := hv w ⟨t, ht, e2⟩
  obtain rfl := hi j ⟨u⁻¹ * t, ⟨N.mul_mem (N.inv_mem hu) ht, mem_normaliser_iff_conj_eq.2 (by rw [cj_mul_left, ← e2, cj_inv_cj₂])⟩,
    by rw [cj_mul_left, ← e1]⟩
  rfl
theorem id_sys_equiv {Ψ : Type} (τ : Ψ ≃ Φ) (h : Sys π x N N' vx A X) :
    Sys π x N N' (fun b => vx (τ b)) A fun b => X (τ b) := by
  refine ⟨h.1, fun b => h.2.1 _, fun Y hY W hW hle hi => ?_⟩
  obtain ⟨φ, h1, h2⟩ := h.2.2 Y hY W hW hle hi
  exact ⟨τ.symm φ, by simpa using h1, fun b hb => by rw [← h2 _ hb, Equiv.symm_apply_apply]⟩
theorem id_sys_at (h : Sys π x N N' vx A X) (hA : ∀ v w : ι, ∀ u ∈ N, A v = cj u (A w) → v = w) (v : ι) :
    ∀ Y ∈ LevelFlags₂ π x N', Y ≤ A v → Im p N Y ≠ Op p N → ∃! b : Φ, vx b = v ∧ ∃ s ∈ N ⊓ nz (A v), Y = cj s (X b) := by
  intro Y hY hle hi
  obtain ⟨φ, ⟨u, hu, e1, e2⟩, h2⟩ := h.2.2 Y hY _ (h.1 v) hle hi
  obtain rfl := hA _ _ u hu e2
  refine ⟨φ, ⟨rfl, u, ⟨hu, mem_normaliser_iff_conj_eq.2 e2.symm⟩, e1⟩, ?_⟩
  rintro b ⟨e3, s, hs, e4⟩
  exact h2 b ⟨s, hs.1, e4, by rw [e3, mem_normaliser_iff_conj_eq.1 hs.2]⟩
end
end AbsoluteGrothendieck.ClosedGroupLevels.Id
