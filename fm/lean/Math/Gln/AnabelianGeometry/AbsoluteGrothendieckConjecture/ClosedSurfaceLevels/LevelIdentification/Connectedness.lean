import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.LevelGraphIdentification.Connectedness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.LevelIdentification.FlagSystem

namespace AbsoluteGrothendieck.ClosedGroupLevels.Id
end AbsoluteGrothendieck.ClosedGroupLevels.Id

namespace AbsoluteGrothendieck.ClosedGroupLevels.Id
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.ClosedGroupLevels.Ba
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality (self_mem_procyclic procyclic_le_of_isClosed₄ procyclic_map_of_continuous procyclic_cuspElement_eq_inf cu_mem_of_isOpen)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* Γ} {n : ℕ} {x : Fin n → π.ker} {N N' : Subgroup π.ker}

theorem id_conn (c : Cx π x N N') (L : Lv x N) (hL : LIs π L) {k : ℕ} (G : CuspidalGraphOfGroups L.F1 k L.n1)
    {A : Fin (G.r + 1) → Subgroup π.ker} {X : GraphFlag k L.n1 → Subgroup π.ker} (h : Sys π x N N' G.vx A X)
    (hA : ∀ v w : Fin (G.r + 1), ∀ u ∈ N, A v = cj u (A w) → v = w) (hal : ∀ v : Fin (G.r + 1), HasNontrivialFlagStabiliser π x N N' (A v))
    (hD : ∀ v : Fin (G.r + 1), G.D v = ((N ⊓ nz (A v)).subgroupOf N).map L.q)
    (he : ∀ e : Fin k, ∃ u : N, L.q u = G.t e ∧ X (Sum.inl (e, true)) = cj (u : π.ker) (X (Sum.inl (e, false))) ∧
      cj (u : π.ker) (A (G.vo e)) ≠ A (G.vt e)) (hc : ∀ j : Fin L.n1, X (Sum.inr j) ∈ LevelCusps₂ π x N')
    (hE : ∀ (U : Subgroup π.ker) (f : Subgroup π.ker → Prop), IsOpen (U : Set π.ker) → Op p N ≤ U → U ≤ N →
        (∀ W ∈ LevelVertices₂ π x N', ∀ u ∈ U, f (cj u W) ↔ f W) →
        (∀ X V1 V2 : Subgroup π.ker, Ends π x N' X V1 V2 → Im p N X ≠ Op p N → (f V1 ↔ f V2)) →
        ∀ V1 V2 : Subgroup π.ker, HasNontrivialFlagStabiliser π x N N' V1 → HasNontrivialFlagStabiliser π x N N' V2 → (f V1 ↔ f V2)) : G.Conn p := by
  intro b b1 b2 b3 v0 v1 f0 f1
  obtain ⟨U, U1, U2⟩ := id_open b b1
  have hU := hL.2.1
  let f : Subgroup π.ker → Prop := fun W => ∃ (v : Fin (G.r + 1)) (u : N), W = cj (u : π.ker) (A v) ∧ b v (L.q u) = b v0 f0
  have hf : ∀ (v : Fin (G.r + 1)) (u : N), f (cj (u : π.ker) (A v)) ↔ b v (L.q u) = b v0 f0 := fun v u => by
    refine ⟨?_, fun h => ⟨v, u, rfl, h⟩⟩
    rintro ⟨w, t, e1, e2⟩
    have e3 : A v = cj ((u⁻¹ * t : N) : π.ker) (A w) := by
      rw [Subgroup.coe_mul, cj_mul_left, ← e1, Subgroup.coe_inv, cj_inv_cj₂]
    obtain rfl := hA _ _ _ (u⁻¹ * t).2 e3
    rw [← e2, ← b2 v (L.q u) (L.q (u⁻¹ * t)) (hD v ▸ ⟨_, ⟨(u⁻¹ * t).2, mem_normaliser_iff_conj_eq.2 e3.symm⟩, rfl⟩), ← map_mul,
      mul_inv_cancel_left]
  have inv : ∀ W : Subgroup π.ker, ∀ u ∈ L.pre U, f W → f (cj u W) := by
    rintro W u hu ⟨v, t, rfl, e⟩
    obtain ⟨hu1, hu2⟩ := (mem_levelPreimage_iff L).1 hu
    exact ⟨v, ⟨u, hu1⟩ * t, (cj_mul_left _ _ _).symm, by rw [map_mul, U2 _ hu2, e]⟩
  have key := hE (L.pre U) f (hL.1.isOpenEmbedding_subtypeVal.isOpenMap _ (U1.preimage hU.1)) (proPResidual_le_levelPreimage L hU U)
    (pre_leN L U) (fun W _ u hu => ⟨fun h => by simpa [cj_inv_cj₂] using inv _ _ (inv_mem hu) h, inv W u hu⟩) ?_
  · obtain ⟨u0, rfl⟩ := hU.2.1 f0
    obtain ⟨u1, rfl⟩ := hU.2.1 f1
    exact ((hf _ _).1 ((key _ _ (c.alive_conj_of_mem u0.2 (hal v0)) (c.alive_conj_of_mem u1.2 (hal v1))).1 ((hf _ _).2 rfl))).symm
  rintro Y V1 V2 ⟨y1, y2, y3, y4, y5, y6⟩ hi
  obtain ⟨φ, ⟨u, hu, e1, e2⟩, -⟩ := h.2.2 Y (Or.inl y1) V1 y2 y5 hi
  have wu : ∀ W ∈ LevelVertices₂ π x N', Y ≤ W → W ≠ V1 → V2 = W := fun W a b d =>
    (c.existsUnique_other_levelVertex₂ y1 y2 y5).unique ⟨y3, y6, y4.symm⟩ ⟨a, b, d⟩
  have hf' : ∀ (v : Fin (G.r + 1)) (u : π.ker) (hu : u ∈ N), f (cj u (A v)) ↔ b v (L.q ⟨u, hu⟩) = b v0 f0 :=
    fun v u hu => hf v ⟨u, hu⟩
  clear_value f
  rcases φ with ⟨e, _ | _⟩ | j
  · obtain ⟨⟨t, ht⟩, t1, t2, t3⟩ := he e
    have hm := N.mul_mem hu (N.inv_mem ht)
    have e4 : V2 = cj (u * t⁻¹) (A (G.vt e)) := by
      refine wu _ (c.conj_mem_levelVertices_of_pair hm (h.1 _)) ?_ fun h => t3 ?_
      · have := (h.2.1 (Sum.inl (e, true))).2.1
        rw [t2, ← cj_le_cj_iff (f := u * t⁻¹), cj_mul_left, cj_inv_cj₂, ← e1] at this
        exact this
      · rw [e2, cj_mul_left, cj_eq_cj_iff] at h
        rw [CuspidalGraphOfGroups.vo, ← h, cj_cj_inv₂]
    have e5 : L.q ⟨u * t⁻¹, hm⟩ * G.t e = L.q ⟨u, hu⟩ := by
      rw [← t1, ← map_mul]; congr 1; exact Subtype.ext (inv_mul_cancel_right u t)
    rw [e4, e2, hf' _ _ hm, hf' _ _ hu, ← b3 e, e5]; rfl
  · obtain ⟨⟨t, ht⟩, t1, t2, t3⟩ := he e
    have hm := N.mul_mem hu ht
    have e4 : V2 = cj (u * t) (A (G.vo e)) := by
      refine wu _ (c.conj_mem_levelVertices_of_pair hm (h.1 _)) ?_ fun h => t3 ?_
      · rw [e1, t2, ← cj_mul_left]
        exact cj_le_cj_iff.2 (h.2.1 (Sum.inl (e, false))).2.1
      · rw [e2, cj_mul_left, cj_eq_cj_iff] at h
        exact h
    have e5 : L.q ⟨u * t, hm⟩ = L.q ⟨u, hu⟩ * G.t e := by rw [← t1, ← map_mul]; rfl
    rw [e4, e2, hf' _ _ hm, hf' _ _ hu, e5, b3 e]; rfl
  · exact absurd (e1 ▸ c.conj_mem_levelCusps_of_pair hu (hc j)) (Set.disjoint_left.1 c.dis y1)
end
end AbsoluteGrothendieck.ClosedGroupLevels.Id
