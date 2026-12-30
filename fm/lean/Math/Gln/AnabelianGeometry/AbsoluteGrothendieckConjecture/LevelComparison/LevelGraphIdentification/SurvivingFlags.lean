import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.LevelGraphIdentification.LevelPairs

namespace AbsoluteGrothendieck.LevelTreeComparison.Id
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.LevelTreeComparison.Ba
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality (self_mem_procyclic procyclic_le_of_isClosed₄ procyclic_map_of_continuous procyclic_cuspElement_eq_inf cu_mem_of_isOpen)
noncomputable section
theorem id_nz_closed {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {V : Subgroup F}
    (h : IsClosed (V : Set F)) : IsClosed (nz V : Set F) := by
  have : (nz V : Set F) = ⋂ a ∈ V, ((fun s => s * a * s⁻¹) ⁻¹' V ∩ (fun s => s⁻¹ * a * s) ⁻¹' V) := by
    ext s
    simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage]
    refine ⟨fun hs a ha => ⟨conj_mem_of_mem_normaliser₂ hs ha, by simpa using conj_mem_of_mem_normaliser₂ (inv_mem hs) ha⟩, fun hs => ?_⟩
    rw [mem_normaliser_iff_conj_eq]; ext a; rw [mem_cj_iff]
    exact ⟨fun ha => by simpa [mul_assoc] using (hs _ ha).1, fun ha => (hs a ha).2⟩
  rw [this]
  exact isClosed_biInter fun a _ => (h.preimage (by fun_prop)).inter (h.preimage (by fun_prop))
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* Γ} {n : ℕ} {x : Fin n → π.ker} {N N' : Subgroup π.ker}

theorem id_ker [CompactSpace E] (hπ : Continuous π) : CompactSpace π.ker :=
  isCompact_iff_compactSpace.mp (isClosed_singleton.preimage hπ : IsClosed (π.ker : Set E)).isCompact
variable (π N') in
def Loc (L : Lv x N) (V : Subgroup π.ker) (D : Subgroup L.F1) (γ al : ℕ) (X : Fin al → Subgroup π.ker)
    (α β : Fin γ → D) (z : Fin al → D) : Prop :=
  (∀ i : Fin al, X i ∈ LevelFlags π x N' ∧ X i ≤ V ∧ Im p N (X i) ≠ Op p N ∧ ∃ y : L.F1, L.pre (Cyc y) = Im p N (X i)) ∧
  (∀ Y ∈ LevelFlags π x N', Y ≤ V → Im p N Y ≠ Op p N → ∃! i : Fin al, ∃ s ∈ N ⊓ nz V, Y = cj s (X i)) ∧
  (∃ ρ : ℕ, HasCharacterRank p (Op p N) (Im p N V) ρ ∧ ρ + 1 = 2 * γ + al) ∧ IsClosed (D : Set L.F1) ∧
  ((MarkSys p α β z ∧ ∀ (i : Fin al) (y : L.F1), L.pre (Cyc y) = Im p N (X i) →
      ∃ d ∈ D, Cyc (z i : L.F1) = Cyc (d * y * d⁻¹)) ∨ (γ = 0 ∧ al = 2 ∧ ∀ i : Fin al, L.pre D = Im p N (X i)))
theorem id_loc (h1 : OneCaseStatement p) (hK : LevelKernelGroupsProperty p) (hT : TwistedConjugationAction p) (hF : Fld_Cut p) (hE : Eq_Cut p) (hp : p ≠ 2)
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {g : ℕ} {α β : Fin g → π.ker} (hA : IsMarkedProfiniteSurfaceExtension p π α β x)
    (c : Cx π x N N') (L : Lv x N) (hL : L.IsProPLevelWithTree π) {V : Subgroup π.ker} (hV : HasNonvanishingFlag π x N N' V) :
    ∃ (γ al : ℕ) (X : Fin al → Subgroup π.ker) (α β : Fin γ → ((N ⊓ nz V).subgroupOf N).map L.q)
      (z : Fin al → ((N ⊓ nz V).subgroupOf N).map L.q), Loc π N' L V _ γ al X α β z := by
  have : CompactSpace π.ker := id_ker hA.2.1
  have hU := hL.2.1
  obtain ⟨⟨KK, _, _, ac, hac⟩, -⟩ := hT hp Γ E π g n α β x hA N' c.op V hV.1
  obtain ⟨h, γ, m, ρ, al, z, X, a, f1, -, f3, f4, f5, f6, -, -, f9⟩ :=
    hF hp Γ E π g n α β x hA N N' c.op c.le c.nm V hV.1 KK ac hac L.F1 L.q hU
  obtain ⟨-, -, e3, -⟩ := hE hp Γ E π g n α β x hA N N' c.op c.le c.nm
  obtain ⟨-, k2, k3, -⟩ := (hK hp Γ E π g n α β x hA N' c.op).2 V hV.1
  have hKO : CentraliserModProPResidual₂ p N' V ⊓ N ≤ Op p N := fun s hs => by
    obtain ⟨m, a, b⟩ := k3 s ((k2 s).1 hs.1)
    exact id_cop a hs.2 (id_Op_mono c.le b)
  have u : ∀ Y ∈ LevelFlags π x N', Y ≤ V → Im p N Y ≠ Op p N → ∃! i : Fin al, ∃ s ∈ N ⊓ nz V, Y = cj s (X (a i)) := by
    intro Y hY hle hi
    obtain ⟨j, ⟨s, hs, rfl⟩, hj⟩ := f1.2 Y hY hle
    obtain ⟨i, rfl⟩ := (f4 j).1 fun h2 => hi ((Im_cj_eq_Op_iff (Subgroup.le_normalizer hs.1) _).2 h2)
    exact ⟨i, ⟨s, hs, rfl⟩, fun i' h' => f3 (hj _ h')⟩
  have h1al : 1 ≤ al := by
    obtain ⟨-, Y, a, b, d⟩ := hV
    obtain ⟨i, -⟩ := u Y a b d
    exact i.pos
  obtain ⟨g1, g2, g3⟩ := f9 h1al
  have eq := e3 V _ γ m ρ al z X a hV.1 f1 f3 f4 h1al f5 f6 g1
  obtain ⟨w, w1, w2, w3, -⟩ := g3 eq _ rfl
  have al1 : ∀ i : Fin al, Im p N (X (a i)) ≠ Op p N := fun i => (f4 _).2 ⟨i, rfl⟩
  have hw : ∀ i : Fin al, L.pre (Cyc (w i : L.F1)) = Im p N (X (a i)) := fun i => by
    obtain ⟨b1, b2, b3⟩ := f1.1 (a i)
    have hd := c.dead _ b1 V hV.1 b2 (al1 i)
    have : N ⊓ nz (X (a i)) = N ⊓ nz V ⊓ nz (X (a i)) :=
      le_antisymm (le_inf (le_inf inf_le_left hd) inf_le_right) (inf_le_inf_right _ inf_le_left)
    rw [w1 i ⟨z (a i), (z (a i)).2.1⟩ rfl, id_pre_cyc L hU hL.1, Im, this, b3, sup_assoc, sup_eq_right.2 hKO]
  have hcl : IsClosed ((((N ⊓ nz V).subgroupOf N).map L.q : Subgroup L.F1) : Set L.F1) := by
    have : CompactSpace N := isCompact_iff_compactSpace.1 (N.isClosed_of_isOpen hL.1).isCompact
    have hc := ((h1 hp Γ E π g n α β x hA N' c.op).1 V (Or.inl hV.1)).1
    rw [Subgroup.coe_map]
    exact ((((N.isClosed_of_isOpen hL.1).inter (id_nz_closed hc)).preimage
      continuous_subtype_val).isCompact.image hU.1).isClosed
  have c1 : ∀ i : Fin al, X (a i) ∈ LevelFlags π x N' ∧ X (a i) ≤ V ∧ Im p N (X (a i)) ≠ Op p N ∧
      ∃ y : L.F1, L.pre (Cyc y) = Im p N (X (a i)) := fun i => ⟨(f1.1 _).1, (f1.1 _).2.1, al1 i, _, hw i⟩
  rcases g2.eq_or_lt with h2 | h2
  · obtain ⟨g0, gD⟩ := w2 h2.symm
    exact ⟨γ, al, fun i => X (a i), 1, 1, 1, c1, u, ⟨ρ, f6, eq⟩, hcl, Or.inr ⟨g0, by omega, fun i => by rw [gD i, hw]⟩⟩
  · obtain ⟨α1, β1, w', m1, m2⟩ := w3 h2
    refine ⟨γ, al, fun i => X (a i), α1, β1, w', c1, u, ⟨ρ, f6, eq⟩, hcl, Or.inl ⟨m1, fun i y hy => ?_⟩⟩
    obtain ⟨d, hd⟩ := m2 i
    refine ⟨d, d.2, ?_⟩
    rw [(id_sub_eq hcl).1 hd, ← conjSubgroup_cyc, (levelPreimage_inj L hU.2.1).1 (hy.trans (hw i).symm), conjSubgroup_cyc]
    rfl
theorem id_cusp (h1 : OneCaseStatement p) (hp : p ≠ 2)
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {g : ℕ} {α β : Fin g → π.ker} (hA : IsMarkedProfiniteSurfaceExtension p π α β x)
    (c : Cx π x N N') (L : Lv x N) (hL : L.IsProPLevelWithTree π) : ∃ C : Fin L.n1 → Subgroup π.ker,
      (∀ j : Fin L.n1, C j ∈ LevelCusps π x N' ∧ L.pre (Cyc (L.y j)) = Im p N (C j)) ∧
      ∀ Y ∈ LevelCusps π x N', ∃ j : Fin L.n1, ∃ u ∈ N, Y = cj u (C j) := by
  have : CompactSpace π.ker := id_ker hA.2.1
  obtain ⟨-, -, -, -, -, -, a7, a8, -⟩ := h1 hp Γ E π g n α β x hA N' c.op
  obtain ⟨ho, hU, -, hl, hi, -⟩ := hL
  refine ⟨fun j => (Cyc (L.tb j * x (L.cb j) * (L.tb j)⁻¹) ⊓ N') ⊔ Op p N', fun j => ⟨(a7 _ _).1, ?_⟩, fun Y hY => ?_⟩
  · rw [← hi j ⟨_, cu_mem_of_isOpen ho _ _⟩ rfl, id_pre_cyc L hU ho, procyclic_cuspElement_eq_inf ho, Im]
    have h := (a7 (L.cb j) (L.tb j)).2
    apply le_antisymm
    · refine sup_le_sup_right (fun s hs => ⟨hs.2, (h.ge (Subgroup.mem_sup_left ⟨hs.1, c.nm hs.2⟩)).2⟩) _
    · refine sup_le (fun s hs => ?_) le_sup_right
      have h2 := h.le ⟨c.nm hs.1, hs.2⟩
      rw [sup_comm, ← SetLike.mem_coe, Subgroup.coe_mul_of_right_le_normalizer_left _ _
        (inf_le_right.trans (normaliser_le_normaliser_proPResidual N'))] at h2
      obtain ⟨o, ho, a, ha, rfl⟩ := h2
      have ho2 := id_Op_mono c.le ho
      exact mul_mem (Subgroup.mem_sup_right ho2)
        (Subgroup.mem_sup_left ⟨ha.1, (N.mul_mem_cancel_left (proPResidual_le₂ N ho2)).1 hs.1⟩)
  · obtain ⟨d, f, rfl⟩ := a8 Y hY
    obtain ⟨j, ⟨rfl, u, hu, z, hz, rfl⟩, -⟩ := hl d f
    refine ⟨j, u, hu, ?_⟩
    rw [cj_sup_distrib, cj_inf_distrib, cj_Op_of_mem_nz (c.nm hu), mem_normaliser_iff_conj_eq.1 (c.nm hu), ← conjSubgroup_cyc, ← conjSubgroup_cyc, cj_mul_left,
      cj_mul_left, cj_eq_self_of_mem hz]
end
end AbsoluteGrothendieck.LevelTreeComparison.Id
