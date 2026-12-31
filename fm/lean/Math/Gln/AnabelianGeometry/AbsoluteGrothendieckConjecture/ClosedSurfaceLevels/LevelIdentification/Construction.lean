import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.LevelGraphIdentification.ImageGraphConstruction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.LevelIdentification.Connectedness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.LevelIdentification.Acyclicity

namespace AbsoluteGrothendieck.ClosedGroupLevels.Id
end AbsoluteGrothendieck.ClosedGroupLevels.Id

namespace AbsoluteGrothendieck.ClosedGroupLevels.Id
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.ClosedGroupLevels.Ba
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality (self_mem_procyclic procyclic_le_of_isClosed₄ procyclic_map_of_continuous procyclic_cuspElement_eq_inf cu_mem_of_isOpen)
noncomputable section
variable (p : ℕ) [Fact p.Prime]
theorem level_identification_construction_of (hNu : QuotientGenusAndHomologyAction p) (hLv : LevelTrees p) (h1 : OneCaseStatement p) (hX : Exa_Cut p) (hK : LevelKernelGroupsStatement p) (hT : TwistedConjugationAction p) (hD : InvertedEdgeVanishes p) (hF : Fld_Cut p)
    (hE : Eq_Cut p) : Bld_Cut p := by
  classical
  intro hp Γ E _ _ _ _ _ _ π g n α β x hA N N' _ _ ho hle hn L hL
  have : CompactSpace π.ker := id_ker hA.2.1
  have c : Cx π x N N' := levelPairProperties_of_isOpen hLv h1 hD hp hA ho hle hn
  have hU := hL.2.1
  obtain ⟨-, e2, -, ⟨r, A, hR⟩, e5⟩ := hE hp Γ E π g n α β x hA N N' ho hle hn
  choose γ al X a b z hloc using fun v : Fin (r + 1) => id_loc h1 hK hT hF hE hp hA c L hL (hR.1 v)
  have hS := id_sys c hR X (fun v i => ⟨((hloc v).1 i).1, ((hloc v).1 i).2.1, ((hloc v).1 i).2.2.1⟩)
    fun v => (hloc v).2.1
  have hn1 : L.n1 = 0 := hL.2.2.2.2.2.1.1
  have hn0 : n = 0 := hA.2.2.2.1
  obtain ⟨-, -, -, -, -, -, -, a8, -, -, a11, -⟩ := h1 hp Γ E π g n α β x hA N' ho
  have hCu : LevelCusps₂ π x N' = ∅ := Set.eq_empty_of_forall_notMem fun Y hY => by
    obtain ⟨j, -⟩ := a8 Y hY
    exact absurd j.pos (by omega)
  obtain ⟨C, C1, C2⟩ := id_cusp h1 hp hA c L hL
  obtain ⟨k, ee, he⟩ := id_edges c hS
  obtain ⟨el, hl⟩ := id_legs c hS C (fun j => absurd j.pos (by omega)) C2 fun j => absurd j.pos (by omega)
  let τ : GraphFlag k L.n1 ≃ (Σ v : Fin (r + 1), Fin (al v)) := (Equiv.sumCongr ee el).trans (Equiv.sumCompl _)
  have hS' := id_sys_equiv τ hS
  choose u hu u1 u2 using he
  choose w hw using fun φ : (Σ v : Fin (r + 1), Fin (al v)) => ((hloc φ.1).1 φ.2).2.2.2
  let y : GraphFlag k L.n1 → L.F1 := fun b => match b with
    | Sum.inl (e, false) => (L.q ⟨u e, hu e⟩)⁻¹ * (w (τ (Sum.inl (e, true))))⁻¹ * L.q ⟨u e, hu e⟩
    | Sum.inl (e, true) => w (τ (Sum.inl (e, true)))
    | Sum.inr j => w (τ (Sum.inr j))
  have hy : ∀ b : GraphFlag k L.n1, L.pre (Cyc (y b)) = Im p N (X (τ b).1 (τ b).2) := by
    rintro (⟨e, _ | _⟩ | j)
    · have h := conjSubgroup_cyc (L.q (⟨u e, hu e⟩ : N)⁻¹) (w (τ (Sum.inl (e, true))))⁻¹
      rw [id_cyc_inv] at h
      have h2 := congrArg L.pre h
      rw [pre_cj_q_eq_cj_pre, hw, map_inv, inv_inv] at h2
      refine h2.symm.trans ?_
      have h3 : X (τ (Sum.inl (e, true))).1 (τ (Sum.inl (e, true))).2 =
        cj (u e) (X (τ (Sum.inl (e, false))).1 (τ (Sum.inl (e, false))).2) := u1 e
      rw [h3, stabiliserImage_conj (hu e)]
      exact cj_inv_cj₂ _ _
    · exact hw _
    · exact hw _
  have hpre : ∀ v : Fin (r + 1), L.pre (((N ⊓ nz (A v)).subgroupOf N).map L.q) = Im p N (A v) :=
    fun v => id_pre_map L hU inf_le_left
  let G : CuspidalGraphOfGroups L.F1 k L.n1 :=
    { r := r
      D := fun v => ((N ⊓ nz (A v)).subgroupOf N).map L.q
      vx := fun b => (τ b).1
      y := y
      hy := fun b => (levelPreimage_le_iff L hU.2.1).1 (by
        rw [hy, hpre]; exact c.id_Im_le (hS'.2.1 b).1 (hS.1 _) (hS'.2.1 b).2.1 (hS'.2.1 b).2.2) (self_mem_procyclic (y b))
      t := fun e => L.q ⟨u e, hu e⟩
      gv := γ
      nv := al
      α := a
      β := b
      z := z
      ev := fun v => (Equiv.sigmaSubtype v).symm.trans (τ.subtypeEquiv fun _ => Iff.rfl).symm }
  have hAu : ∀ v w : Fin (r + 1), ∀ u ∈ N, A v = cj u (A w) → v = w := fun v w u hu h =>
    (hR.2 _ (hR.1 v)).unique ⟨1, one_mem _, (cj_one_left _).symm⟩ ⟨u, hu, h⟩
  have hlc : ∀ j : Fin L.n1, ∃ s ∈ N, C j = cj s (X (τ (Sum.inr j)).1 (τ (Sum.inr j)).2) := hl
  have hr : ∀ e : Fin k, G.t e * G.y (Sum.inl (e, false)) * (G.t e)⁻¹ * G.y (Sum.inl (e, true)) = 1 := fun e => by
    simp only [G, y]; group
  refine ⟨k, G, A, fun b => X (τ b).1 (τ b).2, ⟨fun v => ⟨(hloc v).2.2.2.1, ?_⟩, hr, fun j => ?_⟩,
    id_conn c L hL G hS' hAu hR.1 (fun _ => rfl) (fun e => ⟨⟨u e, hu e⟩, rfl, u1 e, u2 e⟩) (fun j => ?_) e2,
    levelIdentification_acyclic c L hL G hS' hpre hy hr (fun e => ⟨⟨u e, hu e⟩, rfl, u1 e, u2 e⟩) hCu a11
      (fun U η => hX hp Γ E π g n α β x hA N' U η), ?_, hR,
    fun v => ⟨rfl, hpre v⟩, fun b => ⟨(hS'.2.1 b).1, (hS'.2.1 b).2.1, (id_pre_ne L hU).1 (hy b ▸ (hS'.2.1 b).2.2), hy b⟩,
    id_sys_at hS' hAu⟩
  · rcases (hloc v).2.2.2.2 with ⟨m1, m2⟩ | ⟨m1, m2, m3⟩
    · refine Or.inl ⟨m1, fun j => m2 j _ ?_⟩
      have : τ (G.ev v j).1 = ⟨v, j⟩ := τ.apply_symm_apply _
      exact (hy _).trans (by rw [this])
    · refine Or.inr ⟨m1, m2, ?_⟩
      rintro b rfl
      exact (levelPreimage_inj L hU.2.1).1 ((m3 _).trans (hy b).symm)
  · obtain ⟨s, hs, e⟩ := hlc j
    refine id_cc_symm (id_cc.2 ⟨L.q ⟨s, hs⟩, (levelPreimage_inj L hU.2.1).1 ?_⟩)
    rw [pre_cj_q_eq_cj_pre, (C1 j).2, e, stabiliserImage_conj hs]
    exact congrArg _ (hy _).symm
  · obtain ⟨s, hs, e⟩ := hlc j
    have := c.conj_mem_levelCusps_of_pair (inv_mem hs) (C1 j).1
    rwa [e, cj_inv_cj₂] at this
  · choose ρ ρ1 ρ2 using fun v => (hloc v).2.2.1
    have n1 := e5 _ A ρ hR ρ1
    have n2 := ((hNu π.ker g n α β x N L.F1 L.q hn0 hA.2.2.2.2.1 hA.2.2.2.2.2.1 hL.1 hU).2 L.g1 L.n1 L.α1 L.β1 L.y
      hL.2.2.2.2.2.1).1
    have n3 : ∑ v : Fin (r + 1), (2 * γ v + al v) = ∑ v : Fin (r + 1), ρ v + (r + 1) := by
      simp only [← ρ2, Finset.sum_add_distrib]; simp
    show ∑ v : Fin (r + 1), (2 * γ v + al v) + 2 = 2 * L.g1 + L.n1 + 2 * (r + 1)
    omega
end
end AbsoluteGrothendieck.ClosedGroupLevels.Id
