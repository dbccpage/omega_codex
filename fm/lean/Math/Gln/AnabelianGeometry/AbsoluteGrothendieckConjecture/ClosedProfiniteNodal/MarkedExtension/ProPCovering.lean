import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.WeightCondition.ProPExtensionOfCovering
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.MarkedExtension.WeightsFromVertices
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.NodalDataIntermediateStatements

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
open AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ St inc prj HasFiniteConjClassOrbit)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll MkAll cu IsOpenNormalInExtension Quo QuotientIsMarkedExtension IsQuotE ListsCuspDoubleCosets Img Up)
open AbsoluteGrothendieck.LevelTreeComparison (cj Op HasFiniteNormaliserOrbit)
open AbsoluteGrothendieck.LevelTreeComparison.Ba AbsoluteGrothendieck.LevelTreeComparison.MaximalProPQuotient AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality AbsoluteGrothendieck.CrossedProductTowers.CP AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.SufficientConditions
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape Grd)
noncomputable section
open AbsoluteGrothendieck.NodalSurfaceGroup (nl IsCyclotomicSurfaceExtension)
variable {p : ℕ} [Fact p.Prime] {Γ Γ1 : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
  [TotallyDisconnectedSpace E]
  {E2 : Type} [Group E2] [TopologicalSpace E2] [IsTopologicalGroup E2] [CompactSpace E2] [T2Space E2]
  [TotallyDisconnectedSpace E2] {π : E →* Γ} {k n k' : ℕ} {G : CuspidalGraphOfGroups π.ker k n} {N : Subgroup π.ker} {S : NodalGraphShape k' 0} {A : Grd N S}
  {pv : Fin (S.r + 1) → Fin (G.r + 1)} {fv : Fin (S.r + 1) → π.ker} {pb : GraphFlag k' 0 → GraphFlag k n} {fb : GraphFlag k' 0 → π.ker}

theorem exists_proP_extension_of_covering₂ (hSt : Stab_Cut p) (hHT : ClosedProPSurfaceNodal.HT_Cut p) (hLk : NodalSurfaceGroup.Link_Cut p) (hNd : ClosedProPSurfaceNodal.Nod_Cut p)
    (hp : p ≠ 2) {g : ℕ} {α β : Fin g → π.ker} {x : Fin n → π.ker} (H : IsClosedSurfaceGroupExtension p π α β x)
    (hG : Nod p π x g G) (hN : IsOpenNormalInExtension p π N) (hC : Cov G N S A pv fv pb fb) {EU : Subgroup E} {π1 : E2 →* Γ1}
    {Q : EU →* E2} {q : N →* π1.ker} (hQ : Quo p π N EU π1 Q q)
    (e1 : ∀ w : Fin (S.r + 1), ∀ e ∈ EU, ∃ u ∈ N, ∃ γ ∈ cj (fv w : E) (VertexStabiliser₂ G (pv w)), e = (u : E) * γ)
    (e2 : ∀ b : GraphFlag k' 0, ∀ e ∈ EU, ∃ u ∈ N, ∃ γ ∈ cj (fb b : E) (St G (pb b)), e = (u : E) * γ)
    {g1 : ℕ} {α1 β1 : Fin g1 → (⊤ : Subgroup π1.ker)} {A1 : Grd π1.ker S} {d : GraphFlag k' 0 → N}
    (hP : ProP p π1.ker) (hM : SurfSys p ⊤ g1 α1 β1) (hA : A1.gr.Good p (nl π1.ker) g1)
    (d1 : ∀ w : Fin (S.r + 1), A1.D w = (A.D w).map q ∧ (∀ j : Fin (S.nv w), (A1.z w j : π1.ker) = A1.y (S.ev w j).1) ∧
        ∀ u ∈ A.D w, q u = 1 ↔ CurveGroupIsomorphisms.InO p (A.D w) u)
    (d2 : ∀ b : GraphFlag k' 0, d b ∈ A.D (S.vx b) ∧ A1.y b = q (d b * A.y b * (d b)⁻¹))
    (d3 : ∀ e : Fin k', A1.t e = q (d (Sum.inl (e, true)) * A.t e * (d (Sum.inl (e, false)))⁻¹)) :
    IsCyclotomicSurfaceExtension p π1 α1 β1 ∧ MarkedGraphOfGroups.Nodes π1 (nl π1.ker) A1.gr.c := by
  obtain ⟨-, s2, -, s4, -, -, s7, s8, s9⟩ := hSt hp Γ E π g n α β x k G H hG
  obtain ⟨hΓ, hπ, hs, -⟩ := H
  have ⟨_, q2, q3, q4, q5, _, q7, q8, q9, q10⟩ := hQ
  have := ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p hπ
  have := ProfiniteSurfaceGroupLocal.TowerChain.as_cpt p q4
  have : CompactSpace N := isCompact_iff_compactSpace.1 (N.isClosed_of_isOpen hN.1).isCompact
  have hEv : ∀ (v : Fin (G.r + 1)) (a : π.ker), (a : E) ∈ VertexStabiliser₂ G v ↔ a ∈ G.D v := fun v a => by
    rw [← Subgroup.mem_map_iff_mem π.ker.subtype_injective, ← (s7 v).2.2]
    exact ⟨fun h => ⟨h, a.2⟩, fun h => h.1⟩
  choose B b1 b2 b3 hc b4 using fun w => exists_level_vertex_subgroup hp hΓ hπ hs (pv w) s4 (s7 _).1 (s7 _).2.1 (hEv _) (hG.1.1 _).1 (s2 _)
    (hG.1.1 _).2.1 (hG.2.2.2.2.2.2.2.2.2 _) hN hQ (fv w) (e1 w) (A.D w) (hC.1 w) (d1 w).2.2 _ (d1 w).1
  have key : ∀ (b : GraphFlag k' 0) (γ : E2), ∃ e : EU, π1 (Q e) = π1 γ ∧
      (e : E) ∈ cj ((d b * fb b : π.ker) : E) (St G (pb b)) := fun b γ => by
    obtain ⟨e, rfl⟩ := q7 γ
    obtain ⟨u, hu, a, ha, h1⟩ := e2 b e e.2
    have h2 : a ∈ EU := by
      have := EU.mul_mem (EU.inv_mem ((q2 u).2 hu)) e.2
      rwa [h1, inv_mul_cancel_left] at this
    have h3 := (q2 _).2 (d b).2
    refine ⟨⟨_, h3⟩ * ⟨a, h2⟩ * ⟨_, h3⟩⁻¹, Subtype.ext ?_, mem_cj_iff.2 (by simpa [mul_assoc] using mem_cj_iff.1 ha)⟩
    rw [q8, q8, h1]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, show π u = 1 from u.2,
      show π (d b : π.ker) = 1 from (d b : π.ker).2, one_mul, inv_one, mul_one]
  have k2 : ∀ (b : GraphFlag k' 0) (e : EU), (e : E) ∈ cj ((d b * fb b : π.ker) : E) (St G (pb b)) → Q e ∈ B (S.vx b) :=
    fun b e he => by
      obtain ⟨c1, c2, -⟩ := hC.2.2.1 b
      have h1 := (s8 _).2.1 (mem_cj_iff.1 he)
      rw [c1] at h1
      have h2 := (hEv _ _).2 ((G.D _).mul_mem ((hC.1 _ _).1 (d2 b).1) c2)
      refine b3 _ e (mem_cj_iff.2 ?_)
      convert mul_mem (mul_mem h2 h1) (inv_mem h2) using 1
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      group
  have hb : ∀ (b : GraphFlag k' 0) (γ : E2), ∃ η ∈ B (S.vx b), π1 η = π1 γ ∧ η ∈ ExtensionNormaliser π1 (Cyc (A1.y b)) := fun b γ => by
    obtain ⟨e, h1, h2⟩ := key b γ
    refine ⟨_, k2 b e h2, h1, ?_⟩
    rw [(d2 b).2]
    exact quotient_mem_normalizer_cyc hπ hN hQ (quotient_map_conjNormal₂ hQ) (mem_cyc_conj_cusp_iff hN.1 (hC.2.2.1 b).2.2 (d b)) e (mem_cj_iff.2 (mem_cj_iff.1 h2).2)
  have hpw : ∀ (γ : E2) (b : GraphFlag k' 0), ∃ η ∈ B (S.vx b), π1 η = π1 γ ∧
      MarkedGraphOfGroups.IsPadicPower₄ p (A1.y b) (MarkedGraphOfGroups.chE π1 γ) (MulAut.conjNormal η (A1.y b)) := fun γ b => by
    obtain ⟨e, h1, h2⟩ := key b γ
    refine ⟨_, k2 b e h2, h1, ?_⟩
    let Y : N := d b * A.y b * (d b)⁻¹
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (Y : π.ker) = (d b * fb b * G.y (pb b) * (d b * fb b)⁻¹) ^ m :=
      ⟨_, by
        rw [show (d b : π.ker) * fb b * G.y (pb b) * (d b * fb b)⁻¹ =
          d b * (fb b * G.y (pb b) * (fb b)⁻¹) * (d b : π.ker)⁻¹ by group, conj_pow]
        exact congrArg (fun a : π.ker => d b * a * (d b : π.ker)⁻¹) (hC.2.2.1 b).2.2⟩
    have h3 := st_pow_pow (profinitePow_conj (d b * fb b) ((s8 _).2.2.2.2.2.1 _ (mem_cj_iff.1 h2))) m
    have h4 : (d b * fb b * MulAut.conjNormal (((d b * fb b : π.ker) : E)⁻¹ * e * (d b * fb b : π.ker)) (G.y (pb b)) *
        (d b * fb b)⁻¹) ^ m = MulAut.conjNormal (e : E) (Y : π.ker) := by
      rw [hm, map_pow]
      refine congrArg (· ^ m) (Subtype.ext ?_)
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, MulAut.conjNormal_apply]
      group
    rw [← hm, h4] at h3
    obtain ⟨w, hw⟩ := exists_profinitePow Y (chF π (((d b * fb b : π.ker) : E)⁻¹ * e * (d b * fb b : π.ker)))
    have h5 := padicPow_of_profinitePow hP (profinitePow_map q q10.1 hw)
    rw [quotient_map_conjNormal₂ hQ e Y w (profinitePow_unique (profinitePow_map N.subtype continuous_subtype_val hw) h3), chF, st_zp_chA_eq_chG, map_mul π, map_mul π,
      map_inv π, show π (d b * fb b : π.ker) = 1 from (d b * fb b : π.ker).2, inv_one, one_mul, mul_one, ← q8, h1] at h5
    rw [(d2 b).2]
    exact h5
  have hME : ∀ γ : E2, NodalSurfaceGroup.ActsOnSecondHomologyBy p α1 β1 (MulAut.conjNormal γ) (MarkedGraphOfGroups.chE π1 γ) := fun γ =>
    hLk hp _ g1 α1 β1 k' _ _ _ _ hP hM hA (ProfiniteSurfaceGroupLocal.TowerChain.as_cont p π1 γ) (natBy_conjNormal_refl hc (fun w => (b2 w).2.2.1) γ (hpw γ))
  have hW : CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π1 := weights_proP_extension_of_vertices hHT hp q4 q5 hP hM hA hME b1 b2 hc fun e γ => by
    obtain ⟨a, h1, h2⟩ := key (Sum.inl (e, true)) γ
    obtain ⟨e0, c1, c2, c3⟩ := hC.2.2.2.2.1 e
    let τ : EU := ⟨_, (q2 _).2 (d (Sum.inl (e, true)) * A.t e * (d (Sum.inl (e, false)))⁻¹).2⟩
    refine ⟨_, k2 _ a h2, h1, ?_⟩
    rw [d3, ← q9 _ τ rfl, ← map_inv, ← map_mul, ← map_mul]
    refine k2 _ _ (mem_cj_iff.2 ?_)
    rw [c1] at h2
    rw [c2]
    convert (s9 _ _ _ ⟨e0, Or.inl ⟨rfl, rfl, rfl⟩⟩).2 _ |>.1 (mem_cj_iff.1 h2) using 1
    rw [show G.t e0 = (fb (Sum.inl (e, true)))⁻¹ * (A.t e * fb (Sum.inl (e, false))) by rw [c3]; group]
    simp only [τ, Subgroup.coe_mul, Subgroup.coe_inv]
    group
  refine ⟨⟨q3, q4, q5, hP, hM, hME, hW⟩, hNd hp Γ1 E2 π1 g1 α1 β1 k' A1.gr ⟨q3, q4, q5, hP, hM, hME, hW⟩ hA (graph_stabilizer_eq_top hc hb)
    fun w => nsv_of_maxCyc_mem_cusp q4 (b1 w) (hA.1.1 w).1 (hc w) _ fun c c1 c2 => ?_⟩
  obtain ⟨b, t, u, c3, c4, c5, c6⟩ := b4 w c c1 c2
  obtain ⟨b', rfl, a, a1, a2⟩ := exists_covering_flag_mem_cyc hN.1 hC w b c3 c4 u c5 (hG.1.1 _).1
  have : CompactSpace (A1.D (S.vx b')) := isCompact_iff_compactSpace.1 (hA.1.1 _).1.isCompact
  refine ⟨(S.ev _).symm ⟨b', rfl⟩, ⟨q (a * (d b')⁻¹), 
    (d1 _).1.ge ⟨_, mul_mem a1 (inv_mem (d2 b').1), rfl⟩⟩, ?_⟩
  rw [← Subgroup.mem_map_iff_mem (A1.D _).subtype_injective, procyclic_map_of_continuous _ continuous_subtype_val]
  show (c : π1.ker) ∈ Cyc (q (a * (d b')⁻¹) * (A1.z _ ((S.ev _).symm ⟨b', rfl⟩) : π1.ker) * (q (a * (d b')⁻¹))⁻¹)
  rw [(d1 _).2.1, Equiv.apply_symm_apply, (d2 b').2, ← map_inv, ← map_mul, ← map_mul, ← procyclic_map_of_continuous q q10.1]
  exact ⟨u, by simpa [mul_assoc] using a2, c6⟩

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
