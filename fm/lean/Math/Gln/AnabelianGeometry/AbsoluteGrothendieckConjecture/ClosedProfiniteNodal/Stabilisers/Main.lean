import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.NodalDataIntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.GraphFunctoriality.Stabilisers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.Stabilisers.GraphAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.Stabilisers.CyclotomicCharacter

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
open AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups Legs E1 VertexStabiliser₂ St inc as_C as_C0 as_E1 as_E1_sat as_C0_self as_NE as_NE_closed as_NE_cyc
  as_E1_normal cyc_conjNormal_eq_of_cyc_eq as_cyc_inv)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups PresAll)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def st_Rig : Prop := p ≠ 2 → ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] (k n : ℕ) (G : CuspidalGraphOfGroups F k n) (x : Fin n → F),
    n = 0 → 0 < k → HasHyperbolicVertexGroups G x → PresAll G →
    IsRigidProfiniteGraph G ∧ G.Conn p ∧ ∀ v : Fin (G.r + 1), 1 ≤ G.nv v

theorem st_rig (h1 : Cusp_Cut p) (h2 : Con_Cut) (h3 : Cov_Cut) (h4 : Cpl_Cut p) (h5 : Rig_Cut p) : st_Rig p :=
  h5 h1 h2 h3 h4

theorem st_stab (hRig : st_Rig p) : Stab_Cut p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x k G hH hN
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  have hS := hN.1
  obtain ⟨hR, hC, hnv⟩ := hRig hp _ k n G x hH.2.2.2.1 hN.2.2.1.2 hS hN.2.2.2.1
  choose u I hL hI using st_act hH.2.2.2.1 hN.2.2.1.2 hS hR hC hnv hN.2.2.2.2.2.1
  have hT : ∀ (e : E) (b : GraphFlag k n), as_C G e b ((I e).τ b) := fun e b =>
    st_C_nat (hI e) b
  have hτ : ∀ e : E, e ∈ E1 G ↔ (I e).τ = Equiv.refl _ := fun e =>
    ⟨fun h => Equiv.ext fun b => st_C_uniq hR (hT e b) ((as_E1 e).1 h b),
      fun h => (as_E1 e).2 fun b => by have := hT e b; rwa [h] at this⟩
  have hχ : ∀ e ∈ E1 G, (u e : ProfiniteInt₂) = chF π e := fun e he => by
    obtain ⟨f, -, h2⟩ := hI e
    obtain ⟨d, -, h3⟩ := h2 (Sum.inl (⟨0, hN.2.2.1.2⟩, true))
    rw [(hτ e).1 he, Equiv.refl_apply] at h3
    obtain ⟨s, hs⟩ := graphFixing_conj_flag_eq_pow_cyclotomic hS _ (hN.2.2.2.2.2.2.2.2.2 _) (hN.2.2.2.2.2.2.2.2.1 _).1 he
    exact st_exp_uniq hS hR (procyclic_eq_of_profinitePow_unit h3) h3 hs
  have hop := hN.2.2.2.2.2.2.1
  have hcl : IsClosed (E1 G : Set E) := Subgroup.isClosed_of_isOpen _ hop
  have hker : π.ker ≤ E1 G := fun e he => as_E1_sat (e := 1) (by rw [he, map_one]) (one_mem _)
  have hnorm : ∀ (b : GraphFlag k n) {s : π.ker}, s * G.y b * s⁻¹ ∈ Cyc (G.y b) → s ∈ Cyc (G.y b) := fun b s h =>
    inv_mem_iff.1 (st_norm hS hR b (by rwa [inv_inv]))
  have hA : ∀ (b : GraphFlag k n), ∀ e ∈ E1 G, ∃ a : E, π a = π e ∧ a ∈ St G b ∧ a ∈ VertexStabiliser₂ G (G.vx b) := by
    intro b e he
    obtain ⟨a, ha, h⟩ := (as_E1 e).1 he b
    have h1 := (as_C0_self a b).1 h
    exact ⟨a, ha, ⟨as_E1_sat ha he, h1.2⟩, as_E1_sat ha he, h1.1⟩
  have hEv : ∀ v : Fin (G.r + 1), VertexStabiliser₂ G v ⊓ π.ker = (G.D v).map π.ker.subtype := by
    intro v
    apply le_antisymm
    · rintro a ⟨⟨-, h1⟩, ha⟩
      refine ⟨⟨a, ha⟩, inv_mem_iff.1 (hR.1 v v (⟨a, ha⟩ : π.ker)⁻¹ fun d hd => ?_).2, rfl⟩
      rw [inv_inv]
      exact ((as_NE _ a).1 h1 d).1 hd
    · rintro _ ⟨d, hd, rfl⟩
      exact ⟨(inc G v ⟨d, hd⟩).2, d.2⟩
  have hSt : ∀ b : GraphFlag k n, St G b ⊓ π.ker = (Cyc (G.y b)).map π.ker.subtype := by
    intro b
    apply le_antisymm
    · rintro a ⟨⟨-, h1⟩, ha⟩
      exact ⟨⟨a, ha⟩, hnorm b (((as_NE _ a).1 h1 _).1 (grp_self _)), rfl⟩
    · rintro _ ⟨d, hd, rfl⟩
      exact ⟨⟨hker d.2, Subgroup.le_normalizer ⟨d, hd, rfl⟩⟩, d.2⟩
  have hk : ∀ {a e : E}, π a = π e → e * a⁻¹ ∈ π.ker := fun {a e} h => by
    rw [MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]
  have hmap : ∀ A : Subgroup E, A ≤ E1 G → (∀ e ∈ E1 G, ∃ a : E, π a = π e ∧ a ∈ A) →
      A.map π = (E1 G).map π := fun A h1 h2 => le_antisymm (Subgroup.map_mono h1) (by
    rintro _ ⟨e, he, rfl⟩
    obtain ⟨a, ha, h⟩ := h2 e he
    exact ⟨a, h, ha⟩)
  refine ⟨hR, hnv, fun e => ⟨u e, I e, hL e, hI e, hχ e, hτ e⟩, hop, as_E1_normal _ hT, hker, fun v => ⟨hcl.inter
    (as_NE_closed _ (hS.1 v).1), hmap _ inf_le_left fun e he => ?_, hEv v⟩, fun b => ⟨hcl.inter
    (as_NE_closed _ (Subgroup.isClosed_topologicalClosure _)), fun γ hγ => ?_,
    hmap _ inf_le_left fun e he => ?_, hSt b, hR.2.2.2.2.2 b, fun γ hγ => ?_, fun γ hγ => ?_⟩, ?_⟩
  · obtain ⟨b, hb⟩ := G.ev v ⟨0, hnv v⟩
    obtain ⟨a, ha, -, h⟩ := hA b e he
    exact ⟨a, ha, hb ▸ h⟩
  · obtain ⟨a, ha, h1, h2⟩ := hA b γ hγ.1
    have h3 : γ * a⁻¹ ∈ St G b ⊓ π.ker := ⟨(St G b).mul_mem hγ ((St G b).inv_mem h1), hk ha⟩
    rw [hSt b] at h3
    obtain ⟨d, hd, e1⟩ := h3
    have h4 : d ∈ G.D (G.vx b) :=
      Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 (G.hy b)) (hS.1 _).1 hd
    have h5 : γ * a⁻¹ ∈ VertexStabiliser₂ G (G.vx b) := e1 ▸ (inc G _ ⟨d, h4⟩).2
    simpa using mul_mem h5 h2
  · obtain ⟨a, ha, h, -⟩ := hA b e he
    exact ⟨a, ha, h⟩
  · obtain ⟨f, -, h2⟩ := hI γ
    obtain ⟨d, -, h3⟩ := h2 b
    rw [(hτ γ).1 hγ.1, Equiv.refl_apply, hχ γ hγ.1] at h3
    generalize f (G.vx b) * d = a at h3
    have h4 := (as_NE_cyc _ γ).1 hγ.2
    have h5 : a⁻¹ ∈ Cyc (G.y b) := by
      refine hnorm b (grp_le_of_mem (profinitePow_mem_procyclic h3) ?_)
      have := conj_mem_cyc_conj_of_mem₂ a⁻¹ (h4.symm ▸ grp_self _ : G.y b ∈ Cyc (MulAut.conjNormal γ (G.y b)))
      rwa [inv_inv] at this ⊢
    rwa [CrossedProductTowers.CP.mul_comm_of_mem_cyc₃ _ h5 (h4 ▸ grp_self _), inv_mul_cancel_right] at h3
  · obtain ⟨a, ha, h1, h2⟩ := hA b γ hγ.1
    have h3 : γ * a⁻¹ ∈ VertexStabiliser₂ G (G.vx b) ⊓ π.ker := ⟨(VertexStabiliser₂ G _).mul_mem hγ ((VertexStabiliser₂ G _).inv_mem h2), hk ha⟩
    rw [hEv] at h3
    obtain ⟨d, hd, e1⟩ := h3
    refine ⟨d, hd, ?_⟩
    rw [show (d : E) = γ * a⁻¹ from e1]
    simpa using h1
  · intro b1 b2 t hE
    have hrel : t * G.y b2 * t⁻¹ * G.y b1 = 1 := by
      obtain ⟨e, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ := hE
      · exact hS.2.1 e
      · rw [eq_inv_of_mul_eq_one_right (hS.2.1 e)]
        group
    have hc : Cyc (G.y b1) = Cyc (t * G.y b2 * t⁻¹) := by
      rw [eq_inv_of_mul_eq_one_right hrel, as_cyc_inv]
    refine ⟨hrel, fun γ => ?_⟩
    unfold St
    rw [Subgroup.mem_inf, Subgroup.mem_inf, Subgroup.mul_mem_cancel_right _ (hker t.2),
      Subgroup.mul_mem_cancel_left _ (inv_mem (hker t.2)), as_NE_cyc, as_NE_cyc, cyc_conjNormal_eq_of_cyc_eq γ hc, hc]
    refine and_congr Iff.rfl ?_
    have e1 : MulAut.conjNormal ((t : E)⁻¹ * γ * t) (G.y b2) =
        t⁻¹ * MulAut.conjNormal γ (t * G.y b2 * t⁻¹) * t⁻¹⁻¹ := Subtype.ext (by
      simp only [MulAut.conjNormal_apply, Subgroup.coe_mul, Subgroup.coe_inv]; group)
    rw [e1]
    generalize MulAut.conjNormal γ (t * G.y b2 * t⁻¹) = w
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [cyc_conj_eq_cyc_conj t⁻¹ h]; congr 1; group
    · rw [← cyc_conj_eq_cyc_conj t h]; congr 1; group

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
