import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.Stabilisers
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.ExtensionFunctoriality
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.FlagAction
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NodalCurves.NodalDataFieldStatements

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem as_stab_atEveryPrime (hRig : GraphOfGroupsRigidityAtEveryPrime p) (hF : TreeFunctorialityAtEveryPrime p) : VertexAndFlagStabilisersAtEveryPrime₂ p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x k G hH hG hN
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  have hP := hH.2.2.2.1
  have hM := hH.2.2.2.2.1
  have hS := hG.1
  have hR : G.Rig := hRig hp _ g n α β x k G hP hM hS hG.2.1 hG.2.2.1 hG.2.2.2.2.1
  choose I hL hI using exists_graphIso_natural_conjNormal_atEveryPrime hF hp hH hG hN
  have hT : ∀ (e : E) (b : GraphFlag k n), as_C G e b ((I e).τ b) := fun e b =>
    as_C_nat (u := padicCyclotomicChar (π e : padicAbsGaloisGroup p)) (hI e) b
  have hτ : ∀ e : E, e ∈ E1 G ↔ (I e).τ = Equiv.refl _ := fun e =>
    ⟨fun h => Equiv.ext fun b => flagAction_target_unique_atEveryPrime hp hP hS hR (hT e b) ((as_E1 e).1 h b),
      fun h => (as_E1 e).2 fun b => by have := hT e b; rwa [h] at this⟩
  have hop := as_E1_open hH.2.1 (fun v => (hS.1 v).1) _ hT
  have hcl : IsClosed (E1 G : Set E) := Subgroup.isClosed_of_isOpen _ hop
  have hker : π.ker ≤ E1 G := fun e he => as_E1_sat (e := 1) (by rw [he, map_one]) (one_mem _)
  have hmax := maxCyc_flag_generator_atEveryPrime hp hP hM hS hG.2.1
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
      exact ⟨⟨a, ha⟩, as_norm hP hM (hmax b) (((as_NE _ a).1 h1 _).1 (grp_self _)), rfl⟩
    · rintro _ ⟨d, hd, rfl⟩
      exact ⟨⟨hker d.2, Subgroup.le_normalizer ⟨d, hd, rfl⟩⟩, d.2⟩
  have hk : ∀ {a e : E}, π a = π e → e * a⁻¹ ∈ π.ker := fun {a e} h => by
    rw [MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]
  have hmap : ∀ A : Subgroup E, A ≤ E1 G → (∀ e ∈ E1 G, ∃ a : E, π a = π e ∧ a ∈ A) →
      A.map π = (E1 G).map π := fun A h1 h2 => le_antisymm (Subgroup.map_mono h1) (by
    rintro _ ⟨e, he, rfl⟩
    obtain ⟨a, ha, h⟩ := h2 e he
    exact ⟨a, h, ha⟩)
  refine ⟨hR, fun e => ⟨I e, hL e, hI e, hτ e⟩, hop, as_E1_normal _ hT, hker, fun v => ⟨hcl.inter
    (as_NE_closed _ (hS.1 v).1), hmap _ inf_le_left fun e he => ?_, hEv v⟩, fun b => ⟨hcl.inter
    (as_NE_closed _ (Subgroup.isClosed_topologicalClosure _)), fun γ hγ => ?_,
    hmap _ inf_le_left fun e he => ?_, hSt b, hmax b, fun γ hγ => ?_, fun γ hγ => ?_⟩, ?_⟩
  · obtain ⟨b, hb⟩ := G.ev v ⟨0, (hS.1 v).2.1.1⟩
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
    rw [(hτ γ).1 hγ.1, Equiv.refl_apply] at h3
    generalize f (G.vx b) * d = a at h3
    have h4 := (as_NE_cyc _ γ).1 hγ.2
    have h5 : a⁻¹ ∈ Cyc (G.y b) := by
      refine as_norm hP hM (hmax b) (grp_le_of_mem (power_mem_aux h3) ?_)
      have := conj_mem_cyc_conj_of_mem₂ a⁻¹ (h4.symm ▸ grp_self _ : G.y b ∈ Cyc (MulAut.conjNormal γ (G.y b)))
      rwa [inv_inv] at this ⊢
    rwa [as_comm hP h5 (h4 ▸ grp_self _), inv_mul_cancel_right] at h3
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

theorem as_tree_atEveryPrime (hN : MarkedExtensionNodesExistAtEveryPrime p) (hPre : GraphOfNodeFamilyExistsAtEveryPrime p) (hPT : PT_Cut p) (hMV : EdgeClassIsoMapsStabilisers p) (hPs : Pres_Cut p)
    (hL : Lim_Cut p) (hMk : Mark_Cut p) (hS : VertexAndFlagStabilisersAtEveryPrime₂ p) : MarkedTreeActionAtEveryPrime p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x hH
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  have hP := hH.2.2.2.1
  have hM := hH.2.2.2.2.1
  obtain ⟨k, c, h1, h2, h3, h4⟩ := hN hp Γ E π g n α β x hH
  obtain ⟨G0, a1, a2, a3, a4⟩ := hPre hPT hMV hp _ g n α β x k c hP hM h1 h2 h4
  obtain ⟨G, b1, b2, b3, b4, b5⟩ := hMk _ g n α β x k G0 hP hM a1 a2 a3
    (hL _ k n G0 (hPs _ g n α β x k G0 hP hM a1 a2 a3))
  have hc : ∀ e : Fin k, ConjCyc (c e) (G.c e) := fun e => by
    obtain ⟨t, ht⟩ := a4 e
    exact ⟨t, (b5 e).trans ht⟩
  have hG : G.Good p x g := by
    refine ⟨b1, ⟨fun e => ?_, fun e e' hne h => h2 e e' hne
      (conjCyc_trans (hc e) (conjCyc_trans h (conjCyc_symm₂ (hc e'))))⟩, b2, b3,
      hPs _ g n α β x k G hP hM b1 b2 b3, b4⟩
    obtain ⟨t, ht⟩ := hc e
    obtain ⟨s, hs⟩ := conjCyc_symm₂ (hc e)
    exact ⟨ProPTreeDecomposition.VertexGroupAction.maxCyc_of_cyc_eq ht (maxCyc_conj_of_maxCyc t (h1 e).1),
      fun h => (h1 e).2 (ProPTreeDecomposition.Top.mem_cusp_of_mem_cyc_conj h (hs ▸ grp_self _))⟩
  have hNo : Nodes π x G.c := fun z hz hx => (h3 z hz hx).trans (exists_congr fun e =>
    ⟨fun h => conjCyc_trans (conjCyc_symm₂ (hc e)) h, fun h => conjCyc_trans (hc e) h⟩)
  obtain ⟨hR, hA, -⟩ := hS hp Γ E π g n α β x k G hH hG hNo
  exact ⟨k, G, hG, hR, hNo, fun e => (hA e).imp fun I h => ⟨h.1, h.2.1⟩⟩

theorem graphRigidityAndAction_of_atEveryPrime (hI : InAtEveryPrime p) (hS : VertexAndFlagStabilisersAtEveryPrime₂ p) (hC : VertexCurvesExistAtEveryPrime p) (hZ : Zero_Cut p) : GraphVertexPropertiesAtEveryPrime p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x k G ε hH hG hN hε
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  obtain ⟨-, hA, h1, h2, -, h3, -⟩ := hS hp Γ E π g n α β x k G hH hG hN
  refine ⟨h1, h2, fun v => (h3 v).2, hC hI hS hp Γ E π g n α β x k G ε hH hG hN hε, ?_, fun h => ?_, ?_⟩
  · rintro rfl
    refine top_le_iff.1 fun e _ => ?_
    obtain ⟨I, hL, -, h⟩ := hA e
    exact h.2 (hZ _ n x k G I hG.1 hG.2.2.1 hG.2.2.2.1 hL).2
  · by_contra hk
    have e : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
    exact h _ (hG.2.1.1 e).1 (hG.2.1.1 e).2 ((hN _ (hG.2.1.1 e).1 (hG.2.1.1 e).2).2 ⟨e, conjCyc_refl₂ _⟩)
  · rintro rfl c hc hx h
    obtain ⟨e, -⟩ := (hN c hc hx).1 h
    exact e.elim0

theorem nodeGivesBranchPoint_of_atEveryPrime (hT : MarkedTreeActionAtEveryPrime p) (hV : GraphVertexPropertiesAtEveryPrime p) : NodalStatementAtEveryPrime p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x ε hH hε
  obtain ⟨k, G, hG, hR, hN, -⟩ := hT hp Γ E π g n α β x hH
  exact ⟨k, G, hG, hR, hN, hV hp Γ E π g n α β x k G ε hH hG hN hε⟩

end

end AbsoluteGrothendieck.MarkedGraphOfGroups
