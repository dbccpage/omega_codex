import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.Model
import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.Spanning
import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.Transpose

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact

open Characters IsLocalRing

variable {p g : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {Φ : Extension (SurfaceGroup p g) G}

theorem Model.exists_mem_span_act (M : Model Φ) (h : Setting ρ Φ) (O : OpenSubgroup Φ.group) :
    ∃ n : ℕ, ∀ a ∈ maximalIdeal (Iwasawa p (Layer Φ.kernel)) ^ n,
      ∀ (f : Module.End (Iwasawa p (Layer Φ.kernel)) M.complex.module) (S : Finset (DualModule Φ)),
        ∃ b ∈ Submodule.span (ZMod p) (act (p := p) (U := derived Φ.kernel 1) '' (O ∩ torelli Φ)),
          ∀ s ∈ S, b s = M.transpose (a • f) s := by
  classical
  refine (M.exists_smul_mem_of_isClosed h O).imp fun n hn a ha f S => ?_
  let r : Module.End (ZMod p) (DualModule Φ) →ₗ[ZMod p] S → DualModule Φ := .pi fun s => .applyₗ s.1
  suffices r (M.transpose (a • f)) ∈
      (Submodule.span (ZMod p) (act (p := p) (U := derived Φ.kernel 1) '' (O ∩ torelli Φ))).map r from
    this.imp fun b hb => ⟨hb.1, fun s hs => congrFun hb.2 ⟨s, hs⟩⟩
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun l hl => ?_
  choose v hv using fun s : S => M.exists_duality_apply_eq (l ∘ₗ .single _ (fun _ : S => DualModule Φ) s)
  have hr (b) : l (r b) = ∑ s : S, M.duality (b s) (v s) := by
    rw [← Finset.univ_sum_single (r b), map_sum]
    exact Finset.sum_congr rfl fun s _ => (hv s _).symm
  let φ : (M.complex.module → M.complex.module) →+ ZMod p :=
    .mk' (fun u => ∑ s : S, M.duality s (u (v s))) fun _ _ => by
      simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  have hφ : Continuous φ :=
    continuous_finsetSum _ fun s _ => (M.continuous_duality s.1).comp (continuous_apply (v s))
  simp only [hr, M.duality_transpose]
  refine hn φ.ker (isClosed_eq hφ continuous_const)
    (fun u => Finset.sum_eq_zero fun s _ => M.duality_p_smul s.1 (u (v s))) (fun e he h1 => ?_) a ha f
  have := (Submodule.mem_dualAnnihilator l).1 hl _ (Submodule.mem_map_of_mem
    (Submodule.subset_span ⟨e⁻¹, ⟨inv_mem he, inv_mem (mem_torelli.2 h1)⟩, rfl⟩))
  simp only [hr, ← M.duality_rep] at this
  exact this

theorem finite_of_stable (h : Setting ρ Φ) (O : OpenSubgroup Φ.group) {A : Submodule (ZMod p) (DualModule Φ)}
    (hA : A ≠ ⊤) (hO : ∀ e ∈ O, ∀ s ∈ A, act e s ∈ A) : (A : Set (DualModule Φ)).Finite := by
  obtain ⟨M⟩ := nonempty_model Φ h.two_le
  obtain ⟨t, ht⟩ := not_forall.1 (mt Submodule.eq_top_iff'.2 hA)
  obtain ⟨v, hv, htv⟩ := not_forall₂.1 (mt M.mem_subspace_of_forall_duality_eq_zero ht)
  let N := ⨅ s ∈ A, (M.duality s).ker
  have hN (w) : w ∈ N ↔ ∀ s ∈ A, M.duality s w = 0 := by
    simp only [N, AddSubgroup.mem_iInf, AddMonoidHom.mem_ker]
  have hc : IsClosed (N : Set M.complex.module) := by
    simp only [N, AddSubgroup.coe_iInf]
    exact isClosed_iInter fun s => isClosed_iInter fun _ => isClosed_eq (M.continuous_duality s) continuous_const
  obtain ⟨n, hn⟩ := M.exists_smul_mem_of_stable h O hc (fun w => (hN _).2 fun s _ => M.duality_p_smul s w)
    (fun e he w hw => (hN _).2 fun s hs => by
      rw [M.duality_rep]
      exact (hN w).1 hw _ (hO _ (inv_mem he) s hs))
    ((hN v).2 hv) fun w hw => htv (hw ▸ M.duality_p_smul t w)
  refine (M.finite_filtration n).subset fun s hs => DualModule.mem_filtration.2 fun a ha =>
    M.duality_ext fun w => ?_
  rw [M.duality_smul, (hN _).1 (hn a ha w) s hs, map_zero, AddMonoidHom.zero_apply]

end MainClauses.AnabelianReciprocity.Tower.Exact
