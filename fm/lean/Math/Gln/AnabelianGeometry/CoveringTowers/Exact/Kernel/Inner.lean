import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.Matlis
import Gln.AnabelianGeometry.CoveringTowers.Exact.Basic.Model
import Gln.AnabelianGeometry.CoveringTowers.Exact.Kernel.Depth

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Kernel

open Characters DualModule Topology Pointwise

theorem eventually_exists_mul_mem {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] {C N : Subgroup E} (hC : IsClosed (C : Set E)) (hN : IsClosed (N : Set E))
    (O : OpenSubgroup E) : ∀ᶠ e in 𝓝 1, ∀ m ∈ N, m * e ∈ C → ∃ n ∈ N, n ∈ O ∧ n * e ∈ C := by
  have closed : IsClosed (((N : Set E) \ (((C : Set E) ∩ N) * O))⁻¹ * (C : Set E)) :=
    hC.mul_left_of_isCompact (hN.sdiff O.isOpen.mul_left).isCompact.inv
  refine Filter.mem_of_superset (closed.compl_mem_nhds ?_) fun e he m hm hc => ?_
  · rintro ⟨m, ⟨hm, hn⟩, c, hc, e⟩
    exact hn ⟨m⁻¹, ⟨inv_eq_of_mul_eq_one_right e ▸ hc, hm⟩, 1, one_mem O, mul_one _⟩
  · obtain ⟨z, hz, n, hn, rfl⟩ : m ∈ ((C : Set E) ∩ N) * O := by_contra fun hn =>
      he ⟨m⁻¹, Set.inv_mem_inv.2 ⟨hm, hn⟩, _, hc, inv_mul_cancel_left m e⟩
    exact ⟨n, (N.mul_mem_cancel_left hz.2).1 hm, hn, (C.mul_mem_cancel_left hz.1).1 (mul_assoc z n e ▸ hc)⟩

variable {p g : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {Φ : Extension (SurfaceGroup p g) G}

theorem of_sub_one_smul_apply (x : Φ.kernel) (s : DualModule Φ) (v : derived Φ.kernel 1) :
    ((Iwasawa.of p (Layer.mk _ x) - 1) • s) v = s (MulAut.conjNormal x.1 v) - s v := by
  rw [sub_smul, one_smul, of_smul, ← map_inv, translation_mk, Characters.sub_apply, Subgroup.coe_inv,
    act_inv_apply]

theorem exists_mul_mem_magnusKernel (hg : 2 ≤ g) {c : Φ.group} (hc : c ∈ torelli Φ)
    (hH : ∀ s : DualModule Φ, act c s = s) :
    ∃ m ∈ derived Φ.kernel 1, m * c ∈ magnusKernel Φ (derived Φ.kernel 1) := by
  obtain ⟨M⟩ := nonempty_model Φ hg
  obtain ⟨z, hz⟩ : ∃ z : Φ.kernel → derived Φ.kernel 1, ∀ x, (z x).1 = c * x.1 * c⁻¹ * x.1⁻¹ :=
    ⟨fun x => ⟨_, mem_centralizerModulo.1 hc x x.2⟩, fun _ => rfl⟩
  have cocycle (x y : Φ.kernel) (s : DualModule Φ) :
      ((Iwasawa.of p (Layer.mk _ x) - 1) • s) (z y) = ((Iwasawa.of p (Layer.mk _ y) - 1) • s) (z x) := by
    let k : derived Φ.kernel 1 := ⟨_, commutator_mem_derived x.2 y.2⟩
    have : z x * MulAut.conjNormal x.1 (z y) * k =
        MulAut.conjNormal c k * (z y * MulAut.conjNormal y.1 (z x)) := by
      ext
      simp only [Subgroup.coe_mul, MulAut.conjNormal_apply, hz, k]
      group
    replace := congrArg s this
    simp only [Characters.map_mul, s.act_eq_self_iff.1 (hH s)] at this
    rw [of_sub_one_smul_apply, of_sub_one_smul_apply]
    linear_combination this
  obtain ⟨k, i, hik⟩ := (Fin.nontrivial_iff_two_le.2 (le_trans (by norm_num) M.complex.four_le)).exists_pair_ne
  choose x hx using fun i => Layer.mk_surjective Φ.kernel (M.complex.basis i)
  replace hx (i) : Iwasawa.of p (Layer.mk _ (x i)) - 1 = M.complex.param i := by rw [hx, Crowell.param]
  obtain ⟨w, hw⟩ := (M.forall_duality_eq_zero_iff (v := M.complex.param k • (M.hom (z (x i))).toAdd -
      M.complex.param i • (M.hom (z (x k))).toAdd)).1 fun s => by
    simp only [map_sub, ← M.duality_smul, M.duality_hom, ← hx, cocycle (x i), sub_self]
  obtain ⟨m, n, hm⟩ := exists_eq_param_smul M.complex hik
    (eq_add_of_sub_eq' (hw.trans (Nat.cast_smul_eq_nsmul (Iwasawa p (Layer Φ.kernel)) p w).symm))
  obtain ⟨m, rfl⟩ := M.exists_hom_eq m
  refine ⟨m, m.2, mem_magnusKernel.2 fun y hy => ?_⟩
  lift y to Φ.kernel using hy
  have e : m.1 * c * y.1 * (m.1 * c)⁻¹ * y.1⁻¹ = (m * z y * (MulAut.conjNormal y.1 m)⁻¹).1 := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, MulAut.conjNormal_apply, hz]
    group
  rw [e, Characters.mem_proPFrattini_iff (isClosed_derived_kernel Φ 1)]
  intro s
  have : s (z y) = ((Iwasawa.of p (Layer.mk _ y) - 1) • s) m := by
    obtain ⟨s, rfl⟩ : ∃ t, M.complex.param i • t = s := M.smul_surjective (not_dvd_param M.complex i) s
    rw [← hx, cocycle, ← M.duality_hom, hm, map_add, Nat.cast_smul_eq_nsmul, M.duality_p_smul, add_zero,
      ← M.duality_smul, M.duality_hom, hx, smul_comm]
  simp only [Characters.map_mul, Characters.map_inv, this, of_sub_one_smul_apply]
  ring

end MainClauses.AnabelianReciprocity.Tower.Exact.Kernel
