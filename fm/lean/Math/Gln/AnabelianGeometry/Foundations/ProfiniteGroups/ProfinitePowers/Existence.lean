import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProfiniteIntegers.ProfinitePowers

noncomputable section

namespace PadicSections
namespace G
namespace ProfinitePowerExistence

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

theorem index_pos (N : Subgroup G) (hN : IsOpen (N : Set G)) : 0 < N.index := by
  have : Finite (G ⧸ N) := Subgroup.quotient_finite_of_isOpen N hN
  have : N.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero

def cand (x : G) (a : ProfiniteInteger) (N : {N : Subgroup G // IsOpenNormalSubgroup N}) : Set G :=
  {z | ∀ hN : 0 < N.1.index, z⁻¹ * x ^ (a.1 ⟨N.1.index, hN⟩).val ∈ N.1}

theorem isClosed_profinitePowCandidates (x : G) (a : ProfiniteInteger) (N : {N : Subgroup G // IsOpenNormalSubgroup N}) : IsClosed (cand x a N) := by
  unfold cand
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun hN => ?_
  have hc : Continuous fun z : G => z⁻¹ * x ^ (a.1 ⟨N.1.index, hN⟩).val :=
    continuous_inv.mul continuous_const
  exact (Subgroup.isClosed_of_isOpen N.1 N.2.1).preimage hc

theorem pow_congr (x : G) (M : Subgroup G) [M.Normal] (j k : ℕ) (h : j ≡ k [MOD M.index]) :
    (x ^ j)⁻¹ * x ^ k ∈ M := by
  apply QuotientGroup.eq.mp
  rw [QuotientGroup.mk_pow, QuotientGroup.mk_pow]
  apply (pow_eq_pow_iff_modEq).mpr
  apply h.of_dvd
  apply orderOf_dvd_of_pow_eq_one
  rw [← QuotientGroup.mk_pow]
  exact (QuotientGroup.eq_one_iff _).mpr (M.pow_index_mem x)

end ProfinitePowerExistence
end G
end PadicSections

namespace PadicSections
namespace G
namespace ProfinitePowerExistence

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] in
theorem val_modEq {m n : ℕ} [NeZero m] [NeZero n] (h : m ∣ n) (u : ZMod n) (w : ZMod m)
    (hc : ZMod.castHom h (ZMod m) u = w) : u.val ≡ w.val [MOD m] := by
  rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_val, ZMod.natCast_zmod_val, ← hc,
    ZMod.castHom_apply]

theorem exists_pow (x : G) (a : ProfiniteInteger) : ∃ y, IsProfinitePow x a y := by
  classical
  have hfip : ∀ u : Finset {N : Subgroup G // IsOpenNormalSubgroup N},
      (Set.univ ∩ ⋂ i ∈ u, cand x a i).Nonempty := by
    intro u
    let M : Subgroup G := u.inf (fun i => i.1)
    have hM : IsOpenNormalSubgroup M := by
      apply Finset.inf_induction (p := IsOpenNormalSubgroup)
      · exact ⟨by simp, inferInstance⟩
      · intro a1 h1 a2 h2
        have := h1.2
        have := h2.2
        exact ⟨by rw [Subgroup.coe_inf]; exact h1.1.inter h2.1, inferInstance⟩
      · intro b _
        exact b.2
    have hMpos := index_pos M hM.1
    refine ⟨x ^ (a.1 ⟨M.index, hMpos⟩).val, trivial, ?_⟩
    simp only [Set.mem_iInter]
    intro i hi hN
    have hle : M ≤ i.1 := Finset.inf_le hi
    have hdvd : i.1.index ∣ M.index := Subgroup.index_dvd_of_le hle
    have := i.2.2
    apply pow_congr x i.1
    have hc := a.2 ⟨i.1.index, hN⟩ ⟨M.index, hMpos⟩ hdvd
    have : NeZero M.index := ⟨hMpos.ne'⟩
    have : NeZero i.1.index := ⟨hN.ne'⟩
    exact val_modEq (m := i.1.index) (n := M.index) hdvd _ _ hc
  obtain ⟨y, -, hy⟩ := isCompact_univ.inter_iInter_nonempty (cand x a) (isClosed_profinitePowCandidates x a) hfip
  refine ⟨y, fun N hN hpos => ?_⟩
  have h1 := Set.mem_iInter.mp hy ⟨N, hN⟩ hpos
  have : NeZero N.index := ⟨hpos.ne'⟩
  exact ⟨_, ZMod.natCast_zmod_val (n := N.index) _, h1⟩

end ProfinitePowerExistence
end G
end PadicSections
