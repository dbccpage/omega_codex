import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.AdmissibleFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.NormalFormOnCusps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.TransportAlongIsomorphism
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.KernelOfCharacter
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.OpenSubgroups

noncomputable section
namespace ProPGrothendieck.IR.J2
open ProPGrothendieck.CuspidalExtension
open ProPGrothendieck.MeasureValuedCocycles (Pf)
theorem isProPSurfaceGroup_of_index_eq_pow_closed {p : ℕ} [Fact p.Prime] (O : Type) [Group O] [TopologicalSpace O] (e : ℕ) :
    ∀ (g : ℕ) (Q : Type) [Group Q] [TopologicalSpace Q] [Pf Q] (_ : CuspidalExtension.ProPSurfaceGroup p (g + 2) 0 Q) (ι : O →* Q), Topology.IsEmbedding ι →
    IsClosed (ι.range : Set Q) → ι.range.index = p ^ e → ∃ (h : ℕ) (_ : CuspidalExtension.ProPSurfaceGroup p (h + 2) 0 O), h + 1 = p ^ e * (g + 1) := by
  have hp : p.Prime := Fact.out
  induction e with
  | zero =>
    intro g Q _ _ _ S ι h1 _ h3
    rw [pow_zero, Subgroup.index_eq_one, MonoidHom.range_eq_top] at h3
    obtain ⟨T, -⟩ := exists_proPSurfaceGroup_transport S ι h1 h3
    exact ⟨g, T, by simp⟩
  | succ e ih =>
    intro g Q _ _ _ S ι h1 h2 h3
    obtain ⟨c, c1, c2, c3⟩ := exists_character_zmod_trivial_on_proper_closed surfaceGroupBasicProperties_holds S.pro ι.range h2 (fun h => by
      rw [h, Subgroup.index_top] at h3
      exact (Nat.one_lt_pow e.succ_ne_zero hp.one_lt).ne h3)
    let U : OpenSubgroup Q := ⟨c.ker, c1 {1}⟩
    have hU : U.toSubgroup.index = p := by
      have : c.ker.index ∣ p := by
        rw [Subgroup.index_ker]
        simpa using Subgroup.card_subgroup_dvd_card c.range
      refine ((Nat.dvd_prime hp).1 this).resolve_left fun h => c3 ?_
      rwa [Subgroup.index_eq_one, MonoidHom.ker_eq_top_iff] at h
    obtain ⟨S', s1, s2, -⟩ := (characterKernel_of_surfaceGroupBasicProperties surfaceGroupBasicProperties_holds p g Q S).2 U hU
    have hT := surface_group_open_subgroups surfaceGroupBasicProperties_holds p g Q S' U hU s1 s2
    obtain ⟨k, hk⟩ : ∃ k, p * (g + 1) + 1 = k + 2 := ⟨p * (g + 1) - 1, by
      have : 0 < p * (g + 1) := Nat.mul_pos hp.pos g.succ_pos
      omega⟩
    rw [hk] at hT
    obtain ⟨T, -⟩ := hT
    haveI : Pf U := ((surfaceGroupBasicProperties_holds.2.2.2.1 p Q S.pro U.toSubgroup).2 U.isClosed).1
    have hm : ∀ x, ι x ∈ U := fun x => c2 _ ⟨x, rfl⟩
    have hr : (ι.codRestrict U hm).range = ι.range.subgroupOf U.toSubgroup := by
      ext x
      exact ⟨fun ⟨y, hy⟩ => ⟨y, congrArg Subtype.val hy⟩, fun ⟨y, hy⟩ => ⟨y, Subtype.ext hy⟩⟩
    obtain ⟨h, T', hT'⟩ := ih k U T (ι.codRestrict U hm) (h1.codRestrict _ hm) (by
      rw [hr]; exact h2.preimage continuous_subtype_val) (by
      have := Subgroup.relIndex_mul_index (H := ι.range) (K := U.toSubgroup) c2
      rw [hU, h3, pow_succ] at this
      rw [hr]
      exact Nat.eq_of_mul_eq_mul_right hp.pos this)
    exact ⟨h, T', by rw [hT', pow_succ, mul_assoc, show k + 1 = p * (g + 1) by omega]⟩
theorem openSubgroupIsSurfaceGroup_holds₃ : OpenSubgroupIsSurfaceGroup₂ := by
  intro p _ g n X O _
  have hy := X.hy
  rcases Nat.eq_zero_or_pos n with rfl | h0
  · obtain ⟨g, rfl⟩ : ∃ g', g = g' + 2 := ⟨g - 2, by omega⟩
    obtain ⟨e, he⟩ := X.M.S.pro O
    obtain ⟨h, T, hT⟩ := isProPSurfaceGroup_of_index_eq_pow_closed O e g X.F X.M.S O.toSubgroup.subtype Topology.IsEmbedding.subtypeVal (by
      rw [Subgroup.range_subtype]; exact O.isClosed) (by rw [Subgroup.range_subtype]; exact he)
    exact ⟨h + 2, 0, ⟨T⟩, Iff.rfl, by rw [he, show 2 * (g + 2) + 0 - 2 = (g + 1) * 2 by omega, ← mul_assoc, ← hT]; omega⟩
  obtain ⟨⟨k, i, q, e, cs⟩, H⟩ := OrbifoldSurfaceGroup.wt_SH p g n X.F X.M.S O.toSubgroup hy h0 O.isOpen
  obtain ⟨⟨h, T, c, -⟩, -⟩ := H k i q e cs
  obtain ⟨b, -⟩ := (cs.2 ⟨0, h0⟩ 1).exists
  exact ⟨h, k, ⟨T⟩, iff_of_false b.pos.ne' h0.ne', c⟩
end ProPGrothendieck.IR.J2
