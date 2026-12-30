import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part40
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part04.Part01

noncomputable section
namespace ProPGrothendieck.CurveTowers.X
open ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.T ProPGrothendieck.CurveTowers.W Multiplicative
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {Y : A.P.Su p} {O : OpenSubgroup Y.Q} {e : O.toSubgroup →* Multiplicative ℤ_[p]}
theorem x_on (c : Continuous e) {I : Subgroup Y.Q} (cl : IsClosed (I : Set Y.Q)) {d : O.toSubgroup} (m : d.1 ∈ I) (n : ¬ (p : ℤ_[p]) ∣ (e d).toAdd) (z) : ∃ g : O.toSubgroup, g.1 ∈ I ∧ e g = z := by
  have : CompactSpace O.toSubgroup := isCompact_iff_compactSpace.1 O.isClosed.isCompact
  have : CompactSpace (I.subgroupOf O.toSubgroup) := isCompact_iff_compactSpace.1 (cl.preimage continuous_subtype_val).isCompact
  exact (padicHom_surjective_of_isUnit (e.comp (I.subgroupOf O.toSubgroup).subtype) (c.comp continuous_subtype_val) (d := ⟨d, m⟩) (by_contra fun o => n ((PadicInt.norm_lt_one_iff_dvd _).1 (PadicInt.not_isUnit_iff.1 o))) z).elim fun g o => ⟨g, g.2, o⟩
theorem exists_inertia_not_dvd_of_large_class (ft : FT) {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D ζ} (na : IsNonarchimedean v) (cv : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) (z : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) {s ξ} {ρ : ℝ}
    (sm : IsSmoothWithCoordinate v D (fx (Qb p) T.af O) s) (ds : D s = 1) (l : IsLeadApproximation T v D ζ e ξ ρ) (h : v ξ = ρ) (lo : ‖ζ 1 - 1‖ < ρ) : ∃ d : O.toSubgroup, d.1 ∈ A.P.DistinguishedElements T v ∧ ¬ (p : ℤ_[p]) ∣ (e d).toAdd := by
  obtain ⟨y, a1, a2, a3, -, a5⟩ := exists_kummerRoot_normalForm na cv z sm (h ▸ l) (by rw [ds, v.map_one, mul_one, h]) lo
  obtain ⟨π0, π1⟩ := norm_sub_one_pos_and_lt_one (show IsPrimitiveRoot (ζ 1) p by simpa using (z 1).1)
  obtain ⟨ix, on, -⟩ := ft p Y T v D ζ O s na cv z sm e y _ a1 a2 rfl (by rwa [ds, v.map_one, mul_one, a5.eq na, h]) (by rw [ds, v.map_one, mul_one, a5.eq na, h]; exact (pow_le_of_le_one π0.le π1.le hp.1.ne_zero).trans_lt lo)
  obtain ⟨g, m, n⟩ := SetLike.not_le_iff_exists.1 fun o => hp.1.ne_one (ix.symm.trans (Subgroup.relIndex_eq_one.2 o))
  obtain ⟨d, i, k⟩ := on g m
  have j := inv_mem_iff.1 ((mul_mem_cancel_left m).1 (Subgroup.map_subtype_le _ k))
  exact ⟨⟨d, j⟩, i, fun o => n (by simpa using mul_mem k ((B.mem_Lk_iff e 1 d).2 ⟨j, by rwa [pow_one]⟩))⟩
end ProPGrothendieck.CurveTowers.X
