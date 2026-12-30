import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.Coverings.FundamentalGroupOfCovering
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.Coverings.VertexGroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.Coverings.Flags
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.Coverings.FlagNumbering

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open Topology Filter AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag CuspidalGraphOfGroups)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (cu)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups PresAll)
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape Grd)
noncomputable section

theorem graphOfGroups_covering_theorem : Cov_Cut := by
  intro F _ _ _ _ _ _ k n G x N hS hG hv hN hn
  have : Finite (F ⧸ N) := N.quotient_finite_of_isOpen hN
  have hπ := isLocallyConstant_quotient_mk_of_isOpen₇ hN
  have hk : ∀ u : F, u ∈ N ↔ QuotientGroup.mk' N u = 1 := fun u => (QuotientGroup.eq_one_iff u).symm
  have hcu : ∀ t z : F, cu N t z = t * z ^ orderOf (QuotientGroup.mk' N z) * t⁻¹ := fun t z => by
    rw [← cu_ker_eq_conj_pow_orderOf, QuotientGroup.ker_mk']
  obtain ⟨m, pv, fv, hV⟩ := exists_double_coset_representatives G.D N
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := Nat.exists_eq_succ_of_ne_zero (hV 0 1).exists.choose.pos.ne'
  obtain ⟨k', n', pb, g, hB, hE, hL⟩ := covering_flags_over_edges_and_legs hS.2.1 N
  choose n1 g1 cf tb h1 h2 h3 h4 using fun v => vertexGroup_covering_cyc_eq hS _ hπ N hk v (hv v)
  obtain ⟨vx, ev, fb, q1, q2⟩ := exists_covering_flag_numbering (fun v => (hS.1 v).1) N pv fv pb g n1 cf tb hV hB h1 h2
  choose pe p1 p2 p3 using hE
  let D : Fin (r + 1) → Subgroup N := fun w =>
    (G.D (pv w)).comap ((MulAut.conj (fv w)⁻¹).toMonoidHom.comp N.subtype)
  have hD : ∀ (w : Fin (r + 1)) (d : N), d ∈ D w ↔ (fv w)⁻¹ * d * fv w ∈ G.D (pv w) := fun w d => by
    simp [D]
  choose α β z hP hC using fun w => h4 (pv w) (D w) (fv w) (hD w)
  let y : GraphFlag k' n' → N := fun b => ⟨cu N (fb b) (G.y (pb b)), ProfiniteSurfaceGroupLocal.Malnormality.cu_mem_of_isOpen hN _ _⟩
  have hy : ∀ b : GraphFlag k' n', y b ∈ D (vx b) := fun b => by
    have a := (q1 b).2.1
    have c : G.y (pb b) ∈ G.D (pv (vx b)) := (q1 b).1 ▸ G.hy _
    rw [hD]
    simpa [y, hcu, mul_assoc] using mul_mem (mul_mem a (pow_mem c _)) (inv_mem a)
  have ht : ∀ e : Fin k', fb (Sum.inl (e, true)) * G.t (pe e) * (fb (Sum.inl (e, false)))⁻¹ ∈ N := fun e => by
    obtain ⟨u, hu, e1⟩ := (q1 (Sum.inl (e, true))).2.2
    obtain ⟨u', hu', e2⟩ := (q1 (Sum.inl (e, false))).2.2
    simpa [e1, e2, p3, mul_assoc] using mul_mem hu (inv_mem hu')
  let S : NodalGraphShape k' n' := ⟨r, vx, fun w => g1 (pv w), fun w => n1 (pv w), ev⟩
  let A : Grd N S := ⟨D, y, hy, fun e => ⟨_, ht e⟩, α, β, z⟩
  have hA : ∀ e : Fin k', A.t e * A.y (Sum.inl (e, false)) * (A.t e)⁻¹ * A.y (Sum.inl (e, true)) = 1 := fun e => by
    have e1 := eq_inv_of_mul_eq_one_left (hS.2.1 (pe e))
    have e2 : orderOf (QuotientGroup.mk' N (G.y (Sum.inl (pe e, true)))) =
        orderOf (QuotientGroup.mk' N (G.y (Sum.inl (pe e, false)))) := by
      rw [← orderOf_inv, ← map_inv, ← e1, map_mul, map_mul, map_inv, orderOf_conj_eq]
    apply Subtype.ext
    change fb _ * G.t (pe e) * (fb _)⁻¹ * cu N (fb _) (G.y (pb _)) * (fb _ * G.t (pe e) * (fb _)⁻¹)⁻¹ *
      cu N (fb _) (G.y (pb _)) = 1
    rw [hcu, hcu, p1, p2, e2, ← inv_inv (G.y (Sum.inl (pe e, true))), ← e1, inv_pow, conj_pow]
    group
  have hc : Cov G N S A pv fv pb fb := by
    refine ⟨hD, hV, fun b => ⟨(q1 b).1, (q1 b).2.1, rfl⟩, fun b f => ?_,
      fun e => ⟨pe e, p1 e, p2 e, inv_mul_cancel_right _ _⟩, hL⟩
    refine (existsUnique_congr fun b' => and_congr_right fun _ => ?_).1 (hB b f)
    obtain ⟨u, hu, e⟩ := (q1 b').2.2
    constructor
    · rintro ⟨v, hv, w, hw, e'⟩
      exact ⟨v * u⁻¹, mul_mem hv (inv_mem hu), w, hw, by rw [e', e]; group⟩
    · rintro ⟨v, hv, w, hw, e'⟩
      exact ⟨v * u, mul_mem hv hu, w, hw, by rw [e', e]; group⟩
  refine ⟨k', n', S, A, pv, fv, pb, fb, hc, ⟨fun w => ⟨?_, h3 _, hP w, hC w _ fun c => ?_⟩, hA,
    fun j => IsConj.refl _⟩, covering_presents_open_subgroup hG hS.2.1 hN hc hA⟩
  · exact (hS.1 (pv w)).1.preimage ((continuous_const.mul continuous_subtype_val).mul continuous_const)
  · obtain ⟨e1, s, hs, e2⟩ := q2 w c
    change cu N (fb (ev w c).1) (G.y (pb (ev w c).1)) = _
    rw [hcu, e1, ← e2, mul_assoc _ s, ← ((commute_of_mem_cyc₄ hs).pow_left _).eq]
    group

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
