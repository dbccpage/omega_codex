import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.OuterAutomorphisms.GradedPairs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.CommonKernel.ClassStabilizer
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.SolubleBaseCase

noncomputable section
namespace ProPGrothendieck.SO.A.U
open Multiplicative Filter Topology ProPGrothendieck.VirtuallySolubleAction
theorem no_normal_line (fx : NormalSubgroupNodeGivesNode) {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} (Z : SurfaceActionWeightCriterion.Ac Y) (_ki : Function.Injective Z.κ) {D : Subgroup Z.E} (d : IsClosed (D : Set Z.E)) (jD : Z.j.range ≤ D) (mo : IsInfiniteNodeFree (D.map Z.κ))
    (c : Multiplicative ℤ_[p] →* Z.E) (cc : Continuous c) (cD : ∀ z, c z ∈ D) (inf : ∀ n : ℕ, n ≠ 0 → Z.κ (c (.ofAdd 1)) ^ n ∉ In Y)
    {x : Y.Q} (x1 : x ≠ 1) {n : ℕ} (n0 : n ≠ 0) {g : Y.Q} (h : (Z.κ (c (.ofAdd 1)) ^ n) x ∈ (Subgroup.zpowers (g * x * g⁻¹)).topologicalClosure)
    (nr : ∀ᶠ e : D in nhds 1, ∀ z, e.1 * c z * e.1⁻¹ * (c z)⁻¹ ∈ Z.j.range) : False := by
  obtain ⟨cJ, iJ, -⟩ := Z.con
  have JL e q := (Z.inn e q).1
  have Jn : Z.j.range.Normal := ⟨by rintro _ ⟨q, rfl⟩ e; exact ⟨_, JL e q⟩⟩
  have jc : IsClosed (Z.j.range : Set Z.E) := (isCompact_range cJ).isClosed
  let π := QuotientGroup.mk' Z.j.range
  obtain ⟨T, cT, nT, hT⟩ := F.lc_st Z x1
  let G := ((π.comp c).comp (powMonoidHom n)).range.comap π
  have cG : IsClosed (G : Set Z.E) := (isCompact_range (QuotientGroup.continuous_mk.comp (cc.comp (continuous_pow _)))).isClosed.preimage QuotientGroup.continuous_mk
  have jG : ∀ y, Z.j y ∈ G := fun y => ⟨1, (map_one _).trans ((QuotientGroup.eq_one_iff (N := Z.j.range) _).2 ⟨y, rfl⟩).symm⟩
  have le : ∀ K : Subgroup Z.E, IsClosed (K : Set Z.E) → Z.j.range ≤ K → c (ofAdd 1) ^ n ∈ K → G ≤ K := fun K a j m e ⟨z, o⟩ => by
    rw [← mul_inv_cancel_left (c (z ^ n)) e]
    refine mul_mem (PadicInt.denseRange_natCast.induction_on (p := fun z => c (ofAdd z ^ n) ∈ K) z.toAdd (a.preimage (cc.comp (continuous_pow _))) fun i => ?_) (j (QuotientGroup.eq.1 o))
    rw [← nsmul_one i, ofAdd_nsmul, ← pow_mul, mul_comm i, pow_mul, map_pow, map_pow]
    exact pow_mem m i
  have gD := le D d jD (pow_mem (cD _) n)
  have nm : ∀ e, e ∈ Subgroup.normalizer (G : Set Z.E) ↔ ∀ g ∈ G, e * g * e⁻¹ ∈ G ∧ e⁻¹ * g * e ∈ G := fun e => ⟨fun h g m => ⟨(h g).1 m, (h _).2 (by simpa [mul_assoc] using m)⟩, fun h g => ⟨fun m => (h g m).1, fun m => by simpa [mul_assoc] using (h _ m).2⟩⟩
  obtain ⟨y, hy⟩ := fx p Y _ _ (compactness_condition_map cJ iJ JL cG jG) (compactness_condition_map cJ iJ JL (D := Subgroup.normalizer (G : Set Z.E)) (by
      simp only [show (Subgroup.normalizer (G : Set Z.E) : Set Z.E) = {e | _} from Set.ext nm, Set.ofPred_forall]
      exact isClosed_biInter fun g _ => (cG.preimage (by fun_prop)).inter (cG.preimage (by fun_prop))) fun y => G.le_normalizer (jG y)) (Subgroup.map_mono G.le_normalizer) (Subgroup.le_normalizer_map Z.κ) (by_contra fun z => by
      obtain ⟨i, o, -, w, -⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero z (a := Z.κ (c (ofAdd 1 ^ n))) ⟨_, ⟨_, rfl⟩, rfl⟩
      rw [map_pow, map_pow, ← pow_mul] at w
      exact inf _ (mul_ne_zero n0 o.ne') w) (fun k m => mo.2.2.1 k (Subgroup.map_mono gD m)) x (H.nd_of_relIndex_ne_zero (by
      rw [Subgroup.relIndex_eq_one.2 (Subgroup.map_mono (le T cT (by
        rintro _ ⟨y, rfl⟩
        exact hT _ y (by rw [show Z.κ (Z.j y) x = y * x * y⁻¹ from iJ (by rw [JL]; simp)]; exact Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _))) (hT _ g (map_pow Z.κ _ n ▸ h))))]; exact one_ne_zero) nT)
  refine mo.2.2.2 y (H.nd_of_relIndex_ne_zero ?_ hy)
  have : CompactSpace D := isCompact_iff_compactSpace.1 d.isCompact
  have := ((Subgroup.normalizer (G : Set Z.E)).subgroupOf D).quotient_finite_of_isOpen (Subgroup.isOpen_of_mem_nhds _ (nr.mono fun e o => (nm e.1).2 fun g ⟨z, w⟩ => by
    have k : π e * π g * (π e)⁻¹ = π g := w ▸ mul_inv_eq_one.1 ((QuotientGroup.eq_one_iff _).2 (o (z ^ n)))
    exact ⟨⟨z, w.trans k.symm⟩, z, w.trans (show π g = (π e)⁻¹ * π g * π e by rw [mul_assoc, ← mul_inv_eq_iff_eq_mul.1 k, inv_mul_cancel_left])⟩))
  rw [← Subgroup.relIndex_comap]
  exact mt (Subgroup.relIndex_eq_zero_of_le_left (Subgroup.le_comap_map _ _)) Subgroup.index_ne_zero_of_finite
end ProPGrothendieck.SO.A.U
