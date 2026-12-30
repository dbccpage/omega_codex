import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.InfiniteOuterImageStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.TorsionInMarks

noncomputable section
namespace ProPGrothendieck.SO.M
open Multiplicative ProPGrothendieck.MeasureValuedCocycles AbsoluteGrothendieck.SecondMomentDistributions
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (MarkSys Cusp)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [Pf Q] [T2Space Q] {g n : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p g n Q)
theorem exists_subgroup_center_centralizer_mod {x : Fin n → Q} (hS : ∀ c, S.c c (ofAdd 1) = x c) (hn : 0 < n) (O : OpenNormalSubgroup Q) (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) (q : O.toSubgroup →* Y.Q) (qc : Continuous q) (qs : Function.Surjective q)
    (J : Set Q) (hJ : ∀ z, z ∈ J ↔ z = 1 ∨ z ∈ Cusp x) (ker : q.ker = primeSetResidualKernel {p} (Subtype.val ⁻¹' J)) :
    ∃ K : Subgroup Q, K.Normal ∧ K ≤ O.toSubgroup ∧ (∀ v : O.toSubgroup, q v = 1 ↔ v.1 ∈ K) ∧ (∀ H : Subgroup Q, IsClosed (H : Set Q) → (∀ z ∈ O.toSubgroup, z ∈ J → z ∈ H) → K ≤ H) ∧
      (∀ z, (∀ o ∈ O.toSubgroup, z * o * z⁻¹ * o⁻¹ ∈ K) → z ∈ K) ∧ ∀ c t, x c ∉ K → t * x c * t⁻¹ * (x c)⁻¹ ∈ K → ∃ r, t * (S.c c r)⁻¹ ∈ K := by
  obtain rfl : (fun c => S.c c (ofAdd 1)) = x := funext hS
  have cO : IsClosed (O.toSubgroup : Set Q) := O.toOpenSubgroup.isClosed
  have : CompactSpace O.toSubgroup := isCompact_iff_compactSpace.1 cO.isCompact
  choose ε hε using fun c => OrbifoldSurfaceGroup.sh_exp (S.c c) O.toSubgroup O.isOpen 1
  have he : ∀ c r t, r * S.c c (ofAdd t) * r⁻¹ ∈ O.toSubgroup ↔ (p : ℤ_[p]) ^ ε c ∣ t := fun c r t => (O.isNormal'.mem_comm_iff.trans (by simp)).trans (hε c t)
  let K : Subgroup Q := (Subgroup.normalClosure (Set.range fun c => S.c c (ofAdd ((p : ℤ_[p]) ^ ε c)))).topologicalClosure
  have nK : K.Normal := Subgroup.is_normal_topologicalClosure _
  have cK : IsClosed (K : Set Q) := Subgroup.isClosed_topologicalClosure _
  have gK : ∀ c, S.c c (ofAdd ((p : ℤ_[p]) ^ ε c)) ∈ K := fun c => Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure ⟨c, rfl⟩)
  have mn : ∀ H : Subgroup Q, IsClosed (H : Set Q) → (∀ z ∈ O.toSubgroup, z ∈ J → z ∈ H) → K ≤ H := fun H cH h => Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 fun z hz => by
    obtain ⟨_, ⟨c, rfl⟩, cj⟩ := Group.mem_conjugatesOfSet_iff.1 hz
    obtain ⟨r, rfl⟩ := isConj_iff.1 cj
    exact h _ ((he c r _).2 dvd_rfl) ((hJ _).2 (.inr ((mem_cusp_iff_exists_conj S _).2 ⟨c, r, _, rfl⟩)))) cH
  have KO : K ≤ O.toSubgroup := mn _ cO fun z h _ => h
  have JK : ∀ z ∈ O.toSubgroup, z ∈ J → z ∈ K := fun z zO zJ => by
    rcases (hJ z).1 zJ with rfl | zc
    · exact K.one_mem
    obtain ⟨c, r, t, rfl⟩ := (mem_cusp_iff_exists_conj S z).1 zc
    exact nK.conj_mem _ (OrbifoldSurfaceGroup.xa_mem cK (gK c) ((he c r (toAdd t)).1 zO)) r
  have pD : Pf (Q ⧸ K) := SO.V.profinite_quo K cK
  let φ : Q →ₜ* Q ⧸ K := ⟨QuotientGroup.mk' K, QuotientGroup.continuous_mk⟩
  have φ1 : ∀ z, φ z = 1 ↔ z ∈ K := fun z => QuotientGroup.eq_one_iff z
  have pr : OrbifoldSurfaceGroup.IsCuspPowerQuotient S φ (fun c => (p : ℤ_[p]) ^ ε c) := ⟨QuotientGroup.mk'_surjective K, by rw [show φ.toMonoidHom.ker = K from QuotientGroup.ker_mk' K]; rfl⟩
  have Kq : ∀ v : O.toSubgroup, v.1 ∈ K → q v = 1 := fun v vK => by
    change v ∈ q.ker
    rw [ker]
    refine Subgroup.mem_sInf.2 fun U ⟨_, oU, _, jU⟩ => ?_
    obtain ⟨w, wU, ew⟩ := mn (U.map O.toSubgroup.subtype) (cO.isClosedEmbedding_subtypeVal.isClosedMap _ (U.isClosed_of_isOpen oU)) (fun z zO zJ => ⟨⟨z, zO⟩, jU zJ, rfl⟩) vK
    rwa [← Subtype.ext (show w.1 = v.1 from ew)]
  have qK : ∀ v : O.toSubgroup, q v = 1 → v.1 ∈ K := fun v hv => by
    by_contra o
    have t1 : T2Space (Q ⧸ K) := inferInstance
    obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := Q ⧸ K) (U := {φ v.1}ᶜ) isClosed_singleton.isOpen_compl (fun a => o ((φ1 _).1 (Set.mem_singleton_iff.1 a).symm))
    have mem : v ∈ primeSetResidualKernel {p} (Subtype.val ⁻¹' J : Set O.toSubgroup) := ker ▸ hv
    have := Subgroup.mem_sInf.1 mem ((W.toSubgroup.comap φ.toMonoidHom).subgroupOf O.toSubgroup) ⟨inferInstance, (W.isOpen.preimage φ.continuous).preimage continuous_subtype_val, fun r hr dv => by
      obtain ⟨k, hk⟩ := S.pro ⟨W.toSubgroup.comap φ.toMonoidHom, W.isOpen.preimage φ.continuous⟩
      exact ((Nat.prime_dvd_prime_iff_eq hr Fact.out).1 (hr.dvd_of_dvd_pow ((dv.trans (Subgroup.relIndex_dvd_index_of_normal _ _)).trans hk.dvd))), fun z zJ =>
        show φ z.1 ∈ W.toSubgroup from ((φ1 _).2 (JK z.1 z.2 zJ)) ▸ W.toSubgroup.one_mem⟩
    exact hW this rfl
  have nv : OrbifoldSurfaceGroup.NotVirtuallyCommutative (Q ⧸ K) := fun U => by
    obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, nc⟩ := MotivicMarkedExtensions.W.Nv_surface_group Y ⟨((U.toSubgroup.comap φ.toMonoidHom).subgroupOf O.toSubgroup).map q,
      q.isOpenMap_of_sigmaCompact qs qc _ ((U.isOpen.preimage φ.continuous).preimage continuous_subtype_val)⟩
    refine ⟨φ a.1, ha, φ b.1, hb, fun c => nc ?_⟩
    have := Kq ((a * b)⁻¹ * (b * a)) (QuotientGroup.eq.1 (show φ (a.1 * b.1) = φ (b.1 * a.1) by rw [map_mul, map_mul]; exact c))
    rw [map_mul, map_inv, inv_mul_eq_one, map_mul, map_mul] at this
    exact this
  obtain ⟨-, -, -, cen, ctr, -⟩ := OrbifoldSurfaceGroup.orbifoldQuotientLemma2_holds p g n Q (Q ⧸ K) S φ _ pr nv hn
  refine ⟨K, nK, KO, fun v => ⟨qK v, Kq v⟩, mn, fun z h => (φ1 z).1 (ctr ⟨O.toSubgroup.map φ.toMonoidHom, QuotientGroup.isOpenMap_coe _ O.isOpen⟩ (φ z) ?_), fun c t h1 h2 => ?_⟩
  · rintro _ ⟨o, ho, rfl⟩
    have := (φ1 _).2 (h o ho)
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at this
    exact this
  · obtain ⟨-, r, hr⟩ := cen c c t (ofAdd 1) (ofAdd 1) (by
      have := (φ1 _).2 h2
      rwa [map_mul, map_inv, mul_inv_eq_one] at this) fun z => h1 ((φ1 _).1 z)
    exact ⟨r, (φ1 _).1 (by rw [map_mul, map_inv, hr, mul_inv_cancel])⟩
end ProPGrothendieck.SO.M
