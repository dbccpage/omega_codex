import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.TreeOrbitStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.CuspMatching.KernelsAgree
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Curves.SystemsOfRoots
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Part32
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FreeProPQuotients.LocallyConstantModule

noncomputable section
namespace ProPGrothendieck.SO.M
open Multiplicative ProPGrothendieck.MeasureValuedCocycles AbsoluteGrothendieck.SecondMomentDistributions
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (MarkSys Cusp)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [Pf Q] [T2Space Q] {g n : ℕ}
omit [T2Space Q] in
theorem to_S {a b : Fin g → Q} {x : Fin n → Q} (hP : ProP p Q) (hM : MarkSys p a b x) (u : Fin n → Multiplicative ℤ_[p] →* Q) (hu : ∀ c, Continuous (u c) ∧ u c (ofAdd 1) = x c) :
    ∃ S : CuspidalExtension.ProPSurfaceGroup p g n Q, ∀ c, S.c c (ofAdd 1) = x c := by
  obtain rfl : (fun c => u c (ofAdd 1)) = x := funext fun c => (hu c).2
  exact ⟨⟨a, b, fun c => ⟨u c, (hu c).1⟩, CuspidalExtension.Pp_of_proP hP, hM.2.2.1, hM.2.2.2⟩, fun _ => rfl⟩
variable (S : CuspidalExtension.ProPSurfaceGroup p g n Q)
theorem mem_cusp_iff_exists_conj (d : Q) : d ∈ Cusp (fun c => S.c c (ofAdd 1)) ↔ ∃ c q t, d = q * S.c c t * q⁻¹ := by
  constructor
  · rintro ⟨c, q, h⟩
    have le : Cyc (q * S.c c (ofAdd 1) * q⁻¹) ≤ ((MulAut.conj q).toMonoidHom.comp (S.c c).toMonoidHom).range :=
      Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 ⟨ofAdd 1, rfl⟩)
        (isCompact_range (f := fun t => q * S.c c t * q⁻¹) ((continuous_const.mul (S.c c).continuous).mul continuous_const)).isClosed
    obtain ⟨t, rfl⟩ := le h
    exact ⟨c, q, t, rfl⟩
  · rintro ⟨c, q, t, rfl⟩
    exact ⟨c, q, OrbifoldSurfaceGroup.xa_mem (A := S.c c) (H := (Cyc (q * S.c c (ofAdd 1) * q⁻¹)).comap (MulAut.conj q).toMonoidHom)
      ((Subgroup.isClosed_topologicalClosure _).preimage ((continuous_const.mul continuous_id).mul continuous_const)) (s := 1) (t := toAdd t)
      (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)) (one_dvd _)⟩
theorem to_cc : IsClosed (Cusp fun c => S.c c (ofAdd 1)) := by
  have e : Cusp (fun c => S.c c (ofAdd 1)) = ⋃ c, Set.range fun z : Q × Multiplicative ℤ_[p] => z.1 * S.c c z.2 * z.1⁻¹ := Set.ext fun d => by
    rw [mem_cusp_iff_exists_conj, Set.mem_iUnion]; exact exists_congr fun c => ⟨fun ⟨q, t, e⟩ => ⟨(q, t), e.symm⟩, fun ⟨z, e⟩ => ⟨z.1, z.2, e.symm⟩⟩
  rw [e]
  exact isClosed_iUnion_of_finite fun c => (isCompact_range ((continuous_fst.mul ((S.c c).continuous.comp continuous_snd)).mul continuous_fst.inv)).isClosed
theorem to_main {x : Fin n → Q} (hS : ∀ c, S.c c (ofAdd 1) = x c) (hn : 0 < n) (O : OpenNormalSubgroup Q) (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) (q : O.toSubgroup →* Y.Q) (qc : Continuous q) (qs : Function.Surjective q)
    (J : Set Q) (hJ : ∀ z, z ∈ J ↔ z = 1 ∨ z ∈ Cusp x) (ker : q.ker = primeSetResidualKernel {p} (Subtype.val ⁻¹' J)) (y : Q) (m : ℕ) (m0 : m ≠ 0) (u : O.toSubgroup) (e : u.1 = y ^ m) (h : q u = 1) :
    ∃ d ∈ Cusp x, ∃ k ∈ O, y = d * k := by
  obtain rfl : (fun c => S.c c (ofAdd 1)) = x := funext hS
  have cO : IsClosed (O.toSubgroup : Set Q) := O.toOpenSubgroup.isClosed
  have : CompactSpace O.toSubgroup := isCompact_iff_compactSpace.1 cO.isCompact
  choose ε hε using fun c => OrbifoldSurfaceGroup.sh_exp (S.c c) O.toSubgroup O.isOpen 1
  have he : ∀ c r t, r * S.c c (ofAdd t) * r⁻¹ ∈ O.toSubgroup ↔ (p : ℤ_[p]) ^ ε c ∣ t := fun c r t => (O.isNormal'.mem_comm_iff.trans (by simp)).trans (hε c t)
  let K : Subgroup Q := (Subgroup.normalClosure (Set.range fun c => S.c c (ofAdd ((p : ℤ_[p]) ^ ε c)))).topologicalClosure
  have nK : K.Normal := Subgroup.is_normal_topologicalClosure _
  have cK : IsClosed (K : Set Q) := Subgroup.isClosed_topologicalClosure _
  have gK : ∀ c, S.c c (ofAdd ((p : ℤ_[p]) ^ ε c)) ∈ K := fun c => Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure ⟨c, rfl⟩)
  have KO : K ≤ O.toSubgroup := Subgroup.topologicalClosure_minimal _ (Subgroup.normalClosure_le_normal (by
    rintro _ ⟨c, rfl⟩; have := (he c 1 _).2 dvd_rfl; rwa [one_mul, inv_one, mul_one] at this)) cO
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
    have le : K ≤ U.map O.toSubgroup.subtype := Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 fun z hz => by
      obtain ⟨_, ⟨c, rfl⟩, cj⟩ := Group.mem_conjugatesOfSet_iff.1 hz
      obtain ⟨r, rfl⟩ := isConj_iff.1 cj
      exact ⟨⟨_, (he c r _).2 dvd_rfl⟩, jU ((hJ _).2 (.inr ((mem_cusp_iff_exists_conj S _).2 ⟨c, r, _, rfl⟩))), rfl⟩) (cO.isClosedEmbedding_subtypeVal.isClosedMap _ (U.isClosed_of_isOpen oU))
    obtain ⟨w, wU, ew⟩ := le vK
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
  obtain ⟨-, tor, -⟩ := OrbifoldSurfaceGroup.orbifoldQuotientLemma2_holds p g n Q (Q ⧸ K) S φ _ pr nv hn
  obtain ⟨c, r, t, h2⟩ := tor (φ y) (isOfFinOrder_iff_pow_eq_one.2 ⟨m, Nat.pos_of_ne_zero m0, by rw [← map_pow, ← e]; exact (φ1 _).2 (qK u h)⟩)
  exact ⟨_, (mem_cusp_iff_exists_conj S _).2 ⟨c, r, t, rfl⟩, _, KO (QuotientGroup.eq.1 h2.symm), by group⟩
end
theorem to_of : InfiniteOrderOffCusps := fun p _ M y hy => by
  have : Pf M.Q := {}
  obtain ⟨S, hS⟩ := to_S M.pro M.mk' M.u M.lop
  have cc : IsClosed (Cusp M.x) := (funext hS : _ = M.x) ▸ to_cc S
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := (fun k => y * k) ⁻¹' (Cusp M.x)ᶜ) (cc.isOpen_compl.preimage (continuous_const.mul continuous_id)) (by simpa using hy)
  refine ⟨N, fun l le u n n0 e h => ?_⟩
  obtain ⟨d, hd, k, hk, rfl⟩ := to_main S hS (Nat.succ_pos _) l.O l.Y l.q l.con l.sur (⋃₀ MarkedSurfaceGroups.In M.x) (fun z => by
    rw [MarkedSurfaceGroups.In, Set.sUnion_insert]
    exact or_congr Iff.rfl ⟨fun ⟨_, ⟨c, r, rfl⟩, a⟩ => ⟨c, r, a⟩, fun ⟨c, r, a⟩ => ⟨_, ⟨c, r, rfl⟩, a⟩⟩) l.ker y n n0 u e h
  exact hN (show k⁻¹ ∈ N from inv_mem (le hk)) (by simpa using hd)
end ProPGrothendieck.SO.M
