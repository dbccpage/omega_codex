import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.TreeOrbitStatements

noncomputable section
namespace ProPGrothendieck.SO.M
open Filter Topology
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
variable {Q E : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
theorem mk_mp {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] (f : Q →* P) (c : Continuous f) {x z : Q} {y} (h : f x ∈ Cyc y) (m : z ∈ Cyc x) : f z ∈ Cyc y :=
  Subgroup.topologicalClosure_minimal _ (t := (Cyc y).comap f) (Subgroup.zpowers_le.2 h) ((Subgroup.isClosed_topologicalClosure _).preimage c) m
theorem self_mem_cyc₆ (x : Q) : x ∈ Cyc x := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers x)
theorem mem_cyc_conj_iff₅ {x z q : Q} : z ∈ Cyc (q * x * q⁻¹) ↔ q⁻¹ * z * q ∈ Cyc x := ⟨fun h => by
  simpa using mk_mp (MulAut.conj q⁻¹).toMonoidHom (show Continuous fun y => q⁻¹ * y * q⁻¹⁻¹ by fun_prop) (y := x) (by simpa [mul_assoc] using self_mem_cyc₆ x) h, fun h => by
  simpa [mul_assoc] using mk_mp (MulAut.conj q).toMonoidHom (show Continuous fun y => q * y * q⁻¹ by fun_prop) (self_mem_cyc₆ _) h⟩
theorem pow_mem_cyc_pow {x z : Q} (h : z ∈ Cyc x) (n : ℕ) : z ^ n ∈ Cyc (x ^ n) := closure_minimal (t := (· ^ n) ⁻¹' (Cyc (x ^ n) : Set Q)) (by
  rintro _ ⟨k, rfl⟩; exact Subgroup.le_topologicalClosure _ ⟨k, show (x ^ n) ^ k = (x ^ k) ^ n by group⟩) ((Subgroup.isClosed_topologicalClosure _).preimage (continuous_pow n)) h
variable [CompactSpace Q] [T2Space Q]
theorem exists_characteristic_level_le {p g n : ℕ} [Fact p.Prime] {a b : Fin g → Q} {x : Fin n → Q} (h : AbsoluteGrothendieck.CuspedSurfaceGroupWeights.MarkSys p a b x) (pro : AbsoluteGrothendieck.SecondMomentDistributions.ProP p Q) (W : OpenNormalSubgroup Q) : ∃ O ≤ W, MarkedSurfaceGroups.IsOpenCharacteristicSubgroup O.toSubgroup := by
  obtain ⟨e, he⟩ := pro _ W.isOpen inferInstance
  have := W.toSubgroup.quotient_finite_of_isOpen W.isOpen
  have := QuotientGroup.discreteTopology W.isOpen
  have : Finite {t : Q →* Q ⧸ W.toSubgroup // IsLocallyConstant t} := .of_injective (fun t => (t.1 ∘ a, t.1 ∘ b, t.1 ∘ x)) fun s t o => Subtype.ext ((h.2.2.2 _ (.of_card he) (t.1 ∘ a) (t.1 ∘ b) (t.1 ∘ x) (by
    simpa [AbsoluteGrothendieck.CuspedSurfaceGroupWeights.rel, map_list_prod, List.map_ofFn, Function.comp_def] using congrArg t.1 h.2.2.1)).unique ⟨s.2, congrFun (congrArg (·.1) o), congrFun (congrArg (·.2.1) o), congrFun (congrArg (·.2.2) o)⟩ ⟨t.2, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩)
  have o : IsOpen ((⨅ t : {t : Q →* Q ⧸ W.toSubgroup // IsLocallyConstant t}, t.1.ker : Subgroup Q) : Set Q) := by rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite fun t => t.2.isOpen_fiber 1
  exact ⟨⟨⟨_, o⟩, Subgroup.normal_iInf_normal fun _ => inferInstance⟩, fun y m => (QuotientGroup.eq_one_iff y).1 (Subgroup.mem_iInf.1 m ⟨QuotientGroup.mk' _, (IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk⟩),
    o, fun k c y m => Subgroup.mem_iInf.2 fun t => Subgroup.mem_iInf.1 m ⟨t.1.comp k.toMonoidHom, t.2.comp_continuous c⟩⟩
variable [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] {α : E →* MulAut Q} (c : Continuous fun z : E × Q => α z.1 z.2) (x : Q) {O : Subgroup Q}
omit [T2Space Q] in
theorem mk_cl (o : IsClosed (O : Set Q)) (t) : IsClosed {y | ∃ q ∈ O, (t * q)⁻¹ * y * (t * q) ∈ Cyc x} := by
  convert isClosedMap_fst_of_compactSpace _ ((o.preimage continuous_snd).inter ((Subgroup.isClosed_topologicalClosure (.zpowers x)).preimage (show Continuous fun z : Q × Q => (t * z.2)⁻¹ * z.1 * (t * z.2) by fun_prop))) using 1
  exact Set.ext fun y => ⟨fun ⟨q, a⟩ => ⟨(y, q), a, rfl⟩, fun ⟨z, a, e⟩ => ⟨z.2, e ▸ a⟩⟩
include c
theorem mk_H (o : IsClosed (O : Set Q)) (k : ∀ e, ∀ q ∈ O, α e q ∈ O) : ∃ H : Subgroup E, IsClosed (H : Set E) ∧ ∀ e, e ∈ H ↔ ∃ q ∈ O, q⁻¹ * α e x * q ∈ Cyc x := by
  have cl : IsClosed {e | ∃ q ∈ O, q⁻¹ * α e x * q ∈ Cyc x} := by simpa using (mk_cl x o 1).preimage (c.comp (continuous_id.prodMk (continuous_const (y := x))))
  let S : Submonoid E := ⟨⟨{e | ∃ q ∈ O, q⁻¹ * α e x * q ∈ Cyc x}, fun {a b} ⟨q, u, v⟩ ⟨r, s, t⟩ => ⟨α a r * q, mul_mem (k _ _ s) u, by
    simpa [mul_assoc] using mem_cyc_conj_iff₅.1 (mk_mp (α a).toMonoidHom (c.comp (continuous_const.prodMk continuous_id)) (mem_cyc_conj_iff₅.2 v) t)⟩⟩, 1, one_mem _, by simpa using self_mem_cyc₆ x⟩
  exact ⟨⟨S, fun {e} m => cl.mem_of_mapClusterPt (zpow_neg_one e ▸ mapClusterPt_self_zpow_atTop_pow e (-1)) (.of_forall (pow_mem (show e ∈ S from m)))⟩, cl, fun _ => .rfl⟩
theorem mk_op [n : O.Normal] (o : IsOpen (O : Set Q)) (k : ∀ e, ∀ q ∈ O, α e q ∈ O) (h : ∀ᶠ e in 𝓝 1, ∃ q, α e x ∈ Cyc (q * x * q⁻¹)) : ∃ V : OpenSubgroup E, ∀ e ∈ V, ∃ q ∈ O, α e x ∈ Cyc (q * x * q⁻¹) := by
  obtain ⟨H, -, a⟩ := mk_H c x (O.isClosed_of_isOpen o) k
  obtain ⟨N, -, b⟩ := mk_H (α := MulAut.conj) (O := ⊥) (show Continuous fun z : Q × Q => z.1 * z.2 * z.1⁻¹ by fun_prop) x isClosed_singleton (by simp)
  simp only [Subgroup.mem_bot, exists_eq_left, inv_one, one_mul, mul_one, MulAut.conj_apply] at b
  have := O.quotient_finite_of_isOpen o
  refine ⟨⟨H, H.isOpen_of_mem_nhds (g := 1) ?_⟩, fun e m => ((a e).1 m).imp fun _ w => ⟨w.1, mem_cyc_conj_iff₅.2 w.2⟩⟩
  filter_upwards [h, eventually_all.2 fun t : Q ⧸ O => show ∀ᶠ e in 𝓝 1, (¬ ∃ q ∈ O, (t.out * q)⁻¹ * x * (t.out * q) ∈ Cyc x) → ¬ ∃ q ∈ O, (t.out * q)⁻¹ * α e x * (t.out * q) ∈ Cyc x from eventually_imp_distrib_left.2 fun w =>
    ((mk_cl x (O.isClosed_of_isOpen o) t.out).isOpen_compl.preimage (c.comp (continuous_id.prodMk (continuous_const (y := x))))).mem_nhds (by simpa using w)] with e ⟨q, u⟩ v
  obtain ⟨s, w⟩ := QuotientGroup.mk_out_eq_mul O q
  obtain ⟨r, r1, r2⟩ := not_imp_not.1 (v q) ⟨s⁻¹, inv_mem s.2, by simpa [w] using mem_cyc_conj_iff₅.1 u⟩
  have := (b _).1 ((inv_mem_iff (x := q * s * r)).1 ((b _).2 (by simpa [w] using r2)))
  exact (a e).2 ⟨_, n.conj_mem _ (inv_mem (mul_mem s.2 r1)) q, by simpa [mul_assoc] using mk_mp (MulAut.conj (q * s * r)).toMonoidHom (show Continuous fun y => q * s * r * y * (q * s * r)⁻¹ by fun_prop) this (mem_cyc_conj_iff₅.1 u)⟩
end ProPGrothendieck.SO.M
