import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Reduction.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.TorsionInMarks
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.Steps.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.Part01.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.Part02.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Part42
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Part32
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionTwo.SectionOne.Part02

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
open Filter Topology ProPGrothendieck.CuspidalExtension AbsoluteGrothendieck.MarkedGraphOfGroups Multiplicative
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (MarkSys Cusp)
open AbsoluteGrothendieck.SecondMomentDistributions (ProP)
section
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {P : Type} [Group P] [TopologicalSpace P] [Pf P]
omit [Fact p.Prime] in
theorem mem_sUnion_in_iff_eq_one_or_mem_cusp (x : Fin (n + 1) → P) (w : P) : w ∈ ⋃₀ MarkedSurfaceGroups.In x ↔ w = 1 ∨ w ∈ Cusp x := by
  rw [MarkedSurfaceGroups.In, Set.sUnion_insert]
  exact or_congr Iff.rfl ⟨fun ⟨_, ⟨c, r, rfl⟩, a⟩ => ⟨c, r, a⟩, fun ⟨c, r, a⟩ => ⟨_, ⟨c, r, rfl⟩, a⟩⟩
theorem sUnion_cuspGroups_eq_sUnion_inertia (S : CuspidalExtension.ProPSurfaceGroup p g (n + 1) P) : ⋃₀ CuspGroups₄ S = ⋃₀ MarkedSurfaceGroups.In fun c => S.c c (ofAdd 1) :=
  Set.ext fun w => (G.mem_sUnion_cuspGroups_iff S).trans ((or_congr Iff.rfl (SO.M.mem_cusp_iff_exists_conj S w).symm).trans (mem_sUnion_in_iff_eq_one_or_mem_cusp _ w).symm)
theorem conj_mem_sUnion_inertia₂ (S : CuspidalExtension.ProPSurfaceGroup p g (n + 1) P) {w : P} (h : w ∈ ⋃₀ MarkedSurfaceGroups.In fun c => S.c c (ofAdd 1)) (v : P) : v * w * v⁻¹ ∈ ⋃₀ MarkedSurfaceGroups.In fun c => S.c c (ofAdd 1) := by
  rcases (mem_sUnion_in_iff_eq_one_or_mem_cusp _ _).1 h with rfl | h
  · exact (mem_sUnion_in_iff_eq_one_or_mem_cusp _ _).2 (.inl (by simp))
  · obtain ⟨c, q, t, rfl⟩ := (SO.M.mem_cusp_iff_exists_conj S _).1 h
    exact (mem_sUnion_in_iff_eq_one_or_mem_cusp _ _).2 (.inr ((SO.M.mem_cusp_iff_exists_conj S _).2 ⟨c, v * q, t, by simp [mul_assoc]⟩))
omit [Fact p.Prime] in
theorem pow_mem_procyclic_closure_pow {a w : P} (m : ℕ) (h : w ∈ Cyc a) : w ^ m ∈ Cyc (a ^ m) :=
  closure_minimal (s := (Subgroup.zpowers a : Set P)) (t := (fun w => w ^ m) ⁻¹' (Cyc (a ^ m) : Set P)) (by
    rintro _ ⟨k, rfl⟩
    show (a ^ k) ^ m ∈ Cyc (a ^ m)
    rw [show (a ^ k) ^ m = (a ^ m) ^ k by rw [← zpow_natCast (a ^ k), ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]]
    exact Subgroup.le_topologicalClosure _ (Subgroup.zpow_mem_zpowers _ _)) ((Subgroup.isClosed_topologicalClosure _).preimage (continuous_pow m)) h
theorem ke_pow {K Ω E : Type} [Field K] [Field Ω] [Algebra K Ω] [Group E] [TopologicalSpace E] (X : Mx (cy p K Ω) g n P E) (ι : Ω →+* PadicAlgCl p) {z : P} (m : ℕ) (h : ClassPreservedAt X ι z) : ClassPreservedAt X ι (z ^ m) :=
  h.mono fun e w o => by
    obtain ⟨q, v, hv, ev⟩ := w o
    refine ⟨q, v ^ m, ?_, ?_⟩
    · have := pow_mem_procyclic_closure_pow m hv
      rwa [conj_pow] at this
    · show X.j (v ^ m) = _
      rw [map_pow, show X.j v = _ from ev, conj_pow, map_pow]
theorem ker_subset_closure_of_marks {D : Type} [Group D] (hP : ProP p P) (r : P →* D) {J : Set P} (cj : ∀ w ∈ J, ∀ v, v * w * v⁻¹ ∈ J) (ker : r.ker = primeSetResidualKernel {p} J) :
    (r.ker : Set P) ⊆ closure (Subgroup.closure {u : P | u ∈ J ∧ r u = 1}) := by
  have k1 : ∀ w ∈ J, r w = 1 := fun w hw => ker.ge (Subgroup.mem_sInf.2 fun U h => h.2.2.2 hw)
  have e : Subgroup.normalClosure {u : P | u ∈ J ∧ r u = 1} = Subgroup.closure {u : P | u ∈ J ∧ r u = 1} :=
    le_antisymm (Subgroup.closure_mono fun a ha => by
      obtain ⟨b, hb, c⟩ := Group.mem_conjugatesOfSet_iff.1 ha
      obtain ⟨v, rfl⟩ := isConj_iff.1 c
      exact ⟨cj b hb.1 v, k1 _ (cj b hb.1 v)⟩) Subgroup.closure_le_normalClosure
  rw [← e]
  let K : Subgroup P := (Subgroup.normalClosure {u : P | u ∈ J ∧ r u = 1}).topologicalClosure
  have nK : K.Normal := Subgroup.is_normal_topologicalClosure _
  have cK : IsClosed (K : Set P) := Subgroup.isClosed_topologicalClosure _
  intro v hv
  show v ∈ K
  by_contra o
  have pD : Pf (P ⧸ K) := SO.V.profinite_quo K cK
  have t1 : T2Space (P ⧸ K) := inferInstance
  obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := P ⧸ K) (U := {(v : P ⧸ K)}ᶜ) isClosed_singleton.isOpen_compl
    (fun a => o ((QuotientGroup.eq_one_iff v).1 (Set.mem_singleton_iff.1 a).symm))
  have mem : v ∈ primeSetResidualKernel {p} J := ker ▸ hv
  have := Subgroup.mem_sInf.1 mem (W.toSubgroup.comap (QuotientGroup.mk' K)) ⟨inferInstance, W.isOpen.preimage QuotientGroup.continuous_mk, fun s hs dv => by
    obtain ⟨k, hk⟩ := hP _ (W.isOpen.preimage QuotientGroup.continuous_mk) (inferInstance : (W.toSubgroup.comap (QuotientGroup.mk' K)).Normal)
    exact (Nat.prime_dvd_prime_iff_eq hs Fact.out).1 (hs.dvd_of_dvd_pow (dv.trans hk.dvd)), fun y yJ =>
      show (y : P ⧸ K) ∈ W.toSubgroup from ((QuotientGroup.eq_one_iff y).2 (Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure (show y ∈ {u : P | u ∈ J ∧ r u = 1} from ⟨yJ, k1 y yJ⟩)))) ▸ W.toSubgroup.one_mem⟩
  exact hW this rfl
end
theorem closedLevelForClass_of_level (lv : SO.M.ExistsDeepLevels₂) : ClosedLevelForClass := by
  intro p _ g n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X hp hg ι z hz ke
  have tP : T2Space P := inferInstance
  have hP : ProP p P := fun U o _ => X.S.pro ⟨U, o⟩
  have hM : MarkSys p X.S.a X.S.b fun c => X.S.c c (ofAdd 1) := ⟨Nat.succ_pos _, by omega, X.S.one, X.S.univ⟩
  obtain ⟨Y, i, i', r, t, o, db, one⟩ := MarkedSurfaceGroups.doubleExists_holds p P g n X.S.a X.S.b _ hp hP hM
  let M : MarkedSurfaceGroups.MarkedGroupWithDouble p := ⟨P, g, n, X.S.a, X.S.b, fun c => X.S.c c (ofAdd 1), fun c => (X.S.c c).toMonoidHom, Y, i, i', r, t, o, hP, hM, fun c => ⟨(X.S.c c).continuous, rfl⟩, db, one⟩
  have eI := sUnion_cuspGroups_eq_sUnion_inertia X.S
  obtain ⟨-, N, hN⟩ := lv p M
  obtain ⟨N', hN'⟩ := SO.M.to_of p M z fun h => hz (eI ▸ (mem_sUnion_in_iff_eq_one_or_mem_cusp _ z).2 (.inr h))
  have em : IsEmbedding (X.j : P → E) := (X.j.continuous.isClosedEmbedding X.inj).isEmbedding
  obtain ⟨W₀, oW, eW⟩ := em.isInducing.isOpen_iff.1 (N.isOpen.inter N'.isOpen)
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := E) oW (by
    have : (1 : P) ∈ X.j ⁻¹' W₀ := eW ▸ ⟨one_mem N, one_mem N'⟩
    simpa using this)
  have sub : ∀ k, X.j k ∈ U.toSubgroup → k ∈ N ∧ k ∈ N' := fun k hk => by
    have : k ∈ X.j ⁻¹' W₀ := hU hk
    rwa [eW] at this
  obtain ⟨l, hl⟩ := hN ⟨⟨U.toSubgroup.comap X.j.toMonoidHom, U.isOpen.preimage X.j.continuous⟩, inferInstance⟩ fun k hk => (sub k hk).1
  have mO : ∀ k, k ∈ l.O.toSubgroup ↔ X.j k ∈ U.toSubgroup := fun k => by rw [hl]; rfl
  obtain ⟨κ, hκ⟩ := exists_mulAut_hom_of_conj_stable X.j.toMonoidHom X.inj (MonoidHom.id E) fun e q => (X.ex (e * X.j q * e⁻¹)).1 (by simp [(X.ex _).2 ⟨q, rfl⟩])
  replace hκ : ∀ e q, X.j (κ e q) = e * X.j q * e⁻¹ := hκ
  have cκ : ∀ e, Continuous (κ e) := fun e => em.continuous_iff.2 (by
    show Continuous fun q => X.j (κ e q)
    simp only [hκ]
    fun_prop)
  have kO : ∀ e k, κ e k ∈ l.O.toSubgroup ↔ k ∈ l.O.toSubgroup := fun e k => by
    rw [mO, mO, hκ]
    exact U.isNormal'.mem_comm_iff.trans (by simp)
  have : CompactSpace l.O.toSubgroup := isCompact_iff_compactSpace.1 l.O.isClosed.isCompact
  have : Pf l.O.toSubgroup := {}
  obtain ⟨e0, he0⟩ := X.S.pro l.O.toOpenSubgroup
  have m0 : l.O.toSubgroup.index ≠ 0 := by
    rw [he0]
    exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have kl : ∀ u : l.O.toSubgroup, u.1 ∈ ⋃₀ MarkedSurfaceGroups.In M.x → l.q u = 1 := fun u hu => l.ker.ge (Subgroup.mem_sInf.2 fun U h => h.2.2.2 hu)
  refine ⟨l.Y, MotivicMarkedExtensions.W.closedSurfaceGroupNoCusps l.Y, l.O.toSubgroup, l.q, ⟨z ^ l.O.toSubgroup.index, Subgroup.pow_index_mem _ z⟩, rfl, rfl, l.O.isOpen, l.con, l.sur, ?_, ⟨?_, ?_⟩, ke_pow X ι _ ke,
    hN' l (fun k hk => (sub k ((mO k).1 hk)).2) _ _ m0 rfl⟩
  · filter_upwards [MotivicMarkedExtensions.W.eventually_cusp_class_isConj (cyclotomicCharacter.continuous p K Ω) X (κ ·) hκ] with e w
    choose τ hτ using fun c => isConj_iff.1 (w c)
    have by' : M.RaisesMarksToPower (κ e) (cy p K Ω (X.π e)) τ := ⟨cκ e, fun c => (hτ c).symm⟩
    let σ : l.O.toSubgroup →* l.O.toSubgroup := ((κ e).toMonoidHom.comp (Subgroup.subtype _)).codRestrict _ fun v => (kO e v.1).2 v.2
    have cσ : Continuous σ := ((cκ e).comp continuous_subtype_val).subtype_mk _
    obtain ⟨d, -, hd⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.as_lift l.q (l.q.comp σ) l.con l.sur (l.con.comp cσ) fun v o => l.ker.ge (klA σ cσ (J := Subtype.val ⁻¹' ⋃₀ MarkedSurfaceGroups.In M.x) (fun a ha => MarkedSurfaceGroups.map_mem_sUnion_In_of_By M by' a.1 ha) (l.ker.le o))
    have hm := SO.M.levelQuotients_step_holds p M l (κ e) _ τ d by' (kO e) fun u v h => by
      rw [hd u]
      exact congrArg l.q (Subtype.ext h)
    exact ⟨d, ⟨fun i => i.elim0, fun a b _ _ => hm a.toMonoidHom b.toMonoidHom a.continuous b.continuous⟩, fun u => ⟨σ u, hκ e u.1, (hd u).symm⟩⟩
  · rw [eI]
    refine Set.ext fun w => ⟨?_, fun hw => ?_⟩
    · rintro ⟨u, hu, rfl⟩
      exact (G.mem_sUnion_cuspGroups_iff _).2 (.inl (kl u hu))
    · rcases (G.mem_sUnion_cuspGroups_iff _).1 hw with rfl | ⟨i, -⟩
      · exact ⟨1, (mem_sUnion_in_iff_eq_one_or_mem_cusp _ _).2 (.inl rfl), map_one _⟩
      · exact i.elim0
  · rw [eI]
    exact ker_subset_closure_of_marks (AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.proP_subgroup_of_isOpen p hP l.O.isOpen) l.q (J := Subtype.val ⁻¹' ⋃₀ MarkedSurfaceGroups.In M.x) (fun w hw v => conj_mem_sUnion_inertia₂ X.S hw v.1) l.ker
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
