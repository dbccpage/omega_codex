import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.OpenSubgroupPresentation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Curves.Part02

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SurfaceActionWeightCriterion Topology
open AbsoluteGrothendieck.LevelTreeComparison (Op cj)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (Up)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc ConjCyc)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (Cusp)
variable {p : ℕ} [Fact p.Prime] {Q Q' G G' E : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [Group Q'] [TopologicalSpace Q'] [IsTopologicalGroup Q']
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] {N : Subgroup Q} {N' : Subgroup Q'}
set_option linter.unusedSectionVars false
theorem lp_ind (f : Q →* Q') (h : IsInducing f) (z : Q) : (Cyc z : Set Q) = f ⁻¹' Cyc (f z) := by
  rw [Cyc, Cyc, Subgroup.topologicalClosure_coe, Subgroup.topologicalClosure_coe, h.closure_eq_preimage_closure_image, ← MonoidHom.map_zpowers, Subgroup.coe_map]
theorem lp_cyc (φ : Q ≃* Q') (c1 : Continuous φ) (c2 : Continuous φ.symm) (z : Q) : (Cyc z).map φ.toMonoidHom = Cyc (φ z) :=
  le_antisymm (by rintro _ ⟨y, h, rfl⟩; exact map_mem_cyc_map₄ _ c1 h) fun y h => ⟨φ.symm y, by simpa using map_mem_cyc_map₄ _ c2 h, by simp⟩
theorem conjSubgroup_procyclic (f z : Q) : cj f (Cyc z) = Cyc (f * z * f⁻¹) := lp_cyc (MulAut.conj f) (continuous_mulAut_conj₅ f) (by simpa using continuous_mulAut_conj₅ f⁻¹) z
theorem image_markInertiaGroups (φ : Q ≃* Q') (c1 : Continuous φ) (c2 : Continuous φ.symm) {n : ℕ} (x : Fin n → Q) : (φ '' ·) '' MarkInertiaGroups x = MarkInertiaGroups (φ ∘ x) := by
  have cy : ∀ y, φ '' Cyc y = Cyc (φ y) := fun y => congrArg SetLike.coe (lp_cyc φ c1 c2 y)
  rw [MarkInertiaGroups, Set.image_insert_eq, Set.image_singleton, map_one]
  congr 1
  ext S
  constructor
  · rintro ⟨_, ⟨c, q, rfl⟩, rfl⟩
    exact ⟨c, φ q, by simp [cy]⟩
  · rintro ⟨c, q, rfl⟩
    exact ⟨_, ⟨c, φ.symm q, rfl⟩, by simp [cy]⟩
abbrev lpP (q : N →* G) (D : Subgroup G) : Subgroup Q := (D.comap q).map N.subtype
theorem lp_inj {q : N →* G} (h : Function.Surjective q) : Function.Injective (lpP q) := (Subgroup.map_injective N.subtype_injective).comp (Subgroup.comap_injective h)
theorem lp_pre (φ : Q ≃* Q') (ψ : G ≃* G') (h : ∀ u, φ u ∈ N' ↔ u ∈ N) {q : N →* G} {q' : N' →* G'} (e : ∀ (u : N) (v : N'), v.1 = φ u → q' v = ψ (q u)) (D : Subgroup G) :
    (lpP q D).map φ.toMonoidHom = lpP q' (D.map ψ.toMonoidHom) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨_, ⟨u, m, rfl⟩, rfl⟩
    exact ⟨⟨φ u, (h u).2 u.2⟩, ⟨_, m, (e u _ rfl).symm⟩, rfl⟩
  · rintro _ ⟨v, ⟨d, m, a⟩, rfl⟩
    obtain ⟨u, b⟩ := φ.surjective v
    have k := e ⟨u, (h u).1 (b ▸ v.2)⟩ v b.symm
    exact ⟨u, ⟨⟨u, _⟩, (ψ.injective (a.trans k) ▸ m : q _ ∈ D), rfl⟩, b⟩
section
variable (φ : Q ≃* Q') (c1 : Continuous φ) (c2 : Continuous φ.symm) (h : ∀ u, φ u ∈ N' ↔ u ∈ N)
include c1 c2 h
theorem lp_op (u : Q) : φ u ∈ Op p N' ↔ u ∈ Op p N :=
  ⟨fun a => by simpa using map_mem_pResidual φ.symm.toMonoidHom c2 (fun v m => (h _).1 (by simpa using m)) a, map_mem_pResidual φ.toMonoidHom c1 fun v => (h v).2⟩
theorem map_cyclicTraceOnLevel (f c : Q) : (CyclicTraceOnLevel p N f c).map φ.toMonoidHom = CyclicTraceOnLevel p N' (φ f) (φ c) := by
  have k : ∀ {A : Subgroup Q} {B : Subgroup Q'}, (∀ u, φ u ∈ B ↔ u ∈ A) → A.map φ.toMonoidHom = B := fun a => Subgroup.ext fun v => by
    obtain ⟨u, rfl⟩ := φ.surjective v
    exact (Subgroup.mem_map_iff_mem φ.injective).trans (a u).symm
  rw [CyclicTraceOnLevel, CyclicTraceOnLevel, Subgroup.map_sup, Subgroup.map_inf _ _ _ φ.injective, k h, k (lp_op φ c1 c2 h), conjSubgroup_procyclic, conjSubgroup_procyclic, lp_cyc φ c1 c2, map_mul, map_mul, map_inv]
theorem lp_up {q' : N' →* G} (a : Up p N' q') : ∃ q : N →* G, Up p N q ∧ ∀ (u : N) (v : N'), v.1 = φ u → q' v = q u := by
  let t : N →* N' := (φ.toMonoidHom.comp N.subtype).codRestrict N' fun u => (h u).2 u.2
  exact ⟨q'.comp t, ⟨a.1.comp ((c1.comp continuous_subtype_val).subtype_mk _), a.2.1.comp fun v => ⟨⟨φ.symm v, (h _).1 (by simp)⟩, Subtype.ext (φ.apply_symm_apply _)⟩,
    fun u => ((maxProPQuotient_eq_one_iff_mem_pResidual a _).trans (lp_op φ c1 c2 h u)).trans (mem_pResidual_iff u)⟩, fun u v e => congrArg q' (Subtype.ext e)⟩
end
variable [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] [T2Space G] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] {q : N →* G}
theorem maxCyclic_level_iff_exists_maxCyc (o : IsOpen (N : Set Q)) (a : Up p N q) (C) : Mx p N C ↔ ∃ z, MaxCyc z ∧ C = lpP q (Cyc z) := by
  refine ⟨?_, fun ⟨z, b, c⟩ => ⟨G, _, _, ‹_›, ‹_›, q, z, a, b, c⟩⟩
  rintro ⟨H, _, _, _, _, q', z, a', b, rfl⟩
  obtain ⟨e, he⟩ := maxProPQuotient_unique (N.isClosed_of_isOpen o) a' a
  refine ⟨e z, maxCyc_map_mulEquiv e.toMulEquiv e.continuous e.symm.continuous b, (Subgroup.map_id _).symm.trans ?_⟩
  exact (lp_pre (.refl Q) e.toMulEquiv (fun _ => .rfl) (fun u v h => (congrArg q (Subtype.ext h)).trans (he u).symm) _).trans (congrArg _ (lp_cyc _ e.continuous e.symm.continuous z))
variable (κ : E →* MulAut Q) (k1 : ∀ e, Continuous (κ e)) (k2 : ∀ u, Continuous fun e => κ e u)
include k1 k2
theorem lp_fs (o : IsOpenCharacteristicSubgroup N) (a : Up p N q) {z : G} (b : MaxCyc z) : ClassFixedByOpenPart κ Set.univ N (lpP q (Cyc z)) ↔ ∃ S : Finset G, ∀ e (u v : N), q u = z → v.1 = κ e u → ∃ s ∈ S, ConjCyc s (q v) := by
  classical
  obtain ⟨_, _, -⟩ := maxProPQuotient_proP o.1 a
  have st : ∀ e u, κ e u ∈ N ↔ u ∈ N := fun e u => ⟨fun h => by simpa using o.2 _ (k1 e⁻¹) _ h, o.2 _ (k1 e) u⟩
  choose l l1 l2 using fun e => ((ProfiniteSurfaceGroupLocal.largest_proL_quotient_holds p Q N o.1).2 G q a).2.2.2.1 (κ e) (k1 e) (st e)
  have l3 : ∀ e (u : N), l e (q u) = q ⟨_, (st e u).2 u.2⟩ := fun e u => (l2 e u _ rfl).symm
  let μ : E →* MulAut G := .mk' l fun e e' => MulEquiv.ext (a.2.1.forall.2 fun u => by simp only [MulAut.mul_apply, l3, map_mul κ])
  obtain ⟨u, rfl⟩ := a.2.1 z
  have f : ∀ e, (∃ w ∈ N, cj w (lpP q (Cyc (q u))) = (lpP q (Cyc (q u))).map (κ e).toMonoidHom) ↔ ConjCyc (q u) (μ e (q u)) := fun e => by
    rw [lp_pre (κ e) (μ e) (st e) (l2 e), lp_cyc (μ e) (l1 e) (by simpa using show Continuous (μ e⁻¹) from l1 e⁻¹), ConjCyc, a.2.1.exists, ← bex_def, Subtype.exists']
    refine exists_congr fun w => ?_
    rw [cj, lp_pre (MulAut.conj w.1) (MulAut.conj (q w)) (q' := q) (fun v => ⟨fun h => by simpa [mul_assoc] using mul_mem (mul_mem (inv_mem w.2) h) w.2, fun h => mul_mem (mul_mem w.2 h) (inv_mem w.2)⟩)
      fun s t h => by rw [show t = w * s * w⁻¹ from Subtype.ext h]; simp, (lp_inj a.2.1).eq_iff, ← conjSubgroup_procyclic, eq_comm]
    rfl
  refine ⟨fun ⟨U, hU⟩ => ?_, fun ⟨S, hS⟩ => ?_⟩
  · have : Finite (E ⧸ U.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ U.isOpen
    have := Fintype.ofFinite (E ⧸ U.toSubgroup)
    refine ⟨Finset.univ.image fun w : E ⧸ U.toSubgroup => μ w.out (q u), fun γ s t h1 h2 => ?_⟩
    obtain ⟨v, hv⟩ := QuotientGroup.mk_out_eq_mul U.toSubgroup γ
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (γ : E ⧸ U.toSubgroup)), ?_⟩
    rw [hv, map_mul, l2 γ s t h2, h1]
    exact conjCyc_of_conjCyc_of_conjCyc (conjCyc_map_mulEquiv (μ γ) (l1 γ) ((f v).1 (hU v v.2 trivial))) (conjCyc_refl _)
  · obtain ⟨U, hU⟩ := SurfaceGroupOuterActions.K.exists_openSubgroup_mem_cyclic_conj μ l1 _ ((a.1.comp ((k2 u).subtype_mk _)).congr fun e => (l3 e u).symm) b S fun γ => l3 γ u ▸ hS γ u _ rfl rfl
    exact ⟨U, fun e m _ => (f e).2 ((hU e m).imp fun t h => le_antisymm (cyc_le_cyc_of_mem₄ h) ((maxCyc_map_mulEquiv (μ e) (l1 e) (by simpa using show Continuous (μ e⁻¹) from l1 e⁻¹) b).2 _ (cyc_le_cyc_of_mem₄ h)))⟩
theorem level_edge_iff (o : IsOpenCharacteristicSubgroup N) (a : Up p N q) {n l : ℕ} {y : Fin n → G} {c : Fin l → G} (hc : ∀ i, MaxCyc (c i) ∧ c i ∉ Cusp y)
    (hf : ∀ z, MaxCyc z → z ∉ Cusp y → ((∃ S : Finset G, ∀ e (u v : N), q u = z → v.1 = κ e u → ∃ s ∈ S, ConjCyc s (q v)) ↔ ∃ i, ConjCyc (c i) z)) (C) :
    (Mx p N C ∧ (¬ ∃ i f, C = lpP q (cj f (Cyc (y i)))) ∧ ClassFixedByOpenPart κ Set.univ N C) ↔ ∃ i f, C = lpP q (cj f (Cyc (c i))) := by
  have u : ∀ z, MaxCyc z → ((∃ i f, lpP q (Cyc z) = lpP q (cj f (Cyc (y i)))) ↔ z ∈ Cusp y) := fun z b => exists₂_congr fun i f => by
    rw [(lp_inj a.2.1).eq_iff, conjSubgroup_procyclic]
    exact ⟨fun h => h ▸ self_mem_cyc₇ z, fun h => le_antisymm (cyc_le_cyc_of_mem₄ h) (b.2 _ (cyc_le_cyc_of_mem₄ h))⟩
  rw [maxCyclic_level_iff_exists_maxCyc o.1 a]
  constructor
  · rintro ⟨⟨z, b, rfl⟩, d, f⟩
    obtain ⟨i, t, h⟩ := (hf z b (mt (u z b).2 d)).1 ((lp_fs κ k1 k2 o a b).1 f)
    exact ⟨i, t, by rw [conjSubgroup_procyclic, h]⟩
  · rintro ⟨i, f, rfl⟩
    have b := maxCyc_conj f (hc i).1
    have d : f * c i * f⁻¹ ∉ Cusp y := fun ⟨j, t, h⟩ => (hc i).2 ⟨j, f⁻¹ * t, by simpa [mul_assoc] using map_mem_cyc_map₄ (MulAut.conj f⁻¹) (continuous_mulAut_conj₅ _) h⟩
    rw [conjSubgroup_procyclic]
    exact ⟨⟨_, b, rfl⟩, mt (u _ b).1 d, (lp_fs κ k1 k2 o a b).2 ((hf _ b d).2 ⟨i, f, rfl⟩)⟩
end ProPGrothendieck.MarkedSurfaceGroups
