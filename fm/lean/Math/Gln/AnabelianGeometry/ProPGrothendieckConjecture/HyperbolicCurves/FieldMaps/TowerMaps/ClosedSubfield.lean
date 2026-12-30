import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.FieldMaps.TowerMaps.PPowerRoots

set_option linter.unusedSectionVars false
noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField
theorem n4_c {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {L : IntermediateField K Ω} {P : Set ℕ} {c : Ω} (h : IsAlgebraic K c) : MemMaximalProPExtension L P c :=
  fun _ ⟨t, _, e⟩ => e ▸ (hs_mem t.1).1 t.2 c h
variable {p : ℕ} [Fact p.Prime] {P : Set ℕ} {K Ω Ω' E : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
  [Field Ω'] [Algebra K Ω'] [IsAlgClosed Ω'] {L : IntermediateField K Ω} [Algebra.IsAlgebraic L Ω] {L' : IntermediateField K Ω'}
  [Algebra.IsAlgebraic L' Ω'] {e : algebraicClosure K Ω' ≃ₐ[K] algebraicClosure K Ω}
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] {φ : (Ω ≃ₐ[L] Ω) →* E} {j : (Ω' ≃ₐ[L'] Ω') →* E}
variable (p P e φ j) in
structure n4D : Prop where
  p2 : p ≠ 2
  pP : p ∈ P
  gs : IsGaloisOverSubPadic p K
  fg : L.FG
  fg' : L'.FG
  jc : Continuous j
  js : Function.Surjective j
  jk : j.ker = (MaximalProPKernel L' P).map (ProPGrothendieck.Ge L').subtype
  fc : Continuous φ
  fo : IsOpen (φ.range : Set E)
  compatOnConstants : ∀ s t, φ s = j t → ∀ x y : algebraicClosure K Ω', (y : Ω') = t x → (e y : Ω) = s (e x)
  it : HasTripodInfiniteImage {p} K ∨ P = Set.univ ∧ MissesAlgebraicNumber K
variable (P e φ j) in
def IsEquivariantNearOneOnTower {A : Type} [Field A] [Algebra K A] (ι : A →ₐ[K] Ω') (θ : A →ₐ[K] Ω) (S : Finset Ω) : Prop :=
  (∀ a (c : algebraicClosure K Ω'), ι a = c → θ a = e c) ∧ ∀ s : Ω ≃ₐ[L] Ω, (∀ x ∈ S, s x = x) → ∀ t, φ s = j t → ∀ a b, MemMaximalProPExtension L' P (ι a) → ι b = t (ι a) → θ b = s (θ a)
theorem n4_eq (H : n4D p P e φ j) {t u} (h : j t = j u) {x} (hx : MemMaximalProPExtension L' P x) : t x = u x :=
  u.symm_apply_eq.1 (hx (u⁻¹ * t) (by rw [← H.jk, MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]))
theorem exists_finset_fix_of_memMaximalProPExtension (H : n4D p P e φ j) {x} (hx : MemMaximalProPExtension L' P x) : ∃ S : Finset Ω, ∀ s : Ω ≃ₐ[L] Ω, (∀ z ∈ S, s z = z) → ∀ t, φ s = j t → t x = x := by
  have := hs_gal L'
  have : CompactSpace E := ⟨by rw [← H.js.range_eq]; exact isCompact_range H.jc⟩
  obtain ⟨S, hS⟩ := hs_fin (((hs_map j H.jc (by rw [MonoidHom.range_eq_top.2 H.js]; exact isOpen_univ) _ (stabilizer_isOpen_of_isIntegral (K := L') x)).preimage
    H.fc).mem_nhds (x := 1) (by rw [Set.mem_preimage, map_one]; exact one_mem _))
  refine ⟨S, fun s hs t e1 => ?_⟩
  obtain ⟨u, a, b⟩ := hS s hs
  exact (n4_eq H (e1.symm.trans b.symm) hx).trans a
omit [CharZero K] [IsAlgClosed Ω] in
theorem n4_up (fg : L.FG) (S : Finset Ω) : ∃ M : IntermediateField K Ω, M.FG ∧ L ≤ M ∧ (∀ x ∈ S, x ∈ M) ∧ Algebra.IsAlgebraic M Ω ∧
    ∀ s : Ω ≃ₐ[L] Ω, (∀ x ∈ S, s x = x) → ∀ z ∈ M, s z = z := by
  classical
  obtain ⟨A, hA⟩ := fg
  have hL : L ≤ adjoin K ((A ∪ S : Finset Ω) : Set Ω) := hA.ge.trans (adjoin.mono _ _ _ (Finset.coe_subset.2 Finset.subset_union_left))
  exact ⟨_, fg_adjoin_finset _, hL, fun x hx => subset_adjoin _ _ (Finset.mem_coe.2 (Finset.mem_union_right _ hx)), hs_alg hL, fun s hs => hs_fix s fun x hx =>
    (Finset.mem_union.1 hx).elim (fun a => s.commutes ⟨x, hA.le (subset_adjoin _ _ a)⟩) (hs x)⟩
theorem mem_of_forall_algEquiv_fix {z : Ω} (h : ∀ s : Ω ≃ₐ[L] Ω, s z = z) : z ∈ L := by
  have := hs_gal L
  obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := L) z).2 h
  exact hy ▸ y.2
theorem n4_res {B : Type} [Field B] [Algebra K B] [IsAlgClosed B] (ι : B →ₐ[K] Ω') {M : IntermediateField K B} [Algebra.IsAlgebraic M B] {L2 : IntermediateField K Ω'}
    (h : L' ≤ L2) {x} (hx : MemMaximalProPExtension L' P x) (hM : ∀ b, b ∈ M ↔ ι b ∈ L2) (h2 : ∀ s : Ω' ≃ₐ[L'] Ω', s x = x → ∀ z ∈ L2, s z = z) :
    ∃ r : (Ω' ≃ₐ[L2] Ω') →* (B ≃ₐ[M] B), Continuous r ∧ (∀ t z, ι (r t z) = t (ι z)) ∧ Function.Surjective r ∧ ∀ b, MemMaximalProPExtension M P b ↔ MemMaximalProPExtension L' P (ι b) := by
  have := hs_alg h
  have := hs_gal L2
  have := hs_gal M
  obtain ⟨r, r1, r2⟩ := CuspidalExtension.exists_continuous_galois_restriction₂ (L := M) (L' := L2) ι.toRingHom fun c => ⟨⟨_, (hM c).1 c.2⟩, rfl⟩
  have inj : Function.Injective ι := ι.toRingHom.injective
  have r3 : Function.Surjective r := fun t => n4_gal r.range (isCompact_range r1).isClosed t fun z hz =>
    t.commutes ⟨z, (hM z).2 (mem_of_forall_algEquiv_fix fun s => (r2 s z).symm.trans (congrArg ι (hz _ ⟨s, rfl⟩)))⟩
  let i := hsC (M1 := L') (M2 := L2) 1 h
  have pw : ∀ t q b, ι ((r t ^ q) b) = (i t ^ q) (ι b) := fun t (q : ℕ) b => by rw [← map_pow, ← map_pow]; exact r2 _ b
  refine ⟨r, r1, r2, r3, fun b => ⟨fun hb => n4_in hx fun g hg q hq hP a c => ?_, fun hb => n4_in (x := 0) (fun _ _ => map_zero _) fun g hg q hq hP _ c => ?_⟩⟩
  · exact (r2 (hsU g (h2 g a)) b).symm.trans (congrArg ι (n4_out hb ((hs_mem _).2 fun c hc => inj ((r2 _ c).trans ((hs_mem g).1 hg _ (hc.algHom ι)))) hq hP
      (inj ((pw _ q b).trans c))))
  · obtain ⟨t, rfl⟩ := r3 g
    refine inj ((r2 t b).trans (n4_out (g := i t) hb ((hs_mem _).2 fun c hc => ?_) hq hP ((pw t q b).symm.trans (congrArg ι c))))
    obtain ⟨a, rfl⟩ := n4_rng ι ι.fieldRange.algebraMap_mem hc
    exact (r2 t a).symm.trans (congrArg ι ((hs_mem _).1 hg a ((isAlgebraic_algHom_iff ι inj).1 hc)))
theorem n4_loc (n3p : N3') (H : n4D p P e φ j) {x} (hx : MemMaximalProPExtension L' P x) (tr : Transcendental K x) :
    ∃ (B : Type) (_ : Field B) (_ : Algebra K B) (_ : IsAlgClosed B) (ι : B →ₐ[K] Ω') (b : B), ι b = x ∧
      (∀ (A : Type) [Field A] [Algebra K A] [IsAlgClosed A] (ι' : A →ₐ[K] Ω') a, ι' a = x → ∃ κ : B →ₐ[K] A, ∀ b, ι' (κ b) = ι b) ∧
      ∀ S0, ∃ S, S0 ⊆ S ∧ (∃ θ, IsEquivariantNearOneOnTower P e φ j ι θ S) ∧ ∀ θ θ', IsEquivariantNearOneOnTower P e φ j ι θ S → IsEquivariantNearOneOnTower P e φ j ι θ' S → θ b = θ' b := by
  classical
  obtain ⟨L2, f2, h, x2, _, h2⟩ := n4_up H.fg' {x}
  replace h2 := fun s a => h2 s fun z hz => (Finset.mem_singleton.1 hz).symm ▸ (a : s x = x)
  obtain ⟨B, _, _, _, ι, M', _, hf, tr', hM', ⟨b0, e0⟩, un⟩ := n4_geo L2 f2 (x2 x (Finset.mem_singleton_self x)) tr
  refine ⟨B, _, _, inferInstance, ι, b0, e0, un, fun S0 => ?_⟩
  obtain ⟨r, r1, r2, r3, r4⟩ := n4_res ι h hx hM' h2
  obtain ⟨S1, hS⟩ := exists_finset_fix_of_memMaximalProPExtension H hx
  obtain ⟨ε, hε⟩ := n4_ac ι
  have inj : Function.Injective ι := ι.toRingHom.injective
  refine ⟨S0 ∪ S1, Finset.subset_union_left, ?_⟩
  replace hS := fun s (a : ∀ z ∈ S0 ∪ S1, s z = z) t b => h2 t (hS s (fun z hz => a z (Finset.mem_union_right _ hz)) t b)
  generalize S0 ∪ S1 = S at hS
  obtain ⟨M, f1, hL, hB, _, hM⟩ := n4_up H.fg S
  have := hs_gal L
  have := hs_gal L'
  have := hs_gal L2
  have := hs_gal M'
  have : CompactSpace E := ⟨by rw [← H.js.range_eq]; exact isCompact_range H.jc⟩
  let i' := hsC (M1 := L') (M2 := L2) 1 h
  let i := hsC (M1 := L) (M2 := M) 1 hL
  have hi : ∀ s, ∀ x ∈ S, i s x = x := fun s x hx => s.commutes ⟨x, hB x hx⟩
  have hr : ∀ s, ∃ t, j (i' t) = φ (i s) := fun s => by
    obtain ⟨t, e1⟩ := H.js (φ (i s))
    exact ⟨hsU t (hS _ (hi s) t e1.symm), e1⟩
  have k2 := map_Nw_subtype_normal (L := M') (P := P)
  have k3 := n4_cl M' P
  have hq : ∀ u v, QuotientGroup.mk' ((MaximalProPKernel M' P).map (ProPGrothendieck.Ge M').subtype) u = QuotientGroup.mk' _ v ↔ ∀ b, MemMaximalProPExtension L' P (ι b) → u b = v b := fun u v =>
    QuotientGroup.eq.trans ⟨fun a b hb => (u.symm_apply_eq.1 (show u.symm (v b) = b from (r4 b).2 hb (u⁻¹ * v) a)).symm, fun a => n4_mem fun b hb => u.symm_apply_eq.2 (a b ((r4 b).1 hb)).symm⟩
  generalize hN : (MaximalProPKernel M' P).map (ProPGrothendieck.Ge M').subtype = N at k2 k3 hq
  have mc : Continuous ((QuotientGroup.mk' N).comp r) := QuotientGroup.continuous_mk.comp r1
  obtain ⟨g, g1, g2⟩ := hs_via (φ.comp i) (j.comp i') ((QuotientGroup.mk' N).comp r) (H.fc.comp (hsC_cont _ _)) (H.jc.comp (hsC_cont _ _)) mc hr fun t ht =>
    (hq (r t) 1).2 fun b hb => inj ((r2 t b).trans (hb (i' t) (H.jk.le ht)))
  have o2 : IsOpen (i.range : Set (Ω ≃ₐ[L] Ω)) := i.range.isOpen_of_mem_nhds
    (Filter.mem_of_superset ((isOpen_fixing_finset S).mem_nhds (x := 1) fun _ _ => rfl) fun t ht => ⟨hsU t (hM t ht), rfl⟩)
  have o3 : IsOpen (g.range : Set ((B ≃ₐ[M'] B) ⧸ N)) := by
    refine Subgroup.isOpen_mono ?_ (hs_map _ mc (by rw [(MonoidHom.range_eq_top (f := (QuotientGroup.mk' N).comp r)).2 ((QuotientGroup.mk'_surjective N).comp r3)]; exact isOpen_univ)
      ((i.range.map φ).comap (j.comp i')) ((hs_map φ H.fc H.fo _ o2).preimage (H.jc.comp (hsC_cont _ _))))
    rintro _ ⟨t, ⟨_, ⟨s, rfl⟩, e1⟩, rfl⟩
    exact ⟨s, g2 s t e1⟩
  obtain ⟨f, ⟨θ, t1, t2, t3⟩, hu⟩ := n3p p P K Ω B _ M M' (MaximalProPKernel M' P) (ε.trans e) g (QuotientGroup.mk' N) H.p2 H.pP H.gs f1 hf
    QuotientGroup.continuous_mk (QuotientGroup.mk'_surjective N) ((QuotientGroup.ker_mk' N).trans hN.symm) g1 o3
    (fun s t e1 x y hy => by
      obtain ⟨t0, e0⟩ := hr s
      refine H.compatOnConstants (i s) (i' t0) e0.symm (ε x) (ε y) ?_
      rw [hε, hε, hy, ← (hq _ _).1 ((g2 s t0 e0.symm).symm.trans e1) x (n4_c ((mem_algebraicClosure_iff.1 x.2).algHom ι))]
      exact r2 t0 x) tr' rfl H.it
  have back : ∀ θ1, IsEquivariantNearOneOnTower P e φ j ι θ1 S → ∀ z : M', θ1 z = f z := fun θ1 ⟨a, b⟩ z => by
    have m : ∀ z : M', θ1 z ∈ M := fun z => mem_of_forall_algEquiv_fix fun s => by
      obtain ⟨t0, e0⟩ := hr s
      exact (b (i s) (hi s) _ e0.symm z z ((r4 z).1 fun t _ => t.commutes z) (t0.commutes ⟨_, (hM' z).1 z.2⟩).symm).symm
    rw [← hu ((θ1.comp M'.val).codRestrict M.toSubalgebra m) ⟨θ1, fun c => a c _ (hε c).symm, fun _ => rfl, fun s t e1 => ?_⟩]
    · rfl
    · obtain ⟨t0, e0⟩ := hr s
      rw [g2 s t0 e0.symm]
      exact (hq _ _).2 fun c hc => θ1.toRingHom.injective ((e1 c).trans (b (i s) (hi s) _ e0.symm c _ hc (r2 t0 c)).symm)
  have b0m : b0 ∈ M' := (hM' b0).2 (e0 ▸ x2 x (Finset.mem_singleton_self x))
  refine ⟨⟨θ, fun a c e1 => ?_, fun s hs t e1 a b ha e2 => ?_⟩, fun θ1 θ2 a b => (back θ1 a ⟨b0, b0m⟩).trans (back θ2 b ⟨b0, b0m⟩).symm⟩
  · obtain ⟨c, rfl⟩ := ε.surjective c
    rw [inj (e1.trans (hε c))]
    exact t1 c
  · obtain ⟨ρ, -, ρ2⟩ := CuspidalExtension.exists_continuous_galois_restriction₂ (L := M') (L' := M) θ.toRingHom fun c => ⟨f c, (t2 c).symm⟩
    rw [inj (e2.trans (r2 (hsU t (hS s hs t e1)) a).symm), ← (hq _ _).1 ((t3 _ _ (ρ2 (hsU s (hM s hs)))).trans (g2 _ (hsU t (hS s hs t e1)) e1)) a ha]
    exact ρ2 _ a
end ProPGrothendieck.HyperbolicCurves
