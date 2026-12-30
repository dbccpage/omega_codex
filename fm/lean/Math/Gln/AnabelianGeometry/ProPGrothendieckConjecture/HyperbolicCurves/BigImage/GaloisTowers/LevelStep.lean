import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.BigImage.TowerStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.Assembly
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.LargestQuotientMain

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField
def levelNonabelianCondition (p : ℕ) {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (M : IntermediateField K Ω) : Prop := (∃ x y : Ge M, x * y * x⁻¹ * y⁻¹ ∉ NuS M ∅ {p}) ∧ HasInfiniteOuterImage₂ {p} M ∅
variable {p n : ℕ} [Fact p.Prime] {P : Set ℕ} {K Ω Ω' E : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
  [Field Ω'] [Algebra K Ω'] [IsAlgClosed Ω'] {L : IntermediateField K Ω} [Algebra.IsAlgebraic L Ω] {L' : IntermediateField K Ω'}
  [Algebra.IsAlgebraic L' Ω'] {C' : Set (ValuationSubring L')} {A : Finset Ω} {e : algebraicClosure K Ω' ≃ₐ[K] algebraicClosure K Ω}
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] {φ : (Ω ≃ₐ[L] Ω) →* E} {j : (Ω' ≃ₐ[L'] Ω') →* E}

variable (p n P C' A e φ j) in
structure levelStepHypotheses : Prop where
  p2 : p ≠ 2
  pP : p ∈ P
  sp : IsGaloisTowerOverSubPadic p n K
  hA : L = adjoin K A
  fg : L'.FG
  tr : Algebra.trdeg K L' = 1
  fin : C'.Finite
  jc : Continuous j
  js : Function.Surjective j
  jk : j.ker = (NuS L' C' P).map (Ge L').subtype
  fc : Continuous φ
  fo : IsOpen (φ.range : Set E)
  un : ∀ V : ValuationSubring Ω, (∀ c, algebraMap K Ω c ∈ V) → (A : Set Ω) ⊆ V → ∀ s : Ω ≃ₐ[L] Ω, (∀ x ∈ V, V.valuation (s x - x) < 1) → φ s = 1
  compatOnAlgebraicClosure : ∀ s t, φ s = j t → ∀ x y : algebraicClosure K Ω', (y : Ω') = t x → (e y : Ω) = s (e x)

omit [IsAlgClosed Ω] [Algebra.IsAlgebraic L Ω] [IsTopologicalGroup E] [T2Space E] in
theorem sp3_ker (H : levelStepHypotheses p n P C' A e φ j) {M' : IntermediateField K Ω'} (h : L' ≤ M') (hf : M'.FG)
    (hk : ∀ u ∈ j.ker, ∀ x ∈ M', u x = x) {u : Ω' ≃ₐ[L'] Ω'} (hu : u ∈ j.ker) : hsN M' ∅ {p} h u := by
  have h0 := hk u hu
  rw [H.jk] at hu hk
  obtain ⟨s, hs, rfl⟩ := hu
  refine ⟨⟨hsU s.1 h0, (hs_mem _).2 ((hs_mem s.1).1 s.2)⟩, Subgroup.mem_sInf.2 fun U o => Subgroup.mem_sInf.1 (((kl_main p P K Ω' L' M' h C' _ H.fg hf H.tr H.fin rfl).2.2.2.1 _ s
    fun _ => rfl).2 H.pP (fun v hv => hk _ ⟨v, hv, rfl⟩) hs) U ⟨o.1, o.2.1, o.2.2.1, fun V v _ => o.2.2.2 V v id⟩, fun _ => rfl⟩

theorem exists_finset_exists_unique_on_level (hn : TowerCompleteProPGeometric n) (H : levelStepHypotheses p n P C' A e φ j) {M' : IntermediateField K Ω'} (h : L' ≤ M') (hf : M'.FG)
    (hk : ∀ u ∈ j.ker, ∀ x ∈ M', u x = x) (lv : levelNonabelianCondition p M') (B0 : Finset Ω) : ∃ B, B0 ⊆ B ∧ (∃ θ, hsG p ∅ e φ j M' h B θ) ∧
      ∀ θ θ', hsG p ∅ e φ j M' h B θ → hsG p ∅ e φ j M' h B θ' → ∀ z ∈ M', θ z = θ' z := by
  classical
  have := hs_gal L
  have := hs_gal L'
  have := hs_alg h
  have := hs_gal M'
  have : CompactSpace E := ⟨by rw [← H.js.range_eq]; exact isCompact_range H.jc⟩
  let i' := hsC (M1 := L') (M2 := M') 1 h
  have o1 : IsOpen (i'.range : Set (Ω' ≃ₐ[L'] Ω')) := by
    obtain ⟨S, rfl⟩ := hf
    exact i'.range.isOpen_of_mem_nhds (Filter.mem_of_superset ((isOpen_fixing_finset S).mem_nhds (x := 1) fun _ _ => rfl)
      fun t ht => ⟨hsU t (hs_fix t ht), rfl⟩)
  obtain ⟨B1, hB1⟩ := hs_fin (((hs_map j H.jc (by rw [MonoidHom.range_eq_top.2 H.js]; exact isOpen_univ) _ o1).preimage
    H.fc).mem_nhds (x := 1) (by rw [Set.mem_preimage, map_one]; exact one_mem _))
  refine ⟨B0 ∪ B1, Finset.subset_union_left, ?_⟩
  let M := adjoin K ((A ∪ (B0 ∪ B1) : Finset Ω) : Set Ω)
  have hL : L ≤ M := H.hA.le.trans (adjoin.mono _ _ _ (Finset.coe_subset.2 Finset.subset_union_left))
  have hB : ∀ x ∈ B0 ∪ B1, x ∈ M := fun x hx => subset_adjoin _ _ (Finset.mem_coe.2 (Finset.mem_union_right _ hx))
  have hM : ∀ s : Ω ≃ₐ[L] Ω, (∀ x ∈ B0 ∪ B1, s x = x) → ∀ z ∈ M, s z = z := fun s hs => hs_fix s fun x hx =>
    (Finset.mem_union.1 hx).elim (fun a => s.commutes ⟨x, H.hA.ge (subset_adjoin _ _ a)⟩) (hs x)
  have := hs_alg hL
  have := hs_gal M
  let i := hsC (M1 := L) (M2 := M) 1 hL
  have hi : ∀ s, ∀ x ∈ B0 ∪ B1, i s x = x := fun s x hx => s.commutes ⟨x, hB x hx⟩
  have hr : ∀ s, ∃ t, j (i' t) = φ (i s) := fun s => by
    obtain ⟨_, ⟨t, rfl⟩, e1⟩ := hB1 (i s) fun x hx => hi s x (Finset.mem_union_right _ hx)
    exact ⟨t, e1⟩
  have tr' : Algebra.trdeg K M' = 1 := by rw [hs_tr, ← hs_tr L', H.tr]
  obtain ⟨-, k2, k3, -⟩ := kl_main p {p} K Ω' M' M' le_rfl ∅ _ hf hf tr' Set.finite_empty rfl
  generalize hN : (NuS M' ∅ {p}).map (Ge M').subtype = N at k2 k3
  have hN' : ∀ t, t ∈ N ↔ hsN M' ∅ {p} h (i' t) := fun t => by
    rw [← hN]
    exact ⟨fun ⟨n, a, b⟩ => ⟨n, a, fun x => b ▸ rfl⟩, fun ⟨n, a, b⟩ => ⟨n, a, AlgEquiv.ext fun x => (b x).symm⟩⟩
  obtain ⟨g, g1, g2⟩ := hs_via (φ.comp i) (j.comp i') (QuotientGroup.mk' N) (H.fc.comp (hsC_cont _ _)) (H.jc.comp (hsC_cont _ _))
    QuotientGroup.continuous_mk hr fun t ht => by
      rw [QuotientGroup.ker_mk']
      exact (hN' t).2 (sp3_ker H h hf hk ht)
  have o2 : IsOpen (i.range : Set (Ω ≃ₐ[L] Ω)) := i.range.isOpen_of_mem_nhds
    (Filter.mem_of_superset ((isOpen_fixing_finset (B0 ∪ B1)).mem_nhds (x := 1) fun _ _ => rfl) fun t ht => ⟨hsU t (hM t ht), rfl⟩)
  have o3 : IsOpen (g.range : Set ((Ω' ≃ₐ[M'] Ω') ⧸ N)) := by
    refine Subgroup.isOpen_mono (H₁ := ((i.range.map φ).comap (j.comp i')).map (QuotientGroup.mk' N)) ?_
      (QuotientGroup.isOpenMap_coe _ ((hs_map φ H.fc H.fo _ o2).preimage (H.jc.comp (hsC_cont _ _))))
    rintro _ ⟨t, ⟨_, ⟨s, rfl⟩, e1⟩, rfl⟩
    exact ⟨s, g2 s t e1⟩
  obtain ⟨f, ⟨θ, t1, t2, t3⟩, hu⟩ := hn p {p} K Ω Ω' _ M M' ∅ (A ∪ (B0 ∪ B1)) e g (QuotientGroup.mk' N) H.p2 rfl H.sp rfl hf tr' Set.finite_empty
    QuotientGroup.continuous_mk (QuotientGroup.mk'_surjective N) ((QuotientGroup.ker_mk' N).trans hN.symm) lv.1 g1 o3
    (fun V v1 v2 s hs => (g2 s 1 ((H.un V v1 ((Finset.coe_subset.2 Finset.subset_union_left).trans v2) (i s) hs).trans
      (map_one _).symm)).trans (map_one _))
    (fun s t e1 x y hy => by
      obtain ⟨t0, e0⟩ := hr s
      obtain ⟨n, -, b⟩ := (hN' _).1 (QuotientGroup.eq.1 ((g2 s t0 e0.symm).symm.trans e1))
      refine H.compatOnAlgebraicClosure (i s) (i' t0) e0.symm x y (hy.trans ?_)
      exact t0.symm_apply_eq.1 ((b x).trans ((hs_mem _).1 n.2 _ (mem_algebraicClosure_iff.1 x.2)))) rfl rfl lv.2
  have back : ∀ θ1, hsG p ∅ e φ j M' h (B0 ∪ B1) θ1 → ∀ z : M', θ1 z = f z := fun θ1 ⟨a, b⟩ z => by
    have m : ∀ z : M', θ1 z ∈ M := fun z => by
      obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := M) (θ1 z)).2 fun s => (b (i s) (hi s)).1 z z.2
      exact hy ▸ y.2
    rw [← hu ((θ1.comp M'.val).codRestrict M.toSubalgebra m) ⟨θ1, a, fun _ => rfl, fun s t e1 => ?_⟩]
    · rfl
    · obtain ⟨t0, e0⟩ := hr s
      rw [g2 s t0 e0.symm]
      refine QuotientGroup.eq.2 ((hN' _).2 ?_)
      rw [map_mul, map_inv]
      exact (b (i s) (hi s)).2 _ _ e0.symm e1
  refine ⟨⟨θ, t1, fun s hs => ?_⟩, fun θ1 θ2 a b z hz => (back θ1 a ⟨z, hz⟩).trans (back θ2 b ⟨z, hz⟩).symm⟩
  have a : ∀ z ∈ M', s (θ z) = θ z := fun z hz => hM s hs _ (t2 ⟨z, hz⟩ ▸ (f _).2)
  refine ⟨a, fun t t' e1 e2 => ?_⟩
  obtain ⟨t0, e0⟩ := hr (hsU s (hM s hs))
  have b : ∀ z ∈ M', t z = z := fun z hz => by
    have c := hk ((i' t0)⁻¹ * t) (by rw [MonoidHom.mem_ker, map_mul, map_inv, e0, ← e1]; exact inv_mul_cancel _) z hz
    exact (t0.symm_apply_eq.1 c).trans (t0.commutes ⟨z, hz⟩)
  have b' : ∀ z ∈ M', t' z = z := fun z hz => θ.toRingHom.injective ((e2 z).trans (a z hz))
  exact (hN' _).1 (QuotientGroup.eq.1 ((t3 (hsU s (hM s hs)) (hsU t' b') e2).trans (g2 _ (hsU t b) e1)))
theorem exists_algHom_inducing_level_step (hn : TowerCompleteProPGeometric n) (H : levelStepHypotheses p n P C' A e φ j) (G : Finset Ω') (hG : ∀ u ∈ j.ker, ∀ x ∈ G, u x = x)
    (lv : ∀ M' : IntermediateField K Ω', L' ≤ M' → M'.FG → (∀ x ∈ G, x ∈ M') → levelNonabelianCondition p M') :
    ∃! f : L' →ₐ[K] L, ∃ θ : Ω' →ₐ[K] Ω, (∀ x : algebraicClosure K Ω', θ x = e x) ∧ (∀ z : L', θ z = f z) ∧
      ∀ s t, (∀ x, θ (t x) = s (θ x)) → j t = φ s := by
  classical
  have := hs_gal L
  have := hs_gal L'
  let X := fixedField j.ker
  have hX : ∀ x, x ∈ X ↔ ∀ u ∈ j.ker, u x = x := fun x => mem_fixedField_iff _ x
  obtain ⟨O, hO⟩ : ∃ O : Finset X, ∀ x : X, x ∈ O ↔ ∃ z ∈ G, ∃ t : Ω' ≃ₐ[L'] Ω', t z = x := by
    refine Set.Finite.exists_finset (((G.finite_toSet.biUnion fun z _ => (minpoly L' z).rootSet_finite Ω').preimage Subtype.val_injective.injOn).subset ?_)
    rintro x ⟨z, m, t, o⟩
    refine Set.mem_biUnion m ?_
    rw [← o, Polynomial.mem_rootSet_of_ne (minpoly.ne_zero (Algebra.IsIntegral.isIntegral z)), Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  have st : ∀ (t : Ω' ≃ₐ[L'] Ω'), ∀ x ∈ X, t x ∈ X := fun t x hx => (hX _).2 fun u hu => t.symm_apply_eq.1 ((hX x).1 hx (t⁻¹ * u * t) (j.normal_ker.conj_mem' u hu t))
  let M : Finset X → IntermediateField K Ω' := fun S => L' ⊔ adjoin K ((S ∪ O).image Subtype.val : Finset Ω')
  have m1 : ∀ S, L' ≤ M S := fun S => le_sup_left
  have m2 : ∀ S, (M S).FG := fun S => fg_sup H.fg ⟨_, rfl⟩
  have m0 : ∀ S (x : X), x ∈ S ∪ O → (x : Ω') ∈ M S := fun S x hx =>
    (le_sup_right : _ ≤ M S) (subset_adjoin _ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx)))
  have m4 : ∀ S (x : X), x ∈ S → (x : Ω') ∈ M S := fun S x hx => m0 S x (Finset.mem_union_left _ hx)
  have m6 : ∀ S, ∀ z ∈ G, ∀ t : Ω' ≃ₐ[L'] Ω', t z ∈ M S := fun S z m t => m0 S ⟨_, st t z ((hX z).2 fun u hu => hG u hu z m)⟩ (Finset.mem_union_right _ ((hO _).2 ⟨z, m, t, rfl⟩))
  have m7 := fun S => lv _ (m1 S) (m2 S) fun z m => m6 S z m 1
  have m5 : ∀ S (N : IntermediateField K Ω') (t : Ω' ≃ₐ[L'] Ω'), L' ≤ N → (∀ x : X, x ∈ S ∪ O → t x ∈ N) → ∀ z ∈ M S, t z ∈ N := fun S N t a b =>
    (sup_le (fun z hz => show t z ∈ N from (t.commutes ⟨z, hz⟩).symm ▸ a hz) (adjoin_le_iff.2 fun z hz => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
      exact b x hx) : M S ≤ N.comap (t.restrictScalars K).toAlgHom)
  have m3 : ∀ S, ∀ u ∈ j.ker, ∀ x ∈ M S, u x = x := fun S u hu x hx =>
    (hX x).1 (m5 S (X.restrictScalars K) 1 (fun z hz => X.algebraMap_mem ⟨z, hz⟩) (fun x _ => x.2) x hx) u hu
  have uq : ∀ S B B' θ θ', hsG p ∅ e φ j (M S) (m1 S) B θ → hsG p ∅ e φ j (M S) (m1 S) B' θ' → ∀ z ∈ M S, θ z = θ' z :=
    fun S B B' θ θ' a b => by
      obtain ⟨B2, c, -, d⟩ := exists_finset_exists_unique_on_level hn H (m1 S) (m2 S) (m3 S) (m7 S) (B ∪ B')
      exact d θ θ' ⟨a.1, fun s hs => a.2 s fun x hx => hs x (c (Finset.mem_union_left _ hx))⟩
        ⟨b.1, fun s hs => b.2 s fun x hx => hs x (c (Finset.mem_union_right _ hx))⟩
  choose B θ hθ using fun S => (exists_finset_exists_unique_on_level hn H (m1 S) (m2 S) (m3 S) (m7 S) ∅).imp fun _ h => h.2.1
  have tw : ∀ S (x : X) s0 t0, φ s0 = j t0 → t0 x ∈ M S → s0 (θ {x} x) = θ S (t0 x) := fun S x s0 t0 e0 hx => by
    obtain ⟨B', θ', a, b⟩ := hs_tw H.compatOnAlgebraicClosure (m1 {x}) (m1 S) e0 (m5 _ _ t0 (m1 S) fun y hy => (Finset.mem_union.1 hy).elim (fun hy => Finset.mem_singleton.1 hy ▸ hx) fun hy => by
      obtain ⟨z, m, t, o⟩ := (hO y).1 hy
      exact o ▸ m6 S z m (t0 * t)) (hθ S)
    rw [uq _ _ _ _ _ (hθ {x}) a x (m4 _ x (Finset.mem_singleton_self x)), b]
  have t1 : ∀ S (x : X), (x : Ω') ∈ M S → θ {x} x = θ S x := fun S x hx => tw S x 1 1 (by simp) hx
  have p1 : ∀ x y : X, (x : Ω') ∈ M {x, y} := fun x y => m4 _ _ (by simp)
  have p2 : ∀ x y : X, (y : Ω') ∈ M {x, y} := fun x y => m4 _ _ (by simp)
  let F : X →+* Ω :=
    { toFun := fun x => θ {x} x
      map_one' := map_one _
      map_zero' := map_zero _
      map_mul' := fun x y => by
        rw [t1 _ x (p1 x y), t1 _ y (p2 x y), t1 _ (x * y) (mul_mem (p1 x y) (p2 x y))]
        exact map_mul _ _ _
      map_add' := fun x y => by
        rw [t1 _ x (p1 x y), t1 _ y (p2 x y), t1 _ (x + y) (add_mem (p1 x y) (p2 x y))]
        exact map_add _ _ _ }
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : Ω' →ₐ[K] Ω, ∀ x : X, Θ x = θ {x} x := by
    obtain ⟨w, hw⟩ := hs_ext (S := Ω') F
    exact ⟨⟨w, fun c => (hw (algebraMap K X c)).trans ((θ _).commutes c)⟩, hw⟩
  have eqv : ∀ s t, φ s = j t → ∀ x ∈ X, Θ (t x) = s (Θ x) := fun s t e0 x hx => by
    have hy : t x ∈ X := st t x hx
    rw [hΘ ⟨x, hx⟩, hΘ ⟨_, hy⟩]
    exact (tw _ ⟨x, hx⟩ s t e0 (m4 _ ⟨_, hy⟩ (Finset.mem_singleton_self _))).symm
  have mL : ∀ z : L', Θ z ∈ L := fun z => by
    obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := L) (Θ z)).2 fun s => by
      obtain ⟨t, ht⟩ := H.js (φ s)
      rw [← eqv s t ht.symm z (X.algebraMap_mem z)]
      exact congrArg Θ (t.commutes z)
    exact hy ▸ y.2
  have sol : ∀ (f : L' →ₐ[K] L) (θ1 : Ω' →ₐ[K] Ω), (∀ x : algebraicClosure K Ω', θ1 x = e x) → (∀ z : L', θ1 z = f z) →
      (∀ s t, (∀ x, θ1 (t x) = s (θ1 x)) → j t = φ s) → hsG p ∅ e φ j (M ∅) (m1 ∅) (O.image fun x : X => θ1 x) θ1 := fun f θ1 a b c =>
    ⟨a, fun s o => ⟨m5 ∅ ((RingHom.eqLocusField ((s : Ω →+* Ω).comp θ1.toRingHom) θ1.toRingHom).toIntermediateField fun c => show s (θ1 _) = θ1 _ by rw [θ1.commutes]; exact (s.restrictScalars K).commutes c) 1
      (fun z hz => show s (θ1 z) = θ1 z by rw [b ⟨z, hz⟩]; exact s.commutes _) fun x hx => o _ (Finset.mem_image.2 ⟨x, by simpa using hx, rfl⟩), fun t t' e1 e2 => sp3_ker H _ (m2 ∅) (m3 ∅) (by
        rw [MonoidHom.mem_ker, map_mul, map_inv, c s t' e2, e1, inv_mul_cancel])⟩⟩
  refine existsUnique_of_exists_of_unique ⟨(Θ.comp L'.val).codRestrict L.toSubalgebra mL, Θ, fun x => ?_, fun _ => rfl, fun s t e1 => ?_⟩
    fun f f' ⟨θ1, a, b, c⟩ ⟨θ2, a', b', c'⟩ => AlgHom.ext fun z => Subtype.ext ?_
  · refine (hΘ ⟨x, (hX _).2 fun u hu => ?_⟩).trans ((hθ _).1 x)
    rw [H.jk] at hu
    obtain ⟨v, -, rfl⟩ := hu
    exact (hs_mem _).1 v.2 _ (mem_algebraicClosure_iff.1 x.2)
  · obtain ⟨t0, h0⟩ := H.js (φ s)
    have k : t0⁻¹ * t ∈ X.fixingSubgroup := (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx =>
      t0.symm_apply_eq.2 (Θ.toRingHom.injective ((e1 x).trans (eqv s t0 h0.symm x hx).symm))
    have k2 := (InfiniteGalois.fixingSubgroup_fixedField ⟨j.ker, isClosed_singleton.preimage H.jc⟩).le k
    rw [← h0]
    exact (inv_mul_eq_one.1 (by simpa using (show j (t0⁻¹ * t) = 1 from k2))).symm
  · rw [← b, ← b']
    exact uq ∅ _ _ _ _ (sol f θ1 a b c) (sol f' θ2 a' b' c') z (m1 ∅ z.2)
theorem towerInfiniteImageGeometric_of_level_of_complete (hsm : TowerCoveringProperty n) (ig : TowerInfiniteImageOnLevel n) (sv : TowerCompleteProPGeometric n) : TowerInfiniteImageGeometric n := by
  intro p _ P K Ω Ω' E _ _ _ _ _ _ _ _ L _ L' _ C' A e _ _ _ _ φ j a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2 b3 b4 b5 b6 iu
  obtain ⟨M, l, ⟨G, rfl⟩, fx, na, im⟩ := ig p P K Ω' L' C' a1 a2 a3 a5 a6 a7 b2 iu
  have := hs_alg l
  refine exists_algHom_inducing_level_step sv ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, b1, b3, b4, b5, b6⟩ G (fun s m x o => ?_) fun M' _ f a => ?_
  · obtain ⟨s, b, rfl⟩ := b1.le m
    exact fx s b x (subset_adjoin _ _ o)
  · have := hsm p {p} K Ω' _ ∅ a1 rfl a3 ⟨G, rfl⟩ (by rw [hs_tr, ← hs_tr L', a6]) Set.finite_empty na M' (adjoin_le_iff.2 a) ∅ f (fun _ => id) Set.finite_empty
    exact ⟨this.1, this.2.1 im⟩
theorem towerInfiniteImageGeometric_of_completeProP (gtp : ProPGrothendieck.HyperbolicCurves.GT') (hsm : ∀ n, ProPGrothendieck.HyperbolicCurves.TowerCoveringProperty n) (n : ℕ) (ig : ProPGrothendieck.HyperbolicCurves.TowerInfiniteImageOnLevel n) (sv : ProPGrothendieck.HyperbolicCurves.TowerCompleteProPGeometric n) : ProPGrothendieck.HyperbolicCurves.TowerInfiniteImageGeometric n := (fun _ => towerInfiniteImageGeometric_of_level_of_complete (hsm n) ig sv) gtp
end ProPGrothendieck.HyperbolicCurves
