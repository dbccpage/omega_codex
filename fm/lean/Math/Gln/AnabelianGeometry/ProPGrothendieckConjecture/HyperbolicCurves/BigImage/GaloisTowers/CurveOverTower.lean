import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.BigImage.TowerStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.SubPadicFields.GeometricAutomorphism.Main

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open IntermediateField ProPGrothendieck.ModelsAndCentres
variable {N p : ℕ} [Fact p.Prime] {P : Set ℕ} {k Ω E : Type} [Field k] [CharZero k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] {L : IntermediateField k Ω} [Algebra.IsAlgebraic L Ω]
  {C : Set (ValuationSubring L)} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] {j : (Ω ≃ₐ[L] Ω) →* E}
variable (N p P C j) in
structure isCenterlessInfiniteOuterCurve : Prop where
  p2 : p ≠ 2
  pP : p ∈ P
  gt : IsGaloisTowerOverSubPadic p N k
  sp : TowerInfiniteImageGeometric N
  iu : HasInfiniteOuterImage₂ P L C
  fg : L.FG
  tr : Algebra.trdeg k L = 1
  fin : C.Finite
  jc : Continuous j
  js : Function.Surjective j
  jk : j.ker = (NuS L C P).map (ProPGrothendieck.Ge L).subtype
  ab : ∃ x y : ProPGrothendieck.Ge L, x * y * x⁻¹ * y⁻¹ ∉ NuS L C {p}
  ct : ∀ u ∈ ProPGrothendieck.Ge L, (∀ v ∈ ProPGrothendieck.Ge L, j v * j u = j u * j v) → j u = 1
theorem exists_algHom_inducing_on_extension (H : isCenterlessInfiniteOuterCurve N p P C j) {M : IntermediateField k Ω} (h : L ≤ M) (f : M.FG) (φ : (Ω ≃ₐ[M] Ω) →* E) (c : Continuous φ) (o : IsOpen (φ.range : Set E))
    (un : ∀ s, j (hsC 1 h s) = 1 → φ s = 1) (r : ∀ s, ∃ t, φ s = j t ∧ (hsC 1 h s)⁻¹ * t ∈ ProPGrothendieck.Ge L) :
    ∃! f : L →ₐ[k] M, ∃ θ : Ω →ₐ[k] Ω, (∀ x : algebraicClosure k Ω, θ x = x) ∧ (∀ z : L, θ z = f z) ∧ ∀ s t, (∀ x, θ (t x) = s (θ x)) → j t = φ s := by
  classical
  have := hs_alg h
  obtain ⟨A, a1, a2⟩ := dn_mod H.fg H.fin
  obtain ⟨S, m⟩ := f
  refine H.sp p P k Ω Ω E M L C (A ∪ S) .refl φ j H.p2 H.pP H.gt ?_ H.fg H.tr H.fin H.jc H.js H.jk H.ab c o
    (fun V v1 v2 s i => un s (H.jk.ge (a2 P V v1 ((Finset.coe_subset.2 Finset.subset_union_left).trans v2) _ i))) (fun s t e x y w => w.trans ?_) H.iu
  · rw [Finset.coe_union, adjoin_union, ← a1, m, sup_eq_right.2 h]
  · obtain ⟨u, u1, u2⟩ := r s
    obtain ⟨n, -, e⟩ := H.jk.le (show u⁻¹ * t ∈ j.ker by rw [MonoidHom.mem_ker, map_mul, map_inv, ← u1, e, inv_mul_cancel])
    have g : (hsC 1 h s)⁻¹ * t ∈ ProPGrothendieck.Ge L := by simpa using mul_mem u2 (show u⁻¹ * t ∈ ProPGrothendieck.Ge L from e ▸ n.2)
    exact (hsC 1 h s).symm_apply_eq.1 ((hs_mem _).1 g x (mem_algebraicClosure_iff.1 x.2))
theorem isOpen_map_of_isOpen_galois_subgroup (H : isCenterlessInfiniteOuterCurve N p P C j) (U : Subgroup (Ω ≃ₐ[L] Ω)) (o : IsOpen (U : Set (Ω ≃ₐ[L] Ω))) : IsOpen (U.map j : Set E) := by
  have := hs_gal L
  have : CompactSpace E := ⟨by rw [← H.js.range_eq]; exact isCompact_range H.jc⟩
  exact hs_map j H.jc (by rw [MonoidHom.range_eq_top.2 H.js]; exact isOpen_univ) U o
theorem fixes_curve_field_of_trivial_on_geometric_group (H : isCenterlessInfiniteOuterCurve N p P C j) (η : Ω ≃ₐ[k] Ω) (a : ∀ x, IsAlgebraic k x → η x = x) (b : ∀ u ∈ ProPGrothendieck.Ge L, ∃ w : Ω ≃ₐ[L] Ω, (∀ x, η (w x) = u (η x)) ∧ j w = j u) : ∀ z ∈ L, η z = z := by
  classical
  obtain ⟨M, h, f, h'⟩ : ∃ M, L ≤ M ∧ M.FG ∧ ∀ z : L, η z ∈ M := ⟨L ⊔ L.map η, le_sup_left, fg_sup H.fg (let ⟨S, m⟩ := H.fg; ⟨S.image η, by
    rw [← m, adjoin_map, Finset.coe_image]; rfl⟩), fun z => (le_sup_right : _ ≤ L ⊔ L.map η) ⟨z, z.2, rfl⟩⟩
  have := hs_alg h
  have := Ge_normal₃ L
  obtain ⟨U, o, u⟩ := klO (L := L) f
  have q := (exists_algHom_inducing_on_extension H h f (j.comp (hsC 1 h)) (H.jc.comp (hsC_cont _ _)) (Subgroup.isOpen_mono (by
    rintro _ ⟨s, m, rfl⟩
    exact ⟨hsU s (u s m), rfl⟩) (isOpen_map_of_isOpen_galois_subgroup H U o)) (fun _ e => e) fun s => ⟨_, rfl, by simp⟩).unique
    (y₁ := ((η : Ω →ₐ[k] Ω).comp L.val).codRestrict M.toSubalgebra h') (y₂ := inclusion h)
    ⟨η, fun x => a _ (mem_algebraicClosure_iff.1 x.2), fun _ => rfl, fun s t e => ?_⟩ ⟨.id k Ω, fun _ => rfl, fun _ => rfl, fun s t e => congrArg j (AlgEquiv.ext e)⟩
  · exact fun z m => (congrArg Subtype.val (DFunLike.congr_fun q (⟨z, m⟩ : L)) :)
  change j t = j (hsC 1 h s)
  replace e : ∀ x, η (t x) = hsC 1 h s (η x) := e
  generalize hsC 1 h s = s at e
  refine (inv_mul_eq_one.1 ?_).symm
  rw [← map_inv, ← map_mul]
  refine H.ct _ ((hs_mem _).2 fun x m => s.symm_apply_eq.2 ?_) fun v m => ?_
  · exact (a _ (m.algHom (t.restrictScalars k).toAlgHom)).symm.trans ((e x).trans (congrArg s (a x m)))
  · obtain ⟨w, w1, w2⟩ := b v m
    obtain ⟨w', w3, w4⟩ := b _ (this.conj_mem v m s)
    have : w' * t = t * w := AlgEquiv.ext fun x => η.injective (by
      simp only [AlgEquiv.mul_apply, e, w1, w3]
      exact congrArg (fun y => s (v y)) (s.symm_apply_apply _))
    have := congrArg j this
    simp only [map_mul, map_inv, w2, w4] at this ⊢
    rw [mul_assoc, ← this]
    group
theorem exists_algEquiv_inducing_automorphism (H : isCenterlessInfiniteOuterCurve N p P C j) (σ : (Ω ≃ₐ[L] Ω) →* Ω ≃ₐ[L] Ω) (c : Continuous σ) (s1 : ∀ u ∈ ProPGrothendieck.Ge L, σ u ∈ ProPGrothendieck.Ge L) (s2 : ∀ v ∈ ProPGrothendieck.Ge L, ∃ u ∈ ProPGrothendieck.Ge L, σ u = v)
    (s3 : ∀ u, j u = 1 → j (σ u) = 1) (B : Finset Ω) (b : ∀ e : Ω ≃ₐ[L] Ω, (∀ x ∈ B, e x = x) → ∃ t ∈ ProPGrothendieck.Ge L, ∀ v ∈ ProPGrothendieck.Ge L, j v * j (t * (σ e * e⁻¹)) = j (t * (σ e * e⁻¹)) * j v) :
    ∃ θ : Ω ≃ₐ[k] Ω, (∀ x, IsAlgebraic k x → θ x = x) ∧ ∀ u ∈ ProPGrothendieck.Ge L, ∃ w ∈ ProPGrothendieck.Ge L, (∀ x, θ (w x) = u (θ x)) ∧ j w = j (σ u) := by
  have := hs_gal L
  have n0 := Ge_normal₃ L
  have := n0.map j H.js
  obtain ⟨Z, n1, z1, z2⟩ : ∃ Z : Subgroup (Ω ≃ₐ[L] Ω), Z.Normal ∧ IsClosed (Z : Set (Ω ≃ₐ[L] Ω)) ∧ ∀ u, u ∈ Z ↔ ∀ v ∈ ProPGrothendieck.Ge L, j v * j u = j u * j v :=
    ⟨(Subgroup.centralizer ((ProPGrothendieck.Ge L).map j : Set E)).comap j, inferInstance, (Set.isClosed_centralizer _).preimage H.jc, fun u => ⟨fun h v m => h _ ⟨v, m, rfl⟩, by
      rintro h _ ⟨v, m, rfl⟩
      exact h v m⟩⟩
  obtain ⟨R1, c1, r1⟩ := fg_cl _ (isClosed_Ge L) (MonoidHom.fst _ (Ω ≃ₐ[L] Ω)) (MonoidHom.snd _ _) continuous_fst continuous_snd
  obtain ⟨R2, c2, r2⟩ := fg_cl _ z1 (σ.comp (MonoidHom.fst _ (Ω ≃ₐ[L] Ω))) (MonoidHom.snd _ _) (c.comp continuous_fst) continuous_snd
  obtain ⟨R, c3, r⟩ : ∃ R : Subgroup ((Ω ≃ₐ[L] Ω) × Ω ≃ₐ[L] Ω), IsClosed (R : Set ((Ω ≃ₐ[L] Ω) × Ω ≃ₐ[L] Ω)) ∧ ∀ x, x ∈ R ↔ x.1⁻¹ * x.2 ∈ ProPGrothendieck.Ge L ∧ (σ x.1)⁻¹ * x.2 ∈ Z :=
    ⟨R1 ⊓ R2, c1.inter c2, fun x => and_congr (r1 x) (r2 x)⟩
  have : CompactSpace R := isCompact_iff_compactSpace.1 c3.isCompact
  have d : ∀ u ∈ ProPGrothendieck.Ge L, (u, σ u) ∈ R := fun u m => (r _).2 ⟨mul_mem (inv_mem m) (s1 u m), by simp⟩
  have d' : ∀ e : Ω ≃ₐ[L] Ω, (∀ x ∈ B, e x = x) → ∃ t ∈ ProPGrothendieck.Ge L, (e, t⁻¹ * e) ∈ R := fun e h => by
    obtain ⟨t, m, w⟩ := b e h
    refine ⟨t, m, (r _).2 ⟨by simpa [mul_assoc] using n0.conj_mem' _ (inv_mem m) e, ?_⟩⟩
    simpa [mul_assoc] using n1.conj_mem' _ (inv_mem ((z2 _).2 w)) e
  have op : ∀ U : Subgroup (Ω ≃ₐ[L] Ω), (∀ e : Ω ≃ₐ[L] Ω, (∀ x ∈ B, e x = x) → e ∈ U) → IsOpen (U : Set (Ω ≃ₐ[L] Ω)) := fun U h =>
    U.isOpen_of_mem_nhds (Filter.mem_of_superset ((isOpen_fixing_finset B).mem_nhds (x := 1) fun _ _ => rfl) h)
  let J := (MonoidHom.fst _ _).comp R.subtype
  have j1 : ∀ e : Ω ≃ₐ[L] Ω, (∀ x ∈ B, e x = x) → e ∈ J.range := fun e h => let ⟨t, _, w⟩ := d' e h; ⟨⟨_, w⟩, rfl⟩
  obtain ⟨M, m⟩ : ∃ M : IntermediateField k Ω, ∀ z, z ∈ M ↔ ∀ g ∈ J.range, g z = z := ⟨(fixedField J.range).restrictScalars k, mem_fixedField_iff _⟩
  have h : L ≤ M := fun z w => (m z).2 fun g _ => g.commutes ⟨z, w⟩
  have := hs_alg h
  have tr := (hs_tr L).symm.trans H.tr
  have f : M.FG := by
    have h' : L ≤ L ⊔ adjoin k (B : Set Ω) := le_sup_left
    have := hs_alg h'
    have := hs_gal (L ⊔ adjoin k (B : Set Ω))
    refine dn_fg (fun z w => ?_) (fg_sup H.fg ⟨B, rfl⟩) tr
    obtain ⟨y, e⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := (L ⊔ adjoin k (B : Set Ω) :)) z).2 fun s => (m z).1 w (hsC 1 h' s) (j1 _ fun x o =>
      s.commutes ⟨x, (le_sup_right : _ ≤ L ⊔ adjoin k (B : Set Ω)) (subset_adjoin _ _ o)⟩)
    exact e ▸ y.2
  have hr : ∀ s, hsC 1 h s ∈ J.range := fun s => rep_fix _ (J.range.isClosed_of_isOpen (op _ j1)) _ fun x w => s.commutes ⟨x, (m x).2 w⟩
  obtain ⟨φ, f1, f2⟩ := hs_via (hsC 1 h) J (j.comp ((MonoidHom.snd _ _).comp R.subtype)) (hsC_cont _ _) (continuous_fst.comp continuous_subtype_val)
    (H.jc.comp (continuous_snd.comp continuous_subtype_val)) hr fun x e => by
      obtain ⟨a1, a2⟩ := (r _).1 x.2
      rw [show x.1.1 = 1 from e] at a1 a2
      exact H.ct _ (by simpa using a1) ((z2 _).1 (by simpa using a2))
  have up : ∀ x : R, ∃ s, hsC 1 h s = x.1.1 ∧ φ s = j x.1.2 := fun x => ⟨hsU x.1.1 fun z w => (m z).1 w _ ⟨x, rfl⟩, rfl, f2 _ x rfl⟩
  obtain ⟨g, θ, t1, t2, t3⟩ := (exists_algHom_inducing_on_extension H h f φ f1 (Subgroup.isOpen_mono (by
      rintro _ ⟨_, ⟨x, w, rfl⟩, rfl⟩
      exact (up ⟨x, w⟩).imp fun _ o => o.2) (isOpen_map_of_isOpen_galois_subgroup H (R.map (.snd _ _)) (op _ fun e o => by
        obtain ⟨t, a, w⟩ := d' e o
        obtain ⟨u, a', rfl⟩ := s2 t a
        exact ⟨_, mul_mem (d u a') w, by simp⟩)))
    (fun s e => by
      obtain ⟨n, -, o⟩ := H.jk.le e
      exact (f2 s ⟨_, d (hsC 1 h s) (o ▸ n.2)⟩ rfl).trans (s3 _ e)) fun s => let ⟨x, e⟩ := hr s; ⟨x.1.2, f2 s x e.symm, e ▸ ((r _).1 x.2).1⟩).exists
  let η := AlgEquiv.ofBijective θ (dn_bij tr θ)
  have al : ∀ x, IsAlgebraic k x → η x = x := fun x w => t1 ⟨x, mem_algebraicClosure_iff.2 w⟩
  refine ⟨η, al, fun u w => ?_⟩
  obtain ⟨s, rfl, e⟩ := up ⟨_, d u w⟩
  have q : ∀ x, η (hsC η (fun z o => show θ z ∈ M from t2 ⟨z, o⟩ ▸ (g _).2) s x) = s (η x) := fun x => η.apply_symm_apply _
  exact ⟨_, (hs_mem _).2 fun x o => η.injective ((q x).trans (by rw [al x o]; exact (hs_mem _).1 w x o)), q, (t3 s _ q).trans e⟩
variable
  (H : isCenterlessInfiniteOuterCurve N p P C j) (a : Ω ≃ₐ[k] Ω) (h : ∀ z ∈ L, a z ∈ L)
include H
omit [CharZero k] [IsAlgClosed Ω] [IsTopologicalGroup E] [T2Space E] in
theorem conj_image_eq_of_image_eq (c : ∀ V, ProPGrothendieck.IsPlaceTrivialOnConstants k V → (V.comap (a : Ω →+* Ω)).comap (algebraMap L Ω) ∈ C → V.comap (algebraMap L Ω) ∈ C) {u v} (e : j u = j v) : j (hsC a h u) = j (hsC a h v) := by
  rw [← inv_mul_eq_one, ← map_inv, ← map_mul] at e
  rw [← inv_mul_eq_one, ← map_inv, ← map_mul, ← map_inv, ← map_mul]
  obtain ⟨n, m, o⟩ := H.jk.le e
  rw [← o]
  refine H.jk.ge ⟨⟨_, fg_ge a h _ n.2⟩, ?_, rfl⟩
  rw [klE] at m ⊢
  refine klA (((hsC a h).comp (ProPGrothendieck.Ge L).subtype).codRestrict _ fun u => fg_ge a h _ u.2) (((hsC_cont _ h).comp continuous_subtype_val).subtype_mk _)
    (J' := klJ L C) (J := klJ L C) (P := P) (t := n) (fun u ⟨V, v1, v2, v3⟩ => ⟨_, place_comap_algEquiv₄ v1 a, mt (c V v1) v2, fun x o => ?_⟩) m
  have := v3 _ o
  change (V.comap (a : Ω →+* Ω)).valuation (a.symm (u.1 (a x)) - x) < 1
  simp only [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_comap, map_inv₀] at this ⊢
  simpa [sub_eq_zero, a.symm_apply_eq] using this
variable (h' : ∀ z ∈ L, a.symm z ∈ L) (S : Set Ω) (s1 : ∀ e : Ω ≃ₐ[L] Ω, ∀ x ∈ S, e x ∈ S) (s2 : ∀ x ∈ S, a x = x) (B : Finset Ω)
  (b : ∀ g : Ω ≃ₐ[L] Ω, (∀ x ∈ B, g x = x) → (∀ x ∈ S, g x = x) → ∃ t ∈ ProPGrothendieck.Ge L, ∀ v ∈ ProPGrothendieck.Ge L, j v * j (t * g) = j (t * g) * j v)
include h' s1 s2 b
theorem exists_algEquiv_inducing_conj (c : ∀ V, ProPGrothendieck.IsPlaceTrivialOnConstants k V → (V.comap (a : Ω →+* Ω)).comap (algebraMap L Ω) ∈ C → V.comap (algebraMap L Ω) ∈ C) :
    ∃ θ : Ω ≃ₐ[k] Ω, (∀ x, IsAlgebraic k x → θ x = x) ∧ ∀ u ∈ ProPGrothendieck.Ge L, ∃ w ∈ ProPGrothendieck.Ge L, (∀ x, θ (w x) = u (θ x)) ∧ j w = j (hsC a h u) := by
  classical
  refine exists_algEquiv_inducing_automorphism H _ (hsC_cont a h) (fg_ge a h) (fun v m => ⟨_, fg_ge _ h' v m, AlgEquiv.ext fun x => by simp [hsC_ap]⟩)
    (fun u e => by simpa using conj_image_eq_of_image_eq H a h c (e.trans (map_one j).symm)) (B ∪ B.image a) fun e o => b _ (fun x m => a.symm_apply_eq.2 ?_) fun x m => a.symm_apply_eq.2 ?_
  · change e (a (e.symm x)) = a x
    rw [e.symm_apply_eq.2 (o x (Finset.mem_union_left _ m)).symm, o _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ m))]
  · change e (a (e.symm x)) = a x
    rw [s2 _ (s1 e.symm x m), s2 x m, e.apply_symm_apply]
include h in
theorem exists_algEquiv_comp_acting_trivially (c : ∀ V, ProPGrothendieck.IsPlaceTrivialOnConstants k V → ((V.comap (a : Ω →+* Ω)).comap (algebraMap L Ω) ∈ C ↔ V.comap (algebraMap L Ω) ∈ C)) : ∃ θ : Ω ≃ₐ[k] Ω, (∀ x, IsAlgebraic k x → θ x = x) ∧
    ∀ u ∈ ProPGrothendieck.Ge L, ∃ v ∈ ProPGrothendieck.Ge L, ∃ w ∈ ProPGrothendieck.Ge L, (∀ x, v (θ (a x)) = θ (a (u x)) ∧ u (θ (a x)) = θ (a (w x))) ∧ j v = j u ∧ j w = j u := by
  have c1 := fun V v => (c V v).1
  have c2 : ∀ V, ProPGrothendieck.IsPlaceTrivialOnConstants k V → (V.comap (a.symm : Ω →+* Ω)).comap (algebraMap L Ω) ∈ C → V.comap (algebraMap L Ω) ∈ C := fun V v m => by
    convert (c _ (place_comap_algEquiv₄ v a.symm)).2 m using 2
    ext x
    simp
  obtain ⟨θ', t1, t2⟩ := exists_algEquiv_inducing_conj H a h h' S s1 s2 B b c1
  obtain ⟨θ, t3, t4⟩ := exists_algEquiv_inducing_conj H a.symm h' h S s1 (fun x m => a.symm_apply_eq.2 (s2 x m).symm) B b c2
  have i1 : ∀ u, hsC a h (hsC a.symm h' u) = u := fun u => AlgEquiv.ext fun x => by simp [hsC_ap]
  have i2 : ∀ u, hsC a.symm h' (hsC a h u) = u := fun u => AlgEquiv.ext fun x => by simp [hsC_ap]
  have al : ∀ x, IsAlgebraic k x → (θ' * θ) x = x := fun x m => by rw [AlgEquiv.mul_apply, t3 x m, t1 x m]
  have fx := fixes_curve_field_of_trivial_on_geometric_group H (θ' * θ) al fun u m => by
    obtain ⟨w', a1, a2, a3⟩ := t2 u m
    obtain ⟨w, -, a4, a5⟩ := t4 w' a1
    exact ⟨w, fun x => by simp only [AlgEquiv.mul_apply, a4, a2], a5.trans ((conj_image_eq_of_image_eq H _ h' c2 a3).trans (congrArg j (i2 u)))⟩
  obtain ⟨η, e⟩ : ∃ η : Ω ≃ₐ[L] Ω, ∀ x, η x = θ' (θ x) := ⟨.ofRingEquiv (f := (θ' * θ).toRingEquiv) fun z => fx z z.2, fun _ => rfl⟩
  refine ⟨θ, t3, fun u m => ?_⟩
  obtain ⟨v, v1, v2, -⟩ := t2 _ ((Ge_normal₃ L).conj_mem _ (fg_ge _ h' u m) η)
  have v3 : ∀ x, v (θ x) = θ (hsC a.symm h' u x) := fun x => θ'.injective (by rw [v2, ← e, ← e]; simp)
  obtain ⟨y, -, y1, y2⟩ := t4 v v1
  obtain rfl : y = hsC a.symm h' u := AlgEquiv.ext fun x => θ.injective ((y1 x).trans (v3 x))
  obtain ⟨w, w1, w2, w3⟩ := t4 u m
  refine ⟨v, v1, _, fg_ge a h w w1, fun x => ⟨by simp [v3, hsC_ap], by simp [hsC_ap, w2]⟩, ?_, (conj_image_eq_of_image_eq H a h c1 w3).trans (congrArg j (i1 u))⟩
  simpa only [i1] using (conj_image_eq_of_image_eq H a h c1 y2).symm
end ProPGrothendieck.HyperbolicCurves
