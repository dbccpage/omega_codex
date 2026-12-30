import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.CechComplexes.Triangles
namespace ArtinSoluble.R.Divides.Stalk
open Bundle Glue ArtinSoluble.Cech Cx
variable {R S P G I M M' : Type} [CommRing R] [CommRing S] [Algebra R S] [Group G] [AddCommGroup M] [Module S M]
  [AddCommGroup M'] [Module S M'] {u : R} {f : Fin 5 → R} {T : Submonoid S}

section
variable {N : Subgroup G} [N.FiniteIndex] {Q : Finset I} {φ : M →ₗ[S] M'}

theorem fn_denom {v : I → G → M} (hv : IsFn N Q v) (X : Submodule S M) (h : ∀ i g, ∃ t ∈ T, t • v i g ∈ X) :
    ∃ t ∈ T, ∀ i g, t • v i g ∈ X := by
  obtain ⟨t, ht, h⟩ := common_denom (fun a : Q × G ⧸ N => h a.1 a.2.out) fun a t r h => by
    rw [mul_smul]; exact X.smul_mem _ h
  refine ⟨t, ht, fun i g => ?_⟩
  by_cases hi : i ∈ Q
  · exact hv.out i g ▸ h (⟨i, hi⟩, g)
  · simp [hv.supp i hi]

theorem fn_inj (hφ : BijAt T φ) {v : I → G → M} (hv : IsFn N Q v) (h : ∀ i g, φ (v i g) = 0) : ∃ t ∈ T, t • v = 0 :=
  (fn_denom hv ⊥ fun i g => hφ.inj _ (h i g)).imp fun _ h => ⟨h.1, funext₂ h.2⟩

theorem fn_surj (hφ : BijAt T φ) {v : I → G → M'} (hv : IsFn N Q v) :
    ∃ t ∈ T, ∃ w, IsFn N Q w ∧ ∀ i g, φ (w i g) = t • v i g := by
  obtain ⟨t, ht, h⟩ := fn_denom hv (LinearMap.range φ) fun i g => hφ.surj _
  refine ⟨t, ht, _, (hv.smul t).push (φ := fun x => Function.invFun φ x - Function.invFun φ 0) (sub_self _), fun i g => ?_⟩
  simp [Function.invFun_eq (h i g), Function.invFun_eq (f := φ) ⟨0, map_zero φ⟩]
end

theorem isQuasiIsoAfterInverting_pieceMap [Module R M] [Module R M'] [IsScalarTower R S M] [IsScalarTower R S M'] (a : Datum P G u f)
    {I J : Face} (k : I ≤ J) {φ : M →ₗ[S] M'} (hφ : BijAt T φ) {m} (hM : Lives u m (mon f I) M)
    (hM' : Lives u m (mon f J) M') : IsQuasiIsoAfterInverting T (pieceMap (le_refl a) k 1 φ hM'.completeLives_of_lives) := by
  have en := Glue.enlargeOn (le_refl a) le_rfl k
  have := en.split.finiteIndex
  refine isQuasiIsoAfterInverting_twoMap _ (fun x _ hx => ?_) (fun v b e => ?_) fun y => ?_
  · have ag := secMap_agree (le_refl a) k 1 φ hM'.completeLives_of_lives x
    rw [hx] at ag
    refine (fn_inj hφ x.2.isFn ?_).imp fun _ h => ⟨h.1, Subtype.ext h.2⟩
    rintro (q | q) g
    · simpa using (ag.inl q g).symm
    · by_cases hq : q ∈ a.faceIndexUnion I
      · simpa using (ag.inr q hq g).symm
      · rw [x.2.isFn.supp _ (by simpa), map_zero]
  · replace e : ∀ q g, v.1 (.inl q) g = φ (b.1 q g) := fun q g => by simpa using congr($e.1 q g)
    have h0 : ∀ q ∉ a.faceIndexUnion I, ∀ g, v.1 (.inl q) g = 0 := fun q hq g => by rw [e, IsFn.supp b.2 q hq, map_zero]
    have h1 := en.mem_cut hM' ((isAdicSection_iff_mem_of_pow_smul_zero hM'.kill).1 v.2) h0
    obtain ⟨t, ht, w, -, hw⟩ := fn_surj hφ h1.isFn
    obtain ⟨x, hx, h2⟩ := (Glue.enlargeOn (le_refl a) le_rfl (le_refl I)).split.exists_push hM
      (hM'.mono le_rfl (mon_mono f k)) (φ.restrictScalars R) (h1.smul t) fun i g => ⟨_, hw i g⟩
    replace h2 : ∀ i g, φ (x i g) = t • cut ((a.faceIndexUnion I).disjSum (a.faceIndexUnion I)) v.1 i g := congrFun₂ h2
    have h3 : ∀ q g, φ (x (.inl q) g) = t • v.1 (.inl q) g := fun q g => by
      by_cases hq : q ∈ a.faceIndexUnion I <;> simp [h2, cut, hq, h0]
    obtain ⟨s, hs, h4⟩ := fn_inj hφ (hx.isFn.inl.sub (IsFn.smul b.2 t)) fun q g => by simp [h3, e]
    rw [smul_sub, sub_eq_zero, smul_smul] at h4
    exact ⟨s * t, mul_mem hs ht, ⟨s • x, (hx.smul s).cmem⟩, Subtype.ext (secMap_eq _ _ _ _ _ _ ((s * t) • v).2
      ⟨fun q g => by simp [h3, mul_smul], fun q hq g => by simp [h2, cut, hq, mul_smul]⟩), Subtype.ext h4⟩
  · obtain ⟨v, hv, e⟩ := en.exists_s hM' y.2
    obtain ⟨t, ht, w, hw, h⟩ := fn_surj (Q := a.faceIndexUnion I) hφ (v := y.1 - v ∘ .inl)
      ⟨fun q hq g => by simp [e q hq], (IsFn.sub y.2 hv.isFn.inl).inv⟩
    refine ⟨t, ht, ⟨t • v, (hv.smul t).cmem⟩, ⟨w, hw⟩, Subtype.ext (funext₂ fun q g => ?_)⟩
    change t • v (.inl q) g + φ (w q (1⁻¹ * g)) = t • y.1 q g
    simp [h, smul_sub]

theorem isQuasiIsoAfterInverting_bar (a : Datum P G u f) (i : Fin 5) :
    IsQuasiIsoAfterInverting (mon (algebraMap R S ∘ f) (.of i)) (cechProj (a.cube (.bar u f S)) i) :=
  isQuasiIsoAfterInverting_cechProj fun _ _ h h' => isQuasiIsoAfterInverting_pieceMap a h (bijAt_locRes _ h h') (Loc.lives kill_bar) (Loc.lives kill_bar)

variable (T) in
structure IsQuasiIsoMod (v : S) (N : T2 S) (s : M →ₗ[S] M') (α : N.C → M) (β : N.Z → M') : Prop where
  inj : ∀ x y, v • y = N.d x → α x = 0 → ∃ t ∈ T, ∃ x', v • x' = t • x
  mid : ∀ y w, β y = s w → ∃ t ∈ T, ∃ x y', N.d x = t • y - v • y' ∧ α x = t • w
  surj : ∀ z, ∃ t ∈ T, ∃ y w, β y - s w = t • z

theorem isQuasiIsoMod_of {v : S} {N N' : T2 S} {C : Cx S} {e : N.Hom N'} {r : N'.Hom (trunc C)} (he : e.IsQuasiIso) (hr : r.IsRed v)
    (h0 : ∀ x : C.X 0, x = 0) {s : M →ₗ[S] M'} {φ : Hom C (two s)} (hφ : IsQuasiIsoAfterInverting T φ) :
    IsQuasiIsoMod T v N s (fun x => φ.f 1 (r.c (e.c x))) fun y => φ.f 2 (r.z (e.z y)).1 := by
  have kC : ∀ c, r.c (v • c) = 0 := fun c => (hr.kerC _).2 ⟨c, rfl⟩
  have hd : ∀ c, (r.z (N'.d c)).1 = C.d 1 (r.c c) := fun c => congrArg Subtype.val (r.comm c)
  have hs : ∀ c, s (φ.f 1 c) = φ.f 2 (C.d 1 c) := φ.comm 1
  refine ⟨fun x y hy hx => ?_, fun y w h => ?_, fun z => ?_⟩
  · obtain ⟨t, ht, h⟩ := (hφ 1).inj (C.cls (r.c (e.c x)) (by
      rw [← hd, ← e.comm, ← hy, map_smul, (hr.kerZ _).2 ⟨_, rfl⟩]; rfl)) (by
      rw [Hom.H_cls, cls_eq_zero, hx]; exact zero_mem _)
    rw [cls_smul, cls_eq_zero] at h
    obtain ⟨o, ho⟩ := h
    obtain ⟨c, hc⟩ := (hr.kerC (t • e.c x)).1 (by rw [map_smul, ← ho, h0 o, map_zero])
    obtain ⟨x', h1, rfl⟩ := he.mid (t • y) c (sub_eq_zero.1 (hr.tfZ _ (by
      rw [smul_sub, ← map_smul, ← map_smul, hc, smul_comm, hy]; simp [e.comm])))
    exact ⟨t, ht, x', sub_eq_zero.1 (he.inj _ (by simp [h1, smul_comm v, hy]) (by simp [hc]))⟩
  · obtain ⟨t, ht, c, h1, h2⟩ : ∃ t ∈ T, ∃ c, C.d 1 c = t • (r.z (e.z y)).1 ∧ φ.f 1 c = t • w := by
      obtain ⟨t, ht, h1⟩ := (hφ 2).inj (C.cls _ (r.z (e.z y)).2) ((cls_eq_zero _).2 ⟨w, h.symm⟩)
      obtain ⟨c, hc : C.d 1 c = t • (r.z (e.z y)).1⟩ := (cls_eq_zero _).1 h1
      obtain ⟨t', ht', k, hk⟩ := (hφ 1).surj ((two s).cls (n := 1) (t • w - φ.f 1 c)
        (show s _ = 0 by rw [map_sub, hs, hc, map_smul, map_smul, h, sub_self]))
      obtain ⟨k, hk', rfl⟩ := C.cls_surj k
      obtain ⟨o, ho : 0 = φ.f 1 k - t' • (t • w - φ.f 1 c)⟩ := (cls_eq_cls _).1 hk
      exact ⟨t' * t, mul_mem ht' ht, k + t' • c, by simp [hk', hc, mul_smul], by
        simp [sub_eq_zero.1 ho.symm, smul_sub, mul_smul]⟩
    obtain ⟨c, rfl⟩ := hr.surjC c
    obtain ⟨z, hz⟩ := (hr.kerZ (t • e.z y - N'.d c)).1 (Subtype.ext (by simp [hd, h1]))
    obtain ⟨y', c', hy⟩ := he.surj z
    obtain ⟨x, h3, h4⟩ := he.mid (t • y - v • y') (c - v • c') (by simp [hy, hz]; abel)
    exact ⟨t, ht, x, y', h3, by rw [h4, map_sub, kC, sub_zero, h2]⟩
  · obtain ⟨t, ht, k, hk⟩ := (hφ 2).surj ((two s).cls (n := 2) z rfl)
    obtain ⟨k, hk', rfl⟩ := C.cls_surj k
    obtain ⟨w, hw : s w = φ.f 2 k - t • z⟩ := (cls_eq_cls _).1 hk
    obtain ⟨k', h1⟩ := hr.surjZ ⟨k, hk'⟩
    obtain ⟨y, c, hy⟩ := he.surj k'
    exact ⟨t, ht, y, w + φ.f 1 (r.c c), by simp [hy, h1, hd, hw, hs]⟩

end ArtinSoluble.R.Divides.Stalk
