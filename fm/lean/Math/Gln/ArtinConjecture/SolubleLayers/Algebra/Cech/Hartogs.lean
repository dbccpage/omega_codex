import Gln.ArtinConjecture.SolubleLayers.Algebra.Cech.TwoTermComplexes
noncomputable section
namespace ArtinSoluble.Cech
open Function Cx CategoryTheory Abelian
variable {R M N P : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P] {J : Ideal R} {k : ℕ}

def Depth (J : Ideal R) (k : ℕ) (M : Type) [AddCommGroup M] [Module R M] : Prop :=
  ∀ i < k, ∀ x : Abelian.Ext (ModuleCat.of R (R ⧸ J)) (ModuleCat.of R M) i, x = 0

theorem ext_smul {r} (hr : r ∈ J) {i} (x : Abelian.Ext (ModuleCat.of R (R ⧸ J)) (ModuleCat.of R M) i) :
    x.comp (Ext.mk₀ (r • 𝟙 _)) (add_zero i) = 0 :=
  congrArg (fun F => F.hom x) (Ext.postcomp_smul_id_eq_zero_of_mem_annihilator (M := .of R M) (N := .of R (R ⧸ J))
    (r := r) (by rwa [Ideal.annihilator_quotient]) i)

theorem Depth.retract (h : Depth J k N) (i : M →ₗ[R] N) (r : N →ₗ[R] M) (e : ∀ x, r (i x) = x) : Depth J k M := by
  intro n hn x
  have : ModuleCat.ofHom i ≫ ModuleCat.ofHom r = 𝟙 _ := by ext; exact e _
  rw [← x.comp_mk₀_id, ← this, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_second_deg_zero,
    h n hn (x.comp _ _), Ext.zero_comp]

theorem Depth.congr (h : Depth J k N) (e : M ≃ₗ[R] N) : Depth J k M := h.retract e e.symm e.symm_apply_apply

theorem Depth.of_bijective {r} (hr : r ∈ J) (h : Bijective fun x : M => r • x) : Depth J k M := by
  intro n _ x
  let e := LinearEquiv.ofBijective (LinearMap.lsmul R M r) h
  have : (r • 𝟙 _) ≫ ModuleCat.ofHom e.symm.toLinearMap = 𝟙 _ := by ext y; exact e.symm_apply_apply y
  rw [← x.comp_mk₀_id, ← this, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_second_deg_zero, ext_smul hr, Ext.zero_comp]

theorem Depth.of_subsingleton [Subsingleton M] : Depth J k M := .of_bijective J.zero_mem (bijective_of_subsingleton _)

theorem Depth.pi {ι : Type} [Finite ι] {M : ι → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (h : ∀ i, Depth J k (M i)) : Depth J k (∀ i, M i) := by
  classical
  have := Fintype.ofFinite ι
  intro n hn x
  have : ∑ i, ModuleCat.ofHom (LinearMap.proj i) ≫ ModuleCat.ofHom (LinearMap.single R M i) = 𝟙 _ :=
    ModuleCat.hom_ext (LinearMap.ext fun y => by simp [Finset.univ_sum_single])
  rw [← x.comp_mk₀_id, ← this, Ext.mk₀_sum, Ext.comp_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_second_deg_zero, h i n hn (x.comp _ _), Ext.zero_comp]

section
variable {i : M →ₗ[R] N} {q : N →ₗ[R] P} (hi : Function.Injective i) (ex : Exact i q) (hq : Surjective q)
include hi ex hq

theorem Depth.extension (hM : Depth J k M) (hP : Depth J k P) : Depth J k N := by
  intro n hn x
  obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₂ _ (ModuleCat.shortComplex_shortExact
    (ModuleCat.shortComplexOfCompEqZero i q ex.linearMap_comp_eq_zero) ex hi hq) x (hP n hn _)
  rw [hM n hn y, Ext.zero_comp]

theorem Depth.quotient (hM : Depth J (k + 1) M) (hN : Depth J k N) : Depth J k P := by
  intro n hn x
  obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₃ _ (ModuleCat.shortComplex_shortExact
    (ModuleCat.shortComplexOfCompEqZero i q ex.linearMap_comp_eq_zero) ex hi hq) x rfl (hM _ (by omega) _)
  rw [hN n hn y, Ext.zero_comp]
end

theorem Depth.prod (hM : Depth J k M) (hP : Depth J k P) : Depth J k (M × P) :=
  .extension (LinearMap.inl_injective (R := R)) .inl_snd LinearMap.snd_surjective hM hP

theorem Depth.of_regular {l : List R} (hl : ∀ r ∈ l, r ∈ J) (h : RingTheory.Sequence.IsWeaklyRegular M l) :
    Depth J l.length M := by
  induction l generalizing M with
  | nil => intro i hi; simp at hi
  | cons r l ih =>
    rw [RingTheory.Sequence.isWeaklyRegular_cons_iff] at h
    have S := IsSMulRegular.smulShortComplex_shortExact (M := .of R M) h.1
    intro n hn x
    have hx := ext_smul (hl r (by simp)) x
    cases n with
    | zero =>
      have : Mono (r • 𝟙 (ModuleCat.of R M)) := S.mono_f
      exact Ext.postcomp_mk₀_injective_of_mono _ (r • 𝟙 (ModuleCat.of R M)) (hx.trans (map_zero _).symm)
    | succ n =>
      obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₁ _ S x hx rfl
      obtain rfl : y = 0 := ih (fun s hs => hl s (by simp [hs])) h.2 n (by simpa using hn) y
      exact Ext.zero_comp ..

theorem Depth.eq_zero (h : Depth J (k + 1) M) {x : M} {n : ℕ} (hx : ∀ r ∈ J ^ n, r • x = 0) : x = 0 := by
  induction n generalizing x with
  | zero => simpa using hx 1 (by simp)
  | succ n ih =>
    let φ := J.liftQ (LinearMap.toSpanSingleton R M x) fun r hr =>
      ih (x := r • x) fun s hs => by rw [smul_smul]; exact hx _ (Ideal.mul_mem_mul hs hr)
    have := (Ext.mk₀_eq_zero_iff _).1 (h 0 (by omega) (Ext.mk₀ (ModuleCat.ofHom φ)))
    exact (one_smul R x).symm.trans (congrArg (fun F => F.hom (Submodule.Quotient.mk 1)) this)

variable {f : Fin 5 → R}

abbrev Deep (f : Fin 5 → R) (M : Type) [AddCommGroup M] [Module R M] : Prop := Depth (.span (.range f)) 5 M

theorem deep_of_regular (h : RingTheory.Sequence.IsWeaklyRegular M (List.ofFn f)) : Deep f M :=
  Depth.of_regular (fun _ hr => Ideal.subset_span (List.mem_ofFn.1 hr)) h

theorem acyclic {F : Cx R} (hF : ∀ n, Deep f (F.X n)) (H : ∀ n (c : F.H n) i, ∃ t ∈ mon f (.of i), t • c = 0)
    {n} (hn : n ≤ 4) (c : F.H n) : c = 0 := by
  have ex n k (h : Depth (.span (.range f)) (k + 1) (F.X n ⧸ F.B n)) x (hx : F.d n x = 0) : x ∈ F.B n := by
    obtain ⟨m, hm⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := .span (.range f))
      (J := Ideal.torsionOf R _ ((F.B n).mkQ x)) (Ideal.span_le.2 (by
        rintro _ ⟨i, rfl⟩
        obtain ⟨t, ht, e⟩ := H n (F.cls x hx) i
        obtain ⟨m, rfl⟩ := mon_of f i ▸ ht
        exact ⟨m, (Submodule.Quotient.mk_eq_zero _).2 (F.cls_eq_zero.1 e)⟩)) (Submodule.fg_span (Set.finite_range f))
    exact (Submodule.Quotient.mk_eq_zero _).1 (h.eq_zero hm)
  have key n : ∀ k, n + k ≤ 5 → Depth (.span (.range f)) k (F.X n ⧸ F.B n) := by
    induction n with
    | zero => exact fun k hk => Depth.congr (fun i hi => hF 0 i (by omega)) (Submodule.quotEquivOfEqBot _ rfl)
    | succ n ih =>
      intro k hk
      have h := ih (k + 1) (by omega)
      refine Depth.quotient (i := (F.B n).liftQ (F.d n) fun _ => F.d_of_mem_B) ?_ ?_ (Submodule.mkQ_surjective _) h
        fun i hi => hF _ i (by omega)
      · exact LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ (ex n k h))
      · exact LinearMap.exact_iff.2 ((Submodule.ker_mkQ _).trans (Submodule.range_liftQ ..).symm)
  obtain ⟨x, hx, rfl⟩ := F.cls_surj c
  exact F.cls_eq_zero.2 (ex n 0 (key n _ (by omega)) x hx)

theorem hartogs {K C : Cx R} {φ : Cx.Hom K C} (hK : ∀ n, Deep f (K.X n)) (hC : ∀ n, Deep f (C.X n))
    (h : ∀ i, IsQuasiIsoAfterInverting (mon f (.of i)) φ) {n} (hn : n ≤ 3) : Bijective (φ.H n) := by
  let O : Cx R := { X := fun _ => Unit, d := fun _ => 0, dd := fun _ _ => rfl }
  let ψ : Cx.Hom O C := ⟨fun _ => 0, by simp⟩
  have (n : ℕ) : Subsingleton {k // k + 1 = n} := ⟨fun a b => Subtype.ext (by have := a.2; have := b.2; omega)⟩
  have hO n (c : O.H n) : c = 0 := by obtain ⟨x, hx, rfl⟩ := O.cls_surj c; rfl
  have key {n} (hn : n ≤ 4) := acyclic (f := f) (F := pull φ ψ)
    (fun n => Depth.prod (hK n) (.prod (.of_subsingleton (M := Unit)) (.pi fun _ => hC _)))
    (fun n c i => ((h i).snd n).inj c (hO _ _)) hn
  refine ⟨(injective_iff_map_eq_zero _).2 fun a ha => ?_, fun c => ?_⟩
  · obtain ⟨x, hx⟩ := (exact_both_diff φ ψ n (a, 0)).1 (by simp [ha])
    rw [key (by omega) x, map_zero] at hx
    exact congrArg Prod.fst hx.symm
  · obtain ⟨x, hx⟩ := (exact_diff_δ φ ψ n c).1 (key (by omega) _)
    exact ⟨x.1, by simpa [hO _ x.2] using hx⟩

def Cube.IsLocal (f : Fin 5 → R) (X : Cube R Face) : Prop :=
  ∀ I n, ∀ t ∈ mon f I, Bijective fun x : (X.obj I).X n => t • x

theorem Cube.IsLocal.deep {X : Cube R Face} (h : X.IsLocal f) (n) : Deep f ((cech X).X n) :=
  Depth.congr (.pi fun k : Idx n => k.face.nonempty.elim fun i hi =>
    .of_bijective (Ideal.subset_span ⟨i, rfl⟩) (h _ _ _ (mem_mon f hi))) (cechEquiv X n)

theorem bijective_smul_H {C : Cx R} {t : R} (h : ∀ n, Bijective fun x : C.X n => t • x) (n) :
    Bijective fun c : C.H n => t • c := by
  convert Hom.IsIso.H (φ := (⟨fun n => LinearMap.lsmul R _ t, by simp⟩ : Cx.Hom C C)) h n using 1
  funext c; obtain ⟨x, hx, rfl⟩ := C.cls_surj c; rfl

theorem IsQuasiIsoAfterInverting.of_sup {A B : Cx R} {φ : Cx.Hom A B} {T T' : Submonoid R} (h : IsQuasiIsoAfterInverting (T ⊔ T') φ)
    (hA : ∀ n, ∀ t ∈ T, Bijective fun x : A.X n => t • x) (hB : ∀ n, ∀ t ∈ T, Bijective fun x : B.X n => t • x) :
    IsQuasiIsoAfterInverting T' φ := by
  refine fun n => ⟨fun x hx => ?_, fun y => ?_⟩
  · obtain ⟨t, ht, e⟩ := (h n).inj x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Submonoid.mem_sup.1 ht
    exact ⟨b, hb, (bijective_smul_H (hA · a ha) n).1 (by simpa [mul_smul] using e)⟩
  · obtain ⟨t, ht, x, e⟩ := (h n).surj y
    obtain ⟨a, ha, b, hb, rfl⟩ := Submonoid.mem_sup.1 ht
    obtain ⟨x, rfl⟩ := (bijective_smul_H (hA · a ha) n).2 x
    exact ⟨b, hb, x, (bijective_smul_H (hB · a ha) n).1 (by simpa [mul_smul] using e)⟩

theorem Cube.IsLocal.bijective_cech {X Y : Cube R Face} (hX : X.IsLocal f) (hY : Y.IsLocal f) {φ : Map X Y}
    (h : ∀ I, IsQuasiIsoAfterInverting (mon f I) (φ.app I)) (n) : Bijective (φ.cech.H n) :=
  bijAt_bot.1 (Map.isQuasiIsoAfterInverting_cech (fun I => ((h I).mono le_sup_left).of_sup (hX I) (hY I)) n)

theorem hartogs_lift {K : Cx R} {X : Cube R Face} (κ : Map (const K) X) (hK : ∀ n, Deep f (K.X n))
    (hX : X.IsLocal f) (h : ∀ I, IsQuasiIsoAfterInverting (mon f I) (κ.app I)) {n} (hn : n ≤ 3) : Bijective (κ.lift.H n) := by
  refine hartogs hK hX.deep (fun i => ?_) hn
  refine (isQuasiIsoAfterInverting_cechProj (X := X) (T := mon f (.of i)) (i := i) fun I J k k' => ?_).comp_iff_left.1 
    ((h (.of i)).congr fun n x => by rw [Hom.comp_f, cechProj_lift])
  refine IsQuasiIsoAfterInverting.of_sup (T := mon f I) (.mono ?_ ((mon_mono f k').trans_eq (mon_sup f))) (hX I) fun n t ht => hX J n t (mon_mono f k ht)
  exact ((h I).mono (mon_mono f k)).comp_iff_right.1 ((h J).congr fun n x => (κ.nat k n x).symm)

end ArtinSoluble.Cech
