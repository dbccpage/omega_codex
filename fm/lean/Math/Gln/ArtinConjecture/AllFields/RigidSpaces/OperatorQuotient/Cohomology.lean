import Gln.ArtinConjecture.AllFields.RigidSpaces.OperatorQuotient.RankOneValues
import Gln.ArtinConjecture.AllFields.RigidSpaces.OperatorQuotient.Nakayama
noncomputable section
namespace ArtinAllFields.OperatorCalculus.RankOneValues
open CategoryTheory Polynomial CoefficientChange

variable {A R : Type} [CommRing A] [CommRing R] {x : A →+* R} {Y Y' Y'' : Cx A}

section
variable (C : Coeff x) (j : ℤ)

abbrev dd (Y : Cx A) (p q : ℤ) : C.F.obj (Y.X p) →ₗ[R] C.F.obj (Y.X q) := (C.F.map (Y.d p q)).hom

abbrev ff (f : Y ⟶ Y') (p : ℤ) : C.F.obj (Y.X p) →ₗ[R] C.F.obj (Y'.X p) := (C.F.map (f.f p)).hom

theorem dd_ff_comm (f : Y ⟶ Y') (p q : ℤ) (v) : dd C Y' p q (ff C f p v) = ff C f q (dd C Y p q v) := congr($((C.cx.map f).comm p q).hom v)

theorem coeffDifferential_comp_self (p q r : ℤ) (v) : dd C Y q r (dd C Y p q v) = 0 := congr($((C.cx.obj Y).d_comp_d p q r).hom v)

abbrev cyc (Y : Cx A) := LinearMap.ker (dd C Y j (j + 1))

def H (Y : Cx A) : ModuleCat.{0} R := .of R (cyc C j Y ⧸ (LinearMap.range (dd C Y (j - 1) j)).comap (cyc C j Y).subtype)

def cls : cyc C j Y →ₗ[R] H C j Y := Submodule.mkQ _

theorem cls_surj : Function.Surjective (cls C j (Y := Y)) := Submodule.mkQ_surjective _

theorem cls_zero {v : cyc C j Y} : cls C j v = 0 ↔ v.1 ∈ LinearMap.range (dd C Y (j - 1) j) := Submodule.Quotient.mk_eq_zero _

def cocycleMap₅ (f : Y ⟶ Y') : cyc C j Y →ₗ[R] cyc C j Y' :=
  (ff C f j).restrict fun v (h : _ = 0) => by rw [LinearMap.mem_ker, dd_ff_comm, h, map_zero]

def hmap (f : Y ⟶ Y') : H C j Y →ₗ[R] H C j Y' :=
  Submodule.mapQ _ _ (cocycleMap₅ C j f) fun v ⟨u, h⟩ => ⟨ff C f _ u, by rw [dd_ff_comm, h]; rfl⟩

theorem cohomologyMap_class (f : Y ⟶ Y') (v) : hmap C j f (cls C j v) = cls C j (cocycleMap₅ C j f v) := rfl

theorem cohomologyMap_eq_of_cocycleMap {f : Y ⟶ Y'} {g : H C j Y →ₗ[R] H C j Y'} (G : cyc C j Y →ₗ[R] cyc C j Y') (h : ∀ v, cls C j (G v) = g (cls C j v))
    (k : ∀ v : cyc C j Y, ff C f j v = G v) : hmap C j f = g :=
  LinearMap.ext ((cls_surj C j).forall.2 fun v => by rw [← h, cohomologyMap_class]; exact congrArg _ (Subtype.ext (k v)))

theorem cohomologyMap_id₃ : hmap C j (𝟙 Y) = 1 := cohomologyMap_eq_of_cocycleMap C j .id (fun _ => rfl) fun v => congr($(C.F.map_id (Y.X j)).hom v.1)

theorem cohomologyMap_comp₆ (f : Y ⟶ Y') (g : Y' ⟶ Y'') : hmap C j (f ≫ g) = hmap C j g ∘ₗ hmap C j f :=
  cohomologyMap_eq_of_cocycleMap C j (cocycleMap₅ C j g ∘ₗ cocycleMap₅ C j f) (fun _ => rfl) fun v => congr($(C.F.map_comp (f.f j) (g.f j)).hom v.1)

theorem cohomologyMap_add₂ (f g : Y ⟶ Y') : hmap C j (f + g) = hmap C j f + hmap C j g :=
  cohomologyMap_eq_of_cocycleMap C j (cocycleMap₅ C j f + cocycleMap₅ C j g) (fun _ => rfl) fun v => congr($(C.F.map_add (f := f.f j) (g := g.f j)).hom v.1)

def rho : End Y →+* Module.End R (H C j Y) := .mk' ⟨⟨hmap C j, cohomologyMap_id₃ C j⟩, fun f g => cohomologyMap_comp₆ C j g f⟩ (cohomologyMap_add₂ C j)

theorem rho_cls (f : End Y) (v) : rho C j f (cls C j v) = cls C j (cocycleMap₅ C j f v) := rfl

theorem rho_smul (a : A) (f : End Y) : rho C j (a • f) = x a • rho C j f :=
  cohomologyMap_eq_of_cocycleMap C j (x a • cocycleMap₅ C j f) (fun _ => rfl) fun v => congr($(C.smul a (f.f j)).hom v.1)

def thru (a : Y ⟶ Y') (f : End Y') (b : Y' ⟶ Y) : End Y := a ≫ f ≫ b

theorem rho_thru (a : Y ⟶ Y') (f : End Y') (b : Y' ⟶ Y) : rho C j (thru a f b) = hmap C j b ∘ₗ rho C j f ∘ₗ hmap C j a :=
  (cohomologyMap_comp₆ C j _ _).trans congr($(cohomologyMap_comp₆ C j f b) ∘ₗ hmap C j a)

end

variable {j : ℤ} {n : ℕ} {z f : End Y}

theorem val_iff {r : R} : Val x z j f r ↔ V (rho (tens x) j z) (rho (tens x) j f) r := by
  have k (C : Coeff x) (f g : End Y) : rho C j f = r • rho C j g ↔
      ∀ v, dd C Y j (j + 1) v = 0 → ff C f j v - r • ff C g j v ∈ LinearMap.range (dd C Y (j - 1) j) := by
    rw [LinearMap.ext_iff, (cls_surj C j).forall, Subtype.forall]
    refine forall₂_congr fun v h => ?_
    rw [LinearMap.smul_apply, rho_cls, rho_cls, ← map_smul, ← sub_eq_zero, ← map_sub, cls_zero]; rfl
  refine exists_congr fun n => ?_
  simp only [← map_pow, ← map_mul]
  exact (k (tens x) _ _).symm

theorem exists_formula {f : Y ⟶ Y'} {r : ℕ} (k : RankAt x f j r) (p q : ℤ) (hp : p = j - 1) (hq : q = j + 1) :
    ∃ (h : A) (w : Y ⟶ Y') (a : Y.X j ⟶ Y'.X p) (b : Y.X q ⟶ Y'.X j) (s : Fin r → Y.X j →ₗ[A] A) (t : Fin r → Y'.X j),
      IsUnit (x h) ∧ w = h • f ∧ ∀ {S : Type} [CommRing S] {y : A →+* S} (C : Coeff y), (∀ a, x a = 0 → y a = 0) → ∀ v,
      ff C w j v = dd C Y' p j ((C.F.map a).hom v) + (C.F.map b).hom (dd C Y j q v) + ∑ k, form C (s k) v • vec C (t k) := by
  obtain ⟨h, u, a, b, s, t, k⟩ := rankAt_idx k p q hp hq
  refine ⟨h, _, a, b, fun k => LinearMap.proj k ∘ₗ s.hom, fun k => t.hom fun l => if k = l then 1 else 0, u, rfl, fun C hk v => ?_⟩
  have := map_mem (hom C) (I := RingHom.ker x) (J := ⊥) hk k
  rw [Submodule.bot_smul, Submodule.mem_bot, hom_defect, sub_sub, sub_sub, sub_eq_zero, ← add_assoc, ← C.smul, ← C.F.map_comp s] at this
  rw [← map_of_sum C (s ≫ t) (fun k => LinearMap.proj k ∘ₗ s.hom) _ fun m => LinearMap.pi_apply_eq_sum_univ t.hom (s.hom m)]
  exact congr(($this).hom v)

theorem cohomologyMap_eq_zero_of_rankAt (C : Coeff x) {f : Y ⟶ Y'} (k : RankAt x f j 0) : hmap C j f = 0 := by
  obtain ⟨h, _, a, b, s, t, u, rfl, k⟩ := exists_formula k _ _ rfl rfl
  refine LinearMap.ext ((cls_surj C j).forall.2 fun v => u.smul_eq_zero.1 ?_)
  rw [cohomologyMap_class, ← map_smul, cls_zero]
  have := k C (fun _ h => h) v
  rw [LinearMap.mem_ker.1 v.2] at this
  exact ⟨(C.F.map a).hom v, show _ = x h • ff C f j v by simpa [ff, C.smul] using this.symm⟩

theorem cohomologyMap_congr_of_rankAt (C : Coeff x) {f g : Y ⟶ Y'} (k : RankAt x (f - g) j 0) : hmap C j f = hmap C j g := by
  rw [← sub_add_cancel f g, cohomologyMap_add₂, cohomologyMap_eq_zero_of_rankAt C k, zero_add]

theorem rho_congr (C : Coeff x) (k : RankAt x (z - f : End Y) j 0) : rho C j z = rho C j f := cohomologyMap_congr_of_rankAt C k

theorem rho_commute (C : Coeff x) (k : Null x (f * z - z * f : End Y)) : Commute (rho C j f) (rho C j z) := by
  rw [commute_iff_eq, ← map_mul, ← map_mul, rho_congr C (k j)]

theorem rho_square (C : Coeff x) {a : Y ⟶ Y'} {g : End Y'} (k : Null x (f ≫ a - a ≫ g)) (v) :
    hmap C j a (rho C j f v) = rho C j g (hmap C j a v) :=
  LinearMap.congr_fun ((cohomologyMap_comp₆ C j f a).symm.trans ((cohomologyMap_congr_of_rankAt C (k j)).trans (cohomologyMap_comp₆ C j a g))) v

theorem rho_aeval (C : Coeff x) {Q : A[X]} (k : RankAt x (z ^ n * aeval z Q : End Y) j 0) :
    rho C j z ^ n * aeval (rho C j z) (Q.map x) = 0 := by
  rw [← map_aeval_eq_aeval_map (RingHom.ext fun a => by
    simp only [RingHom.comp_apply, Algebra.algebraMap_eq_smul_one, rho_smul, map_one]), ← map_pow, ← map_mul]
  exact cohomologyMap_eq_zero_of_rankAt C k

theorem rho_split_of_splitAt (C : Coeff x) (k : SplitAt x z j n) : IsInvertibleOnPowerImage (rho C j z) n :=
  let ⟨Q, u, k⟩ := k.2; split_of_pow_mul_aeval_eq_zero (Q := Q.map x) (by simpa using u) (rho_aeval C k)

theorem exists_cycle (h : Cuts x z j) : ∃ (c : A) (n : ℕ) (w : End Y) (t : Y.X j) (φ : Y.X j →ₗ[A] A) (I : Ideal A),
    IsUnit (x c) ∧ n ≠ 0 ∧ w = c • z ^ n ∧ I.FG ∧ ∀ {S : Type} [CommRing S] {y : A →+* S} (C : Coeff y), (∀ a, x a = 0 → y a = 0) →
      dd C Y j (j + 1) (vec C t) = 0 ∧
      (∀ v, dd C Y j (j + 1) v = 0 → ff C w j v - form C φ v • vec C t ∈ LinearMap.range (dd C Y (j - 1) j)) ∧
      (∀ v, form C φ (dd C Y (j - 1) j v) ∈ I.map y) ∧ ∀ r ∈ I.map y, r • vec C t ∈ LinearMap.range (dd C Y (j - 1) j) := by
  obtain ⟨n₀, ⟨r, k₀⟩, -⟩ := h.riesz (j - 1)
  obtain ⟨n₁, k₁⟩ := h.one
  obtain ⟨n₂, k₂⟩ := h.above (j + 1) (by omega)
  obtain ⟨h₀, w₀, a₀, b₀, s₀, t₀, u₀, e₀, K₀⟩ := exists_formula (rank_dvd k₀ (pow_dvd_pow z n₀.le_succ)) _ j rfl (by simp)
  obtain ⟨h₁, w₁, a₁, b₁, s, t, u₁, e₁, K₁⟩ := exists_formula k₁ _ _ rfl rfl
  obtain ⟨h₂, w₂, a₂, b₂, s₂, t₂, u₂, e₂, K₂⟩ := exists_formula k₂ j _ (by simp) rfl
  refine ⟨h₂ * h₁ * h₀, n₂ + n₁ + (n₀ + 1), w₀ ≫ w₁ ≫ w₂, (w₂.f j - Y.d _ _ ≫ a₂).hom (t 0), s 0 ∘ₗ (w₀.f j - b₀ ≫ Y.d _ _).hom,
    .span (.range fun k => s 0 ((Y.d _ _).hom (t₀ k))), by simp [u₀, u₁, u₂], by omega, ?_, Submodule.fg_span (Set.finite_range _),
    fun {S} _ y C hk => ?_⟩
  · rw [pow_add, pow_add z n₂, ← smul_mul_smul_comm, ← smul_mul_smul_comm, e₀, e₁, e₂]; rfl
  replace K₀ := K₀ C hk
  replace K₁ := K₁ C hk
  replace K₂ := K₂ C hk
  simp only [Fin.sum_univ_zero, Fin.sum_univ_one, add_zero] at K₁ K₂
  have ht : vec C ((w₂.f j - Y.d _ _ ≫ a₂).hom (t 0)) = ff C w₂ j (vec C (t 0)) - (C.F.map a₂).hom (dd C Y _ _ (vec C (t 0))) := by
    rw [← map_vec, C.F.map_sub, C.F.map_comp]; rfl
  have hφ (v) : form C (s 0 ∘ₗ (w₀.f j - b₀ ≫ Y.d _ _).hom) v = form C (s 0) (ff C w₀ j v - dd C Y _ _ ((C.F.map b₀).hom v)) := by
    rw [← form_map, C.F.map_sub, C.F.map_comp]; rfl
  generalize vec C ((w₂.f j - Y.d _ _ ≫ a₂).hom (t 0)) = T at *
  have key (v) (hv : dd C Y j (j + 1) v = 0) : ff C w₂ j (ff C w₁ j v) - form C (s 0) v • T ∈ LinearMap.range (dd C Y (j - 1) j) := by
    have : form C (s 0) v • vec C (t 0) = ff C w₁ j v - dd C Y _ _ ((C.F.map a₁).hom v) := by
      rw [K₁, hv, map_zero]; abel
    refine ⟨ff C w₂ _ ((C.F.map a₁).hom v), ?_⟩
    rw [ht, smul_sub, ← (ff C w₂ j).map_smul, ← (C.F.map a₂).hom.map_smul, ← (dd C Y j _).map_smul, this]
    simp only [map_sub, dd_ff_comm, coeffDifferential_comp_self, hv, map_zero]; abel
  have bd (v) : ff C w₂ j (ff C w₁ j (dd C Y (j - 1) j v)) ∈ LinearMap.range (dd C Y (j - 1) j) := by
    rw [← dd_ff_comm, ← dd_ff_comm]; exact ⟨_, rfl⟩
  have gen (k) : form C (s 0) (dd C Y (j - 1) j (vec C (t₀ k))) = y (s 0 ((Y.d _ _).hom (t₀ k))) := by rw [map_vec, form_vec]
  refine ⟨?_, fun v hv => ?_, fun v => ?_, ?_⟩
  · rw [ht, map_sub, dd_ff_comm, K₂, coeffDifferential_comp_self]; simp
  · convert add_mem (key (ff C w₀ j v - dd C Y _ _ ((C.F.map b₀).hom v)) (by rw [map_sub, dd_ff_comm, hv, coeffDifferential_comp_self]; simp))
      (bd ((C.F.map b₀).hom v)) using 1
    rw [hφ]
    simp only [map_sub, ff, HomologicalComplex.comp_f, Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]; abel
  · rw [hφ, ← dd_ff_comm, K₀, map_add, map_add, coeffDifferential_comp_self, zero_add, add_sub_cancel_left]
    simp only [map_sum, map_smul, gen]
    exact sum_mem fun k _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨k, rfl⟩))
  · change _ ≤ (LinearMap.range (dd C Y (j - 1) j)).comap (LinearMap.toSpanSingleton S _ T)
    rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
    rintro _ ⟨k, rfl⟩
    have := sub_mem (bd (vec C (t₀ k))) (key _ (coeffDifferential_comp_self C _ _ _ (vec C (t₀ k))))
    rwa [sub_sub_cancel, gen] at this

theorem exists_universal (h : Cuts x z j) : ∃ (c : A) (t : Y.X j) (φ : Y.X j →ₗ[A] A) (I : Ideal A), IsUnit (x c) ∧ I.FG ∧
    ∀ {S : Type} [CommRing S] {y : A →+* S} (C : Coeff y) (g : R →+* S), y = g.comp x → ∀ (f : End Y) (r : S),
      V (rho C j z) (rho C j f) r ↔ y c * r - y (φ ((f.f j).hom t)) ∈ I.map y := by
  obtain ⟨c, n, w, t, φ, I, uc, hn, hw, fg, K⟩ := exists_cycle h
  obtain ⟨m, -, Q, u, k⟩ := ((riesz_pow hn).2 h.riesz).smul uc j
  rw [← hw] at k
  refine ⟨Q.coeff 0, t, -Q.divX.eval (φ t) • φ, .span {Q.eval (φ t)} ⊔ I, u, (Submodule.fg_span_singleton _).sup fg,
    fun {S} _ y C g e f r => ?_⟩
  have hk (a) (h : x a = 0) : y a = 0 := by simp [e, h]
  have hu (a) (h : IsUnit (x a)) : IsUnit (y a) := e ▸ h.map g
  obtain ⟨cy, h1, h2, h3⟩ := K C hk
  rw [← V.pow_iff hn, ← V.smul_iff (hu _ uc), ← map_pow, ← rho_smul, ← hw,
    V.rank_one (cls C j) (cls_surj C j) (form C φ ∘ₗ Submodule.subtype _) ⟨vec C t, cy⟩ (cocycleMap₅ C j f ⟨vec C t, cy⟩) (I.map y) _ _ ?_ ?_ ?_
      (Q := Q.map y) (by simpa using hu _ u) (rho_aeval C (k.of_ker hk hu)) (rho_cls ..)]
  · have a : (cocycleMap₅ C j f ⟨vec C t, cy⟩).1 = vec C ((f.f j).hom t) := map_vec C _ _
    have b : (Q.map y).divX = Q.divX.map y := by ext; simp
    simp [a, b, form_vec, Ideal.map_sup, Ideal.map_span]
  · intro v
    rw [rho_cls, ← map_smul, ← sub_eq_zero, ← map_sub, cls_zero]; exact h1 v.1 v.2
  · intro v hv
    obtain ⟨u, e⟩ := (cls_zero C j).1 hv
    have := h2 u
    rwa [e] at this
  · intro r hr
    rw [← map_smul, cls_zero]; exact h3 r hr

theorem rank_eq {f g : Y ⟶ Y'} {r : ℕ} (h : RankAt x f j r) (e : f = g) : RankAt x g j r := e ▸ h

theorem null_pow {a : Y ⟶ Y'} {w : End Y'} (h : RankAt x (z ≫ a - a ≫ w) j 0) (n : ℕ) :
    RankAt x ((z ^ n : End Y) ≫ a - a ≫ (w ^ n : End Y')) j 0 := by
  induction n with
  | zero => exact rank_eq (h.smul 0) ((zero_smul _ _).trans (sub_self a).symm)
  | succ n ih =>
    have k (z z' : Y ⟶ Y) (w w' : Y' ⟶ Y') : z ≫ (z' ≫ a - a ≫ w') + (z ≫ a - a ≫ w) ≫ w' = (z ≫ z') ≫ a - a ≫ w ≫ w' := by simp
    exact rank_eq ((ih.precomp z).add (h.postcomp (w ^ n : End Y'))) (k ..)

theorem null_thru {a : Y ⟶ Y'} {b : Y' ⟶ Y} {w : End Y'} (ba : Null x (b ≫ a - 𝟙 _)) (ab : Nil x (z * (1 - End.of (a ≫ b))))
    (ca : Null x (z ≫ a - a ≫ w)) (cb : Null x (w ≫ b - b ≫ z)) (i : ℤ) :
    ∃ n, ∀ m > n, RankAt x (thru a (w ^ m) b - z ^ m : End Y) i 0 := by
  let N : TwoSidedIdeal (End Y) := .mk' {f | RankAt x f i 0} ⟨1, by simp, 0, 0, 0, 0, by
    change (1 : A) • (0 : Y.X i ⟶ Y.X i) - _ - _ - _ ∈ _; simp⟩ (fun h k => RankAt.add h k)
    (fun h => rank_eq (RankAt.smul h (-1)) (neg_one_smul _ _)) (fun {f _} h => RankAt.postcomp h f) fun {_ f} h => RankAt.precomp h f
  have mem {f : End Y} : f ∈ N ↔ RankAt x f i 0 := TwoSidedIdeal.mem_mk' ..
  have k (z : Y ⟶ Y) (w : Y' ⟶ Y') : (𝟙 _ - a ≫ b) ≫ (z ≫ a - a ≫ w) ≫ b + (-a) ≫ (b ≫ a - 𝟙 _) ≫ w ≫ b = (𝟙 _ - a ≫ b) ≫ z ≫ a ≫ b := by
    simp; abel
  have h1 : End.of (a ≫ b) * z * (1 - End.of (a ≫ b)) ∈ N :=
    mem.2 (rank_eq ((((ca i).postcomp b).precomp (𝟙 _ - a ≫ b)).add (((ba i).postcomp (w ≫ b)).precomp (-a))) (k z w))
  have h2 (m : ℕ) : thru a (w ^ m) b - z ^ m * End.of (a ≫ b) ∈ N :=
    mem.2 (rank_eq ((null_pow (cb i) m).precomp a) (Preadditive.comp_sub _ _ _))
  generalize End.of (a ≫ b) = p at *
  have h3 (m : ℕ) : (z * (1 - p)) ^ (m + 1) - z ^ (m + 1) * (1 - p) ∈ N := by
    induction m with
    | zero => rw [zero_add, pow_one, pow_one, sub_self]; exact N.zero_mem
    | succ m ih =>
      convert N.sub_mem (N.mul_mem_right _ (z * (1 - p)) ih) (N.mul_mem_left (z ^ (m + 1)) _ h1) using 1
      simp only [pow_succ _ (m + 1), mul_sub, sub_mul, mul_one, mul_assoc]; abel
  refine (ab i).imp fun n hn m hm => mem.1 ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hm.ne_bot
  convert N.sub_mem (N.add_mem (h2 (m + 1)) (h3 m)) (mem.2 (rank_dvd hn (pow_dvd_pow _ hm.le))) using 1
  rw [mul_sub (z ^ _), mul_one]; abel

theorem cuts_of_thru {a : Y ⟶ Y'} {b : Y' ⟶ Y} {w : End Y'} (h : Cuts x w j)
    (k : ∀ i, ∃ n, ∀ m > n, RankAt x (thru a (w ^ m) b - z ^ m : End Y) i 0) : Cuts x z j := by
  choose N k using k
  have p {i n r} (h : RankAt x (w ^ n : End Y') i r) : RankAt x (z ^ (N i + 1 + n) : End Y) i r :=
    rank_congr (((rank_dvd h (pow_dvd_pow w (Nat.le_add_left n (N i + 1)))).postcomp b).precomp a) (k i _ (by omega))
  refine ⟨fun i => ?_, fun i hi => ⟨_, p (h.above i hi).choose_spec⟩, _, p h.one.choose_spec⟩
  obtain ⟨n, ⟨r, hr⟩, Q, u, hQ⟩ := h.riesz i
  have q (m) (hm : m > N i) (Q : A[X]) : RankAt x (thru a (w ^ m * aeval w Q) b - z ^ m * aeval z Q : End Y) i 0 := by
    have ad (f g : End Y') : thru a (f + g) b = thru a f b + thru a g b := congrArg (a ≫ ·) (Preadditive.add_comp _ _ _ f g b)
    have sm (c : A) (f : End Y') : thru a (c • f) b = c • thru a f b := congrArg (a ≫ ·) (Linear.smul_comp _ _ _ c f b)
    induction Q using Polynomial.induction_on' with
    | add P Q hP hQ => rw [map_add, map_add, mul_add, mul_add, ad, add_sub_add_comm]; exact hP.add hQ
    | monomial l c =>
      simp only [aeval_monomial, ← Algebra.smul_def, mul_smul_comm, ← pow_add, sm, ← smul_sub]
      exact (k i (m + l) (by omega)).smul c
  have : RankAt x (w ^ (N i + 1 + n) * aeval w Q : End Y') i 0 := by
    rw [pow_add, mul_assoc]; exact hQ.postcomp _
  exact ⟨_, ⟨r, p hr⟩, Q, u, rank_congr ((this.postcomp b).precomp a) (q _ (by omega) Q)⟩

end ArtinAllFields.OperatorCalculus.RankOneValues
