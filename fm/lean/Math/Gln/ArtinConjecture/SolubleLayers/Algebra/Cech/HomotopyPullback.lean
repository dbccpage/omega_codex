import Gln.ArtinConjecture.SolubleLayers.Algebra.Presentations.CochainComplexes
noncomputable section
namespace ArtinSoluble.Cech
open Function Cx
variable {R : Type} [CommRing R]

section Modules
variable {M N P M' N' : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P] [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']

structure BijAt (T : Submonoid R) (f : M →ₗ[R] N) : Prop where
  inj : ∀ x, f x = 0 → ∃ t ∈ T, t • x = 0
  surj : ∀ y, ∃ t ∈ T, ∃ x, f x = t • y

variable {T T' : Submonoid R} {f : M →ₗ[R] N} {g : N →ₗ[R] P}

theorem BijAt.mono (h : BijAt T f) (hT : T ≤ T') : BijAt T' f :=
  ⟨fun x hx => (h.inj x hx).imp fun _ h => ⟨hT h.1, h.2⟩, fun y => (h.surj y).imp fun _ h => ⟨hT h.1, h.2⟩⟩

theorem bijAt_bot : BijAt ⊥ f ↔ Bijective f :=
  ⟨fun h => ⟨(injective_iff_map_eq_zero _).2 (by simpa using h.inj), fun y => by simpa using h.surj y⟩,
    fun h => ⟨by simpa using (injective_iff_map_eq_zero _).1 h.1, fun y => by simpa using h.2 y⟩⟩

theorem BijAt.of_bijective (h : Bijective f) : BijAt T f := (bijAt_bot.2 h).mono bot_le

variable (T) in
def locMap (f : M →ₗ[R] N) : LocalizedModule T M →ₗ[R] LocalizedModule T N :=
  IsLocalizedModule.map T (LocalizedModule.mkLinearMap T M) (LocalizedModule.mkLinearMap T N) f

@[simp] theorem locMap_mk (x t) : locMap T f (.mk x t) = .mk (f x) t := IsLocalizedModule.map_LocalizedModules ..

theorem locMap_comp : locMap T (g ∘ₗ f) = locMap T g ∘ₗ locMap T f := by
  ext x; induction x using LocalizedModule.induction_on; simp

theorem locMap_exact (h : Exact f g) : Exact (locMap T f) (locMap T g) := LocalizedModule.map_exact T f g h

theorem mk_eq_zero {x : M} {s : T} : LocalizedModule.mk x s = 0 ↔ ∃ t ∈ T, t • x = 0 := by
  rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq]; simp

theorem bijAt_iff : BijAt T f ↔ Bijective (locMap T f) := by
  refine ⟨fun h => ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩,
    fun h => ⟨fun x hx => ?_, fun y => ?_⟩⟩
  · induction x using LocalizedModule.induction_on with | h x s => ?_
    rw [locMap_mk, mk_eq_zero] at hx
    obtain ⟨t, ht, e⟩ := hx
    obtain ⟨t', ht', e'⟩ := h.inj (t • x) (by simpa using e)
    exact mk_eq_zero.2 ⟨_, mul_mem ht' ht, by rwa [mul_smul]⟩
  · induction y using LocalizedModule.induction_on with | h y s => ?_
    obtain ⟨t, ht, x, e⟩ := h.surj y
    exact ⟨.mk x (⟨t, ht⟩ * s), by rw [locMap_mk, e]; exact LocalizedModule.mk_cancel_common_left ⟨t, ht⟩ s y⟩
  · exact (mk_eq_zero (s := 1)).1 (h.1 (by simp [hx]))
  · obtain ⟨x, hx⟩ := h.2 (.mk y 1)
    induction x using LocalizedModule.induction_on with | h x s => ?_
    rw [locMap_mk, LocalizedModule.mk_eq] at hx
    obtain ⟨t, e⟩ := hx
    exact ⟨_, (t * s).2, t.1 • x, by simpa [mul_smul, Submonoid.smul_def] using e⟩

theorem BijAt.comp_iff_left (hg : BijAt T g) : BijAt T (g ∘ₗ f) ↔ BijAt T f := by
  simp only [bijAt_iff, locMap_comp] at *; exact hg.of_comp_iff' _

theorem BijAt.comp_iff_right (hf : BijAt T f) : BijAt T (g ∘ₗ f) ↔ BijAt T g := by
  simp only [bijAt_iff, locMap_comp] at *; exact Bijective.of_comp_iff (locMap T g) hf

theorem BijAt.prodMap {f' : M' →ₗ[R] N'} (h : BijAt T f) (h' : BijAt T f') : BijAt T (f.prodMap f') := by
  refine ⟨fun x hx => ?_, fun y => ?_⟩
  · obtain ⟨t, ht, e⟩ := h.inj x.1 (congrArg Prod.fst hx)
    obtain ⟨t', ht', e'⟩ := h'.inj x.2 (congrArg Prod.snd hx)
    exact ⟨_, mul_mem ht ht', Prod.ext (by rw [mul_comm]; simp [mul_smul, e]) (by simp [mul_smul, e'])⟩
  · obtain ⟨t, ht, x, e⟩ := h.surj y.1
    obtain ⟨t', ht', x', e'⟩ := h'.surj y.2
    exact ⟨_, mul_mem ht ht', (t' • x, t • x'),
      Prod.ext (by rw [mul_comm]; simp [mul_smul, e]) (by simp [mul_smul, e'])⟩

end Modules

variable {A B C A' B' C' : Cx R} {T T' : Submonoid R} {n : ℕ}

def IsQuasiIsoAfterInverting (T : Submonoid R) (φ : Hom A B) : Prop := ∀ n, BijAt T (φ.H n)

theorem IsQuasiIsoAfterInverting.of_bijective {φ : Hom A B} (h : ∀ n, Bijective (φ.H n)) : IsQuasiIsoAfterInverting T φ := fun n => .of_bijective (h n)
theorem IsQuasiIsoAfterInverting.mono {φ : Hom A B} (h : IsQuasiIsoAfterInverting T φ) (hT : T ≤ T') : IsQuasiIsoAfterInverting T' φ := fun n => (h n).mono hT

theorem H_comp (ψ : Hom B C) (φ : Hom A B) (n) : (ψ.comp φ).H n = ψ.H n ∘ₗ φ.H n := LinearMap.ext (Hom.H_comp ψ φ)

theorem IsQuasiIsoAfterInverting.comp_iff_left {φ : Hom A B} {ψ : Hom B C} (h : IsQuasiIsoAfterInverting T ψ) : IsQuasiIsoAfterInverting T (ψ.comp φ) ↔ IsQuasiIsoAfterInverting T φ :=
  forall_congr' fun n => by rw [H_comp, (h n).comp_iff_left]

theorem IsQuasiIsoAfterInverting.comp_iff_right {φ : Hom A B} {ψ : Hom B C} (h : IsQuasiIsoAfterInverting T φ) : IsQuasiIsoAfterInverting T (ψ.comp φ) ↔ IsQuasiIsoAfterInverting T ψ :=
  forall_congr' fun n => by rw [H_comp, (h n).comp_iff_right]

theorem IsQuasiIsoAfterInverting.comp {φ : Hom A B} {ψ : Hom B C} (h : IsQuasiIsoAfterInverting T ψ) (h' : IsQuasiIsoAfterInverting T φ) : IsQuasiIsoAfterInverting T (ψ.comp φ) :=
  h.comp_iff_left.2 h'

theorem IsQuasiIsoAfterInverting.congr {φ ψ : Hom A B} (h : IsQuasiIsoAfterInverting T φ) (e : ∀ n x, φ.f n x = ψ.f n x) : IsQuasiIsoAfterInverting T ψ := Hom.ext e ▸ h

theorem IsQuasiIsoAfterInverting.of_terms {φ : Hom A B} (h : ∀ n, BijAt T (φ.f n)) : IsQuasiIsoAfterInverting T φ := by
  refine fun n => ⟨fun c hc => ?_, fun c => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := cls_surj _ c
    simp only [Hom.H_cls, cls_smul, cls_eq_zero] at hc ⊢
    cases n with
    | zero => exact (h 0).inj x hc
    | succ n =>
      obtain ⟨y, hy⟩ := hc
      obtain ⟨t, ht, z, e⟩ := (h n).surj y
      obtain ⟨t', ht', e'⟩ := (h _).inj (A.d n z - t • x) (by simp [← φ.comm, e, hy])
      exact ⟨_, mul_mem ht' ht, t' • z, by simpa [smul_sub, sub_eq_zero, mul_smul] using e'⟩
  · obtain ⟨y, hy, rfl⟩ := cls_surj _ c
    obtain ⟨t, ht, z, e⟩ := (h n).surj y
    obtain ⟨t', ht', e'⟩ := (h _).inj (A.d n z) (by simp [← φ.comm, e, hy])
    exact ⟨_, mul_mem ht' ht, A.cls (t' • z) (by simpa using e'), by simp [cls_smul, e, mul_smul]⟩

abbrev Prev (C : Cx R) (n : ℕ) : Type := ∀ k : {k // k + 1 = n}, C.X k.1

theorem Prev.eq_zero (x : Prev C 0) : x = 0 := funext fun k => absurd k.2 (by simp)

def up (C : Cx R) (n : ℕ) : C.X n →ₗ[R] Prev C (n + 1) :=
  LinearMap.single R (fun k : {k // k + 1 = n + 1} => C.X k.1) ⟨n, rfl⟩

@[simp] theorem up_apply (x : C.X n) : up C n x ⟨n, rfl⟩ = x :=
  Pi.single_eq_same (M := fun k : {k // k + 1 = n + 1} => C.X k.1) ⟨n, rfl⟩ x

theorem Prev.ext {x y : Prev C (n + 1)} (h : x ⟨n, rfl⟩ = y ⟨n, rfl⟩) : x = y := by
  funext ⟨k, hk⟩; obtain rfl : k = n := by omega
  exact h

theorem up_surj (x : Prev C (n + 1)) : ∃ y, up C n y = x := ⟨x ⟨n, rfl⟩, Prev.ext (by simp)⟩
@[simp] theorem up_inj {x y : C.X n} : up C n x = up C n y ↔ x = y :=
  ⟨fun h => by simpa using congrFun h ⟨n, rfl⟩, congrArg _⟩
@[simp] theorem up_eq_zero {x : C.X n} : up C n x = 0 ↔ x = 0 := by rw [← up_inj (y := 0), map_zero]

def dPrev (C : Cx R) : ∀ n, Prev C n →ₗ[R] C.X n
  | 0 => 0
  | n + 1 => C.d n ∘ₗ LinearMap.proj (φ := fun k : {k // k + 1 = n + 1} => C.X k.1) ⟨n, rfl⟩

@[simp] theorem dPrev_up (x : C.X n) : dPrev C (n + 1) (up C n x) = C.d n x := congrArg (C.d n) (up_apply x)

theorem mem_B {x : C.X n} : x ∈ C.B n ↔ ∃ y, dPrev C n y = x := by
  cases n with
  | zero => simp [dPrev, eq_comm]
  | succ n => exact ⟨fun ⟨y, h⟩ => ⟨up C n y, by simpa⟩, fun ⟨y, h⟩ => ⟨_, h⟩⟩

@[simp] theorem d_dPrev (x : Prev C n) : C.d n (dPrev C n x) = 0 := C.d_of_mem_B (mem_B.2 ⟨x, rfl⟩)

def prevMap (φ : Hom A B) (n : ℕ) : Prev A n →ₗ[R] Prev B n := LinearMap.pi fun k => φ.f k.1 ∘ₗ LinearMap.proj k

theorem prevMap_apply (φ : Hom A B) (x : Prev A n) (k) : prevMap φ n x k = φ.f k.1 (x k) := rfl

@[simp] theorem prevMap_up (φ : Hom A B) (x) : prevMap φ (n + 1) (up A n x) = up B n (φ.f n x) :=
  Prev.ext (by simp [prevMap_apply])

@[simp] theorem dPrev_prevMap (φ : Hom A B) (x) : dPrev B n (prevMap φ n x) = φ.f n (dPrev A n x) := by
  cases n with
  | zero => simp [dPrev]
  | succ n => exact φ.comm n _

variable (φ : Hom A C) (ψ : Hom B C)

def homotopyPullbackDifferential (n : ℕ) : A.X n × B.X n × Prev C n →ₗ[R] A.X (n + 1) × B.X (n + 1) × Prev C (n + 1) where
  toFun x := (A.d n x.1, B.d n x.2.1, up C n (φ.f n x.1 - ψ.f n x.2.1 - dPrev C n x.2.2))
  map_add' x y := by simp; abel
  map_smul' r x := by simp [smul_sub]

theorem homotopyPullbackDifferential_apply (x) : homotopyPullbackDifferential φ ψ n x =
    (A.d n x.1, B.d n x.2.1, up C n (φ.f n x.1 - ψ.f n x.2.1 - dPrev C n x.2.2)) := rfl

theorem homotopyPullbackDifferential_eq_zero_iff {x} : homotopyPullbackDifferential φ ψ n x = 0 ↔
    A.d n x.1 = 0 ∧ B.d n x.2.1 = 0 ∧ φ.f n x.1 - ψ.f n x.2.1 = dPrev C n x.2.2 := by
  simp only [homotopyPullbackDifferential_apply, Prod.mk_eq_zero, up_eq_zero, sub_eq_zero]

abbrev pull : Cx R where
  X n := A.X n × B.X n × Prev C n
  d := homotopyPullbackDifferential φ ψ
  dd n x := (homotopyPullbackDifferential_eq_zero_iff φ ψ).2 (by simp [homotopyPullbackDifferential_apply, Cx.dd, Hom.comm])

def fst : Hom (pull φ ψ) A := ⟨fun _ => LinearMap.fst .., fun _ _ => rfl⟩
def snd : Hom (pull φ ψ) B := ⟨fun _ => LinearMap.fst .. ∘ₗ LinearMap.snd .., fun _ _ => rfl⟩
@[simp] theorem fst_f (x) : (fst φ ψ).f n x = x.1 := rfl
@[simp] theorem snd_f (x) : (snd φ ψ).f n x = x.2.1 := rfl

def δ (n : ℕ) : C.H n →ₗ[R] (pull φ ψ).H (n + 1) :=
  C.desc ((pull φ ψ).mkH (n + 1) ∘ₗ (LinearMap.inr .. ∘ₗ LinearMap.inr .. ∘ₗ up C n).restrict
    fun x (h : C.d n x = 0) => (homotopyPullbackDifferential_eq_zero_iff φ ψ).2 (by simp [h])) fun x h => (pull φ ψ).cls_eq_zero.2 (by
      obtain ⟨y, hy⟩ := mem_B.1 h
      exact ⟨(0, 0, -y), by simp [homotopyPullbackDifferential_apply, hy]⟩)

theorem δ_cls (x : C.X n) (hx) : δ φ ψ n (C.cls x hx) =
    (pull φ ψ).cls (0, 0, up C n x) ((homotopyPullbackDifferential_eq_zero_iff φ ψ).2 (by simp [hx])) := rfl

def both (n : ℕ) : (pull φ ψ).H n →ₗ[R] A.H n × B.H n := ((fst φ ψ).H n).prod ((snd φ ψ).H n)
def diff (n : ℕ) : A.H n × B.H n →ₗ[R] C.H n := φ.H n ∘ₗ LinearMap.fst .. - ψ.H n ∘ₗ LinearMap.snd ..
@[simp] theorem both_apply (x) : both φ ψ n x = ((fst φ ψ).H n x, (snd φ ψ).H n x) := rfl
@[simp] theorem diff_apply (x) : diff φ ψ n x = φ.H n x.1 - ψ.H n x.2 := rfl

theorem both_inj : Injective (both φ ψ 0) := by
  refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
  obtain ⟨x, hx, rfl⟩ := cls_surj _ c
  simp only [both_apply, Hom.H_cls, Prod.mk_eq_zero, cls_eq_zero, mem_B_zero] at hc
  exact (cls_eq_zero _).2 (Prod.ext hc.1 (Prod.ext hc.2 (Prev.eq_zero _)))

theorem exact_both_diff (n) : Exact (both φ ψ n) (diff φ ψ n) := by
  refine fun c => ⟨fun hc => ?_, ?_⟩
  · obtain ⟨a, b⟩ := c
    obtain ⟨a, ha, rfl⟩ := cls_surj _ a; obtain ⟨b, hb, rfl⟩ := cls_surj _ b
    obtain ⟨y, hy⟩ := mem_B.1 (C.cls_eq_cls.1 (sub_eq_zero.1 hc))
    exact ⟨(pull φ ψ).cls (a, b, y) ((homotopyPullbackDifferential_eq_zero_iff φ ψ).2 ⟨ha, hb, hy.symm⟩), rfl⟩
  · rintro ⟨c, rfl⟩
    obtain ⟨x, hx, rfl⟩ := cls_surj _ c
    exact sub_eq_zero.2 (C.cls_eq_cls.2 (mem_B.2 ⟨_, ((homotopyPullbackDifferential_eq_zero_iff φ ψ).1 hx).2.2.symm⟩))

theorem exact_diff_δ (n) : Exact (diff φ ψ n) (δ φ ψ n) := by
  refine fun c => ⟨fun hc => ?_, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := cls_surj _ c
    rw [δ_cls, cls_eq_zero] at hc
    obtain ⟨⟨a, b, y⟩, e⟩ := hc
    simp only [homotopyPullbackDifferential_apply, Prod.mk.injEq, up_inj] at e
    refine ⟨(A.cls a e.1, B.cls b e.2.1), ?_⟩
    simp only [diff_apply, Hom.H_cls, cls_sub, cls_eq_cls]
    exact mem_B.2 ⟨y, by simp [← e.2.2]⟩
  · rintro ⟨⟨a, b⟩, rfl⟩
    obtain ⟨a, ha, rfl⟩ := cls_surj _ a; obtain ⟨b, hb, rfl⟩ := cls_surj _ b
    simp only [diff_apply, Hom.H_cls, cls_sub, δ_cls]
    exact (cls_eq_zero _).2 ⟨(a, b, 0), by simp [homotopyPullbackDifferential_apply, ha, hb]⟩

theorem exact_δ_both (n) : Exact (δ φ ψ n) (both φ ψ (n + 1)) := by
  refine fun c => ⟨fun hc => ?_, ?_⟩
  · obtain ⟨⟨a, b, y⟩, hx, rfl⟩ := cls_surj _ c
    simp only [both_apply, Hom.H_cls, Prod.mk_eq_zero, cls_eq_zero, mem_B_succ] at hc
    obtain ⟨⟨a, rfl⟩, b, rfl⟩ : (∃ y, A.d n y = a) ∧ ∃ y, B.d n y = b := hc
    obtain ⟨y, rfl⟩ := up_surj y
    have := ((homotopyPullbackDifferential_eq_zero_iff φ ψ).1 hx).2.2
    simp only [dPrev_up] at this
    refine ⟨C.cls (y - (φ.f n a - ψ.f n b)) (by simp [Hom.comm, this]), ?_⟩
    rw [δ_cls, eq_comm, cls_eq_cls]
    exact ⟨(a, b, 0), by simp [homotopyPullbackDifferential_apply]⟩
  · rintro ⟨c, rfl⟩
    obtain ⟨x, hx, rfl⟩ := cls_surj _ c
    rfl

variable {φ ψ}

theorem both_injAt (h : ∀ n c, ∃ t ∈ T, ∃ x, diff φ ψ n x = t • c) (n x) {t} (ht : t ∈ T)
    (hx : both φ ψ n (t • x) = 0) : ∃ t ∈ T, t • x = 0 := by
  cases n with
  | zero => exact ⟨t, ht, both_inj φ ψ (by rw [hx, map_zero])⟩
  | succ n =>
    obtain ⟨c, hc⟩ := (exact_δ_both φ ψ n _).1 hx
    obtain ⟨t', ht', e⟩ := h n c
    exact ⟨_, mul_mem ht' ht, by rw [mul_smul, ← hc, ← map_smul]; exact (exact_diff_δ φ ψ n _).2 e⟩

theorem IsQuasiIsoAfterInverting.snd (h : IsQuasiIsoAfterInverting T φ) : IsQuasiIsoAfterInverting T (snd φ ψ) := by
  refine fun n => ⟨fun x hx => ?_, fun b => ?_⟩
  · obtain ⟨t, ht, e⟩ := (h n).inj ((fst φ ψ).H n x)
      (by simpa [hx] using (exact_both_diff φ ψ n).apply_apply_eq_zero x)
    refine both_injAt (fun n c => ?_) n x ht (by simp [e, hx])
    obtain ⟨t, ht, a, e⟩ := (h n).surj c
    exact ⟨t, ht, (a, 0), by simp [e]⟩
  · obtain ⟨t, ht, a, e⟩ := (h n).surj (ψ.H n b)
    obtain ⟨x, hx⟩ := (exact_both_diff φ ψ n (a, t • b)).1 (by simp [e])
    exact ⟨t, ht, x, congrArg Prod.snd hx⟩

theorem IsQuasiIsoAfterInverting.fst (h : IsQuasiIsoAfterInverting T ψ) : IsQuasiIsoAfterInverting T (fst φ ψ) := by
  refine fun n => ⟨fun x hx => ?_, fun b => ?_⟩
  · obtain ⟨t, ht, e⟩ := (h n).inj ((Cech.snd φ ψ).H n x)
      (by simpa [hx] using (exact_both_diff φ ψ n).apply_apply_eq_zero x)
    refine both_injAt (fun n c => ?_) n x ht (by simp [e, hx])
    obtain ⟨t, ht, a, e⟩ := (h n).surj c
    exact ⟨t, ht, (0, -a), by simp [e]⟩
  · obtain ⟨t, ht, a, e⟩ := (h n).surj (φ.H n b)
    obtain ⟨x, hx⟩ := (exact_both_diff φ ψ n (t • b, a)).1 (by simp [e])
    exact ⟨t, ht, x, congrArg Prod.fst hx⟩

variable {φ' : Hom A' C'} {ψ' : Hom B' C'} (α : Hom A A') (β : Hom B B') (γ : Hom C C')
  (h₁ : ∀ n x, φ'.f n (α.f n x) = γ.f n (φ.f n x)) (h₂ : ∀ n x, ψ'.f n (β.f n x) = γ.f n (ψ.f n x))

def pullMap : Hom (pull φ ψ) (pull φ' ψ') where
  f n := (α.f n).prodMap ((β.f n).prodMap (prevMap γ n))
  comm n x := by simp [homotopyPullbackDifferential_apply, Hom.comm, h₁, h₂]

theorem pullMap_f (x) : (pullMap α β γ h₁ h₂).f n x = (α.f n x.1, β.f n x.2.1, prevMap γ n x.2.2) := rfl

def pullLift (α : Hom A' A) (β : Hom A' B) (h : ∀ n x, φ.f n (α.f n x) = ψ.f n (β.f n x)) : Hom A' (pull φ ψ) where
  f n := (α.f n).prod ((β.f n).prod 0)
  comm n x := by simp [homotopyPullbackDifferential_apply, Hom.comm, h]

variable {α β γ} in
theorem IsQuasiIsoAfterInverting.pullMap (hα : IsQuasiIsoAfterInverting T α) (hβ : IsQuasiIsoAfterInverting T β) (hγ : IsQuasiIsoAfterInverting T γ) : IsQuasiIsoAfterInverting T (pullMap α β γ h₁ h₂) := by
  let F n := locMap T ((α.H n).prodMap (β.H n))
  let G n := locMap T (γ.H n)
  let E n := locMap T ((Cech.pullMap α β γ h₁ h₂).H n)
  have hF n : Bijective (F n) := bijAt_iff.1 ((hα n).prodMap (hβ n))
  have hG n : Bijective (G n) := bijAt_iff.1 (hγ n)
  have c₁ n : locMap T (diff φ' ψ' n) ∘ₗ F n = G n ∘ₗ locMap T (diff φ ψ n) := by
    simp only [F, G, ← locMap_comp]
    exact congrArg _ (LinearMap.ext fun x => by simp [H_sq (h₁ n), H_sq (h₂ n)])
  have c₂ n : locMap T (δ φ' ψ' n) ∘ₗ G n = E (n + 1) ∘ₗ locMap T (δ φ ψ n) := by
    simp only [E, G, ← locMap_comp]
    refine congrArg _ (LinearMap.ext fun x => ?_)
    obtain ⟨x, hx, rfl⟩ := cls_surj _ x
    simp only [LinearMap.comp_apply, Hom.H_cls, δ_cls]
    exact cls_congr _ (by rw [pullMap_f]; simp)
  have c₃ n : locMap T (both φ' ψ' n) ∘ₗ E n = F n ∘ₗ locMap T (both φ ψ n) := by
    simp only [E, F, ← locMap_comp]
    refine congrArg _ (LinearMap.ext fun x => ?_)
    obtain ⟨x, hx, rfl⟩ := cls_surj _ x
    rfl
  intro n
  rw [bijAt_iff]
  cases n with
  | zero =>
    exact LinearMap.bijective_of_bijective_of_injective_of_left_exact _ _ _ _ _ _ _ (c₃ 0) (c₁ 0)
      (locMap_exact (exact_both_diff _ _ _)) (locMap_exact (exact_both_diff _ _ _)) (hF 0) (hG 0).1
      (IsLocalizedModule.map_injective _ _ _ _ (both_inj _ _)) (IsLocalizedModule.map_injective _ _ _ _ (both_inj _ _))
  | succ n =>
    exact LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective _ _ _ _ _ _ _ _ _ _ _ _ _
      (c₁ n) (c₂ n) (c₃ _) (c₁ _) (locMap_exact (exact_diff_δ _ _ _)) (locMap_exact (exact_δ_both _ _ _))
      (locMap_exact (exact_both_diff _ _ _)) (locMap_exact (exact_diff_δ _ _ _)) (locMap_exact (exact_δ_both _ _ _))
      (locMap_exact (exact_both_diff _ _ _)) (hF n).2 (hG n) (hF _) (hG _).1

end ArtinSoluble.Cech
