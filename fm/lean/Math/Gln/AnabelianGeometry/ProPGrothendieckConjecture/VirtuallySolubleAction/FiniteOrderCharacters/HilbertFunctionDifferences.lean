import Mathlib

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open Filter
def hfD : ℕ → (ℕ → ℤ) → ℤ → Prop
  | 0, f, c => ∀ᶠ n in atTop, f n = c
  | r + 1, f, c => hfD r (fun n => f (n + 1) - f n) c

theorem hfD_sh {P : ℕ → Prop} (h : ∀ᶠ n in atTop, P n) : ∀ᶠ n in atTop, P (n + 1) :=
  (tendsto_add_atTop_nat 1).eventually h

theorem hfD_lin (r : ℕ) (u v : ℤ) : ∀ {f g k : ℕ → ℤ} {a b : ℤ}, hfD r f a → hfD r g b →
    (∀ᶠ n in atTop, k n = u * f n + v * g n) → hfD r k (u * a + v * b) := by
  induction r with
  | zero =>
    intro f g k a b h1 h2 h3
    exact (h3.and (Eventually.and h1 h2)).mono fun n ⟨x, y, z⟩ => by rw [x, y, z]
  | succ r ih =>
    intro f g k a b h1 h2 h3
    exact ih h1 h2 ((h3.and (hfD_sh h3)).mono fun n ⟨x, y⟩ => by rw [x, y]; ring)

theorem hfD_congr {r : ℕ} {f k : ℕ → ℤ} {a : ℤ} (h : hfD r f a) (e : ∀ᶠ n in atTop, k n = f n) :
    hfD r k a := by
  simpa using hfD_lin r 1 0 h h (by simpa using e)

theorem hfD_succ (r : ℕ) : ∀ {f : ℕ → ℤ} {a : ℤ}, hfD r f a → hfD r (fun n => f (n + 1)) a := by
  induction r with
  | zero => intro f a h; exact hfD_sh h
  | succ r ih => intro f a h; exact ih h

theorem hfD_uniq (r : ℕ) : ∀ {f : ℕ → ℤ} {a b : ℤ}, hfD r f a → hfD r f b → a = b := by
  induction r with
  | zero =>
    intro f a b h1 h2
    obtain ⟨n, x, y⟩ := (Eventually.and h1 h2).exists
    rw [← x, y]
  | succ r ih => intro f a b h1 h2; exact ih h1 h2

theorem hfD_zero (r : ℕ) : hfD r (fun _ => 0) 0 := by
  induction r with
  | zero => exact Eventually.of_forall fun _ => rfl
  | succ r ih => simpa [hfD] using ih

theorem hfD_ex (r : ℕ) : ∀ {f : ℕ → ℤ}, hfD (r + 1) f 0 → ∃ c, hfD r f c := by
  induction r with
  | zero =>
    intro f h
    obtain ⟨N, hN⟩ := eventually_atTop.1 h
    refine ⟨f N, eventually_atTop.2 ⟨N, fun n hn => ?_⟩⟩
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => have := hN n hn; simp only at this; omega
  | succ r ih => intro f h; exact ih h

theorem hfD_neg (r : ℕ) : ∀ {f : ℕ → ℤ} {a : ℤ}, hfD r f a → a < 0 → ∀ᶠ n in atTop, f n < 0 := by
  induction r with
  | zero => intro f a h ha; exact Eventually.mono h fun n x => x ▸ ha
  | succ r ih =>
    intro f a h ha
    obtain ⟨N, hN⟩ := eventually_atTop.1 (ih h ha)
    have key : ∀ n, N ≤ n → f n ≤ f N + N - n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => omega
      | succ n hn ih => have := hN n hn; push_cast; omega
    refine eventually_atTop.2 ⟨N + (f N).toNat + 1, fun n hn => ?_⟩
    have := key n (by omega)
    omega

theorem hfD_dvd (r : ℕ) (d : ℤ) : ∀ {f : ℕ → ℤ} {a : ℤ}, hfD r f a → (∀ n, d ∣ f n) → d ∣ a := by
  induction r with
  | zero => intro f a h hd; obtain ⟨n, x⟩ := Eventually.exists h; exact x ▸ hd n
  | succ r ih => intro f a h hd; exact ih h fun n => dvd_sub (hd _) (hd _)

theorem hf_ex (S : Type) [CommRing S] [IsDomain S] {N M P : Type} [AddCommGroup N] [Module S N]
    [AddCommGroup M] [Module S M] [AddCommGroup P] [Module S P] [Module.Finite S M]
    (f : N →ₗ[S] M) (g : M →ₗ[S] P) (hf : Function.Injective f) (hg : Function.Surjective g)
    (h : Function.Exact f g) : Module.finrank S M = Module.finrank S P + Module.finrank S N := by
  rw [← (LinearMap.ker g).finrank_quotient_add_finrank, (g.quotKerEquivOfSurjective hg).finrank_eq,
    h.linearMap_ker_eq, LinearMap.finrank_range_of_inj hf]

section
variable {R : Type} [CommRing R] (B : Subring R)
def hfR (N : Type) [AddCommGroup N] [Module R N] : ℤ := (Module.finrank B N : ℕ)
def hfF (N : Type) [AddCommGroup N] [Module R N] : Prop := Module.Finite B N
variable {B} {N M P : Type} [AddCommGroup N] [Module R N]
    [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]

theorem hfR_ex [IsDomain R] (hM : hfF B M) (f : N →ₗ[R] M) (g : M →ₗ[R] P)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (h : Function.Exact f g) : hfR B M = hfR B P + hfR B N := by
  have : Module.Finite B M := hM
  unfold hfR
  rw [hf_ex B (f.restrictScalars B) (g.restrictScalars B) hf hg h]
  push_cast; rfl

theorem hfF_ex (hN : hfF B N) (hP : hfF B P) (f : N →ₗ[R] M) (g : M →ₗ[R] P)
    (hg : Function.Surjective g) (h : Function.Exact f g) : hfF B M := by
  have : Module.Finite B N := hN
  have : Module.Finite B P := hP
  exact Module.Finite.of_exact (f := f.restrictScalars B) (g := g.restrictScalars B) h hg

theorem hfF_of_surjective (hM : hfF B M) (g : M →ₗ[R] P) (hg : Function.Surjective g) : hfF B P := by
  have : Module.Finite B M := hM
  exact Module.Finite.of_surjective (g.restrictScalars B) hg

theorem hfR_sub [IsDomain R] [Subsingleton N] : hfR B N = 0 := by
  simp [hfR, Module.finrank_zero_of_subsingleton]

theorem hfF_sub [Subsingleton N] : hfF B N := by
  unfold hfF; infer_instance

theorem hfF_le {C D : Submodule R M} (h : C ≤ D) (hC : hfF B (M ⧸ C)) : hfF B (M ⧸ D) :=
  hfF_of_surjective hC (Submodule.factor h) (Submodule.factor_surjective h)

theorem hf_seq (f : N →ₗ[R] M) (C : Submodule R M) :
    Function.Injective ((C.comap f).mapQ C f le_rfl) ∧
    Function.Exact ((C.comap f).mapQ C f le_rfl)
      (Submodule.factor (le_sup_left : C ≤ C ⊔ LinearMap.range f)) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro y hy
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
    simpa using hy
  · intro y
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ y
    rw [Submodule.factor_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_sup]
    constructor
    · rintro ⟨c, hc, _, ⟨z, rfl⟩, rfl⟩
      refine ⟨Submodule.Quotient.mk z, ?_⟩
      simp [(Submodule.Quotient.mk_eq_zero C).2 hc]
    · rintro ⟨z, hz⟩
      obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective _ z
      have : y - f z ∈ C := by
        rw [← Submodule.Quotient.eq]; exact hz.symm
      exact ⟨_, this, _, ⟨z, rfl⟩, by simp⟩

theorem hfK0 [IsDomain R] (f : N →ₗ[R] M) (C : Submodule R M) (hC : hfF B (M ⧸ C)) :
    hfR B (M ⧸ C) = hfR B (M ⧸ (C ⊔ LinearMap.range f)) + hfR B (N ⧸ C.comap f) :=
  hfR_ex hC _ _ (hf_seq f C).1 (Submodule.factor_surjective _) (hf_seq f C).2

theorem hfK [IsDomain R] (f : N →ₗ[R] M) (C : Submodule R M) (A : Submodule R N)
    (hC : hfF B (M ⧸ C)) (hA : hfF B (N ⧸ (A ⊓ C.comap f))) :
    hfR B (M ⧸ C) + hfR B (N ⧸ A) = hfR B (M ⧸ (C ⊔ A.map f)) + hfR B (N ⧸ (A ⊓ C.comap f)) := by
  have h1 := hfK0 (f ∘ₗ A.subtype) C hC
  have h2 := hfK0 A.subtype _ hA
  rw [LinearMap.range_comp, Submodule.range_subtype] at h1
  rw [Submodule.range_subtype, sup_eq_right.2 inf_le_left, Submodule.comap_inf,
    Submodule.comap_subtype_self, top_inf_eq, ← Submodule.comap_comp] at h2
  omega

theorem hf_top {p : Ideal R} (hB : Function.Bijective fun b : B => Ideal.Quotient.mk p b)
    [Module.Finite R N] : hfF B (N ⧸ (p • ⊤ : Submodule R N)) ∧
    hfR B (N ⧸ (p • ⊤ : Submodule R N)) = Module.finrank (R ⧸ p) (N ⧸ (p • ⊤ : Submodule R N)) := by
  have hc : ∀ (b : B) (m : N ⧸ (p • ⊤ : Submodule R N)), (b : R) • m = Ideal.Quotient.mk p b • m := by
    intro b m
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ m
    rfl
  constructor
  · obtain ⟨s, hs⟩ := (inferInstance : Module.Finite (R ⧸ p) (N ⧸ (p • ⊤ : Submodule R N))).1
    refine ⟨s, eq_top_iff.2 fun m _ => ?_⟩
    have hm : m ∈ Submodule.span (R ⧸ p) (s : Set _) := hs ▸ trivial
    induction hm using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span hx
    | zero => exact zero_mem _
    | add x y _ _ h1 h2 => exact add_mem (h1 trivial) (h2 trivial)
    | smul a x _ h =>
      obtain ⟨b, rfl⟩ := hB.2 a
      simp only [← hc]
      exact Submodule.smul_mem _ b (h trivial)
  · unfold hfR Module.finrank
    congr 2
    exact rank_eq_of_equiv_equiv _ (AddEquiv.refl _) hB hc
end
end ProPGrothendieck.VirtuallySolubleAction
