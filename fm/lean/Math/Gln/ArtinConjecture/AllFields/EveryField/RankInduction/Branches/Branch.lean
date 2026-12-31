import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Ribbons
namespace ArtinAllFields.EF
open LocalRingUniversalProperty TensorProduct
variable {R U B L A : Type} [CommRing R] [CommRing U] [CommRing B] [CommRing L] [CommRing A]

namespace BranchToFlatRibbon
theorem extend (κ : R →+* B) (g : R →+* A) (k : ∀ r, κ r = 0 → g r = 0) (s : ∀ x, ∃ u r, IsUnit (g u) ∧ κ u * x = κ r) :
    ∃ F : B →+* A, ∀ r, F (κ r) = g r := by
  choose u r hu e using s
  choose F hF using fun x => (hu x).dvd (a := g (r x))
  have key {x y} (v s) (hv : IsUnit (g v)) (h : κ v * x = κ s) (h' : g v * y = g s) : F x = y := by
    have := k (v * r x - u x * s) (by simp only [map_sub, map_mul, ← e, ← h]; ring)
    simp only [map_sub, map_mul, hF, ← h'] at this
    exact (hv.mul (hu x)).mul_left_cancel (by linear_combination this)
  have c (r) : F (κ r) = g r := key 1 r (by simp) (by simp) (by simp)
  have uu (x y) : IsUnit (g (u x * u y)) := by simp [hu]
  refine ⟨.mk' ⟨⟨F, by simpa using c 1⟩, fun x y => key _ (r x * r y) (uu x y) ?_ ?_⟩
    fun x y => show F _ = F _ + F _ from key _ (r x * u y + u x * r y) (uu x y) ?_ ?_, c⟩ <;>
  · simp only [map_mul, map_add, ← e, hF]; ring

open Ideal.Quotient in
theorem unram_mem [Algebra R B] [Algebra R A] [Algebra.FormallyUnramified R B] (F : B →ₐ[R] A) (S : Subalgebra R A) {w : R} {m : ℕ}
    (nil : algebraMap R A w ^ m = 0) (h : ∀ x, ∃ a : S, algebraMap R A w ∣ F x - a)
    (fl : ∀ a : S, algebraMap R A w ∣ a → algebraMap R S w ∣ a) (x) : F x ∈ S := by
  choose σ hσ using h
  obtain ⟨D, hD⟩ : ∃ D, S ⊔ F.range = D := ⟨_, rfl⟩
  let W : Ideal A := .span {algebraMap R A w}
  let q := mkₐ R (Ideal.span {algebraMap R D w})
  let i : S →ₐ[R] D := Subalgebra.inclusion (le_sup_left.trans hD.le)
  let F' : B →ₐ[R] D := F.codRestrict D fun x => hD.le (Algebra.mem_sup_right ⟨x, rfl⟩)
  have e (x) : mk W (σ x) = mk W (F x) := (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (hσ x))).symm
  have key {x} (a : S) (h : mk W (F x) = mk W a) : q (i (σ x)) = q (i a) := Ideal.Quotient.eq.2 <| Ideal.mem_span_singleton.2 <| by
    rw [← map_sub, ← i.commutes]
    exact map_dvd i (fl _ (Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 ((e x).trans h))))
  let G : B →ₐ[R] D ⧸ Ideal.span {algebraMap R D w} :=
    { toFun x := q (i (σ x))
      map_one' := (key 1 (by simp)).trans (by simp)
      map_zero' := (key 0 (by simp)).trans (by simp)
      map_mul' x y := (key (σ x * σ y) (by simp [e])).trans (by simp)
      map_add' x y := (key (σ x + σ y) (by simp [e])).trans (by simp)
      commutes' r := (key (algebraMap R S r) (by simp)).trans (by simp) }
  have eq : q.comp F' = G := by
    refine Algebra.FormallyUnramified.ext ((W.comap D.val).map q) ⟨m, ?_⟩ fun x => Ideal.Quotient.eq.2 ?_
    · have : W.comap D.val ^ m = ⊥ := le_bot_iff.1 <| (Ideal.le_comap_pow _ m).trans fun x hx => by
        simpa [W, Ideal.span_singleton_pow, nil] using hx
      rw [← Ideal.map_pow, this, Ideal.map_bot]; rfl
    · exact Ideal.mem_map_of_mem q (x := F' x - i (σ x)) (Ideal.mem_comap.2 (Ideal.mem_span_singleton.2 (hσ x)))
  have le : D ≤ ((q.comp i).range.comap q).map D.val := hD.ge.trans <| sup_le (fun a ha => ⟨i ⟨a, ha⟩, ⟨_, rfl⟩, rfl⟩) <| by
    rintro _ ⟨x, rfl⟩
    exact ⟨F' x, ⟨σ x, (AlgHom.congr_fun eq x).symm⟩, rfl⟩
  have (n : ℕ) : ∃ a ∈ S, ∃ d ∈ D, F x = a + algebraMap R A w ^ n * d := by
    induction n with
    | zero => exact ⟨0, zero_mem _, F x, (F' x).2, by simp⟩
    | succ n ih =>
      obtain ⟨a, ha, _, hd, e⟩ := ih
      obtain ⟨d, ⟨a', h⟩, rfl⟩ := le hd
      obtain ⟨d', h⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 h.symm)
      have h : (d : A) - a' = algebraMap R A w * d' := congrArg Subtype.val h
      change F x = a + _ * (d : A) at e
      exact ⟨_, add_mem ha (mul_mem (pow_mem (S.algebraMap_mem w) n) a'.2), d', d'.2, by linear_combination e + algebraMap R A w ^ n * h⟩
  obtain ⟨a, ha, d, -, e⟩ := this m
  rwa [e, nil, zero_mul, add_zero]

theorem exists_gen {w : U} {G Y} (g : IsRibbon w G Y) {m : ℕ} (m0 : 0 < m) :
    ∃ (A : Type) (_ : CommRing A) (θ : U →+* A), IsGerm (G m) Y θ ∧ ∀ a, θ a = 0 ↔ a ∈ G m := by
  have q := g.prime
  have : Nontrivial (Localization.AtPrime Y ⧸ (G m).map (algebraMap U _)) := Ideal.Quotient.nontrivial_iff.2 <|
    ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal _).ne_top ((Ideal.map_mono ((g.anti m0).trans g.one.le)).trans (germ_bot q).max.le)
  have t := (germ_bot q).quot (K := G m) bot_le
  exact ⟨_, _, _, t, fun a => ⟨fun h => have ⟨u, hu, e⟩ := (mem_sat q).1 (t.ker.1 h); g.cancel _ _ u hu e, t.zero⟩⟩

theorem w_pow {w : U} {G Y} (g : IsRibbon w G Y) (m : ℕ) : w ^ m ∈ G m := by simpa [g.zero] using g.pow_mul m 0 1
theorem w_mem {w : U} {G Y} (g : IsRibbon w G Y) : w ∈ Y := by simpa [g.one] using w_pow g 1
end BranchToFlatRibbon
open BranchToFlatRibbon

variable [Algebra R B] {w r : R} {I : ℕ → Ideal R} {f : R →+* U} {Y 𝔭 : Ideal U} {ρ : U →+* L} {π : B →+* L} {G : ℕ → Ideal U} {m : ℕ}

variable (w I f Y 𝔭 ρ π) in
structure IsBranch : Prop where
  unram : Algebra.FormallyUnramified R B
  prime : Y.IsPrime
  germ : IsGerm Y 𝔭 ρ
  comm : ∀ r, π (algebraMap R B r) = ρ (f r)
  ker : ∀ x, π x = 0 ↔ algebraMap R B w ∣ x
  reg : IsSMulRegular B w
  mem : ∀ m r, r ∈ I m ↔ algebraMap R B w ^ m ∣ algebraMap R B r
  birat : ∀ x, ∃ u ∉ I 1, ∃ r : R, π (u • x) = π (algebraMap R B r)

def JetOn (w : R) (I : ℕ → Ideal R) (f : R → U) (Y : Ideal U) (m : ℕ) (r : R) (a b : U) : Prop :=
  ∀ a' b', Jet w I m r a' b' → a * f b' - f a' * b ∈ Y

namespace IsBranch
variable (β : IsBranch w I f Y 𝔭 ρ π)
include β

theorem eq_zero {a} : ρ a = 0 ↔ a ∈ Y := ⟨fun h => sat_le β.prime le_rfl β.germ.le (β.germ.ker.1 h), β.germ.zero⟩
theorem mem_one : r ∈ I 1 ↔ f r ∈ Y := by rw [β.mem, pow_one, ← β.ker, β.comm, β.eq_zero]

theorem dvd {k : ℕ} {x} (h : r ∈ I (m + k)) (e : algebraMap R B r = algebraMap R B w ^ m * x) : algebraMap R B w ^ k ∣ x :=
  ((β.mem _ _).1 h).imp fun y h => β.reg.pow m (by simp only [Algebra.smul_def, map_pow]; linear_combination h - e)

theorem jetOn {x a b} (e : algebraMap R B r = algebraMap R B w ^ m * x) (h : ρ b * π x = ρ a) : JetOn w I f Y m r a b := fun a' b' j => by
  have := β.dvd (x := algebraMap R B b' * x - algebraMap R B a') j (by simp only [map_sub, map_mul, map_pow, e]; ring)
  simp only [pow_one, ← β.ker, ← β.eq_zero, map_sub, map_mul, β.comm, ← h] at this ⊢
  linear_combination ρ b * this

theorem defAt_jet (hr : r ∈ I m) : DefAt (JetOn w I f Y m r) 𝔭 :=
  have ⟨x, e⟩ := (β.mem _ _).1 hr; have ⟨a, b, hb, h⟩ := β.germ.surj (π x); ⟨a, b, hb, β.jetOn e h⟩

variable (g : IsRibbon (f w) G Y) (fl : FlatAt (f w) G 𝔭) (m0 : 0 < m) (l : I m ≤ (G m).comap f)
include g fl m0 l

theorem exists_local : ∃ (A : Type) (_ : CommRing A) (ψ : U →+* A) (F : B →+* A), (∀ a, ψ a = 0 ↔ a ∈ G m) ∧ (∀ x, ∃ a, ∃ u ∉ 𝔭, ψ u * x = ψ a) ∧
    (∀ r, F (algebraMap R B r) = ψ (f r)) ∧ ∀ x a u, ρ u * π x = ρ a → ψ (f w) ∣ ψ u * F x - ψ a := by
  obtain ⟨A, _, θ, t, z⟩ := exists_gen g m0
  have q := β.germ.prime
  have un {u} (h : u ∉ I 1) : IsUnit (θ (f u)) := t.unit.2 (mt β.mem_one.2 h)
  have un' {u} (h : u ∉ 𝔭) : IsUnit (θ u) := t.unit.2 fun k => h (β.germ.le k)
  have bir (k : ℕ) (x : B) : ∃ u r, IsUnit (θ (f u)) ∧ algebraMap R B w ^ k ∣ algebraMap R B u * x - algebraMap R B r := by
    induction k with
    | zero => exact ⟨1, 0, by simp⟩
    | succ k ih =>
      obtain ⟨u, r, hu, y, e⟩ := ih
      obtain ⟨v, hv, s, h⟩ := β.birat y
      rw [← sub_eq_zero, ← map_sub, β.ker, Algebra.smul_def] at h
      refine ⟨v * u, v * r + w ^ k * s, by simp [hu, un hv], h.imp fun _ h => ?_⟩
      simp only [map_mul, map_add, map_pow]
      linear_combination algebraMap R B v * e + algebraMap R B w ^ k * h
  obtain ⟨F, hF⟩ : ∃ F : B →+* A, ∀ r, F (algebraMap R B r) = θ (f r) := by
    obtain ⟨F, h⟩ := extend ((Ideal.Quotient.mk (.span {algebraMap R B w ^ m})).comp (algebraMap R B)) (θ.comp f)
      (fun r h => (z _).2 (l ((β.mem _ _).2 (Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h)))))
      (Ideal.Quotient.mk_surjective.forall.2 fun x => have ⟨u, r, hu, h⟩ := bir m x; ⟨u, r, hu, Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 h)⟩)
    exact ⟨F.comp (Ideal.Quotient.mk _), h⟩
  let := (θ.comp f).toAlgebra
  obtain ⟨S, hS⟩ : ∃ S : Subalgebra R A, ∀ x, x ∈ S ↔ ∃ a, ∃ u ∉ 𝔭, θ u * x = θ a := ⟨
    { carrier := {x | ∃ a, ∃ u ∉ 𝔭, θ u * x = θ a}
      mul_mem' := fun ⟨a, u, hu, h⟩ ⟨b, v, hv, k⟩ => ⟨a * b, _, q.mul_notMem hu hv, by simp only [map_mul, ← h, ← k]; ring⟩
      add_mem' := fun ⟨a, u, hu, h⟩ ⟨b, v, hv, k⟩ => ⟨a * v + u * b, _, q.mul_notMem hu hv, by simp only [map_add, map_mul, ← h, ← k]; ring⟩
      algebraMap_mem' := fun r => ⟨f r, 1, q.one_notMem, by rw [map_one, one_mul]; rfl⟩ }, fun _ => .rfl⟩
  have div (a) {u} (hu : u ∉ 𝔭) : ∃ x : S, θ u * x = θ a := have ⟨x, e⟩ := (un' hu).dvd (a := θ a); ⟨⟨x, (hS x).2 ⟨a, u, hu, e.symm⟩⟩, e.symm⟩
  have flat {x a u} (hu : u ∉ 𝔭) (e : θ u * x = θ a) (h : a ∈ Y) : ∃ y : S, x = θ (f w) * y := by
    obtain ⟨v, hv, s, k⟩ := fl m a (g.one.ge h)
    refine (div s (q.mul_notMem hu hv)).imp fun y h => (un' (q.mul_notMem hu hv)).mul_left_cancel ?_
    simp only [← z, map_sub, map_mul] at k h ⊢
    linear_combination θ v * e + k - θ (f w) * h
  have sat (x : S) (h : θ (f w) ∣ x) : algebraMap R S w ∣ x := by
    obtain ⟨⟨a, u, hu, e⟩, y, h⟩ := And.intro ((hS x).1 x.2) h
    obtain ⟨b, v, hv, k⟩ := t.surj y
    have := t.le ((z (v * a - u * b * f w)).1 (by simp only [map_sub, map_mul, ← e, ← k, h]; ring))
    exact (flat hu e ((g.prime.mem_or_mem ((Submodule.sub_mem_iff_left _ (Y.mul_mem_left _ (w_mem g))).1 this)).resolve_left hv)).imp fun _ => Subtype.ext
  have cong (x a u) (e : ρ u * π x = ρ a) : θ (f w) ∣ θ u * F x - θ a := by
    obtain ⟨v, r, hv, h⟩ := bir 1 x
    have k := map_dvd F h
    simp only [pow_one, ← β.ker, map_sub, map_mul, β.comm, hF] at h k
    obtain ⟨y, hy⟩ := flat (x := θ u * θ (f r) - θ a * θ (f v)) (a := u * f r - a * f v) q.one_notMem (by simp)
      (β.eq_zero.1 (by simp only [map_sub, map_mul, ← e]; linear_combination -ρ u * h))
    exact hv.dvd_mul_left.1 (k.elim fun c k => ⟨θ u * c + y, by linear_combination θ u * k + hy⟩)
  have := β.unram
  have mem : ∀ x, F x ∈ S := unram_mem (w := w) (m := m) ⟨F, hF⟩ S ((map_pow θ _ _).symm.trans (t.zero (w_pow g m))) (fun x => by
    obtain ⟨a, u, hu, e⟩ := β.germ.surj (π x)
    exact (div a hu).imp fun y h => (un' hu).dvd_mul_left.1 (by rw [mul_sub, h]; exact cong x a u e)) sat
  exact ⟨S, inferInstance, θ.codRestrict S fun a => (hS _).2 ⟨a, 1, q.one_notMem, by simp⟩, F.codRestrict S mem, fun a => Subtype.ext_iff.trans (z a),
    fun x => have ⟨a, u, hu, e⟩ := (hS x).1 x.2; ⟨a, u, hu, Subtype.ext e⟩, fun r => Subtype.ext (hF r), fun x a u e => sat _ (cong x a u e)⟩

theorem exists_hom (ψ : U →+* A) (k : ∀ a ∈ G m, ψ a = 0) (un : ∀ u ∉ 𝔭, IsUnit (ψ u)) :
    ∃ F : B →+* A, (∀ r, F (algebraMap R B r) = ψ (f r)) ∧ ∀ x a u, ρ u * π x = ρ a → ψ (f w) ∣ ψ u * F x - ψ a := by
  obtain ⟨S, _, θ, F, z, s, c, d⟩ := β.exists_local g fl m0 l
  obtain ⟨δ, e⟩ := extend θ ψ (fun a h => k a ((z a).1 h)) fun x => have ⟨a, u, hu, e⟩ := s x; ⟨u, a, un u hu, e⟩
  exact ⟨δ.comp F, by simp [c, e], fun x a u h => by simpa [e] using map_dvd δ (d x a u h)⟩

theorem exists_err {x} (e : algebraMap R B r = algebraMap R B w * x) : ∃ a, ∃ b ∉ 𝔭, Err w I f G m r a b ∧ ∃ s, b * f r - f w * s - a * f w ^ m ∈ G (m + 1) ∧
    ∀ (A : Type) [CommRing A] (ψ : U →+* A), (∀ a ∈ G m, ψ a = 0) → (∀ u ∉ 𝔭, IsUnit (ψ u)) →
      ∃ F : B →+* A, ψ b * F x = ψ s ∧ (∀ r, F (algebraMap R B r) = ψ (f r)) ∧ ∀ x a u, ρ u * π x = ρ a → ψ (f w) ∣ ψ u * F x - ψ a := by
  obtain ⟨S, _, θ, F, z, su, c, d⟩ := β.exists_local g fl m0 l
  have q := β.germ.prime
  obtain ⟨a, b, s, hb, hs, j⟩ : ∃ a b s, b ∉ 𝔭 ∧ θ b * F x = θ s ∧ b * f r - f w * s - a * f w ^ m ∈ G (m + 1) := by
    obtain ⟨s, u, hu, h⟩ := su (F x)
    obtain ⟨v, hv, a, j⟩ := (sat_sup q).1 (g.le_sat fl q m (m + 1) ((z (u * f r - f w * s)).1 (by simp only [map_sub, map_mul, ← c, e, ← h]; ring)))
    exact ⟨a, _, v * s, q.mul_notMem hv hu, by simp [mul_assoc, h], of_eq j⟩
  refine ⟨a, b, hb, fun u t h => ?_, s, j, fun A _ ψ k un => ?_⟩
  · rw [add_comm] at h
    have := map_dvd F (β.dvd (x := algebraMap R B u * x - algebraMap R B t) h (by simp only [map_sub, map_mul, e]; ring))
    rw [map_pow, c, ← map_pow, (z _).2 (w_pow g m), zero_dvd_iff, map_sub, map_mul, c, c] at this
    have := (g.mul m _).2 ((z (f u * s - b * f t)).1 (by simp only [map_sub, map_mul, ← hs]; linear_combination θ b * this))
    simp only [Jet, map_sub, map_mul]
    exact of_eq (add_mem (Ideal.mul_mem_left _ (f u) j) this)
  · obtain ⟨δ, e⟩ := extend θ ψ (fun a h => k a ((z a).1 h)) fun x => have ⟨a, u, hu, e⟩ := su x; ⟨u, a, un u hu, e⟩
    exact ⟨δ.comp F, by simpa [e] using congrArg δ hs, by simp [c, e], fun x a u h => by simpa [e] using map_dvd δ (d x a u h)⟩

theorem defAt_err (hr : r ∈ I 1) : DefAt (Err w I f G m r) 𝔭 := by
  rw [β.mem, pow_one] at hr
  obtain ⟨a, b, hb, h, -⟩ := β.exists_err g fl m0 l hr.choose_spec
  exact ⟨a, b, hb, h⟩
end IsBranch

variable {T κ : Type} [CommRing T] [Algebra R T] [CommRing κ] {f₃ : T →+* U} {P : ℕ → Ideal T} {ε : L →+* κ} {φ : B ⊗[R] T →+* κ}

variable (w f 𝔭 ρ π f₃ P ε φ) in
structure IsMeet : Prop where
  comm : ∀ r, f₃ (algebraMap R T r) = f r
  ker : ∀ a, ε (ρ a) = 0 ↔ a ∈ 𝔭
  left : ∀ x, φ (x ⊗ₜ 1) = ε (π x)
  right : ∀ t, φ (Algebra.TensorProduct.includeRight t) = ε (ρ (f₃ t))
  ribbonData : RibbonAt (Algebra.TensorProduct.includeRight (R := R) (A := B) (algebraMap R T w))
    (fun m => (P m).map (Algebra.TensorProduct.includeRight (R := R) (A := B) (B := T)).toRingHom) (RingHom.ker φ)

namespace IsMeet
open Algebra.TensorProduct (includeRight includeLeft)
variable (M : IsMeet w f 𝔭 ρ π f₃ P ε φ)
include M

theorem div {k : ℕ} {x a b} (e : algebraMap R B r = algebraMap R B w ^ m * x) (h : b * algebraMap R T r - a * algebraMap R T w ^ m ∈ P (m + k)) :
    includeRight b * x ⊗ₜ 1 - includeRight a ∈ sat ((P k).map (includeRight (R := R) (A := B) (B := T)).toRingHom) (RingHom.ker φ) := by
  refine (M.ribbonData.pow_mul m k _).1 (le_sat M.ribbonData.prime (of_eq (Ideal.mem_map_of_mem _ h) ?_))
  have := congrArg (includeLeft (R := R) (S := R) (B := T)) e
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_mul, map_pow, AlgHom.commutes] at this ⊢
  rw [this, Algebra.TensorProduct.includeLeft_apply]; ring

variable (β : IsBranch w I f Y 𝔭 ρ π)
include β

theorem jet (hr : r ∈ I m) : ∃ a, ∃ b ∉ 𝔭, JetOn w I f Y m r a b ∧ JetOn (algebraMap R T w) P f₃ 𝔭 m (algebraMap R T r) a b := by
  obtain ⟨x, e⟩ := (β.mem _ _).1 hr
  obtain ⟨a, b, hb, h⟩ := β.germ.surj (π x)
  refine ⟨a, b, hb, β.jetOn e h, fun a' b' j => ?_⟩
  have := M.ribbonData.one.le (M.div e j)
  simp only [RingHom.mem_ker, ← M.ker, map_sub, map_mul, M.left, M.right, ← h] at this ⊢
  linear_combination ε (ρ b) * this

theorem err (g : IsRibbon (f w) G Y) (fl : FlatAt (f w) G 𝔭) (m0 : 0 < m) (l : I m ≤ (G m).comap f) {G'} (g' : IsRibbon (f w) G' 𝔭) (le : ∀ m, G m ≤ G' m)
    (l' : P m ≤ (G' m).comap f₃) (hr : r ∈ I 1) : ∃ a, ∃ b ∉ 𝔭, Err w I f G m r a b ∧ Err (algebraMap R T w) P f₃ G' m (algebraMap R T r) a b := by
  obtain ⟨x, e⟩ := (β.mem _ _).1 hr
  obtain ⟨a, b, hb, E, s, j, H⟩ := β.exists_err g fl m0 l (x := x) (r := r) (by rw [e, pow_one])
  refine ⟨a, b, hb, E, fun u t h => ?_⟩
  obtain ⟨A, _, ψ, γ, z⟩ := exists_gen g' m0
  obtain ⟨F, hs, c, d⟩ := H A ψ (fun a h => γ.zero (le m h)) fun _ => γ.unit.2
  obtain ⟨δ, hδ⟩ := extend ψ (ε.comp ρ) (fun a h => (M.ker a).2 (γ.le ((z a).1 h))) fun x => have ⟨a, u, hu, e⟩ := γ.surj x; ⟨u, a, (β.germ.unit.2 hu).map ε, e⟩
  simp only [RingHom.comp_apply] at hδ
  obtain ⟨Φ, Φ1, Φ2⟩ : ∃ Φ : B ⊗[R] T →+* A, (∀ x, Φ (x ⊗ₜ 1) = F x) ∧ ∀ t, Φ (includeRight t) = ψ (f₃ t) := by
    let := (ψ.comp f).toAlgebra
    exact ⟨(Algebra.TensorProduct.productMap (⟨F, c⟩ : B →ₐ[R] A) ⟨ψ.comp f₃, fun r => congrArg ψ (M.comm r)⟩).toRingHom, by simp, by simp⟩
  have red (y) : δ (Φ y) = φ y := by
    induction y with
    | zero => simp
    | add _ _ a b => simp [a, b]
    | tmul x t =>
      rw [show x ⊗ₜ[R] t = x ⊗ₜ 1 * includeRight t by simp]
      simp only [map_mul, Φ1, Φ2, hδ, M.left, M.right]
      obtain ⟨a, u, hu, e⟩ := β.germ.surj (π x)
      have := map_dvd δ (d x a u e)
      simp only [map_sub, map_mul, hδ, (M.ker _).2 (w_mem g'), zero_dvd_iff, ← e, sub_eq_zero] at this
      rw [((β.germ.unit.2 hu).map ε).mul_left_cancel this]
  obtain ⟨v, hv, k⟩ := (mem_sat M.ribbonData.prime).1 (M.div (k := m) (a := t) (b := u) e (by rw [add_comm]; exact of_eq h))
  have un : IsUnit (Φ v) := by
    obtain ⟨a, u, hu, e⟩ := γ.assoc (Φ v)
    exact e ▸ hu.mul (γ.unit.2 fun h => hv (by rw [RingHom.mem_ker, ← red, e, map_mul, hδ, (M.ker a).2 h, mul_zero]))
  have := (Ideal.map_le_iff_le_comap (K := RingHom.ker Φ)).2 (fun t h => (Φ2 t).trans (γ.zero (l' h))) k
  simp only [RingHom.mem_ker, map_mul, un.mul_right_eq_zero, map_sub, Φ1, Φ2] at this
  have := (g'.mul m _).2 ((z (f₃ u * s - b * f₃ t)).1 (by simp only [map_sub, map_mul, ← hs]; linear_combination ψ b * this))
  simp only [Jet, map_sub, map_mul, M.comm]
  exact of_eq (add_mem (Ideal.mul_mem_left _ (f₃ u) (le _ j)) this)
end IsMeet
end ArtinAllFields.EF
