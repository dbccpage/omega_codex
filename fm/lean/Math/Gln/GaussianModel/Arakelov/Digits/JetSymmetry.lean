import Gln.GaussianModel.Arakelov.Digits.TaylorCoefficients
import Gln.GaussianModel.Arakelov.Digits.AdmissibleLinearMaps

noncomputable section
namespace Arakelov.Digit
open Finset MvPowerSeries
variable {R I : Type} [CommRing R] {d : ℕ} {u : I → ℕ}

section
variable {t : ℕ} {f g : Series d R} {U V W : Type}

def cut (t : ℕ) : Series d R →ₗ[R] Mono d t → R := .pi fun γ => coeff γ.1

def poly : (Mono d t → R) →ₗ[R] Series d R := ∑ γ : Mono d t, monomial γ.1 ∘ₗ .proj γ

theorem poly_apply (y : Mono d t → R) : poly y = ∑ γ : Mono d t, monomial γ.1 (y γ) := LinearMap.sum_apply ..

@[simp] theorem cut_poly (y : Mono d t → R) : cut t (poly y) = y := by ext; simp [cut, poly_apply, coeff_monomial, Subtype.val_inj]

theorem cut_eq_zero : cut t f = 0 ↔ f ∈ high t := by simp [funext_iff, cut, mem_high]

theorem cut_eq : cut t f = cut t g ↔ f - g ∈ high t := by rw [← cut_eq_zero, map_sub, sub_eq_zero]

theorem cut_mul (h : cut t f = cut t g) (c) : cut t (f * c) = cut t (g * c) := cut_eq.2 (sub_mul f g c ▸ Ideal.mul_mem_right _ _ (cut_eq.1 h))

namespace Shift
variable (T : Shift R d)

def twist : (V × Mono d t → R) →+ Mono d t → V → R := .mk' (fun w γ p => cut t (T.σ (poly (w ⟨p, ·⟩))) γ) fun v w => by
  ext γ p; exact congrFun (by simp only [← map_add]; rfl : _ = cut t (T.σ (poly (v ⟨p, ·⟩))) + cut t (T.σ (poly (w ⟨p, ·⟩)))) γ

def untwist (y : Mono d t → V → R) (p : V × Mono d t) : R := T.twist (fun q => y q.2 q.1) p.2 p.1

theorem twist_cut (f : V → Series d R) (γ p) : T.twist (fun q => cut t (f q.1) q.2) γ p = coeff γ.1 (T.σ (f p)) :=
  congrFun (cut_eq.2 (map_sub T.σ .. ▸ swap_high (cut_eq.1 (cut_poly (cut t (f p)))))) γ

@[simp] theorem twist_untwist (y : Mono d t → V → R) : T.twist (T.untwist y) = y :=
  funext₂ fun γ p => (T.twist_cut (fun p => T.σ (poly (y · p))) γ p).trans ((congrArg _ (T.σ_σ _)).trans (congrFun (cut_poly (y · p)) γ))

@[simp] theorem untwist_twist (w : V × Mono d t → R) : T.untwist (T.twist w) = w := funext fun p => congrFun₂ (T.twist_untwist fun γ p => w (p, γ)) p.2 p.1

theorem twist_ext {v w : V × Mono d t → R} (h : ∀ γ, T.twist v γ = T.twist w γ) : v = w := by rw [← T.untwist_twist v, funext h, untwist_twist]

theorem twist_smul (r : R) (w : V × Mono d t → R) (γ) : T.twist (r • w) γ = ∑ δ : Mono d t, coeff γ.1 (monomial δ.1 1 * T.θ r) • T.twist w δ := by
  ext p
  change cut t (T.σ (poly (r • (w ⟨p, ·⟩)))) γ = _
  rw [map_smul, smul_eq_C_mul, map_mul, swap_C, mul_comm, ← cut_mul (cut_poly _), poly_apply, sum_mul, map_sum, Finset.sum_apply, Finset.sum_apply]
  exact sum_congr rfl fun δ _ => by simp [cut, coeff_monomial_mul, mul_comm (coeff _ (T.θ r))]; rfl

variable (t) in
def jets (K : Submodule R (V → R)) : Submodule R (V × Mono d t → R) where
  carrier := {w | ∀ γ, T.twist w γ ∈ K}
  zero_mem' := by simp
  add_mem' a b γ := by simpa using add_mem (a γ) (b γ)
  smul_mem' r w h γ := T.twist_smul r w γ ▸ sum_mem fun _ _ => K.smul_mem _ (h _)

variable (t) in
def map (f : (V → R) →ₗ[R] W → R) : (V × Mono d t → R) →ₗ[R] W × Mono d t → R :=
  ⟨⟨fun w => T.untwist (f <| T.twist w ·), fun _ _ => T.twist_ext (by simp)⟩, fun _ _ => T.twist_ext (by simp [twist_smul])⟩

theorem mem_jets {K : Submodule R (V → R)} {w} : w ∈ T.jets t K ↔ ∀ γ, T.twist w γ ∈ K := .rfl

@[simp] theorem twist_map (f : (V → R) →ₗ[R] W → R) (w γ) : T.twist (T.map t f w) γ = f (T.twist w γ) := congrFun (T.twist_untwist (f <| T.twist w ·)) γ

@[simp] theorem jets_bot : T.jets t (⊥ : Submodule R (V → R)) = ⊥ := eq_bot_iff.2 fun _ h => T.twist_ext fun γ => by simpa using h γ

end Shift
end

variable {t : I → ℕ} {U V W : I → Type}

theorem Admits.cut {f : I → Series d R} (h : Admits u f) (s : Short u t) (γ : ∀ i, Mono d (t i)) : Digits u fun i => cut (t i) (f i) (γ i) := h id _ (s.mono (γ · |>.2.le))

theorem admits_poly {y : ∀ i, Mono d (t i) → R} (h : Digits₁ u y) (s : Short u t) : Admits u (poly <| y ·) :=
  have := cardHasFewDigits_monomials_of_short (d := d) s
  (Admits.sum (f := fun i (γ : Mono d (t i)) => monomial γ.1 (y i γ)) (.monomial (digits₁_iff.1 h) _)).congr fun _ => (poly_apply _).symm

namespace Shift
variable (T : Shift R d) (s : Short u t)
include s

theorem digits_twist {w : ∀ i, V i × Mono d (t i) → R} (h : Digits₁ u w) : Digits₁ (I := Σ i, Mono d (t i)) (u ·.1) fun p => T.twist (w p.1) p.2 :=
  .of fun _ _ => (T.σ_digits (admits_poly (.of fun _ _ => h.seq ..) (s.comp _))).cut (s.comp _) _

theorem digits_untwist {y : ∀ p : Σ i, Mono d (t i), V p.1 → R} (h : Digits₁ (u ·.1) y) : Digits₁ u fun i => T.untwist (y ⟨i, ·⟩) :=
  .of fun e p => (T.digits_twist s (w := fun i q => y ⟨i, q.2⟩ q.1) (.of fun e q => h.seq (fun j => ⟨e j, (q j).2⟩) _)).seq (fun j => ⟨e j, (p j).2⟩) _

theorem tidy_map {f : ∀ i, (V i → R) →ₗ[R] W i → R} (h : Tidy u (f ·)) : Tidy u fun i => T.map (t i) (f i) :=
  fun _ e _ k => (T.digits_untwist (V := (W <| e ·)) (s.comp e) (h _ (T.digits_twist (s.comp e) k)) :)

theorem framed_jets [∀ i, Fintype (V i)] [CardHasFewDigits u V] {K : ∀ i, Submodule R (V i → R)} (h : Framed u K) : Framed u fun i => T.jets (t i) (K i) :=
  have ⟨P, tidy, mem, fix⟩ := h.proj; have := cardHasFewDigits_monomials_of_short (d := d) s
  Framed.top.retract (fun i => T.map _ (P i)) (fun _ => .id) (T.tidy_map s tidy) .id (by simp [mem_jets, mem]) fun i _ m => ⟨trivial, T.twist_ext fun γ => by simp [fix i _ (m γ)]⟩

end Shift

def Resolved (u : I → ℕ) : ℕ → ∀ {V : I → Type}, (∀ i, Submodule R (V i → R)) → Prop
  | 0, _, K => Framed u K
  | n + 1, V, K => ∃ (U : I → Type) (_ : ∀ i, Fintype (U i)) (_ : CardHasFewDigits u U) (f : ∀ i, (U i → R) →ₗ[R] V i → R),
    Tidy u (f ·) ∧ (∀ i x, f i x ∈ K i) ∧ Covers u (f ·) (fun _ => .univ) (K ·) ∧ Resolved u n (f · |>.ker)

variable [∀ i, Fintype (U i)] [CardHasFewDigits u U] [∀ i, Fintype (V i)] [CardHasFewDigits u V] {K : ∀ i, Submodule R (V i → R)} {L : ∀ i, Submodule R (W i → R)} {n : ℕ}

omit [∀ i, Fintype (U i)] [CardHasFewDigits u U] in
theorem Covers.lift {f : ∀ i, (U i → R) →ₗ[R] W i → R} (c : Covers u (f ·) (fun _ => .univ) (L ·)) (g : ∀ i, (V i → R) →ₗ[R] W i → R) (t : Tidy u (g ·))
    (m : ∀ i x, g i x ∈ L i) : ∃ s : ∀ i, (V i → R) →ₗ[R] U i → R, Tidy u (s ·) ∧ ∀ i x, f i (s i x) = g i x := by
  simpa using Framed.top.lift (L := fun _ => ⊤) c t fun i x _ => m i x

variable (u K L) in
def Retracts : Prop := ∃ (φ : ∀ i, (V i → R) →ₗ[R] W i → R) (ψ : ∀ i, (W i → R) →ₗ[R] V i → R) (χ : ∀ i, Module.End R (V i → R)),
  Tidy u (φ ·) ∧ Tidy u (ψ ·) ∧ Tidy u (χ ·) ∧ (∀ i, ∀ x ∈ K i, φ i x ∈ L i ∧ χ i x = 0) ∧ (∀ i, ∀ y ∈ L i, ψ i y ∈ K i) ∧ ∀ i x, x - ψ i (φ i x) - χ i x ∈ K i

theorem Retracts.ker {U' : I → Type} [∀ i, Fintype (U' i)] [CardHasFewDigits u U'] (h : Retracts u K L) {f : ∀ i, (U i → R) →ₗ[R] V i → R} {g : ∀ i, (U' i → R) →ₗ[R] W i → R}
    (tf : Tidy u (f ·)) (mf : ∀ i x, f i x ∈ K i) (cf : Covers u (f ·) (fun _ => .univ) (K ·))
    (tg : Tidy u (g ·)) (mg : ∀ i x, g i x ∈ L i) (cg : Covers u (g ·) (fun _ => .univ) (L ·)) : Retracts u (f · |>.ker) (g · |>.ker) := by
  obtain ⟨φ, ψ, χ, a, b, c, p, q, r⟩ := h
  obtain ⟨φ', a', p'⟩ := cg.lift (fun i => φ i ∘ₗ f i) (a.comp tf) fun i x => (p i _ (mf i x)).1
  obtain ⟨ψ', b', q'⟩ := cf.lift (fun i => ψ i ∘ₗ g i) (b.comp tg) fun i x => q i _ (mg i x)
  obtain ⟨χ', c', r'⟩ := cf.lift (fun i => .id - ψ i ∘ₗ φ i - χ i) ((Tidy.id.sub (b.comp a)).sub c) r
  exact ⟨φ', ψ', fun i => χ' i ∘ₗ f i, a', b', c'.comp tf, by simp +contextual [p'], by simp +contextual [q'], fun i x => by simp [p', q', r', p i _ (mf i x)]⟩

theorem Resolved.retract (h : Resolved u n L) (k : Retracts u K L) : Resolved u n K := by
  induction n generalizing V W with obtain ⟨φ, ψ, χ, a, b, c, p, q, r⟩ := id k
  | zero =>
    obtain ⟨P, t, mem, fix⟩ := Framed.proj h
    exact Framed.top.retract (fun i => .id - ψ i ∘ₗ φ i - χ i + ψ i ∘ₗ P i ∘ₗ φ i) (fun _ => .id) (((Tidy.id.sub (b.comp a)).sub c).add (b.comp (t.comp a))) .id
      (fun i x _ => add_mem (r i x) (q i _ (mem ..))) fun i x m => by simp [fix, p i x m]
  | succ n ih =>
    obtain ⟨U, _, _, g, tg, mg, cg, h⟩ := h
    let f (i) : (V i ⊕ U i → R) →ₗ[R] _ := (.id - ψ i ∘ₗ φ i - χ i) ∘ₗ .funLeft R R .inl + ψ i ∘ₗ g i ∘ₗ .funLeft R R .inr
    have tf : Tidy u (f ·) := (((Tidy.id.sub (b.comp a)).sub c).comp (.index _)).add (b.comp (tg.comp (.index _)))
    have mf (i x) : f i x ∈ K i := add_mem (r i _) (q i _ (mg ..))
    refine ⟨_, _, inferInstance, f, tf, mf, ?cf, ih h (k.ker tf mf ?cf tg mg cg)⟩
    intro J e y hy m
    obtain ⟨x, hx, eq⟩ := cg e (a e hy) fun j => (p _ _ (m j)).1
    exact ⟨fun j => Sum.elim (y j) (x j), (hy.union hx).mono (by simp), fun j => by simp [f, LinearMap.funLeft, (eq j).2, p _ _ (m j)]⟩

theorem Resolved.ker (h : Resolved u (n + 1) K) {f : ∀ i, (U i → R) →ₗ[R] V i → R} (t : Tidy u (f ·)) (m : ∀ i x, f i x ∈ K i)
    (c : Covers u (f ·) (fun _ => .univ) (K ·)) : Resolved u n (f · |>.ker) :=
  have ⟨_, _, _, _, t', m', c', h⟩ := h
  h.retract (Retracts.ker (K := K) (L := K) ⟨fun _ => .id, fun _ => .id, 0, .id, .id, .zero, by simp, by simp, by simp⟩ t m c t' m' c')

theorem Resolved.succ (h : Resolved u n K) : Resolved u (n + 1) K := by
  induction n generalizing V with
  | zero =>
    obtain ⟨P, t, mem, fix⟩ := Framed.proj h
    exact ⟨V, _, ‹_›, P, t, mem, fun _ _ y h m => ⟨y, h, fun j => ⟨trivial, fix _ _ (m j)⟩⟩,
      Framed.top.retract (1 - P ·) (fun _ => .id) (Tidy.id.sub t) .id (by simp [fix, mem]) (by simp)⟩
  | succ n ih => obtain ⟨U, _, s, f, t, m, c, h⟩ := h; exact ⟨U, _, s, f, t, m, c, ih h⟩

theorem Resolved.jets (h : Resolved u n K) (T : Shift R d) (s : Short u t) : Resolved u n fun i => T.jets (t i) (K i) := by
  have := cardHasFewDigits_monomials_of_short (d := d) s
  induction n generalizing V with
  | zero => exact T.framed_jets s h
  | succ n ih =>
    obtain ⟨U, _, _, f, tf, m, c, h⟩ := h
    refine ⟨_, _, inferInstance, fun i => T.map _ (f i), T.tidy_map s tf, by simp [Shift.mem_jets, m], fun J e y hy m => ?_, ?_⟩
    · obtain ⟨x, hx, eq⟩ := c _ (T.digits_twist (s.comp e) hy) fun p => m p.1 p.2
      exact ⟨_, T.digits_untwist (V := (U <| e ·)) (s.comp e) hx, fun j => ⟨trivial, T.twist_ext fun γ => by simpa using (eq ⟨j, γ⟩).2⟩⟩
    convert ih h with i
    exact (congrArg (Submodule.comap _) T.jets_bot).symm.trans (by ext; simp [Shift.mem_jets, -Shift.jets_bot])

theorem Resolved.inf (h : Resolved u n K) {N : ∀ i, Submodule R (U i → R)} (k : Framed u N) {f : ∀ i, (U i → R) →ₗ[R] V i → R} (t : Tidy u (f ·))
    (m : ∀ i, ∀ x ∈ N i, f i x ∈ K i) (c : Covers u (f ·) (N ·) (K ·)) : Resolved u (n - 1) fun i => N i ⊓ (f i).ker := by
  obtain ⟨P, p, mem, fix⟩ := k.proj
  replace h : Resolved u (n - 1 + 1) K := by cases n; exacts [h.succ, h]
  refine (h.ker (f := fun i => f i ∘ₗ P i) (t.comp p) (fun i x => m i _ (mem i x))
    fun _ e _ a b => (c e a b).imp fun x h => ⟨h.1, fun j => ⟨trivial, (congrArg _ (fix _ _ (h.2 j).1)).trans (h.2 j).2⟩⟩).retract ?_
  exact ⟨fun _ => .id, P, (1 - P ·), .id, p, Tidy.id.sub p, by simp +contextual [fix], by simp [mem], by simp⟩

end Arakelov.Digit
