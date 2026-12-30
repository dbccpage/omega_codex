import Gln.ForMathlib.AsymptoticSpectrum.Tensor.Mass
later_mathlib

open Finset Filter Real
open Fintype (card)

namespace Tensor

open Classes Partitions

variable {K : Type} [CommRing K] [ValuedDomainWithHeight K] {V W Ω : Type} [Fintype Ω]
  {c c' m e e' x x' : ℝ} {a : Classes K V} {p q u : Classes K V × ℝ} {B C : Set (Classes K V × ℝ)}
  {B' : Set (Classes K W × ℝ)} {κ : Partitions V Ω} [κ.HasFiniteSupport] {μ : Ω → K}

variable (c e p B) in
def ImagesInHull : Prop := ∀ ⦃W A : Type⦄ [Fintype A] (g : V → W) (τ : Partitions W A),
  ∀ S ∈ p.1.images g τ, ∃ (J : Type) (_ : Fintype J) (q : J → Classes K V × ℝ) (R : J → A → K),
    card J ≤ exp e ∧ (∀ j, q j ∈ B) ∧ (∀ j, R j ∈ (q j).1.images g τ) ∧
      ∀ φ, LogMassLE φ c → ∀ t, (∀ j, abv K (φ ⬝ᵥ R j) < exp ((q j).2 + t)) →
        abv K (φ ⬝ᵥ S) < exp (p.2 + e + t)

theorem abv_dotProduct_sum_lt {J A : Type} [Fintype A] {s : Finset J} {γ : J → K} {R : J → A → K}
    {φ : A → K} {y z : ℝ} (small : ∀ j ∈ s, abv K (γ j) ≤ exp y)
    (lt : ∀ j : s, abv K (φ ⬝ᵥ R j) < exp z) :
    abv K (φ ⬝ᵥ ∑ j ∈ s, γ j • R j) < exp (y + z) := by
  rw [dotProduct_sum]
  refine sum_induction _ (abv K · < exp (y + z))
    (fun u v hu hv => (ValuedDomainWithHeight.isNonarchimedean u v).trans_lt (max_lt hu hv))
    (by simp [exp_pos]) fun j hj => ?_
  calc _ = abv K (γ j) * abv K (φ ⬝ᵥ R j) := by simp
    _ < _ := by grw [small j hj, lt ⟨j, hj⟩, exp_add]

namespace ImagesInHull

theorem of_le (le : p.1 ≤ u.1) (cheap : u.2 ≤ p.2) (mem : u ∈ B) : ImagesInHull c 0 p B :=
  fun _ _ _ _ _ S hS => ⟨Unit, inferInstance, fun _ => u, fun _ => S, by simp, fun _ => mem,
    fun _ => images_mono le hS, fun _ _ _ small => (small ()).trans_le (by simpa)⟩

theorem trans (h : ImagesInHull c e p B) (h' : ∀ q ∈ B, ImagesInHull c e' q C) :
    ImagesInHull c (e + e') p C := by
  intro W A _ g τ S hS
  obtain ⟨J, _, q, R, few, mem, image, bound⟩ := h g τ S hS
  choose J' _ q' R' few' mem' image' bound' using fun j => h' _ (mem j) g τ _ (image j)
  refine ⟨Σ j, J' j, inferInstance, (q' _ ·.2), (R' _ ·.2), ?_, (mem' _ ·.2), (image' _ ·.2),
    fun φ hφ t small => ?_⟩
  · grw [Fintype.card_sigma, Nat.cast_sum, few', sum_const, card_univ, nsmul_eq_mul, few, exp_add]
  · have middle (j) : abv K (φ ⬝ᵥ R j) < exp ((q j).2 + (e' + t)) := by
      simpa only [add_assoc] using bound' j φ hφ t (small ⟨j, ·⟩)
    simpa only [add_assoc] using bound φ hφ (e' + t) middle

theorem mono (h : ImagesInHull c e p B) (hc : c' ≤ c) (he : e ≤ e') (subset : B ⊆ C) :
    ImagesInHull c' e' p C := by
  intro W A _ g τ S hS
  obtain ⟨J, _, q, R, few, mem, image, bound⟩ := h g τ S hS
  exact ⟨J, inferInstance, q, R, by grw [few, he], fun j => subset (mem j), image,
    fun φ hφ t small => by grw [bound φ (hφ.trans (exp_le_exp.2 hc)) t small, he]⟩

theorem add_right (h : ImagesInHull (c + m) e p B) (hu : (u.1, m) ∈ logMassBounds K V) :
    ImagesInHull c e (p + u) ((· + u) '' B) := by
  obtain ⟨_, z⟩ := u
  obtain ⟨U, rfl, mass⟩ := hu
  intro W A _ g τ S hS
  let Φ (R : A × U.Ω → K) (x) := ∑ s, U.weight s * R (x, s)
  have pull (φ R) : φ ⬝ᵥ Φ R = (φ ⊠ U.weight) ⬝ᵥ R := by
    simp [Φ, dotProduct, Fintype.sum_prod_type, mul_sum, mul_assoc]
  obtain ⟨S', hS', rfl : Φ S' = S⟩ := images_add.le hS
  obtain ⟨J, _, q, R, few, mem, image, bound⟩ := h g _ S' hS'
  have tested (φ) (hφ : LogMassLE φ c) (t) : (∀ j, abv K (φ ⬝ᵥ Φ (R j)) < exp ((q j).2 + z + t)) →
      abv K (φ ⬝ᵥ Φ S') < exp (p.2 + z + e + t) := by
    simpa only [pull, add_assoc, add_left_comm z] using bound _ (hφ.kron mass) (z + t)
  exact ⟨J, inferInstance, _, _, few, fun j => ⟨q j, mem j, rfl⟩,
    fun j => images_add.ge ⟨R j, image j, rfl⟩, tested⟩

theorem nsmul_add (h : ∀ c, ImagesInHull c e p {q}) (k : ℕ) (u) :
    ImagesInHull c (k * e) (k • p + u) {k • q + u} := by
  induction k generalizing u with
  | zero => simp; exact of_le le_rfl le_rfl rfl
  | succ k ih =>
    obtain ⟨m, mass⟩ := (k • q + u).1.exists_mem_logMassBounds
    have last : ImagesInHull c e (k • q + (p + u)) {k • q + (q + u)} := by
      simpa [add_left_comm] using (h _).add_right mass
    simpa [add_mul, succ_nsmul, add_assoc] using (ih (p + u)).trans (forall_eq.2 last)

theorem reposition {W' : Type} {f : V → W} {g : V → W'} {C : Set (Classes K W' × ℝ)}
    (h : ImagesInHull c e (.push f a, x) B')
    (placed : ∀ q ∈ B', ∃ r, r ∘ f = g ∧ ∃ y ≤ q.2, (.push r q.1, y) ∈ C) :
    ImagesInHull c e (.push g a, x) C := by
  intro U A _ k τ S hS
  let Maps := {r // r ∘ f = g}
  let all (w : W) (r : Maps) : U := k (r.1 w)
  let τ' : Partitions (Maps → U) A := τ.push (Function.const Maps)
  have embed : (Classes.push g a).images k τ ⊆ (Classes.push f a).images all τ' := by
    have constant : Function.const Maps ∘ k ∘ g = all ∘ f :=
      funext₂ fun v r => congrArg k (congrFun r.2 v).symm
    have known (u : U) : τ' (Function.const Maps u) ≤ τ u := fun _ _ rel => push_apply.1 rel u rfl
    calc _ = a.images (k ∘ g) τ := a.images_push g
      _ ⊆ a.images (all ∘ f) τ' := Classes.images_subset (Function.const Maps) constant known
      _ = _ := (a.images_push f).symm
  have evaluate (b : Classes K W) (r : Maps) :
      b.images all τ' ⊆ (Classes.push r.1 b).images k τ := by
    have known (w : Maps → U) : τ (w r) ≤ τ' w :=
      fun _ _ rel => push_apply.2 fun _ same => by rwa [← same] at rel
    calc _ ⊆ b.images (k ∘ r.1) τ := Classes.images_subset (Function.eval r) rfl known
      _ = _ := (b.images_push r.1).symm
  obtain ⟨J, _, q, R, few, mem, image, bound⟩ := h all τ' S (embed hS)
  choose r eq y cheap moved using fun j => placed (q j) (mem j)
  let q' (j) : Classes K W' × ℝ := (.push (r j) (q j).1, y j)
  have image' (j) : R j ∈ (q' j).1.images k τ := evaluate (q j).1 ⟨r j, eq j⟩ (image j)
  have bound' (φ) (hφ : LogMassLE φ c) (t) (small : ∀ j, abv K (φ ⬝ᵥ R j) < exp (y j + t)) :
      abv K (φ ⬝ᵥ S) < exp (x + e + t) :=
    bound φ hφ t fun j => by grw [small j, ← cheap j]
  exact ⟨J, inferInstance, q', R, few, moved, image', bound'⟩

theorem scalar_of_abv_le {γ δ : K} (small : abv K γ ≤ abv K δ * exp x) :
    ImagesInHull c 0 ((scalar γ : Classes K V), x) {(scalar δ, 0)} := by
  rintro W A _ g τ _ ⟨E, box, rfl⟩
  let R (β : K) := fibreSum E fun _ => β
  have factor (φ β) : φ ⬝ᵥ R β = β * φ ⬝ᵥ R 1 := by
    simp [R, dotProduct, sum_mul, mul_assoc, mul_comm β]
  have le (φ) : abv K (φ ⬝ᵥ R γ) ≤ exp x * abv K (φ ⬝ᵥ R δ) := by
    grw [factor φ γ, factor φ δ, map_mul, map_mul, small, mul_right_comm, mul_comm]
  exact ⟨Unit, inferInstance, fun _ => (scalar δ, 0), fun _ => R δ, by simp, fun _ => rfl,
    fun _ => ⟨E, box, rfl⟩,
    fun φ _ t lt => (le φ).trans_lt (by simpa [exp_add, exp_pos] using lt ())⟩

theorem of_eq_sum {J : Type} {s : Finset J} {γ : J → K} {ν : J → Ω → K}
    (eq : μ = ∑ j ∈ s, γ j • ν j) (small : ∀ j ∈ s, abv K (γ j) ≤ exp (x + e - x'))
    (below : ∀ j ∈ s, ∃ b, (b, x') ∈ B ∧ classOf κ (ν j) ≤ b)
    (few : #s ≤ exp e) : ImagesInHull c e (classOf κ μ, x) B := by
  rintro W A _ g τ _ ⟨E, box, rfl⟩
  choose b mem le using fun j : s => below j j.2
  refine ⟨s, inferInstance, _, fun j => fibreSum E (ν j), by simpa, mem,
    fun j => images_mono (le j) ⟨E, box, rfl⟩, fun φ _ t lt => ?_⟩
  simpa [eq, ← add_assoc] using
    abv_dotProduct_sum_lt (R := fun j => fibreSum E (ν j)) (z := x' + t) small lt

theorem ghz_unit_of_card_lt_two_pow {N : ℕ} (short : card Ω < 2 ^ N) :
    ImagesInHull c (log N) ((greenbergerHorneZeilinger Ω : Classes K Unit), 0) {0} := by
  classical
  rw [ghz_eq_classOf]
  rintro W A _ g τ _ ⟨E, box, rfl⟩
  let odd (i : Fin N) (F : Set Ω) := #{s | s ∈ F} / 2 ^ i.1 % 2 = 1
  have binary (F : Set Ω) : #{s | s ∈ F} = ∑ i, 2 ^ i.1 * if odd i F then 1 else 0 := by
    let count : Fin (2 ^ N) := ⟨#{s | s ∈ F}, (card_le_univ _).trans_lt short⟩
    calc count.1 = ∑ i : Fin N, count.1 / 2 ^ i.1 % 2 * 2 ^ i.1 := by
          simpa using finFunctionFinEquiv_apply (finFunctionFinEquiv.symm count)
      _ = _ := sum_congr rfl fun i _ => by grind
  let digit (i) := {z : A × Unit | odd i {s | (z.1, s) ∈ E}}
  let R (i) : A → K := fibreSum (digit i) 1
  have expand : fibreSum E 1 = ∑ i, (2 ^ i.1 : K) • R i := funext fun a => by
    simpa [R, digit, apply_ite Finset.card] using congrArg ((↑) : ℕ → K) (binary {s | (a, s) ∈ E})
  replace box : (τ.prod (single Ω (g ()))).IsBox E := box
  have nonempty (i F) (h : odd i F) : F.Nonempty := by
    contrapose! h
    simp [odd, h]
  have image (i) : R i ∈ (0 : Classes K Unit).images g τ :=
    ⟨digit i, (box.fibre (nonempty i)).preimage id Prod.fst fun _ _ _ => And.left, rfl⟩
  have integral (i : Fin N) : abv K (2 ^ i.1) ≤ exp (log N) :=
    (mem_integers.1 (pow_mem (ofNat_mem _ 2) i)).trans (one_le_exp (log_natCast_nonneg N))
  refine ⟨(univ : Finset (Fin N)), inferInstance, 0, _, by simp [le_exp_log], by simp, (image ·),
    fun φ _ t lt => ?_⟩
  simpa [expand] using abv_dotProduct_sum_lt (fun i _ => integral i) fun j =>
    show _ < Real.exp t from (lt j).trans_eq (by simp)

theorem eventually_singleton_zero (p : Classes K V × ℝ) :
    ∀ᶠ e in atTop, ∀ c, ImagesInHull c e p {0} := by
  classical
  obtain ⟨_, x⟩ := p
  obtain ⟨T, rfl⟩ := Classes.exists_classOf_eq ‹_›
  have sum_eq : T.weight = ∑ s, T.weight s • Pi.single s 1 := pi_eq_sum_univ' _
  filter_upwards [tendsto_exp_atTop.eventually_ge_atTop (card T.Ω), eventually_all.2 fun s =>
    eventually_ge_atTop (log (abv K (T.weight s)) - x)] with e few paid c
  have small (s) : abv K (T.weight s) ≤ exp (x + e - 0) := by
    grw [← paid s]
    simp [le_exp_log]
  exact of_eq_sum sum_eq (fun s _ => small s)
    (fun s _ => ⟨0, rfl, IsSimulatedBy.single s 1⟩) few

variable (K V) in
noncomputable abbrev _root_.Tensor.scaleLogBound (t : ℝ) : Classes K V × ℝ →+ Classes K V × ℝ :=
  (AddMonoidHom.id _).prodMap (.mulLeft t)

variable {K : Type} [NormedDomain K] {a : Classes K V} {B C : Set (Classes K V × ℝ)}

theorem iff_forall_eq_zero : ImagesInHull c e (a, x) B ↔
    ∀ ⦃W A : Type⦄ [Fintype A] (g : V → W) (τ : Partitions W A), ∀ S ∈ a.images g τ,
      ∃ (J : Type) (_ : Fintype J) (q : J → Classes K V × ℝ) (R : J → A → K),
        card J ≤ exp e ∧ (∀ j, q j ∈ B) ∧ (∀ j, R j ∈ (q j).1.images g τ) ∧
          ∀ φ, LogMassLE φ c → (∀ j, (q j).2 ≤ x + e → φ ⬝ᵥ R j = 0) → φ ⬝ᵥ S = 0 := by
  have threshold {J : Type} (z : J → K) (y : J → ℝ) (s : K) (x : ℝ) :
      (∀ t, (∀ j, abv K (z j) < exp (y j + t)) → abv K s < exp (x + t)) ↔
        ((∀ j, y j ≤ x → z j = 0) → s = 0) := by
    refine ⟨fun bound => ?_, fun vanishes t small => ?_⟩
    ·
      simpa [or_iff_not_imp_right, -exp_zero] using bound (-x)
    ·
      refine abv_lt_exp.2 (or_iff_not_imp_right.2 fun neg => vanishes fun j le => ?_)
      exact (abv_lt_exp.1 (small j)).resolve_right (by linarith)
  simp only [ImagesInHull, threshold]

theorem change_bounds (h : ImagesInHull c e (a, x) B) (he : e ≤ e')
    (cheap : ∀ q ∈ B, q.2 ≤ x + e → ∃ y ≤ x' + e', (q.1, y) ∈ C) : ImagesInHull c e' (a, x') C := by
  refine iff_forall_eq_zero.2 fun W A _ g τ S hS => ?_
  obtain ⟨J, _, q, R, few, mem, image, vanishes⟩ := iff_forall_eq_zero.1 h g τ S hS
  let J' := {j // (q j).2 ≤ x + e}
  choose y le mem' using fun j : J' => cheap _ (mem j) j.2
  have fewer : card J' ≤ exp e' := by grw [Fintype.card_subtype_le, few, he]
  exact ⟨J', inferInstance, fun j => ((q j).1, y j), (R ·), fewer, mem', (image ·),
    fun φ hφ kills => vanishes φ hφ fun j hj => kills ⟨j, hj⟩ (le _)⟩

theorem scale {t} (h : ImagesInHull c e (a, x) B) (ht : 0 ≤ t) (he : e ≤ e')
    (paid : t * (x + e) ≤ x' + e') : ImagesInHull c e' (a, x') (scaleLogBound K V t '' B) :=
  h.change_bounds he fun q hq le => ⟨t * q.2, by grw [le, paid], q, hq, rfl⟩

end ImagesInHull

end Tensor
