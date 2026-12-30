import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.Spans

noncomputable section

namespace FormsAsCovers.Summit.Diagonal.Fibration.Square

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Set Filter Topology Seeds Model
open MulOpposite (op)
open GaussianFoundations.TestsBoundedBy (even odd)
open Submodule (span subset_span)
open scoped Pointwise

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Model P d} {B : Fibration X} (S : B.Square) {D D' : P → ℝ} {γ θ w w' : ℝ} {Z Z' U U' V V' : Set X.F} {σ τ : X.F} {k : ℕ}

local notation "𝔽" => X.self.Fn
local notation "𝒮" => MulAction.fixedPoints 𝔖 X.F

abbrev sums (U V : Set X.F) : AddSubgroup S.G := .closure (image2 (S.x · * S.y ·) U V)

theorem _root_.FormsAsCovers.Summit.Diagonal.Seeds.ncard_image2_le {α β δ : Type} {s : Set α} {t : Set β} (f : α → β → δ) (a : s.Finite) (b : t.Finite) :
    (image2 f s t).ncard ≤ s.ncard * t.ncard := image_prod f ▸ (ncard_image_le (a.prod b)).trans_eq ncard_prod

theorem _root_.FormsAsCovers.Summit.Model.isSystem_of_all {N : Set X.F} (f : N.Finite) (ne : N.Nonempty) (h : ∀ a ∈ N, X.IsSystem θ D {a}) : X.IsSystem (N.ncard * θ) D N := by
  lift N to Finset X.F using f
  induction (show N.Nonempty from ne) using Finset.Nonempty.cons_induction with
  | singleton a => simpa using h
  | cons a s _ n ih => rw [ncard_coe_finset, Finset.card_cons]; simpa [add_mul] using (ih n fun b m => h b (by simp_all)).union (h a (by simp))

theorem _root_.FormsAsCovers.Summit.Model.IsSystem.exists_clear (h : X.IsSystem θ D U) (k : X.IsSystem θ D' {σ}) (c : IsConvex D) (c' : IsConvex D') (p : 0 < θ) (large : 1 - θ ≤ ‖σ‖)
    {T : Set Site} (t : T.Countable) : ∃ u v : 𝔽ˣ, u.1 ∈ secs X ((2 * θ) • X.first) ∧ Lies Tᶜ u.1 ∧ (v.1 ∈ allDegreeSections X ∧ v.1 ∈ secs X ((D' + (2 * θ) • X.first) ⊔ 0)) ∧
      ‖u * X.self.embed σ - v‖ ≤ 5 * θ ∧
      ∀ a ∈ U, ∃ b ∈ secs X (D + (2 * θ) • X.first), ‖u * X.self.embed a - b‖ ≤ 5 * θ := by
  have big := X.isBig_first.smul p
  obtain ⟨u, mu, off, y, ny, a⟩ := h.2.exists_unit big.1 big.2 (Divisors.add_mem c big.1) (h.1.image _).countable t
  obtain ⟨T', t', lies⟩ := exists_lies u.1
  obtain ⟨v, mv, fresh, z, nz, b⟩ := k.2.exists_unit big.1 big.2 (Divisors.add_mem c' big.1) (k.1.image _).countable (t.union t')
  obtain ⟨s, m, e⟩ := b _ ⟨σ, rfl, rfl⟩
  obtain ⟨x, i, near⟩ := exists_unit_sec (sections_mono₂ (le_sup_left (b := 0)) (mul_mem_sections₂ mu m)) le_sup_right
  have : ‖(u * v).1 * X.self.embed σ - u * s‖ ≤ 2 * θ := by grw [Units.val_mul, mul_assoc, ← mul_sub, rank_mul_le_right, norm_le_of_dvd e, nz]
  refine ⟨u * v, x, sections_mono₂ (le_of_eq (by module)) (mul_mem_sections₂ mu mv), (lying 𝔽 _).mul_mem off (fresh.mono (by simp)),
    ⟨⟨_, Divisors.sup_mem (Divisors.add_mem big.1 (Divisors.add_mem c' big.1)) convex_zero, i⟩, sections_mono₂ (sup_le_sup_right (le_of_eq (by module)) _) i⟩, ?_, fun x m => ?_⟩
  · linarith [norm_sub_le_norm_sub_add_norm_sub ((u * v).1 * X.self.embed σ) (u * s) x, norm_sub_rev x.1 (u * s), norm_sub_norm_le ((u * v).1 * X.self.embed σ) (u * s),
      rank_unit_mul (u * v).isUnit (X.self.embed σ), X.self.embed.rank_map σ]
  obtain ⟨b, i, e⟩ := a _ ⟨x, m, rfl⟩
  refine ⟨_, sections_mono₂ (le_of_eq (by module)) (mul_mem_sections₂ mv i), ?_⟩
  grw [Units.val_mul, (commute_of_lies lies (fresh.mono (by simp))).eq, mul_assoc, ← mul_sub, rank_mul_le_right, norm_le_of_dvd e]; linarith

namespace Slight

variable {S} (C : S.Slight)

def Shifts (γ : ℝ) (Z U V : Set X.F) (σ τ : X.F) : Prop := ∀ z ∈ Z, z ∈ 𝒮 ∧ ∃ f ∈ S.sums U V, C.Is γ {S.x (z * σ) * S.y τ - f}

def Narrows (γ w : ℝ) (Z U V : Set X.F) : Prop := ∃ A ⊆ U, ∃ A' ⊆ V, A.Finite ∧ A'.Finite ∧ ∃ k, ∀ θ > 0, ∃ M : Set X.F, M.ncard ≤ k ∧ X.IsSystem θ (w • X.first) M ∧
  ∃ σ ∈ M, ∃ τ ∈ M, IsUnit σ ∧ IsUnit τ ∧ C.Shifts γ Z (A * M) (A' * M) σ τ

def Moves {n} (φ : X.E n) (w : ℝ) (t : ℚ) : Prop := ∀ γ > 0, ∃ (κ : Type) (_ : Fintype κ) (s : κ → ℚ), (∀ l, 0 ≤ s l ∧ s l ≤ w * t) ∧ ∀ η > 0,
  letI N := {a | IsUnit a ∧ X.IsSystem η ((w * t) • X.first) {a}}; letI z (s : ℚ) := (X.chart n).x (s • φ)
  ∃ (σ τ : N) (a b : κ → N) (c : κ → ℤ), C.Is γ {S.x (z t * σ) * S.y τ - ∑ l, c l • (S.x (z (s l) * a l) * S.y (z (t - s l) * b l))}

variable {C}

theorem move_scalar {z : X.F} (m : z ∈ 𝒮) (J a) : moveHom J (z * a) = z * moveHom J a := let ⟨g, e⟩ := exists_move_eq J z; (map_mul ..).trans (congrArg (· * _) (e.trans (m g)))

theorem Shifts.twist (h : C.Shifts γ Z U V σ τ) (J) (p q : X.F) (u : ∀ a ∈ U, p * moveHom J a ∈ U') (v : ∀ b ∈ V, moveHom J b * q ∈ V') :
    C.Shifts γ Z U' V' (p * moveHom J σ) (moveHom J τ * q) := fun z m => by
  obtain ⟨fix, f, m, slight⟩ := h z m
  let φ : S.G →+ S.G := .mk' (S.x p * moveHom J · * S.y q) fun _ _ => by rw [map_add, mul_add, add_mul]
  have term (a b) : φ (S.x a * S.y b) = S.x (p * moveHom J a) * S.y (moveHom J b * q) := by
    simp only [φ, AddMonoidHom.mk'_apply, map_mul, mul_assoc, show ∀ (ψ : X.F →ₒ S.G) a, ψ (moveHom J a) = moveHom J (ψ a) from fun ψ a => map_move _ ψ (by simp) a]
  obtain ⟨g, e⟩ := exists_move_eq J (S.x (z * σ) * S.y τ - f)
  refine ⟨fix, φ f, (AddSubgroup.closure_le ((S.sums U' V').comap φ)).2 (image2_subset_iff.2 fun a i b j => AddSubgroup.subset_closure ⟨_, u a i, _, v b j, (term a b).symm⟩) m,
    C.of_span (finite_singleton _) (singleton_subset_iff.2 ?_) (C.mul p (C.copy g slight))⟩
  rw [(Apart.of_fixed fix).commute.left_comm, ← move_scalar fix, ← term, ← map_sub]
  exact Submodule.smul_mem _ (op q) (subset_span ⟨_, ⟨_, rfl, e.symm⟩, rfl⟩)

theorem Moves.narrows {n} {φ : X.E n} {t : ℚ} (h : C.Moves φ w t) (p : 0 < γ) (mem : ∀ s : ℚ, 0 ≤ s ∧ s ≤ w * t → (X.chart n).x (s • φ) ∈ U ∧ (X.chart n).x ((t - s) • φ) ∈ V) :
    C.Narrows γ (w * t) {(X.chart n).x (t • φ)} U V := by
  obtain ⟨κ, _, s, small, h⟩ := h γ p
  refine ⟨_, range_subset_iff.2 fun l => (mem _ (small l)).1, _, range_subset_iff.2 fun l => (mem _ (small l)).2, finite_range _, finite_range _,
    Nat.card (Option κ ⊕ Option κ), fun θ z => ?_⟩
  obtain ⟨η, pos, tiny⟩ := exists_pos_mul_lt z (Nat.card (Option κ ⊕ Option κ))
  obtain ⟨σ, τ, a, b, c, slight⟩ := h η pos
  let f := Sum.elim (Option.elim' σ a) (Option.elim' τ b)
  have card : (range (f · |>.1)).ncard ≤ _ := Finite.card_range_le _
  exact ⟨range (f · |>.1), card, (isSystem_of_all (finite_range _) ⟨_, .inl none, rfl⟩ (forall_mem_range.2 (f · |>.2.2))).mono (by grw [card, tiny]),
    σ, ⟨.inl none, rfl⟩, τ, ⟨.inr none, rfl⟩, σ.2.1, τ.2.1, forall_eq.2 ⟨((X.chart n).smul_x · _), _, sum_mem fun l _ => zsmul_mem (AddSubgroup.subset_closure
      (by exact ⟨_, ⟨_, ⟨l, rfl⟩, _, ⟨.inl l, rfl⟩, rfl⟩, _, ⟨_, ⟨l, rfl⟩, _, ⟨.inr l, rfl⟩, rfl⟩, rfl⟩)) (c l), slight⟩⟩

theorem Narrows.union (u : U ⊆ 𝒮) (v : V ⊆ 𝒮) : C.Narrows γ w Z U V → C.Narrows γ w' Z' U V → C.Narrows γ (w + w') (Z ∪ Z') U V := by
  rintro ⟨A, a, A', a', f, f', k, h⟩ ⟨E, e, E', e', g, g', l, h'⟩
  refine ⟨_, union_subset a e, _, union_subset a' e', f.union g, f'.union g', k * l, fun θ p => ?_⟩
  obtain ⟨⟨M, card, sys, σ, i, τ, j, uσ, uτ, h⟩, N, card', sys', σ', i', τ', j', uσ', uτ', h'⟩ := And.intro (h _ (half_pos p)) (h' _ (half_pos p))
  have comm {z : X.F} (m : z ∈ 𝒮) (a b) : a * (z * b) = z * (a * b) := ((Apart.of_fixed m).commute.left_comm b).symm
  refine ⟨tens M N, by grw [tens_eq, ncard_image2_le _ sys.1 sys'.1, card, card'], by simpa only [add_halves, add_smul] using sys.tens sys', _, mul_mem_tens i i',
    _, mul_mem_tens j j', (uσ.map _).mul (uσ'.map _), (uτ.map _).mul (uτ'.map _), fun z m => m.elim ?_ ?_⟩
  · rw [(commute_evenEmbedding_oddEmbedding σ σ').eq]
    exact h.twist even _ _ (forall_mem_image2.2 fun z m x n => by rw [move_scalar (u (a m)), comm (u (a m))]; exact mul_mem_mul (.inl m) (mem_of_eq_of_mem (commute_evenEmbedding_oddEmbedding x σ').symm (mul_mem_tens n i')))
      (forall_mem_image2.2 fun z m x n => by rw [move_scalar (v (a' m)), mul_assoc]; exact mul_mem_mul (.inl m) (mul_mem_tens n j')) z
  · rw [(commute_evenEmbedding_oddEmbedding τ τ').eq]
    exact h'.twist odd _ _ (forall_mem_image2.2 fun z m x n => by rw [move_scalar (u (e m)), comm (u (e m))]; exact mul_mem_mul (.inr m) (mul_mem_tens i n))
      (forall_mem_image2.2 fun z m x n => by rw [move_scalar (v (e' m)), mul_assoc]; exact mul_mem_mul (.inr m) (mem_of_eq_of_mem (commute_evenEmbedding_oddEmbedding τ x).symm (mul_mem_tens j n))) z

theorem Narrows.image {Φ : Set ι} {z : ι → X.F} (f : Φ.Finite) (u : U ⊆ 𝒮) (v : V ⊆ 𝒮) (h : ∀ φ ∈ Φ, C.Narrows γ w {z φ} U V) : C.Narrows γ (Φ.ncard * w) (z '' Φ) U V := by
  induction Φ, f using Finite.induction_on with
  | empty => exact ⟨∅, by simp, ∅, by simp, finite_empty, finite_empty, _, fun θ p => ⟨1, le_rfl, by simpa using isSystem_one p, 1, rfl, 1, rfl, by simp [Shifts]⟩⟩
  | @insert φ Φ no f ih => simpa [ncard_insert_of_notMem no f, add_mul, image_insert_eq] using (ih (h · <| .inr ·)).union u v (h φ (.inl rfl))

theorem Narrows.exists_shifts {g h : 𝔽} {E : P → ℝ} (a : C.Narrows γ w Z U V) (c : IsConvex D) (c' : IsConvex D') (e : IsConvex E) (mg : g ∈ secs X E) (mh : h ∈ secs X E)
    (ug : IsUnit g) (uh : IsUnit h) (u : ∀ a ∈ U, g * X.self.embed a ∈ secs X D) (v : ∀ a ∈ V, h * X.self.embed a ∈ secs X D') (fix : U ⊆ 𝒮 ∧ V ⊆ 𝒮) : ∃ k, ∀ θ > 0,
    ∃ (U V : Set X.F) (σ τ : X.F), (U.ncard ≤ k ∧ X.IsSystem θ (D + w • X.first) U ∧ X.IsSystem θ (E + w • X.first) {σ} ∧ 1 - θ ≤ ‖σ‖) ∧
      (V.ncard ≤ k ∧ X.IsSystem θ (D' + w • X.first) V ∧ X.IsSystem θ (E + w • X.first) {τ} ∧ 1 - θ ≤ ‖τ‖) ∧ C.Shifts γ Z U V σ τ := by
  obtain ⟨A, sub, A', sub', f, f', k, a⟩ := a
  refine ⟨max A.ncard A'.ncard * k, fun θ p => ?_⟩
  obtain ⟨M, card, sys, σ, i, τ, j, uσ, uτ, shifts⟩ := a _ (half_pos p)
  have side {g : 𝔽} {A : Set X.F} {D σ n} (c : IsConvex D) (m : g ∈ secs X E) (ug : IsUnit g) (f : A.Finite) (u : ∀ a ∈ A, g * X.self.embed a ∈ secs X D) (i : σ ∈ M) (uσ : IsUnit σ)
      (l : A.ncard ≤ n) : ∃ t : X.F, letI U := tens ((t * ·) '' A) M
      U.ncard ≤ n * k ∧ X.IsSystem θ (D + w • X.first) U ∧ X.IsSystem θ (E + w • X.first) {ev t * od σ} ∧ 1 - θ ≤ ‖ev t * od σ‖ := by
    obtain ⟨g, rfl⟩ := mk₂_surjective g
    obtain ⟨q, x, y, z⟩ := ((tendsto_systems.1 (tendsto_terms c (f.image fun a q => g q * a) (forall_mem_image.2 fun a m =>
      mem_of_eq_of_mem (map_mul mk₂ g fun _ => a) (u a m))) _ (half_pos p)).and ((tendsto_systems.1 ((mk_mem_secs_iff_tendsto e).1 m) _ (half_pos p)).and
      ((tendsto_mk₂ g).eventually_const_le ((sub_lt_self 1 p).trans_eq (isUnit_iff_rank.1 ug).symm)))).exists
    rw [image_image] at x
    exact ⟨g q, by grw [tens_eq, ncard_image2_le _ x.1 sys.1, ncard_image_le f, l, card], (x.tens sys).mono (add_halves θ).le,
      ((y.tens sys).subset (singleton_subset_iff.2 (mul_mem_tens rfl i))).mono (add_halves θ).le, by rwa [(commute_evenEmbedding_oddEmbedding ..).eq, rank_unit_mul (uσ.map od), norm_hom]⟩
  obtain ⟨s, left⟩ := side c mg ug f (u · <| sub ·) i uσ (le_max_left _ A'.ncard)
  obtain ⟨t, right⟩ := side c' mh uh f' (v · <| sub' ·) j uτ (le_max_right A.ncard _)
  have mem {A : Set X.F} (fix : A ⊆ 𝒮) (t) : ∀ x ∈ A * M, ev t * moveHom odd x ∈ tens ((t * ·) '' A) M := forall_mem_image2.2 fun z m x n =>
    mem_tens.2 ⟨_, ⟨z, m, rfl⟩, x, n, by rw [move_scalar (fix m), map_mul, mul_assoc, show ev z = z from fix m _]; rfl⟩
  refine ⟨_, _, _, _, left, right, ?_⟩
  rw [(commute_evenEmbedding_oddEmbedding t τ).eq]
  exact shifts.twist odd _ _ (mem (sub.trans fix.1) s) fun x m => mem_of_eq_of_mem (commute_evenEmbedding_oddEmbedding t x).symm (mem (sub'.trans fix.2) t x m)

end Slight

end FormsAsCovers.Summit.Diagonal.Fibration.Square
