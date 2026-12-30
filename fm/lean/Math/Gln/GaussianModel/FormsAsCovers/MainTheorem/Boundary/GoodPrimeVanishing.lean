import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.WeakLimitNorm
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.BoundaryDecomposition
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Hecke.VanishingOperators

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Boundary
open CategoryTheory RamanujanBound Transport Filter Topology Fibres FormsAsCovers.Tests FormsAsCovers.Tests.Sheaves
open Grand.Limit (Divisors IsConvex majorant)
open Hecke (Killed Above Always supportFrameCostConst points sized nefs dead)
open FormsAsCovers.Tests.Space (polar sup_div)
open FormsAsCovers.Tests.Cox (ob)
open Period.Local (euler)

variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] (X : Summit.Model P d) (B : (convex P).Convex) (Z : P → ℝ) (L : List (P → ℝ)) (R : ℝ)

variable {X} in
noncomputable def pointed {H} {Y : X.Over} (N : ℕ) (E : Y.Cx H) : Operator P →ₗ[ℝ] ℝ :=
  .proj (ob E) ∘ₗ (theory H Y).op (points N L) ∘ₗ .proj euler ∘ₗ .proj (φ := fun T : Sheaves P => (T.Ob → ℝ) → T.Ob → ℝ) (theory H Y)

def VanishesOn (u : P → ℝ) (Φ : Operator P) : Prop := ∀ᶠ H in polars P, X.IsBig H.1 → ∀ ⦃b g : Deg H⦄, b.1 = B → g.1 = u → Always X b R fun N h Y _ E ε =>
  Dom (X.self.all.rich H) ((80 * supportFrameCostConst d)⁻¹ • h) g → (theory H Y).Kills (N • Z) (ob E) → Killed g E → |pointed L N E Φ| ≤ ε

def Mimics (H : (convex P).Convex) (D : P → ℝ) (Φ : Operator P) (a : ℝ) : Prop := ∀ Y : X.Over, letI T := theory H Y
  ∃ s, T.IsTest (T.LiesOn Z) a s ∧ ∀ M, T.LiesOn Z M → T.LiesOn D M → Φ T euler M = s M

def NearlyNullOnCover (u : P → ℝ) (Φ : Operator P) : Prop := ∃ (S : ℕ → List (P → ℝ)) (Ψ : ℕ → (P → ℝ) → Operator P),
  (∀ n : ℕ, Covers X B u (1 / (n + 1)) (S n) ∧ ∀ D ∈ S n, Ψ n D ∈ Hecke.dead X B Z L) ∧
    ∀ᶠ H in polars P, ∀ ε > 0, ∀ᶠ n in atTop, ∀ D ∈ S n, Mimics X Z H D (Φ - Ψ n D) ε

variable {X B Z L R} {u u' : P → ℝ} {Φ Φ' : Operator P}

theorem NearlyNullOnCover.mono (f : NearlyNullOnCover X B Z L u Φ) (l : u' ≤ u) : NearlyNullOnCover X B Z L u' Φ :=
  let ⟨S, Ψ, a, b⟩ := f; ⟨S, Ψ, fun n => ⟨(a n).1.mono l le_rfl, (a n).2⟩, b⟩

open Classical in
theorem NearlyNullOnCover.add : NearlyNullOnCover X B Z L u Φ → NearlyNullOnCover X B Z L u' Φ → NearlyNullOnCover X B Z L (u + u') Φ := by
  rintro ⟨S, Ψ, a, b⟩ ⟨S', Ψ', a', b'⟩
  refine ⟨fun n => S (2 * n + 1) ++ S' (2 * n + 1), fun n D => if D ∈ S (2 * n + 1) then Ψ (2 * n + 1) D else Ψ' (2 * n + 1) D,
    fun n => ⟨((a _).1.add (a' _).1).mono le_rfl (le_of_eq (by push_cast; field_simp; ring)), fun D m => ?_⟩, ?_⟩
  · dsimp only; split_ifs with i; exacts [(a _).2 D i, (a' _).2 D ((List.mem_append.1 m).resolve_left i)]
  filter_upwards [b, b'] with H b b' ε p
  filter_upwards [(tendsto_atTop_mono (g := fun n : ℕ => 2 * n + 1) (by grind) tendsto_id).eventually ((b ε p).and (b' ε p))] with n k D m
  split_ifs with i; exacts [k.1 D i, k.2 D ((List.mem_append.1 m).resolve_left i)]

theorem NearlyNullOnCover.congr (f : NearlyNullOnCover X B Z L u Φ) (e : ∀ᶠ H in polars P, ∀ (Y : X.Over) M, (theory H Y).LiesOn Z M → Φ' _ euler M = Φ _ euler M) : NearlyNullOnCover X B Z L u Φ' := by
  obtain ⟨S, Ψ, a, b⟩ := f
  refine ⟨S, Ψ, a, ?_⟩
  filter_upwards [b, e] with H b e ε p
  exact (b ε p).mono fun n k D m Y => (k D m Y).imp fun s => .imp_right fun k M x y => (congrArg (· - _) (e Y M x)).trans (k M x y)

theorem share_kills {H} {Y : X.Over} {σ} {E I : Y.Cx H} {h g C c} (s : IsShare σ E I h C c (Y.all.rich H)) (e : g.1 = u) (p : 0 ≤ u)
    (small : Dom (X.self.all.rich H) ((20 * C)⁻¹ • h) g) : (theory H Y).Kills u (ob E) → (theory H Y).Kills u (ob I) := by
  subst e
  have k (E : Y.Cx H) : (theory H Y).Kills g.1 (ob E) ↔ Killed g E := (Y.all.cox H).killed_ord (g := g) p
  rw [k, k]; exact s.4 (by rwa [Cox.form_g])

set_option maxHeartbeats 1600000 in
theorem NearlyNullOnCover.vanishes (f : NearlyNullOnCover X B Z L u Φ) (theta : X.HasTheta B) (B0 : 0 ≤ B.1) (du : u ∈ (convex P).Div) (u0 : 0 ≤ u) (Z0 : 0 ≤ Z) (R0 : 0 < R)
    (small : (convex P).Dominates ((R / (20 * supportFrameCostConst d)) • B.1) Z) (lines : ∀ υ ∈ L, υ ⊔ 0 ∈ Deg B)
    (bound : ∀ᶠ H in polars P, ∃ a, Mimics X Z H Z Φ a) : VanishesOn X B Z L R u Φ := by
  obtain ⟨S, Ψ, cover, near⟩ := f
  filter_upwards [eventually_le theta B0 B.2 du u0 fun n => (cover n).1, near, bound, polars_mem small.div,
    eventually_countable_forall.2 fun n => (S n).finite_toSet.eventually_all.2 (cover n).2]
    with H main near ⟨c, bound⟩ mZ null big b g eb eg ω lim ε ε0
  have C1 := Hecke.one_le_supportFrameCostConst d
  have nb : b ∈ nefs H := by have := B.2; rw [← eb] at this; exact this
  have scaled {x : ℝ} {v : Deg H} {N h} (a : Above b R N h) (p : 0 ≤ x) (k : (convex P).Dominates (x • B.1) v) := a.dom (Y := X.self) (G := v) R0 p
    (show IsConvex (x • b.1 + v.1) ∧ IsConvex (x • b.1 - v.1) from eb ▸ And.intro k.1 k.2)
  obtain ⟨κ, κ0, norm⟩ : ∃ κ ≥ 0, ∀ ⦃N h⦄, Above b R N h → ∀ ⦃Y : X.Over⦄ ⦃a s⦄, (theory H Y).IsTest ((theory H Y).LiesOn Z) a s →
      (theory H Y).Additive ((theory H Y).LiesOn Z) ((theory H Y).op (points N L) s) ∧
        ∀ I, (theory H Y).LiesOn Z (ob I) → |(theory H Y).op (points N L) s (ob I)| ≤ κ * a * size h I := by
    obtain ⟨κ, κ0, k⟩ := Hecke.exists_points (X := X) (Z := Z) lines eb R0
    refine ⟨κ, κ0, fun N h above Y a s t => ?_⟩
    replace k := k above (above.ample nb R0) t
    exact ⟨k.1, fun I m => (k.le m).trans_eq (congrArg _ Hecke.size_out)⟩
  obtain ⟨a, a0, la⟩ := exists_pos_mul_lt (half_pos ε0) (290 * supportFrameCostConst d ^ 4 * κ)
  obtain ⟨n, ⟨η, η0, main⟩, near⟩ := ((main big eb eg R R0 lim (κ * c) _ (half_pos ε0)).and (near a a0)).exists
  filter_upwards [main, (S n).finite_toSet.eventually_all.2 fun D m => null n D m big eb R R0 (lastPiecesConstCost (supportFrameCostConst d)) (by unfold lastPiecesConstCost; positivity) 1 lim η η0]
    with N main null h above Y σ E m r fine mod dg kZ kg
  have kills {I c} (s : IsShare σ E I h (supportFrameCostConst d) c (Y.all.rich H)) : (theory H Y).Kills (N • Z) (ob I) :=
    share_kills (g := N • ⟨Z, mZ⟩) s rfl (nsmul_nonneg Z0 N)
      ((scaled (v := ⟨Z, mZ⟩) above (by positivity) small).of_le (above.ample nb R0).nef (by field_simp; rfl)) kZ
  have on {I c} (s) : (theory H Y).LiesOn Z (ob I) := ⟨N, Nat.cast_smul_eq_nsmul ℝ N Z ▸ kills (c := c) s⟩
  obtain ⟨s, t, e⟩ := bound Y
  have eq {I} (l : (theory H Y).LiesOn Z (ob I)) : pointed L N I Φ = _ := (thick_liesOn Z).op_congr (fun M m => e M m m) _ l
  have := t.nonneg; have := (size_nonneg ..).trans mod.1
  refine (main (τ := (pointed L N · Φ)) above dg r.toIsFrame fine.regular mod kg ⟨by positivity, fun I J T x i j => ?_, fun I i => eq (on i) ▸ (norm above t).2 I (on i)⟩
    (κ * a) (by positivity) fun D mem G I eG i angles k => ?_).trans (by grw [mod.1, ← mul_assoc _ κ, la, ← add_mul, add_halves])
  · have y : (theory H Y).LiesOn Z (ob J) := let ⟨a, k⟩ := on i; let ⟨b, l⟩ := on j
      ⟨a + b, by simpa [add_smul] using (theory H Y).kills_ext (Cox.ext_ob_iff_isExt.2 x) (smul_nonneg a.cast_nonneg Z0) (smul_nonneg b.cast_nonneg Z0) k l⟩
    rw [eq y, eq (on i), eq (on j)]
    exact (norm above t).1 (Cox.ext_ob_iff_isExt.2 x) (on i) y (on j)
  obtain ⟨s, t, e⟩ := near D mem Y
  have eq : pointed L N I (Φ - Ψ n D) = _ := ((thick_liesOn Z).and (thick_liesOn D)).op_congr (fun M m => e M m.1 m.2) _
    ⟨on i, eG ▸ Hecke.killed_liesOn (eG ▸ ((cover n).1.1 D mem).1) k⟩
  grw [← sub_add_cancel Φ (Ψ n D), map_add, abs_add_le, eq, (norm above t).2 I (on i), show |pointed L N I _| ≤ _ from null D mem above r fine mod i angles ((one_nsmul (N • Z)).symm ▸ kills i)]

end FormsAsCovers.Summit.Boundary
