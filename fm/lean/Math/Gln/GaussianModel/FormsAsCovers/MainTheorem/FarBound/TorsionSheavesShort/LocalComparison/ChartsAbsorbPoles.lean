import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.Crosses

noncomputable section
namespace FormsAsCovers.Summit.Far.Boxes
open Filter Finset GaussianFoundations.Laurent Grand.Variety
open Grand.Limit (Divisors IsConvex)

variable {K F P I I' J : Type} [OpField K] [OpField F] [Consts K F] {S : Surface K F P} {e f g v t V : P → ℝ} {u : J → P → ℝ}

theorem exists_polytope [Fintype I] {y : P → ℝ} {a : I → P → ℝ} (le : ∃ M ≥ 0, ∀ p, y p ≤ M * (max (V p) 0 + ∑ i, max (a i p) 0)) :
    ∃ c > (0 : ℕ), ∀ p, (∀ s : Finset I, 0 < (c : ℝ)⁻¹ * y p - ∑ i ∈ s, a i p) → (c : ℝ)⁻¹ * y p ≤ V p := by
  obtain ⟨M, -, le⟩ := le
  obtain ⟨c, c0, big⟩ := (tendsto_natCast_atTop_atTop.eventually ((eventually_gt_atTop (0 : ℝ)).and (eventually_ge_atTop (2 * M)))).exists
  refine ⟨c, mod_cast c0, fun p all => ?_⟩
  have pos : 0 ≤ ∑ i, max (a i p) 0 := by positivity
  replace le := le p; replace all := all {i | 0 ≤ a i p}
  grw [(le_div_iff₀' two_pos).2 big, div_eq_mul_inv, mul_assoc, ← inv_mul_le_iff₀ c0] at le
  simp only [sum_filter, ← max_def'] at all
  grind

def Clears (U z : P → ℝ) (u : J → P → ℝ) (v t : P → ℝ) : Prop := ∀ᶠ c : ℕ in atTop, ∀ p, 0 < U p → 0 < z p →
  t p ∈ Set.Icc 0 (c * z p) ∧ 0 ≤ v p ∧ min (v p) (U p) ≤ c * z p ∧ ∀ j, U p ≤ c * (v p + u j p)

def Cuts (U z : P → ℝ) (φ : I → P → ℝ) (s : Finset I) : Prop := ∀ᶠ c : ℕ in atTop, ∀ p, 0 < U p → 0 < z p → ∀ i, 0 ≤ φ i p ∧ (i ∈ s → z p ≤ c * φ i p)

namespace Cross
variable (X : Cross S f)

def Divides (g v : P → ℝ) : Prop := ∃ c > (0 : ℕ), g ≤ c • (v + X.A)

structure Takes (φ : I → P → ℝ) (s : Finset I) (u : J → P → ℝ) (v t : P → ℝ) : Prop where
  clears : Clears X.U X.z u v t
  regular (i : I) : X.Divides 0 (φ i)
  nil : ∀ i ∈ s, X.Divides X.z (φ i)
  den : X.Divides 0 v
  kills (j : J) : X.Divides X.U (v + u j)

structure Within (Y : Cross S f) : Prop where
  band : Y.U = X.U
  fibre : Y.z = X.z
  poles : X.A ≤ Y.A

variable {X} {Y : Cross S f} {φ : I → P → ℝ} {s : Finset I}

theorem Takes.within (h : X.Takes φ s u v t) (k : X.Within Y) : Y.Takes φ s u v t :=
  have more {g v} (h : X.Divides g v) : Y.Divides g v := h.imp fun _ => .imp_right (·.trans (nsmul_le_nsmul_right (add_le_add le_rfl k.poles) _))
  ⟨k.band ▸ k.fibre ▸ h.1, (more <| h.2 ·), k.fibre ▸ (more <| h.3 · ·), more h.4, k.band ▸ (more <| h.5 ·)⟩

theorem poles_zero (X : Cross S f) {p} (a : 0 < X.U p) (b : 0 < X.z p) : X.A p = 0 := by have := congrFun X.apart p; dsimp at this; grind

variable (X) in
abbrev double : Cross S f := X.more X.mem X.nonneg fun _ => X.poles_zero

theorem within_double : X.Within X.double := ⟨rfl, rfl, le_add_of_nonneg_right X.nonneg⟩

theorem Divides.le (h : X.Divides 0 v) (p) : 0 ≤ v p + X.A p := let ⟨c, c0, le⟩ := h
  nonneg_of_mul_nonneg_right ((le p).trans_eq (nsmul_eq_mul c (v p + X.A p))) (Nat.cast_pos.2 c0)

theorem Takes.divides {w} {k : ℝ} (h : X.Takes φ s u v t) (regular : X.Divides 0 w) (le : ∀ p, (∀ i ∈ s, 0 < φ i p) → ∃ i ∈ s, φ i p ≤ k * max (w p) 0) : X.double.Divides X.z w := by
  choose! c _ nil using h.nil
  obtain ⟨n, big⟩ := exists_nat_gt ((s.sup c : ℕ) * (|k| + 1))
  refine ⟨n, Nat.cast_pos.1 (lt_of_le_of_lt (by positivity) big), fun p => ?_⟩
  have pos := regular.le p; have A0 : 0 ≤ X.A p := X.nonneg p
  obtain ⟨i, m, le⟩ : ∃ i ∈ s, φ i p ≤ |k| * (w p + X.A p) := by
    by_cases! all : ∀ i ∈ s, 0 < φ i p
    · exact (le p all).imp fun _ => .imp_right (·.trans (mul_le_mul (le_abs_self k) (max_le (le_add_of_nonneg_right A0) pos) (le_max_right ..) (abs_nonneg k)))
    exact all.imp fun _ => .imp_right (·.trans (by positivity))
  calc X.z p ≤ c i * (φ i p + X.A p) := (nil i m p).trans_eq (nsmul_eq_mul (c i) (φ i p + X.A p))
    _ ≤ (s.sup c : ℕ) * ((|k| + 1) * (w p + (X.A p + X.A p))) :=
      mul_le_mul (Nat.cast_le.2 (le_sup m)) (by linarith [mul_nonneg (abs_nonneg k) A0]) ((h.regular i).le p) (Nat.cast_nonneg _)
    _ ≤ n * (w p + (X.A p + X.A p)) := (mul_assoc ..).ge.trans (mul_le_mul_of_nonneg_right big.le (by linarith))
    _ = _ := (nsmul_eq_mul n (w p + (X.A p + X.A p))).symm

variable [Divisors P] [Fintype I] [Fintype I'] [Fintype J] (cone : ∀ {D}, IsConvex D ↔ D ∈ S.cone)
include cone

theorem exists_poles (clears : Clears X.U X.z u v t) (cuts : Cuts X.U X.z φ s) (concavity : IsConvex (-v) ∧ (∀ i, IsConvex (-φ i)) ∧ ∀ j, IsConvex (-u j)) : ∀ᶠ c : ℕ in atTop, ∃ A ∈ S.cone,
    0 ≤ A ∧ (∀ p, 0 < X.U p → 0 < X.z p → A p = 0) ∧ (∀ Y, X.Within Y → A ≤ Y.A → Y.Takes φ s u v t) ∧ ∀ 𝒞 : AddSubmonoid (P → ℝ), letI Has g v := (X.A + g - c • v)⁺ ∈ 𝒞
      (∀ i, Has 0 (φ i) ∧ Has X.z (φ i)) → Has 0 v → (∀ j, Has X.U (v + u j)) → A ∈ 𝒞 := by
  filter_upwards [clears, cuts, eventually_gt_atTop 0] with c a b c0
  let x : Option (I ⊕ s ⊕ J) → (P → ℝ) × (P → ℝ) := fun | none => (0, v) | some (.inl i) => (0, φ i) | some (.inr (.inl i)) => (X.z, φ i) | some (.inr (.inr j)) => (X.U, v + u j)
  have flat : ∀ i, X.A + (x i).1 ∈ S.cone ∧ IsConvex (-(x i).2) ∧ ∀ p, 0 < X.U p → 0 < X.z p → (x i).1 p ≤ c * (x i).2 p := by
    rintro (_ | i | i | j)
    exacts [⟨S.congr X.mem, concavity.1, fun p x y => mul_nonneg c.cast_nonneg (a p x y).2.1⟩, ⟨S.congr X.mem, concavity.2.1 i, fun p x y => mul_nonneg c.cast_nonneg (b p x y i).1⟩,
      ⟨S.congr X.fibre.1, concavity.2.1 i, fun p x y => (b p x y i).2 i.2⟩, ⟨S.congr X.band.1, neg_add v _ ▸ Divisors.add_mem concavity.1 (concavity.2.2 j), fun p x y => (a p x y).2.2.2 j⟩]
  refine ⟨∑ i, (X.A + (x i).1 - c • (x i).2)⁺, sum_mem fun i _ => S.sup_mem (S.congr (add_mem (flat i).1 (nsmul_mem (cone.1 (flat i).2.1) c))) (zero_mem _),
    sum_nonneg fun _ _ => posPart_nonneg _, fun p a b => (Finset.sum_apply ..).trans (sum_eq_zero fun i _ => max_eq_right ?_), fun Y k le => ?_, fun 𝒞 a b c => sum_mem ?_⟩
  · simpa [X.poles_zero a b] using (flat i).2.2 p a b
  · have key i : Y.Divides (x i).1 (x i).2 := ⟨c, c0, by
      have := sub_le_iff_le_add'.1 ((le_posPart _).trans ((single_le_sum (f := fun i => (X.A + (x i).1 - c • (x i).2)⁺) (fun _ _ => posPart_nonneg _) (mem_univ i)).trans le))
      rw [smul_add]; exact (le_of_add_le_of_nonneg_right this X.nonneg).trans (add_le_add le_rfl (le_self_nsmul Y.nonneg c0.ne'))⟩
    exact ⟨k.band ▸ k.fibre ▸ clears, fun i => key (some (.inl i)), fun i m => k.fibre ▸ key (some (.inr (.inl ⟨i, m⟩))), key none, fun j => k.band ▸ key (some (.inr (.inr j)))⟩
  rintro (_ | i | i | j) -; exacts [b, (a i).1, (a i).2, c j]

theorem Shares.exists_takes {R : Cross S e} {φ₀ : I' → P → ℝ} {s₀} (h : R.Shares X) (clears : Clears R.U R.z u v t ∧ Clears X.U X.z u v t) (cuts : Cuts R.U R.z φ₀ s₀ ∧ Cuts X.U X.z φ s)
    (concavity : IsConvex (-v) ∧ (∀ i, IsConvex (-φ₀ i)) ∧ ∀ j, IsConvex (-u j)) (own : ∀ i, IsConvex (-φ i)) (other : ∃ k : ℕ, ∀ p, 0 < X.U p → 0 < X.z p → R.z p = 0 ∧ ∀ i, -φ₀ i p ≤ k * X.z p) :
    ∃ R' X', R.Within R' ∧ X.Within X' ∧ R'.Shares X' ∧ R'.Takes φ₀ s₀ u v t ∧ X'.Takes φ s u v t ∧ ∀ 𝒞 : AddSubmonoid (P → ℝ), (∀ ⦃D E⦄, E ∈ 𝒞 → D ≤ E → D ∈ 𝒞) →
      R.A ∈ 𝒞 ∧ R.U ∈ 𝒞 ∧ R.z ∈ 𝒞 → |v| ∈ 𝒞 → (∀ i, |φ₀ i| ∈ 𝒞) → (∀ j, |u j| ∈ 𝒞) → R'.A ∈ 𝒞 := by
  obtain ⟨c, ⟨A, mA, A0, zero, takes, mem⟩, ⟨B, mB, B0, zero', takes', -⟩, far⟩ :=
    ((exists_poles cone clears.1 cuts.1 concavity).and ((exists_poles cone clears.2 cuts.2 ⟨concavity.1, own, concavity.2.2⟩).and clears.2)).exists
  obtain ⟨⟨k, other⟩, a, le⟩ := And.intro other h.le
  have bound {g v : P → ℝ} (k : ℕ) (l : ∀ p, 0 < X.U p → 0 < X.z p → g p - c * v p ≤ k * X.z p) : ∃ k : ℕ, ∀ p, 0 < X.U p → 0 < X.z p → (R.A + g - c • v)⁺ p ≤ k * X.z p :=
    ⟨a + k, fun p x y => max_le (by have := le p; simp [X.poles_zero x y] at this ⊢; linarith [l p x y]) (mul_nonneg (Nat.cast_nonneg _) y.le)⟩
  obtain ⟨n, vertical⟩ := mem ⟨⟨{D | ∃ k : ℕ, ∀ p, 0 < X.U p → 0 < X.z p → D p ≤ k * X.z p},
    fun ⟨a, x⟩ ⟨b, y⟩ => ⟨a + b, fun p u v => by rw [Nat.cast_add, add_mul]; exact add_le_add (x p u v) (y p u v)⟩⟩, 0, by simp⟩
    (fun i => by constructor <;> refine bound (c * k) fun p x y => ?_ <;> simpa [(other p x y).1, mul_assoc] using mul_le_mul_of_nonneg_left ((other p x y).2 i) c.cast_nonneg)
    (bound 0 fun p x y => by simpa using mul_nonneg c.cast_nonneg (far p x y).2.1) fun j => bound 0 fun p x y => by simpa [h.band] using (far p x y).2.2.2 j
  obtain ⟨E, mE, E0, off, shares⟩ := h.more mA A0 zero n vertical
  have first : R.Within (R.more mA A0 zero) := ⟨rfl, rfl, le_add_of_nonneg_right A0⟩
  have second : X.Within ((X.more mE E0 off).more mB B0 zero') := ⟨rfl, rfl, le_add_of_le_of_nonneg (le_add_of_nonneg_right E0) B0⟩
  refine ⟨_, _, first, second, ⟨h.band, h.same, h.fast, shares.le.imp fun _ l => l.trans (nsmul_le_nsmul_right (add_le_add (le_add_of_nonneg_right B0) le_rfl) _)⟩,
    takes _ first (le_add_of_nonneg_left R.nonneg), takes' _ second (le_add_of_nonneg_left (add_nonneg X.nonneg E0)), fun 𝒞 down old x y z => add_mem old.1 ?_⟩
  have key {g v : P → ℝ} (p : 0 ≤ g) (a : g ∈ 𝒞) (b : |v| ∈ 𝒞) : (R.A + g - c • v)⁺ ∈ 𝒞 := down (add_mem (add_mem old.1 a) (nsmul_mem b c)) <| sup_le
    (by rw [sub_eq_add_neg, ← smul_neg]; exact add_le_add le_rfl (nsmul_le_nsmul_right (neg_le_abs v) c)) (add_nonneg (add_nonneg R.nonneg p) (nsmul_nonneg (abs_nonneg v) c))
  exact mem 𝒞 (fun i => ⟨key le_rfl (zero_mem _) (y i), key R.z_nonneg old.2.2 (y i)⟩) (key le_rfl (zero_mem _) x) fun j => key R.U_nonneg old.2.1 (down (add_mem x (z j)) (abs_add_le ..))

end Cross
end FormsAsCovers.Summit.Far.Boxes
