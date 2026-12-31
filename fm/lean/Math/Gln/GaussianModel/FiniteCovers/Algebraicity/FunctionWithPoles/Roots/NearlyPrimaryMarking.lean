import Gln.GaussianModel.FiniteCovers.Algebraicity.FunctionWithPoles.Defs
import Gln.GaussianModel.FiniteCovers.Algebraicity.FunctionWithPoles.Roots.Chains

noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Roots
open Carrier Filter Index Model Model.Noise

variable {I : Index} {X : Primes} {T : Theory I X} {ε : I.K}

structure Fine (T : Theory I X) (ε : I.K) extends Leg T ε where
  le_ε : ℓ⁻¹ ≤ ε
  ε_le : ε ≤ 1000⁻¹

theorem card_pos : (0 : I.K) < Fintype.card X.G := Nat.cast_pos.2 Fintype.card_pos

namespace Fine
variable (L : Fine T ε) {x : I.K}

abbrev W := L.w + 3 * L.P ^ 3
def K₁ := T.piece L.B L.W 0 ((L.u + L.u') / 2)
abbrev K₂ := T.piece L.B (L.w + L.P ^ 4) 0 L.u'

abbrev big := PrimeSet.window L.P

abbrev marking₂ (p : I.P) (γ : Option X.G) (x : I.K) := T.marking₂ p γ (x / L.w).log

theorem sizes : 10 ≤ L.ℓ ∧ L.ℓ ≤ L.P ∧ L.P ≤ L.ℓ * L.P ∧ L.ℓ * L.P ≤ L.ℓ ^ 2 * L.P ∧ 10 * (L.ℓ ^ 2 * L.P) ≤ L.P ^ 3 ∧
    10 * L.P ^ 3 ≤ L.P ^ 4 ∧ 10 * L.P ^ 4 ≤ L.w ∧ 2⁻¹ < L.u ∧ L.u < L.u' ∧ L.P⁻¹ ≤ 10⁻¹ ∧ L.W = L.w + 3 * L.P ^ 3 := by
  have a := L.large_ℓ.ofNat_le 10
  have b := L.large_P.ofNat_le 10
  have := L.P_pos
  refine ⟨a, L.ℓ_le_P, by nlinarith, by gcongr; nlinarith, ?_, by rw [pow_succ' _ 3]; gcongr, mod_cast L.pow_le_w 10 4,
    by linarith [L.le_u, L.ε_le], by linarith [L.u_add_le, inv_pos.2 L.ℓ_pos], by gcongr, rfl⟩
  rw [pow_three]; gcongr; exact L.mild 2

theorem errors : 0 < ε * L.μ ∧ 1000 * (ε * L.μ) ≤ L.μ := by
  have := (inv_pos.2 L.ℓ_pos).trans_le L.le_μ
  exact ⟨mul_pos ((inv_pos.2 L.ℓ_pos).trans_le L.le_ε) this, by nlinarith [L.ε_le]⟩

theorem div_le (n : ℕ) {a} (h : L.ℓ ^ 3 ≤ a) : n / a ≤ ε * L.μ := by
  have := L.ℓ_pos
  calc _ ≤ L.ℓ / L.ℓ ^ 3 := by gcongr; exact L.large n
    _ = L.ℓ⁻¹ * L.ℓ⁻¹ := by field_simp
    _ ≤ _ := mul_le_mul L.le_ε L.le_μ (by positivity) (le_trans (by positivity) L.le_ε)

theorem smul_K₁ {c : I.Z} (h : c.size ≤ 2 * L.P ^ 3) : c • T.hat L.K₁ ≤ T.hat L.K₂ :=
  T.smul_hat_le (T.smul_piece_le _ _ (by linarith [L.sizes]) (by linarith [L.sizes]))

theorem le_K₁ {w u} (h : w ≤ L.W) (k : u ≤ L.u) : T.piece L.B w 0 u ≤ L.K₁ := T.piece_mono _ _ h (by linarith [L.sizes])

theorem K₁_le : L.K₁ ≤ T.gen.β L.W := by simpa [K₁] using T.piece_le L.B L.W 0 _

theorem gap_hat (p γ δ w u) : (T.marking₂ p γ δ).gap (T.loc.β w) (T.hat (T.piece L.B w 0 u)) = T.corank L.B w 0 u := by
  rw [← T.hat_beta, Rank.gap_of_ge _ (T.hat_mono (by simpa using T.piece_le L.B w 0 u)), T.dim_hat]
  simp [Pretheory.corank]

theorem corank_eq_gap (w u) : T.corank L.B w 0 u = T.rk.gap (T.gen.β w) (T.piece L.B w 0 u) := by simp [T.corank_eq]

theorem gap_K₁ : T.rk.gap (T.gen.β L.W) L.K₁ ≤ L.μ + 2 * (ε * L.μ) := by
  have s := L.sizes
  have h₁ := (T.rk.gap_mono le_rfl (sup_le_sup (β_mono (w' := L.w) (by linarith)) (L.le_K₁ le_rfl (by linarith)))).trans
    (L.narrow (w := L.W) ⟨by linarith, by linarith⟩)
  have h₂ := T.rk.gap_mono (le_refl (T.gen.β L.w)) (L.le_K₁ (w := L.w) (by linarith) le_rfl)
  have h₃ := L.div_le 1 (L.mild 3)
  rw [Nat.cast_one, one_div] at h₃
  linarith [T.rk.gap_triangle (T.gen.β L.W) (T.gen.β L.w ⊔ L.K₁) L.K₁, T.rk.gap_sup_le (T.gen.β L.w) L.K₁ L.K₁,
    T.rk.gap_self L.K₁, L.corank_le, L.corank_eq_gap L.w L.u]

theorem gap_hat_K₁ (p γ δ) : (T.marking₂ p γ δ).gap (T.loc.β L.W) (T.hat L.K₁) ≤ L.μ + 2 * (ε * L.μ) :=
  ((L.gap_hat ..).trans (L.corank_eq_gap ..)).trans_le L.gap_K₁

theorem ht_K₁ : T.Ht 0 L.K₁ (2 * L.μ) := (T.ht_piece ..).mono <| by
  set u := (L.u + L.u') / 2 with hu
  have h := T.height_le_corank L.B L.W 0 u
  rw [Marking.dvd_down] at h
  linarith [T.h1_nonneg L.B L.W u, mul_nonneg (by linarith [L.sizes] : 0 ≤ u) (T.corank_nonneg L.B L.W 0 u), L.errors,
    (L.corank_eq_gap L.W u).trans_le L.gap_K₁]

theorem two_mul_logU_le_logCard : 2 * I.logU ≤ L.big.logCard := by
  have := (div_lt_iff₀ L.P_pos).1 (L.slight_logU_div.lt_inv (.ofNat 4))
  linarith [PrimeSet.half_le_logCard L.large_P]

theorem not_few_big : ¬L.big.IsSparsePrimeSet := fun h => by
  have := L.big.few_iff_mul_logCard_le.1 h 1
  push_cast at this
  linarith [L.two_mul_logU_le_logCard, I.large_logU.pos]

theorem logU_le_log_add_logCard (a : I.K) : 0 + I.logU ≤ a.log + L.big.logCard := by
  have := a.mul_log_le_logU 1
  push_cast at this
  linarith [L.two_mul_logU_le_logCard, neg_abs_le a.log]

theorem typical {A} {Y : T.gen.Noise A} {H} (h : T.Ht 0 Y H) (x) : T.Typical L.big (x / L.w).log Y (T.hat Y) :=
  (h.vanish (L.logU_le_log_add_logCard _)).typical

theorem _root_.FiniteCoverTheory.DivisibilityMarkings.Roots.same {A} {Y : T.gen.Noise A} {s δ Z} (h : T.Typical s δ Y Z) :
    ∀ᶠ p in s.family.ae, ∀ γ, (T.marking₂ p γ δ).Same (T.hat Y) Z := h.same.mono fun _ k γ => k γ _ le_rfl

theorem _root_.FiniteCoverTheory.DivisibilityMarkings.Roots.gap_eq {A} {Y Y' : T.gen.Noise A} {s δ Z Z'} (h : T.Typical s δ Y Z) (k : T.Typical s δ Y' Z') :
    ∀ᶠ p in s.family.ae, ∀ γ, (T.marking₂ p γ δ).gap Z Z' = T.rk.gap Y Y' := by
  filter_upwards [same (h.sup k), same k] with p a b γ
  simp only [Rank.gap, ← (a γ).dim_eq, ← (b γ).dim_eq, T.dim_hat]

theorem narrow_at (x) {w} (h : w ∈ Set.Icc (L.w / 2) (2 * L.w)) : ∀ᶠ p in L.big.family.ae, ∀ γ,
    (L.marking₂ p γ x).gap (T.loc.β w) (T.loc.β (L.ℓ * L.P) ⊔ T.hat (T.piece L.B w 0 100⁻¹)) ≤ L.P⁻¹ :=
  (gap_eq (.β w) (.sup (.β _) (L.typical (T.ht_piece ..) x))).mono fun _ k γ => (k γ).trans_le (L.narrow h)

theorem smul_narrow (x) {w} (h : w ∈ Set.Icc (L.w / 2) (2 * L.w)) : ∀ᶠ p in L.big.family.ae, ∀ γ (c : I.Z),
    w + c.size ≤ L.w + L.P ^ 4 → (L.marking₂ p γ x).gap (c • T.loc.β w) (T.hat L.K₂) ≤
      (L.marking₂ p γ x).gap (c • T.loc.β (L.ℓ * L.P)) (T.hat L.K₂) + ε * L.μ / 2 := (L.narrow_at x h).mono fun p k γ c le => by
  set r := L.marking₂ p γ x
  have h₁ := (r.gap_smul_le _ _ c).trans (k γ)
  have h₂ : r.gap (c • T.hat (T.piece L.B w 0 100⁻¹)) (T.hat L.K₂) = 0 :=
    r.gap_of_le (T.smul_hat_le (T.smul_piece_le _ _ le (by linarith [L.sizes])))
  have h₃ := L.div_le 2 (L.mild 3)
  rw [Nat.cast_ofNat, div_eq_mul_inv] at h₃
  rw [Noise.smul_sup] at h₁
  exact ((r.gap_triangle ..).trans (add_le_add h₁ (r.gap_sup_le ..))).trans (by linarith)

def Onto (p : I.P) (x : I.K) : Prop := ∀ γ (c : I.Z), c ≠ 0 → c.size ≤ x / L.ℓ ^ 4 →
  L.μ - ε * L.μ ≤ (L.marking₂ p γ x).gap (c • T.loc.β (L.ℓ * L.P)) (T.hat L.K₂)

theorem div_pow_le (pos : 0 < x) (n : ℕ) : x / L.ℓ ^ n ≤ x := div_le_self pos.le (one_le_pow₀ L.large_ℓ.one_le)

theorem onto (pos : 0 < x) (le : x ≤ L.P ^ 3) : ∀ᶠ p in L.big.family.ae, L.Onto p x := by
  have s := L.sizes
  have := L.ℓ_pos; have := L.w_pos
  have s₁ := L.div_pow_le pos 4
  have s₂ : 0 < x / L.ℓ ^ 4 := by positivity
  set w := L.w + L.P ^ 4 - x / L.ℓ ^ 4 with hw
  filter_upwards [L.smul_narrow x (w := w) ⟨by linarith, by linarith⟩, L.big.ae_notMem L.not_few_big L.few] with p h free γ c ne size
  have h₁ := L.bezout_at (w := w) (w' := L.w + L.P ^ 4) (u := L.u') 0 ne (by linarith) (by linarith) (by linarith) (by linarith)
    free (div_pos pos L.w_pos)
  have h₂ : L.ℓ * (L.w + L.P ^ 4 - w) / L.w * ((x / L.w)⁻¹ + L.u'⁻¹) ≤ 2 / L.ℓ ^ 3 := by
    have : x / L.w ≤ L.u' := le_trans ((div_le_iff₀ L.w_pos).2 (by linarith)) (by linarith : 2⁻¹ ≤ L.u')
    rw [hw, sub_sub_cancel]
    calc _ ≤ L.ℓ * (x / L.ℓ ^ 4) / L.w * ((x / L.w)⁻¹ + (x / L.w)⁻¹) := by gcongr
      _ = _ := by field_simp; norm_num
  rw [zero_add] at h₁
  have h₃ := (T.gap_le_none p γ ..).trans (mul_le_mul_of_nonneg_left (h₁.trans h₂) card_pos.le)
  have h₄ := L.div_le (4 * Fintype.card X.G) le_rfl
  have h₅ : (L.marking₂ p γ x).gap (T.loc.β (L.w + L.P ^ 4)) (T.hat L.K₂) = L.μ := (L.gap_hat ..).trans L.corank_eq
  push_cast at h₄
  linear_combination h γ c (by linarith) + h₃ + h₄ / 2 - h₅ + (L.marking₂ p γ x).gap_self (T.hat L.K₂) +
    (L.marking₂ p γ x).gap_triangle (T.loc.β (L.w + L.P ^ 4)) (c • T.loc.β w ⊔ T.hat L.K₂) (T.hat L.K₂) +
    (L.marking₂ p γ x).gap_sup_le (c • T.loc.β w) (T.hat L.K₂) (T.hat L.K₂)

def Primary (p : I.P) (θ : I.K) : Prop :=
  ∀ γ x, 0 < x → x ≤ θ * L.P / L.ℓ → (L.marking₂ p γ x).gap (p.pow θ • T.loc.β L.w) (T.hat L.K₂) ≤ L.μ / 10

theorem most_primary {θ} (h : θ = 1 ∨ θ = L.P ^ 2) : L.big.family.Most (10 * Fintype.card X.G * ε) (L.Primary · θ) := by
  have n := card_pos (I := I) (X := X)
  have := L.w_pos
  refine (L.big.family.markov (a := L.μ / 10 / Fintype.card X.G) (fun _ _ => Rank.gap_nonneg ..)
    (div_pos (by linarith [L.errors]) n) ((L.primary h).trans_eq (by field_simp))).mono fun p _ k γ x pos le => ?_
  exact (T.image_mono _ _ _ _ (by rw [← div_div]; gcongr)).trans ((T.gap_le_none ..).trans ((le_div_iff₀' n).1 k))

theorem exists_quot (r : T.loc.Rank) {N : I.Z} {E} (ne : N ≠ 0) (size : N.size ≤ 2 * L.P ^ 3)
    (le : E ≤ T.loc.β (L.w + 5 * L.P ^ 3)) : ∃ Q : T.loc.Quot, Q.N = N ∧ E ≤ Q.R ∧ (∀ y ∈ T.hat L.K₁, y ∈ Q.ideal) ∧
      ∀ c : I.Z, c.size ≤ L.P ^ 3 → Q.image r c ≤ r.gap (c • T.loc.β L.w) (T.hat L.K₂) ∧
        r.gap (c • T.loc.β (L.ℓ * L.P)) (T.hat L.K₂) ≤
          Q.image r c + r.gap E (T.hat L.K₂) + r.gap (N • T.loc.β (L.w + 5 * L.P ^ 3)) (T.hat L.K₂) := by
  have s := L.sizes
  set C := T.loc.β (L.w + 5 * L.P ^ 3)
  let Q : T.loc.Quot := ⟨N, ne, E ⊔ T.hat L.K₂ ⊓ C⟩
  refine ⟨Q, rfl, le_sup_left, fun y m => Q.mem_ideal fun c (h : _ ≤ N.size) => mem_sup_right <| mem_inf.2
    ⟨L.smul_K₁ (h.trans size) (smul_mem_smul c m), smul_mem (T.hat_le_β L.K₁_le m) (by linarith)⟩, fun c h => ⟨?_, ?_⟩⟩
  · exact (Q.dim_le_gap r (Y := c • T.loc.β N.size) fun y a b => Q.mem_null (t := 0) <| mem_sup_left <| mem_sup_right <|
      mem_inf.2 ⟨b, smul_β_le (by linarith) a⟩).trans (r.gap_mono (smul_mono (β_mono (by linarith))) le_rfl)
  have h₁ := Q.dim_le_image r (Y := c • T.loc.β (L.ℓ * L.P)) (c := c) fun y m =>
    let ⟨z, k, e⟩ := mem_smul.1 m; ⟨_, z, k, by simp [e]⟩
  rw [Q.dim_eq r (sup_le le inf_le_right) (smul_β_le (by linarith))] at h₁
  refine ((r.gap_triangle ..).trans (add_le_add h₁ (r.gap_sup_le (E ⊔ T.hat L.K₂ ⊓ C) (N • C) _))).trans ?_
  linarith [r.gap_sup_le E (T.hat L.K₂ ⊓ C) (T.hat L.K₂), r.gap_of_le (inf_le_left : T.hat L.K₂ ⊓ C ≤ _)]

structure Wide (W : I.K) (K : T.gen.Noise (int I)) (Z : T.loc.Noise (int I)) : Prop where
  spans : T.Spans 0 (8 * L.μ * W / L.w) K Z
  gap : T.rk.gap (T.gen.β (L.W + W)) K ≤ L.μ + 2 * (ε * L.μ)
  ker {Q : T.loc.Quot} : (∀ y ∈ T.hat L.K₁, y ∈ Q.ideal) → ∀ y ∈ Z, y ∈ Q.ideal

theorem exists_wide {W} (le : L.w ≤ W) : ∃ K Z, L.Wide W K Z := by
  have s := L.sizes
  have := L.w_pos
  obtain ⟨u, size, gen⟩ := L.generates (w := L.W) ⟨by linarith, by linarith⟩
  have ne : u ≠ 0 := by rintro rfl; rw [Z.size_zero] at size; linarith
  have one : 1 ≤ W / L.w := (one_le_div this).2 le
  set k := (2 * (W / L.w)).ceil
  let K (k : I.N) := Noise.iSup (k + 1) fun j => u.npow j • L.K₁
  have mem {j k} (h : j ≤ k) : u.npow j • L.K₁ ≤ K k := Noise.le_iSup (fun j => u.npow j • L.K₁) (N.lt_add_one_iff.2 h)
  obtain ⟨A, f, Y, ht, eq⟩ := Pretheory.Spans.multiples L.ht_K₁ (k + 1) u.npow
  refine ⟨K k, _, ⟨A, f, Y, ht.mono ?_, eq⟩, ?_, fun {Q} h => Q.iSup_le_ideal fun j _ y m =>
    let ⟨z, m, e⟩ := mem_smul.1 m; e ▸ Q.ideal.smul_mem _ (h z m)⟩
  · rw [mul_div_assoc]; push_cast
    nlinarith [Index.K.ceil_lt_add_one (by linarith : 0 ≤ 2 * (W / L.w)), (by linarith [L.errors] : 0 ≤ L.μ)]
  have step (j : I.N) : T.rk.gap (T.gen.β (L.W + (j + 1).val * u.size)) (K (j + 1)) ≤
      T.rk.gap (T.gen.β (L.W + j.val * u.size)) (K j) + 0 := by
    have := mul_nonneg j.val_nonneg u.size_nonneg
    refine (T.rk.gap_mono ?_ ?_).trans <| (T.rk.gap_sup_sup _ L.K₁ _ L.K₁).trans <|
      add_le_add (T.rk.gap_smul_le _ _ u) (T.rk.gap_self _).le
    · exact (β_le_smul_sup ne (by push_cast; linarith) (by linarith)).trans <| sup_le le_sup_left <| gen.trans <|
        sup_le_sup (smul_mono (β_mono (by linarith))) (L.le_K₁ le_rfl (by linarith))
    · refine sup_le ((smul_iSup u).trans_le (Noise.iSup_le fun i lt => ?_)) (by simpa using mem (j := 0) (by simp))
      rw [← mul_smul, mul_comm, ← Z.npow_succ]; exact mem (N.add_one_le_iff.2 lt)
  have h := k.le_add_mul (fun j => T.rk.gap (T.gen.β (L.W + j.val * u.size)) (K j)) fun j _ => step j
  simp only [N.val_zero, zero_mul, mul_zero, add_zero] at h
  refine (T.rk.gap_mono (β_mono ?_) le_rfl).trans <| h.trans <|
    (T.rk.gap_mono le_rfl (by simpa using mem (j := 0) le_rfl)).trans L.gap_K₁
  calc _ = L.W + 2 * (W / L.w) * (L.w / 2) := by field_simp
    _ ≤ _ := by gcongr; exacts [k.val_nonneg, Index.K.le_ceil _, by linarith]

end Fine
end FiniteCoverTheory.DivisibilityMarkings.Roots
