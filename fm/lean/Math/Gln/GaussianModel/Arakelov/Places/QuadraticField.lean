import Gln.GaussianModel.Arakelov.Places.AbsoluteValueScaling

noncomputable section
namespace Arakelov.Places
open GaussianFoundations GaussianFoundations.Places Filter Topology MeasureTheory GaussianVarieties Setting Ground RankTwoForms.Planes NumberField
open GaussianVarieties.Pascal (num num_mul num_add num_one num_congr galOf)
open GaussianFoundations.Motives (GalQ IsFrobenius)
open Maass.AllFields (SizeOn)
variable {m c : ℕ} {α : Qbar} {ℓ : Nat.Primes}

theorem integral_root (root : α * (m - α) = c) : IsIntegral ℤ α :=
  ⟨.X ^ 2 - .C (m : ℤ) * .X + .C (c : ℤ), by monicity!, by simp [Polynomial.eval₂_sub]; linear_combination -root⟩

theorem frobenius_root (root : α * (m - α) = c) (inert : ∀ x : ZMod ℓ, x * (m - x) ≠ c) {σ : GalQ} : IsFrobenius ℓ σ → σ α = m - α
  | ⟨𝔭, prime, mem, frob⟩ => by
    have h := congrArg σ root
    simp only [map_mul, map_sub, map_natCast] at h
    refine sub_eq_zero.1 ((mul_eq_zero.1 (by linear_combination root - h : (σ α - α) * _ = 0)).resolve_left fun fix => ?_)
    have := Fact.mk ℓ.2
    let a : 𝓞 Qbar := ⟨α, integral_root root⟩
    obtain ⟨K, _, φ, ker⟩ : ∃ (K : Type) (_ : Field K) (φ : 𝓞 Qbar →+* K), ∀ x ∈ 𝔭, φ x = 0 := ⟨𝔭.ResidueField, _, algebraMap _ _, by simp⟩
    have : CharP K ℓ := (CharP.charP_iff_prime_eq_zero ℓ.2).2 (by simpa using ker _ mem)
    replace frob := ker _ (frob a)
    rw [show σ • a = a from RingOfIntegers.ext (sub_eq_zero.1 fix), map_sub, map_pow, sub_eq_zero] at frob
    obtain ⟨n, e⟩ := (mem_bot_iff_intCast ℓ K).1 ((Subfield.mem_bot_iff_pow_eq_self K ℓ).2 frob.symm)
    exact inert n ((ZMod.castHom dvd_rfl K).injective (by
      simpa only [map_mul, map_sub, map_natCast, map_intCast, e] using congrArg φ (show a * (m - a) = c from RingOfIntegers.ext root)))

theorem exists_inert (ne : (m : ZMod ℓ) ≠ 0) : ∃ c : ZMod ℓ, ∀ x, x * (m - x) ≠ c := by
  have := Fact.mk ℓ.2
  by_contra! h; exact ne (Finite.injective_iff_surjective.2 h (by simp))

variable [Ground] {s : Option Nat.Primes} {v : L.Place}

theorem size_root (root : α * (m - α) = c) (pos : 0 < m) : matrices.size α ≤ Real.log (m + c) • spot none := by
  obtain ⟨n, mem⟩ := Motives.Fields.exists_mem_layer α
  obtain ⟨K, _, _, e, y, rfl⟩ : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (e : K →+* Qbar) (y : K), e y = α :=
    ⟨Motives.Fields.layer n, _, inferInstance, algebraMap _ _, ⟨α, mem⟩, rfl⟩
  replace root : y * (m - y) = c := e.injective (by simpa)
  have one : (1 : ℝ) ≤ m + c := mod_cast (by omega)
  have le : house y ≤ m + c := (canonicalEmbedding.norm_le_iff ..).2 fun φ => by
    have := congrArg (‖φ ·‖) root; have l := norm_sub_norm_le (φ y) m
    simp [norm_sub_rev (φ y)] at this l; by_contra! n; nlinarith [c.cast_nonneg (α := ℝ)]
  refine (matrices.size_le_house e ⟨.X ^ 2 - .C (m : ℤ) * .X + .C (c : ℤ), by monicity!, by simp [Polynomial.eval₂_sub]; linear_combination -root⟩).trans
    fun z => mul_le_mul_of_nonneg_right ?_ (spot_nonneg none z)
  obtain z | p := (house_nonneg y).eq_or_lt; exacts [by simpa [← z] using Real.log_nonneg one, Real.log_le_log p le]

theorem exists_equation (ne : s ≠ ℓ) : ∃ (m c : ℕ) (a b C : ℝ), 0 < m ∧ (∀ x : ZMod ℓ, x * (m - x) ≠ c) ∧ a + 4 * b + 2 * C + 16 ≤ 0 ∧ 0 ≤ C ∧ ∀ z, (spot s).1 z ≠ 0 →
    (matrices.size c).1 z ≤ a * (spot s).1 z ∧ (matrices.size (m : Qbar)⁻¹).1 z ≤ b * (spot s).1 z ∧ Real.log (m + c) * (spot none).1 z ≤ C * (spot s).1 z := by
  have := Fact.mk ℓ.2
  have nat (c : ℕ) : matrices.size c ≤ Real.log c • spot none := by simpa using! matrices.size_int_le c
  have unit {p : Nat.Primes} (ne : p ≠ ℓ) (k) : ((p : ℕ) ^ k : ZMod ℓ) ≠ 0 :=
    pow_ne_zero _ fun h => ne (Subtype.ext ((Nat.prime_dvd_prime_iff_eq ℓ.2 p.2).1 ((ZMod.natCast_eq_zero_iff ..).1 h)).symm)
  have power (p : Nat.Primes) (k : ℕ) : matrices.size ((p : ℕ) ^ k : ℚ) = (k * Real.log p) • (spot none - spot p) := by
    rw [size_pow (mod_cast p.2.ne_zero), Rat.cast_natCast, matrices.size_prime, smul_smul]; rfl
  have large (p : Nat.Primes) (C : ℝ) : ∃ k : ℕ, C ≤ k * Real.log p := (exists_nat_ge _).imp fun _ => (div_le_iff₀ (Real.log_pos (mod_cast p.2.one_lt))).1
  obtain _ | p := s
  · obtain ⟨p, ne⟩ := exists_ne ℓ; obtain ⟨k, big⟩ := large p (2 * Real.log ℓ + 10)
    obtain ⟨c, inert⟩ := exists_inert (m := p ^ k) (mod_cast unit ne k)
    have pos := pow_pos p.2.pos k; have z := Real.log_natCast_nonneg ℓ
    refine ⟨p ^ k, c.val, Real.log ℓ, -(k * Real.log p), Real.log ℓ + k * Real.log p, pos, by simpa using inert, by linarith, by linarith, fun z m => ⟨?_, ?_, ?_⟩⟩
    · exact (nat _ z).trans (mul_le_mul_of_nonneg_right (Real.log_le_log (mod_cast ZMod.val_pos.2 (by simpa using (inert 0).symm)) (mod_cast c.val_le)) (spot_nonneg _ z))
    · have := matrices.size_rat_inv ((p : ℕ) ^ k); rw [power] at this; push_cast at this ⊢; rw [this]
      change -(_ * ((spot none).1 z - (spot p).1 z)) ≤ _; simp [spot_apply m p]
    refine mul_le_mul_of_nonneg_right ?_ (spot_nonneg _ z)
    rw [← Real.log_pow, ← Real.log_mul (mod_cast ℓ.2.ne_zero) (mod_cast pos.ne')]
    exact Real.log_le_log (by positivity) (mod_cast (by nlinarith [c.val_lt, ℓ.2.pos]))
  obtain ⟨k, big⟩ := large p 16; obtain ⟨c, inert⟩ := exists_inert (ℓ := ℓ) (m := 1) (by simp)
  obtain ⟨d, e⟩ := ZMod.natCast_zmod_surjective (c / (p.1 : ZMod ℓ) ^ k)
  rw [← (eq_div_iff (unit (by simpa using ne) k)).1 e] at inert
  refine ⟨1, d * p ^ k, -(k * Real.log p), 0, 0, one_pos, mod_cast inert, by linarith, le_rfl, fun z m => ⟨?_, by simp, by simp [spot_apply m none]⟩⟩
  have := matrices.size_rat_mul (a := d) (b := (p : ℕ) ^ k) (Nat.cast_ne_zero.2 fun h => inert 0 (by simp [h])) (by simp [p.2.ne_zero])
  rw [power] at this; push_cast at this ⊢; rw [this]
  refine (add_le_add (nat d z) le_rfl).trans ?_
  change _ * (spot none).1 z + _ * ((spot none).1 z - (spot p).1 z) ≤ _; simp [spot_apply m none]

theorem r_num_or (o : Over s v) {x y : τ → Qbar} (a : Adm x) (b : Adm y) (e : ∀ i, x i * y i = 1) (t) :
    (powers o).r t (num matrices x) ≤ 0 ∨ (powers o).r (-t) (num matrices y) ≤ 0 := by
  have := (powers o).r_add_inv_le ⟨num matrices x, num matrices y, by simp [← num_mul a b, e, num_one], by simp [← num_mul b a, mul_comm (y _), e, num_one]⟩ t
  have lies : On ∅ (Maass.Reduction.ValuationRanks.Valuations.poles (val v) ((powers o t)⁻¹ • num matrices x).graph) := by
    rw [scalar_smul]; exact Class.comap _ (on_val v (Class.HasMap.comp ((powers o t)⁻¹).2 (Frame.on_scalar _ a)))
  obtain h | h := GaussianVarieties.Pascal.eq_bot_or_top lies
  exacts [.inl ((congrArg rk h).trans_le (by simp)), .inr (by simpa [show (powers o).r t (num matrices x) = 1 from (congrArg rk h).trans (by simp)] using this)]

theorem exists_quadratic (ne : s ≠ ℓ) : ∃ ρ : Qbar, ρ ≠ 0 ∧ (∀ σ : GalQ, IsFrobenius ℓ σ → σ ρ = ρ⁻¹) ∧
    ∀ {v} (o : Over s v), (powers o).r 11 (num matrices (ρ ^ τ.N ·)) ≤ 0 ∨ (powers o).r 11 (num matrices (ρ⁻¹ ^ τ.N ·)) ≤ 0 := by
  obtain ⟨m, c, a, b, C, pos, inert, small, C0, size⟩ := exists_equation ne
  obtain ⟨α, root⟩ : ∃ α : Qbar, α * (m - α) = c := let ⟨x, e⟩ := IsAlgClosed.exists_eq_mul_self (m ^ 2 / 4 - c : Qbar); ⟨m / 2 + x, by linear_combination e⟩
  obtain ⟨n, n'⟩ := mul_ne_zero_iff.1 (root.trans_ne (Nat.cast_ne_zero.2 fun h => inert 0 (by simp [h])))
  have ne := div_ne_zero n n'
  refine ⟨α / (m - α), ne, fun σ h => by simp [frobenius_root root inert h], fun {v} o => ?_⟩
  have unit : (Width.N τ).Ratio τ.N 1 := by simpa using! (Width.N τ).ratio_scale
  have times (k : ℕ) : (Width.N τ).Ratio (k * τ.N ·) k := by simpa [Width.Ratio, mul_div_assoc] using Tendsto.const_mul (k : ℝ) unit
  have adm (ρ : Qbar) : Adm (ρ ^ τ.N ·) := .pow ρ (.of_ratio unit)
  refine (r_num_or o (adm _) (adm (α / (m - α))⁻¹) (by simp [-inv_div, ne]) 11).imp_right fun p =>
    (r_num_or o (adm _) (adm (α / (m - α))) (by simp [-inv_div, ne]) 11).resolve_right fun q => ?_
  obtain ⟨β, sum⟩ : ∃ β, m - α = β := ⟨_, rfl⟩
  have root' : β * (m - β) = c := by rw [← root, ← sum]; ring
  have half {α β : Qbar} (h : α * (m - α) = c) (k : β * (m - β) = c) (p : (powers o).r (-11) (num matrices ((α / β) ^ τ.N ·)) ≤ 0) (e : ℕ) (l : e ≤ 1) :
      let x i := (∑ j ∈ .range (2 * τ.N i + e), β ^ j * α ^ (2 * τ.N i - j) * ((4 * τ.N i).choose j : Qbar)) * (c : Qbar) ^ τ.N i * (m : Qbar)⁻¹ ^ (4 * τ.N i) * (α / β) ^ τ.N i
      Adm x ∧ (powers o).r 1 (num matrices x) ≤ 0 := by
    have bound {α : Qbar} (h : α * (m - α) = c) {z} (m : (spot s).1 z ≠ 0) : (matrices.size α ⊔ 0).1 z ≤ C * (spot s).1 z :=
      max_le ((size_root h pos z).trans (size z m).2.2) (mul_nonneg C0 (spot_nonneg s z))
    have both (j : τ → ℕ) (l : ∀ᶠ i in τ.𝒰, j i ≤ 2 * τ.N i) : matrices.SizeAt (spot s) ((2 * C) • spot s) fun i => β ^ j i * α ^ (2 * τ.N i - j i) := by
      obtain ⟨t, r⟩ := ((Short.of_ratio (times 2)).mono l).exists_ratio
      have r' : (Width.N τ).Ratio (fun i => 2 * τ.N i - j i) (2 - t) := (Tendsto.sub (times 2) r).congr' (l.mono fun i l => by simp only [Nat.cast_sub l, sub_div])
      exact ((SizeOn.pow β r).mul (.pow α r')).mono_on le_rfl fun z m => (add_le_add (mul_le_mul_of_nonneg_left (le_sup_left.trans (bound k m)) (Width.ratio_nonneg _ r))
        (mul_le_mul_of_nonneg_left (le_sup_left.trans (bound h m)) (Width.ratio_nonneg _ r'))).trans_eq (show _ = 2 * C * (spot s).1 z by ring)
    have A := SumClosed.long_sum (P := matrices.SizeAt (spot s) _) (s := fun i => .range (2 * τ.N i + e))
      (f := fun i j => β ^ j * α ^ (2 * τ.N i - j) * ((4 * τ.N i).choose j : Qbar))
      (((Width.N τ).times 3).poly.mono (.of_forall fun i => by have : 0 < τ.N i := (Width.N τ).pos i; change _ ≤ 3 * τ.N i; simp; omega)) fun x h =>
        let ⟨j, e⟩ := h.choice; SumClosed.congr ((both j (e.mono fun _ h => by have := Finset.mem_range.1 h.1; omega)).mul (.choose (times 4) (.of_forall fun _ => le_rfl) j)) (e.mono fun _ => And.right)
    replace A := (SizeOn.mul A (.pow c unit)).mul (.pow (m : Qbar)⁻¹ (times 4))
    refine ⟨A.adm.mul (adm _), ?_⟩
    rw [num_mul A.adm (adm _)]
    refine (r_mul o (r_num (e := 12) o A fun z m => ?_) p (by norm_num)).trans (by simp)
    have p : 0 ≤ (spot s).1 z := spot_nonneg s z; have p' : 0 ≤ (spot none).1 z := spot_nonneg _ z
    have l : (spot none).1 z ≤ (spot s).1 z := by rw [spot_apply m]; split <;> simp [p]
    change _ * (spot s).1 z + _ * (spot none).1 z + _ * (matrices.size _).1 z + _ * (matrices.size _).1 z ≤ _
    grw [l, (size z m).1, (size z m).2.1, Real.log_le_sub_one_of_pos two_pos]; push_cast; nlinarith
  rw [sum] at p q n'; rw [inv_div] at p
  obtain ⟨x, hx⟩ := half root root' q 1 le_rfl; obtain ⟨y, hy⟩ := half root' root p 0 (by simp)
  have := ((powers o).r_add ..).trans (add_le_add hx hy)
  rw [← num_add x y, num_congr (y := fun _ => 1) (x.add y) (.of_forall fun i => ?_), num_one] at this
  · linarith [show 1 ≤ (powers o).r 1 (1 : L.Map Unit Unit) from Maass.Reduction.ValuationRanks.Valuations.Powers.LiesIn.one.one_le one_pos]
  generalize τ.N i = N
  have term {α β : Qbar} (n : β ≠ 0) (h : α * β = c) {e} (l : e ≤ 1) (w) : (∑ j ∈ .range (2 * N + e), β ^ j * α ^ (2 * N - j) * ((4 * N).choose j : Qbar)) * (c : Qbar) ^ N * w * (α / β) ^ N =
      (∑ j ∈ .range (2 * N + e), β ^ j * α ^ (4 * N - j) * ((4 * N).choose j : Qbar)) * w := by
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j m => by
      rw [show 4 * N - j = 2 * N - j + N + N by have := Finset.mem_range.1 m; omega, ← h, div_pow, mul_pow, pow_add, pow_add]; field_simp
  rw [term n' (sum ▸ root) le_rfl, term n ((mul_comm ..).trans (sum ▸ root)) (by simp), ← add_mul, inv_pow, mul_inv_eq_one₀ (by simp [pos.ne']), eq_add_of_sub_eq sum, add_pow,
    show 4 * N + 1 = 2 * N + 1 + (2 * N + 0) by ring, Finset.sum_range_add _ (2 * N + 1), ← Finset.sum_range_reflect _ (2 * N + 0)]
  refine congrArg _ (Finset.sum_congr rfl fun j m => ?_)
  have := Finset.mem_range.1 m
  rw [mul_comm (α ^ _), ← Nat.choose_symm (by omega)]; congr 2 <;> [skip; skip; skip] <;> first | omega | (congr 1; omega)

theorem ae_not_frobenius (ne : s ≠ ℓ) : ∀ᵐ v, Over s v → ∀ z, Fixes z v → modulus z = ℓ → ¬IsFrobenius ℓ (galOf z)⁻¹ := by
  have key {ρ : Qbar} (n : ρ ≠ 0) : ∀ᵐ v, ∀ (o : Over s v) z, Fixes z v → modulus z = ℓ → gal z ρ = ρ⁻¹ → ¬(powers o).r 11 (num matrices (ρ⁻¹ ^ τ.N ·)) ≤ 0 := by
    obtain ⟨m⟩ := nonempty_markers s n Set.countable_empty
    obtain ⟨q, eq⟩ : ∃ q : ℕ+, (q : ℕ) = ℓ := ⟨⟨ℓ, ℓ.2.pos⟩, rfl⟩
    filter_upwards [m.late (.N τ) (by simp), m.late ((Width.N τ).times q) (by simp)] with v a b o z fix mod move h
    have p := div_pos m.pos three_pos
    obtain ⟨k, a, b⟩ := ((a o _ p).and (b o _ p)).exists
    have pow (j : ℕ) : (powers o).r (11 * j) (num matrices fun i => ρ⁻¹ ^ (j * τ.N i)) ≤ 0 := by
      induction j with
      | zero => simp [num_one, (powers o).r_at_zero]
      | succ j ih =>
        simp only [add_one_mul, pow_add]
        rw [num_mul (x := fun i => ρ⁻¹ ^ (j * τ.N i)) (y := (ρ⁻¹ ^ τ.N ·)) (.pow _ ((Width.Linear.short (Q := .N τ)).mul j)) (.pow _ (Width.Linear.short (Q := .N τ)))]
        exact (r_mul o ih h (by push_cast; linarith)).trans (by simp)
    replace a := (a 1 (by simp) (by simp)).ge 11 (by simpa using! h)
    replace b := (b z (by simpa [eq]) (.inr move)).le 11 (by simpa [move] using! pow q)
    replace a := a.trans (add_le_add ((powers o).r_mono (t := 0) _ (by norm_num)) le_rfl)
    replace b := ((powers o).r_mono (s := 0) _ (by norm_num)).trans b
    rw [(powers o).r_at_zero] at a b
    linarith [fix.same.pol_eq (m.mem k), (fixes_one v).same.pol_eq (m.mem k)]
  obtain ⟨ρ, n, frob, split⟩ := exists_quadratic ne
  filter_upwards [key n, key (inv_ne_zero n)] with v a b o z fix mod h
  have e : gal z ρ⁻¹ = ρ := by rw [← frob _ h, gal_eq]; exact (galOf z).apply_symm_apply ρ
  rw [inv_inv] at b
  exact (split o).elim (b o z fix mod e) (a o z fix mod (inv_eq_iff_eq_inv.1 ((map_inv₀ ..).symm.trans e)))

end Arakelov.Places
