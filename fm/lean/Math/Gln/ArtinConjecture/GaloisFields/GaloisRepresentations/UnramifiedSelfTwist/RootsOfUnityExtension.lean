import Gln.Functoriality.SmallRank.EllipticCurves.Conductor.PotentiallyGood
set_option autoImplicit false
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
set_option linter.style.haveILetI false
noncomputable section
namespace ArtinGaloisProofs.a5_e2d

theorem pow_pow_eq_pow_pow_mod {M : Type} [Monoid M] {t : M} {q n : ℕ} (hq : 1 ≤ q ^ n) (h : t ^ (q ^ n - 1) = 1) (c : ℕ) :
    t ^ (q ^ c) = t ^ (q ^ (c % n)) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; rw [Nat.mod_zero]
  have t1 : t ^ (q ^ n) = t := by
    have : q ^ n = (q ^ n - 1) + 1 := (Nat.sub_add_cancel hq).symm
    rw [this, pow_succ, h, one_mul]
  have per : ∀ c, t ^ (q ^ (n + c)) = t ^ (q ^ c) := fun c => by rw [pow_add, pow_mul, t1]
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    by_cases hc : c < n
    · rw [Nat.mod_eq_of_lt hc]
    · have e : c = n + (c - n) := by omega
      rw [e, per, Nat.add_mod_left, ih _ (by omega)]

theorem pow_pow_pow_pow_eq_pow_pow_add {M : Type} [Monoid M] {t : M} (q a b : ℕ) : (t ^ (q ^ a)) ^ (q ^ b) = t ^ (q ^ (a + b)) := by
  rw [← pow_mul, ← pow_add]

theorem pow_q_inj {M : Type} [Monoid M] {t s : M} {q n : ℕ} (hn : 0 < n) (hq : 1 ≤ q ^ n) (ht : t ^ (q ^ n - 1) = 1)
    (hs : s ^ (q ^ n - 1) = 1) (b : ℕ) (h : t ^ (q ^ b) = s ^ (q ^ b)) : t = s := by
  have key : ∀ u : M, u ^ (q ^ n - 1) = 1 → (u ^ (q ^ b)) ^ (q ^ (n - b % n)) = u := fun u hu => by
    rw [pow_pow_pow_pow_eq_pow_pow_add, pow_pow_eq_pow_pow_mod hq hu]
    have : (b + (n - b % n)) % n = 0 := by
      have h1 := Nat.mod_lt b hn
      have h2 : b + (n - b % n) = n * (b / n + 1) := by
        have := Nat.div_add_mod b n
        rw [Nat.mul_add, Nat.mul_one]; omega
      rw [h2, Nat.mul_mod_right]
    rw [this, pow_zero, pow_one]
  rw [← key t ht, ← key s hs, h]

variable (x : Pt)

theorem act {n : ℕ} (hn : 0 < n) {ζ : Qb} (hζ : IsPrimitiveRoot ζ (x.q ^ n - 1)) (g : G) (hg : g ∈ x.W) :
    g ζ = ζ ↔ (n : ℤ) ∣ deg x.k x.P g := by
  have W := LocalCoefficients.Loc.WeilGroupRankOne.weil
  set q := x.q with hq
  have q1 : 1 < q := (W.phi x).2.2.1
  have hq1 : 1 ≤ q ^ n := Nat.one_le_pow _ _ (by omega)
  have qn : q ≤ q ^ n := Nat.le_self_pow hn.ne' q
  set m := q ^ n - 1 with hm
  have hζm : ζ ^ m = 1 := hζ.pow_eq_one
  have hint : IsIntegral ℤ ζ := ⟨Polynomial.X ^ m - 1, Polynomial.monic_X_pow_sub_C 1 (by omega), by simp [hζm]⟩
  let ζZ : Zb := ⟨ζ, hint⟩
  have hζZ : ζZ ^ m = 1 := FaithfulSMul.algebraMap_injective Zb Qb (by rw [map_pow, map_one]; exact hζm)
  have hmP : ((m : ℕ) : Zb) ∉ x.P := fun h => x.max.ne_top ((Ideal.eq_top_iff_one _).2 (by
    have h2 : ((q : ℕ) : Zb) ^ n ∈ x.P := x.P.pow_mem_of_mem (TotallyRealModularity.RootsOfUnityModPrime.q_mem x) n hn
    have h3 := x.P.sub_mem h2 h
    have e : ((q : ℕ) : Zb) ^ n - ((m : ℕ) : Zb) = 1 := by
      rw [hm, Nat.cast_sub hq1, Nat.cast_pow, Nat.cast_one]; ring
    rwa [e] at h3))
  obtain ⟨d, hd⟩ := (W.mem x g).1 hg
  rw [W.uniq x g d hd]
  obtain ⟨-, a, b, rfl, hab⟩ := hd
  have e1 : (g • ζZ) ^ (q ^ b) = ζZ ^ (q ^ a) := by
    refine TotallyRealModularity.RootsOfUnityModPrime.root_eq (m := m) ?_ ?_ (hab ζZ) hmP
    · rw [← pow_mul, mul_comm, pow_mul, ← smul_pow', hζZ, smul_one, one_pow]
    · rw [← pow_mul, mul_comm, pow_mul, hζZ, one_pow]
  have e2 : (g ζ) ^ (q ^ b) = ζ ^ (q ^ a) := congrArg Subtype.val e1
  have gm : (g ζ) ^ m = 1 := by rw [← map_pow, hζm, map_one]
  constructor
  · intro hfix
    rw [hfix, pow_pow_eq_pow_pow_mod hq1 hζm b, pow_pow_eq_pow_pow_mod hq1 hζm a] at e2
    rcases Nat.lt_or_ge n 2 with hn2 | hn2
    · have : n = 1 := by omega
      subst this; simp
    · have lt : ∀ k, k < n → q ^ k < m := fun k hk => by
        have h1 : q ^ k ≤ q ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have h2 : q ^ n = q * q ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
        have h3 : 2 ≤ q ^ (n - 1) := le_trans (by omega) (Nat.le_self_pow (by omega) q)
        have h4 : 2 * q ^ (n - 1) ≤ q * q ^ (n - 1) := Nat.mul_le_mul_right _ q1
        rw [hm]; omega
      have e3 := hζ.pow_inj (lt _ (Nat.mod_lt b hn)) (lt _ (Nat.mod_lt a hn)) e2
      have e4 : b % n = a % n := Nat.pow_right_injective q1 e3
      have : (a : ℤ) ≡ b [ZMOD n] := by
        unfold Int.ModEq; rw [← Int.natCast_mod, ← Int.natCast_mod, e4]
      exact Int.ModEq.dvd this.symm
  · intro hdv
    have e4 : a % n = b % n := by
      have h5 : (b : ℤ) ≡ a [ZMOD n] := Int.modEq_iff_dvd.2 hdv
      unfold Int.ModEq at h5
      rw [← Int.natCast_mod, ← Int.natCast_mod] at h5
      exact_mod_cast h5.symm
    rw [pow_pow_eq_pow_pow_mod hq1 hζm a, e4, ← pow_pow_eq_pow_pow_mod hq1 hζm b] at e2
    exact pow_q_inj hn hq1 gm hζm b e2

theorem deg_pow (k : ℕ) : Phi x.k x.P ^ k ∈ x.W ∧ deg x.k x.P (Phi x.k x.P ^ k) = -(k : ℤ) := by
  have W := LocalCoefficients.Loc.WeilGroupRankOne.weil
  obtain ⟨p1, p2, -⟩ := W.phi x
  induction k with
  | zero =>
    refine ⟨one_mem _, ?_⟩
    have h := W.mul x 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at h
    rw [pow_zero]; push_cast; linarith
  | succ k ih =>
    refine ⟨by rw [pow_succ]; exact mul_mem ih.1 p1, ?_⟩
    rw [pow_succ, W.mul x _ ih.1 _ p1, ih.2, p2]; push_cast; ring

theorem unr_pt (n : ℕ) (hn : 0 < n) : ∃ y : Pt, x.IsLocalExtension y ∧ y.q = x.q ^ n ∧ y.W ≤ x.W ∧
    (∀ g ∈ x.W, g ∈ y.W ↔ (n : ℤ) ∣ deg x.k x.P g) ∧ ∀ g ∈ y.W, deg x.k x.P g = n * deg y.k y.P g := by
  have W := LocalCoefficients.Loc.WeilGroupRankOne.weil
  have q1 : 1 < x.q := (W.phi x).2.2.1
  have m0 : x.q ^ n - 1 ≠ 0 := by have := Nat.le_self_pow hn.ne' x.q; omega
  haveI : NeZero ((x.q ^ n - 1 : ℕ) : Qb) := ⟨by exact_mod_cast m0⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb (x.q ^ n - 1)
  have hζm : ζ ^ (x.q ^ n - 1) = 1 := hζ.pow_eq_one
  have hint : IsIntegral ℤ ζ := ⟨Polynomial.X ^ (x.q ^ n - 1) - 1, Polynomial.monic_X_pow_sub_C 1 m0,
    by simp [hζm]⟩
  set k' : Fld := x.k ⊔ IntermediateField.adjoin ℚ {ζ} with hk'
  haveI := x.fd
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {ζ}) :=
    IntermediateField.adjoin.finiteDimensional (IsIntegral.tower_top (A := ℚ) hint)
  have fd' : FiniteDimensional ℚ k' := IntermediateField.finiteDimensional_sup _ _
  have gal : ∀ g ∈ x.W, g ∈ Gal k' ↔ (n : ℤ) ∣ deg x.k x.P g := fun g hg => by
    rw [← act x hn hζ g hg]
    have gk : g ∈ Gal x.k := ((W.mem x g).1 hg).choose_spec.1
    change g ∈ (x.k ⊔ IntermediateField.adjoin ℚ {ζ}).fixingSubgroup ↔ _
    rw [IntermediateField.fixingSubgroup_sup]
    refine ⟨fun h => mem_Gal.1 (Subgroup.mem_inf.1 h).2 ζ (IntermediateField.subset_adjoin _ _ rfl),
      fun h => Subgroup.mem_inf.2 ⟨gk, TotallyRealModularity.RootsOfUnityModPrime.fix_adj h⟩⟩
  let y : Pt := ptP k' fd' x.P x.max
  have le : x.IsLocalExtension y := ⟨le_sup_left, rfl⟩
  obtain ⟨hW, f, f0, hqf, hd, -⟩ := W.sub x y le
  have memy : ∀ g ∈ x.W, g ∈ y.W ↔ (n : ℤ) ∣ deg x.k x.P g := fun g hg => by
    rw [hW, Subgroup.mem_inf, ← gal g hg]; exact and_iff_right hg
  have yx : y.W ≤ x.W := hW ▸ inf_le_left
  have fn : f = n := by
    obtain ⟨q1', q2', -⟩ := W.phi y
    have e1 := hd _ q1'
    rw [q2'] at e1
    have ev := (memy _ (yx q1')).1 q1'
    rw [e1] at ev
    have s := (memy _ (deg_pow x n).1).2 (by rw [(deg_pow x n).2]; exact dvd_neg.2 dvd_rfl)
    have e2 := hd _ s
    rw [(deg_pow x n).2] at e2
    have d1 : (f : ℤ) ∣ n := ⟨-deg y.k y.P (Phi x.k x.P ^ n), by linarith⟩
    have d2 : (n : ℤ) ∣ f := by simpa using ev
    exact Nat.dvd_antisymm (by exact_mod_cast d1) (by exact_mod_cast d2)
  subst fn
  exact ⟨y, le, hqf, yx, memy, hd⟩

end ArtinGaloisProofs.a5_e2d
