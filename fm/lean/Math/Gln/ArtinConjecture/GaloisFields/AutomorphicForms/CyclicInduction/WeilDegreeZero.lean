import Gln.Reciprocity.RegularWeight.Statements.EndStatements.LocalGlobalCompatibility
set_option autoImplicit false
open NumberField Polynomial
noncomputable section
namespace ArtinGaloisProofs.RankOneHeckeRestriction
open LocalCorrespondence (lf)

section weil
variable {x : LocalCorrespondence.LF}

def Acts (x : LocalCorrespondence.LF) (g : x.Kb ≃ₐ[x.K] x.Kb) (d : ℤ) : Prop :=
  ∀ (ζ : x.Kb) (m : ℕ), 0 < m → ζ ^ x.q ^ m = ζ → ∀ j : ℕ, (j : ℤ) ≡ d [ZMOD m] → g ζ = ζ ^ x.q ^ j

theorem per_add {K : Type} [CommMonoid K] {q m : ℕ} {ζ : K} (h : ζ ^ q ^ m = ζ) (j k : ℕ) :
    ζ ^ q ^ (j + m * k) = ζ ^ q ^ j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← add_assoc, pow_add, pow_mul, ih, ← pow_mul, mul_comm, pow_mul, h]

theorem per_mod {K : Type} [CommMonoid K] {q m : ℕ} {ζ : K} (h : ζ ^ q ^ m = ζ) (j : ℕ) :
    ζ ^ q ^ j = ζ ^ q ^ (j % m) := by
  conv_lhs => rw [← Nat.mod_add_div j m]
  exact per_add h _ _

theorem per_eq {K : Type} [CommMonoid K] {q m : ℕ} {ζ : K} (h : ζ ^ q ^ m = ζ) {j j' : ℕ}
    (hj : (j : ℤ) ≡ j' [ZMOD m]) : ζ ^ q ^ j = ζ ^ q ^ j' := by
  rw [per_mod h j, per_mod h j', Int.natCast_modEq_iff.1 hj]

theorem per_fix {K : Type} [CommMonoid K] {q m : ℕ} {ζ : K} (h : ζ ^ q ^ m = ζ) (j : ℕ) :
    (ζ ^ q ^ j) ^ q ^ m = ζ ^ q ^ j := by
  rw [← pow_mul, mul_comm, pow_mul, h]

theorem canon (d : ℤ) {m : ℕ} (hm : 0 < m) : ∃ j : ℕ, (j : ℤ) ≡ d [ZMOD m] ∧ j < m := by
  have h0 : (0 : ℤ) ≤ d % m := Int.emod_nonneg d (by exact_mod_cast hm.ne')
  refine ⟨(d % m).toNat, ?_, ?_⟩
  · rw [Int.toNat_of_nonneg h0]
    exact Int.mod_modEq d m
  · have := Int.emod_lt_of_pos d (by exact_mod_cast hm : (0 : ℤ) < m)
    omega

theorem acts_one : Acts x 1 0 := by
  intro ζ m _ hζ j hj
  rw [AlgEquiv.one_apply, per_eq hζ (j' := 0) (by simpa using hj), pow_zero, pow_one]

theorem acts_mul {g1 g2 : x.Kb ≃ₐ[x.K] x.Kb} {d1 d2 : ℤ} (h1 : Acts x g1 d1) (h2 : Acts x g2 d2) :
    Acts x (g1 * g2) (d1 + d2) := by
  intro ζ m hm hζ j hj
  obtain ⟨j1, hj1, -⟩ := canon d1 hm
  obtain ⟨j2, hj2, -⟩ := canon d2 hm
  rw [AlgEquiv.mul_apply, h2 ζ m hm hζ j2 hj2, h1 _ m hm (per_fix hζ j2) j1 hj1, ← pow_mul, ← pow_add]
  apply per_eq hζ
  push_cast
  exact ((hj2.add hj1).trans (by rw [add_comm])).trans hj.symm

theorem acts_inv {g : x.Kb ≃ₐ[x.K] x.Kb} {d : ℤ} (h : Acts x g d) : Acts x g⁻¹ (-d) := by
  intro ζ m hm hζ j hj
  obtain ⟨j', hj', -⟩ := canon d hm
  have e : g (ζ ^ x.q ^ j) = ζ := by
    rw [h _ m hm (per_fix hζ j) j' hj', ← pow_mul, ← pow_add, per_eq hζ (j' := 0), pow_zero, pow_one]
    push_cast
    have := hj.add hj'
    rwa [neg_add_cancel] at this
  rw [AlgEquiv.aut_inv]
  conv_lhs => rw [← e]
  exact AlgEquiv.symm_apply_apply _ _

theorem acts_W (w : x.W) : Acts x w.1.1 (LocalCorrespondence.LF.deg w) := by
  obtain ⟨g, hg⟩ := w
  show Acts x g.1 g.2.toAdd
  unfold LocalCorrespondence.LF.W at hg
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨h2, hF⟩ := hg
    rw [h2, toAdd_ofAdd]
    intro ζ m hm hζ j hj
    rw [hF ζ m hm hζ, per_eq hζ (j := j) (j' := 1) (by simpa using hj), pow_one]
  | one => exact acts_one
  | mul a b _ _ ha hb =>
    rw [Prod.fst_mul, Prod.snd_mul, toAdd_mul]
    exact acts_mul ha hb
  | inv a _ ha =>
    rw [Prod.fst_inv, Prod.snd_inv, toAdd_inv]
    exact acts_inv ha

theorem pow_eq_of_mod {K : Type} [Monoid K] {z : K} {N : ℕ} (hz : z ^ N = 1) (k : ℕ) : z ^ k = z ^ (k % N) := by
  conv_lhs => rw [← Nat.mod_add_div k N, pow_add, pow_mul, hz, one_pow, mul_one]

theorem deg_im {y : LocalCorrespondence.LF} (e : LocalCorrespondence.Ext x y) (hq : 2 ≤ x.q) (hcop : ∀ n, Nat.Coprime x.q n → Nat.Coprime y.q n)
    {w' : y.W} {w : x.W} (h : e.Im w' w) (hd : LocalCorrespondence.LF.deg w' = 0) : LocalCorrespondence.LF.deg w = 0 := by
  have fix : ∀ (ζ : x.Kb) (m : ℕ), 0 < m → ζ ^ x.q ^ m = ζ → w.1.1 ζ = ζ := by
    intro ζ m hm hζ
    by_cases hz : ζ = 0
    · rw [hz, map_zero]
    set N := x.q ^ m - 1 with hN
    have hqm : 2 ≤ x.q ^ m := le_trans hq (Nat.le_self_pow hm.ne' _)
    have hN1 : x.q ^ m = N + 1 := by omega
    have hNpos : 0 < N := by omega
    have hζN : ζ ^ N = 1 := by
      have : ζ ^ N * ζ = 1 * ζ := by rw [← pow_succ, ← hN1, hζ, one_mul]
      exact mul_right_cancel₀ hz this
    have hcx : Nat.Coprime x.q N := by
      have h1 : Nat.Coprime (x.q ^ m) N := by
        rw [hN1, add_comm, Nat.coprime_add_self_left]; exact Nat.coprime_one_left N
      exact Nat.Coprime.coprime_dvd_left (dvd_pow_self _ hm.ne') h1
    have hcy := hcop N hcx
    have hmod := Nat.ModEq.pow_totient hcy
    have hζ'N : (e.b ζ) ^ N = 1 := by rw [← map_pow, hζN, map_one]
    have hfix' : (e.b ζ) ^ y.q ^ (Nat.totient N) = e.b ζ := by
      rw [pow_eq_of_mod hζ'N, hmod, ← pow_eq_of_mod hζ'N, pow_one]
    have := acts_W w' (e.b ζ) (Nat.totient N) (Nat.totient_pos.2 hNpos) hfix' 0 (by rw [hd]; rfl)
    rw [pow_zero, pow_one] at this
    apply e.b.injective
    rw [h ζ]
    exact this
  set d := LocalCorrespondence.LF.deg w with hdd
  set M := d.natAbs + 1 with hM
  set N := x.q ^ M - 1 with hN
  have hqM : 2 ≤ x.q ^ M := le_trans hq (Nat.le_self_pow (by omega) _)
  have hNpos : 0 < N := by omega
  haveI : CharZero x.Kb := charZero_of_injective_ringHom ((algebraMap x.K x.Kb).comp (algebraMap x.F x.K)).injective
  haveI : NeZero (N : x.Kb) := ⟨Nat.cast_ne_zero.2 hNpos.ne'⟩
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (cyclotomic N x.Kb) (degree_cyclotomic_pos N x.Kb hNpos).ne'
  have hprim : IsPrimitiveRoot ζ N := isRoot_cyclotomic_iff.1 hζ
  have hζM : ζ ^ x.q ^ M = ζ := by rw [show x.q ^ M = N + 1 by omega, pow_succ, hprim.pow_eq_one, one_mul]
  obtain ⟨j, hj, hjM⟩ := canon d (by omega : 0 < M)
  have e1 := acts_W w ζ M (by omega) hζM j hj
  rw [fix ζ M (by omega) hζM] at e1
  have hj0 : j = 0 := by
    by_contra hj0
    have hqj : 2 ≤ x.q ^ j := le_trans hq (Nat.le_self_pow hj0 _)
    have hlt : x.q ^ j < x.q ^ M := Nat.pow_lt_pow_right (by omega) hjM
    have hz : ζ ≠ 0 := hprim.ne_zero hNpos.ne'
    have h1 : ζ ^ (x.q ^ j - 1) = 1 := by
      have : ζ ^ (x.q ^ j - 1) * ζ = 1 * ζ := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega), ← e1, one_mul]
      exact mul_right_cancel₀ hz this
    have hdvd := (hprim.pow_eq_one_iff_dvd _).1 h1
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  subst hj0
  have hdv : (M : ℤ) ∣ d - ((0 : ℕ) : ℤ) := Int.ModEq.dvd hj
  rw [Nat.cast_zero, sub_zero] at hdv
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdv (by rw [Int.natAbs_natCast, hM]; exact Nat.lt_succ_self _)

end weil
end ArtinGaloisProofs.RankOneHeckeRestriction
