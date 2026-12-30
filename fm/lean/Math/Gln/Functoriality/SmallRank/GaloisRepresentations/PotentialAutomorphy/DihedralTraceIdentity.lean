import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.TraceIdentityImpossible
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.DicksonUnipotent
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField DworkFamily DworkFamily.M DworkFamily.M.TwistedCountIntegrality
open scoped Classical
noncomputable section
namespace TotallyRealModularity.D
attribute [local instance] Ideal.Quotient.field
namespace l
variable {p : ℕ} [Fact p.Prime] {M : Fld} {Pq : Ideal Zb → G → Prop} {v v' : Ideal Zb → G → kl p}
lemma comb {r : ℕ} {θ : G → (kl p)ˣ} (h : IsDifferenceOfCharacterSums M Pq v {0, 1} 4) (h' : IsDifferenceOfCharacterSums M Pq v' {r + 2} 1) (g : Gd M θ)
    (w : Wt M (fun g => θ g * θ g) (r + 1 + (r + 1))) : ∃ X Y : Multiset (G → (kl p)ˣ),
    Multiset.card X + Multiset.card Y ≤ 6 ∧
    (∀ ψ ∈ X + Y, Gd M ψ ∧ ∃ w, (w = r + 1 ∨ w = r + 2) ∧ Wt M (fun g => ψ g * ψ g) (w + w)) ∧
    ∀ P φ, Pq P φ → ((θ φ : (kl p)ˣ) : kl p) * v P φ + v' P φ = ev X φ - ev Y φ := by
  obtain ⟨X, Y, h1, h2, h3⟩ := h
  obtain ⟨X', Y', h1', h2', h3'⟩ := h'
  let f : (G → (kl p)ˣ) → G → (kl p)ˣ := fun ψ g => ψ g * θ g
  refine ⟨X.map f + X', Y.map f + Y', by simp only [Multiset.card_add, Multiset.card_map]; omega,
    fun ψ hψ => ?_, fun P φ hh => ?_⟩
  · rw [add_add_add_comm, Multiset.mem_add, ← Multiset.map_add, Multiset.mem_map] at hψ
    rcases hψ with ⟨a, ha, rfl⟩ | hψ
    · obtain ⟨g1, w', hw, g2⟩ := h2 a ha
      refine ⟨g1.mul g, w' + (r + 1), by rcases hw with rfl | rfl <;> omega, fun c hc x hx => ?_⟩
      have := (g2.mul g2).mul w c hc x hx
      rw [add_add_add_comm, ← this]
      simp only [f]
      rw [mul_mul_mul_comm (a x), mul_mul_mul_comm (a (c * x * c⁻¹))]
    · obtain ⟨g1, w', hw, g2⟩ := h2' ψ hψ
      exact ⟨g1, w', Or.inr hw, g2.mul g2⟩
  · have e : ∀ Z : Multiset (G → (kl p)ˣ), ev (Z.map f) φ = ((θ φ : (kl p)ˣ) : kl p) * ev Z φ := fun Z => by
      simp only [TwistedCountIntegrality.ev, Multiset.map_map, ← Multiset.sum_map_mul_left]
      exact congrArg Multiset.sum (Multiset.map_congr rfl fun ψ _ => by simp [f, mul_comm])
    rw [h3 P φ hh, h3' P φ hh, ev_add, ev_add, e, e]; ring
lemma Rp_of_le_of_Rp {a b : Fld} {W : Set ℕ} {k : ℕ} (h : a ≤ b) (H : IsDifferenceOfCharacterSums a Pq v W k) : IsDifferenceOfCharacterSums b Pq v W k := by
  obtain ⟨X, Y, h1, h2, h3⟩ := H
  exact ⟨X, Y, h1, fun ψ hψ => ⟨(h2 ψ hψ).1.anti h, (h2 ψ hψ).2.imp fun _ hw => ⟨hw.1, hw.2.anti h⟩⟩, h3⟩
end l
open l

theorem dihedralTraceIdentityImpossible_of_sums (art : DworkFamily.M.ART) (sd : DworkFamily.M.PowerResidueJacobiSumChar) (sb : DworkFamily.M.SumB₂) (sc : DworkFamily.M.SumC₂) : DihedralTraceIdentityImpossible := by
  rintro N p _ j J ⟨hpar, -⟩ hp norms_le_uniformBound ⟨θ, e, c0, B, hθ1, hθ2, he, hθ, H⟩
  have hN := hpar.odd
  have hN0 : 0 < N := hN.pos
  have hN3 := hpar.three
  have h4 : 0 < 4 * N := by omega
  have : NeZero N := ⟨hN0.ne'⟩
  have hpN : ¬ p ∣ N := fun h => hp (Dvd.dvd.mul_left h 2)
  have hp4 : ¬ p ∣ 4 * N := fun h => by
    rcases (Nat.Prime.dvd_mul Fact.out).1 h with h | h
    · have := Nat.le_of_dvd (by omega) h; omega
    · exact hpN h
  obtain ⟨r, a, hnz, hr, hr2, ha0, hasum⟩ := exists_nonzero_labels_sum_eq_zero hpar
  obtain ⟨ε1, w1, hw1, hY1⟩ := sb N 2 (N - 1) r a hpar hnz
  obtain ⟨ε2, c, w2, hw2, hY2⟩ := sc N 2 (N - 1) hpar
  let Pq : Ideal Zb → G → Prop := fun P φ => IsDegreeOnePrimeWithFrobenius (4 * N) p P φ ∧ Off B P ∧ (c ≠ 0 → (c : Zb) ∉ P)
  have hPq : ∀ P φ, Pq P φ → IsDegreeOnePrimeWithFrobenius (4 * N) p P φ := fun _ _ h => h.1
  have hle : AutomorphyLiftingStatement.cyc N ≤ AutomorphyLiftingStatement.cyc (4 * N) := cyc_mono (Dvd.intro_left 4 rfl)
  have gθ : Gd (AutomorphyLiftingStatement.cyc (4 * N)) (iv θ) := Gd.iv ⟨hθ1, hθ2⟩
  have hsq : ∀ g ∈ Gal (AutomorphyLiftingStatement.cyc (4 * N)), θ g * θ g * omU p g ^ (r + 1) = 1 := fun g hg => Units.ext (by
    rw [Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val, coe_modCyclotomicCharacterUnit, Units.val_one, ← sq,
      show r + 1 = N - 2 by omega]
    exact hθ g hg)
  have wθ : Wt (AutomorphyLiftingStatement.cyc (4 * N)) (fun g => iv θ g * iv θ g) (r + 1 + (r + 1)) :=
    weight_inv_of_mul_conj_eq_one (ψ := fun g => θ g * θ g) fun c' _ g hg => by
      have h1 := hsq _ (conj_gal (c := c') hg)
      rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm] at h1
      rw [pow_add, mul_mul_mul_comm, hsq g hg, h1, one_mul]
  have hα : ∀ k, (((2 * e.val + k * N : ℕ)) : ZMod (4 * N)) ≠ 0 := fun k h0 => by
    rw [ZMod.natCast_eq_zero_iff] at h0
    have h1 : N ∣ 2 * e.val := (Nat.dvd_add_left (Dvd.intro_left k rfl)).1 ((Dvd.intro_left 4 rfl : N ∣ _).trans h0)
    have h2 : e.val = 0 := Nat.eq_zero_of_dvd_of_lt
      ((Nat.coprime_two_right.2 hN).dvd_of_dvd_mul_left h1) (ZMod.val_lt _)
    have := nt₂ hpar
    exact he.ne_zero ((ZMod.val_eq_zero _).1 h2)
  have RD : ∀ a, ((a : ℕ) : ZMod (4 * N)) ≠ 0 → IsDifferenceOfCharacterSums (AutomorphyLiftingStatement.cyc (4 * N)) Pq
      (fun P _ => ResidualJacobiSum j N P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc (4 * N)) P) a (2 * N * c0)) {0, 1} 1 := fun a ha =>
    rp_cyc_residue_DD sd J (by omega) hp4 hPq _ _ ha
  have R1 := ((RD (2 * e.val) (by simpa using hα 0)).add (RD (2 * e.val + N) (by simpa using hα 1)).neg).add
    ((RD _ (hα 2)).add (RD _ (hα 3)).neg)
  have R2 := Rp_of_le_of_Rp hle (isDifferenceOfCharacterSums_quadratic_fermatTwistedCount (n := 2) (u := N - 1) J hpar hp (fun P φ h => (residueCard_cyclotomic_eq_four_mul (hPq P φ h)).2) ε2 c w2 hw2
    fun P φ h => h.2.2)
  obtain ⟨X, Y, hc, hz, hv⟩ := comb (r := r) R1 (R2.mono (by rw [show r + 2 = N - 1 by omega]) le_rfl) gθ wθ
  have hj : IsAdmissibleJacobiExponent p N r (fun i => w1 * a i) := by
    refine ⟨hN0, hpN, hr2, fun i => ?_, by rw [← Finset.mul_sum, hasum, mul_zero]⟩
    rcases hw1 with rfl | rfl
    · simpa using ha0 i
    · simpa using ha0 i
  let ψ0 : G → (kl p)ˣ := fun g => omU p g * thU J N r (fun i => w1 * a i) g
  have g0 : Gd (AutomorphyLiftingStatement.cyc (4 * N)) ψ0 := (smooth_modCyclotomicCharacter _).mul ((smooth_jacobiCharacter J hj).anti hle)
  have w0 : Wt (AutomorphyLiftingStatement.cyc (4 * N)) ψ0 r := by
    have h1 := (weight_modCyclotomicCharacter_two (p := p) (AutomorphyLiftingStatement.cyc (4 * N)) (fun c' _ g _ => by
      rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm])).mul ((wt_th J hj).anti hle)
    rwa [show 2 + (r - 2) = r by omega] at h1
  have hsx := sign_mul_unit_mul_sign_eq_one_or_neg_one (N - 2) r ε1
  have key : ∀ P φ, Pq P φ → rs p (j ((-1) ^ (N - 2) * ((ε1 : ℤ) : Qb) * (-1) ^ r *
      ((GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P : Qb) * ((-1) ^ r * fermatJacobiTwistedCount N r (fun i => w1 * a i) P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P))))) =
        ev X φ - ev Y φ := fun P φ hh => by
    have hk := hh.1
    obtain ⟨hQ, hk'⟩ := residueCard_cyclotomic_eq_four_mul hk
    have hs := hk'.std hN
    have hI := ident (j := j) (n := 2) (u := N - 1) hN0 hpN (frobeniusPlace_std hk h4) hk.qp hk.q_mem e.val c0
      ((θ φ⁻¹ : (kl p)ˣ) : kl p) (H P φ _ hk.max hh.2.1 rfl hk.qp hk.fr)
    have e2 : ∑ᶠ (s : Zb ⧸ P) (_ : s ∈ FQx P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P)), chr 2 P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P) s *
        cnt N 2 (N - 1) P (s ^ (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P - 2)) 1 (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P) =
        ((ε2 : ℤ) : Qb) * chr 2 P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P) ((c : ℤ) : Zb ⧸ P) *
          fermatJacobiTwistedCount (2 * N) (N + 1) (vx N 2 (N - 1) w2) P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P) := hY2 P _ hs
    have h3 := hv P φ hh
    beta_reduce at h3
    rw [← hQ] at hI h3
    rw [hY1 P _ hs, e2] at hI
    have hs2 : ((-1 : Qb) ^ r) * (-1) ^ r = 1 := by rw [← mul_pow]; simp
    have e3 : (-1) ^ (N - 2) * ((ε1 : ℤ) : Qb) * (-1) ^ r *
        ((GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P : Qb) * ((-1) ^ r * fermatJacobiTwistedCount N r (fun i => w1 * a i) P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P))) =
        (-1) ^ (N - 2) * (((ε1 : ℤ) : Qb) * (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P : Qb) *
          fermatJacobiTwistedCount N r (fun i => w1 * a i) P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P)) := by
      linear_combination ((-1 : Qb) ^ (N - 2) * ((ε1 : ℤ) : Qb) * (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P : Qb) *
        fermatJacobiTwistedCount N r (fun i => w1 * a i) P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P)) * hs2
    rw [e3, ← h3, hI]
    rfl
  have hval : ∀ P φ, Pq P φ →
      In j ((GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P : Qb) * ((-1) ^ r * fermatJacobiTwistedCount N r (fun i => w1 * a i) P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P))) ∧
      rs p (j ((GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P : Qb) * ((-1) ^ r * fermatJacobiTwistedCount N r (fun i => w1 * a i) P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P)))) =
        ((ψ0 φ : (kl p)ˣ) : kl p) := fun P φ hh => by
    have hk := (residueCard_cyclotomic_eq_four_mul hh.1).2
    obtain ⟨i1, i2⟩ := jc J hj hk.max hk.pp hk.N_notMem hk.fr
    have i3 : In j ((-1) ^ r * fermatJacobiTwistedCount N r (fun i => w1 * a i) P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P)) := (in_one.neg.pow r).mul i1
    refine ⟨(in_nat _).mul i3, ?_⟩
    have h3 : ((-1 : kl p) ^ r) * (-1) ^ r = 1 := by rw [← mul_pow]; simp
    have h4 : ((omU p φ : (kl p)ˣ) : kl p) = (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P : kl p) := by
      rw [coe_modCyclotomicCharacterUnit, om, LocalLiftingRing.B.eps_frob hk.max hk.pp hk.fr, ← map_natCast j, residueMap_embedding_natCast]
    rw [residueMap_embedding_mul (in_nat _) i3, residueMap_embedding_natCast, residueMap_embedding_mul (in_one.neg.pow r) i1, residueMap_embedding_neg_one_pow, i2, ← mul_assoc ((-1) ^ r), h3, one_mul,
      ← h4]
    rfl
  let B' : Finset ℕ := B ∪ (2 * (4 * N)).primeFactors ∪ p.primeFactors ∪ c.natAbs.primeFactors
  have hB : ∀ (P : Ideal Zb) (φ : G), P.IsMaximal → Off B' P → (GaloisComparison.qq (AutomorphyLiftingStatement.cyc (4 * N)) P).Prime →
      IsFrob (AutomorphyLiftingStatement.cyc (4 * N)) P φ → Pq P φ := fun P φ a1 a2 a3 a4 => by
    have hpr : P.IsPrime := a1.isPrime
    have hpp : (p : ℕ) ≠ 0 := (Fact.out : p.Prime).ne_zero
    refine ⟨⟨a1, notMem_of_off (by omega) hpr fun q hq => a2 q (by simp only [B', Finset.mem_union]; tauto),
      notMem_of_off hpp hpr fun q hq => a2 q (by simp only [B', Finset.mem_union]; tauto), a3, a4⟩,
      fun q hq => a2 q (by simp only [B', Finset.mem_union]; tauto), fun hc0 => ?_⟩
    have h5 : ((c.natAbs : ℕ) : Zb) ∉ P := notMem_of_off (Int.natAbs_ne_zero.2 hc0) hpr fun q hq =>
      a2 q (by simp only [B', Finset.mem_union]; tauto)
    rcases Int.natAbs_eq c with h6 | h6
    · rw [h6]; simpa using h5
    · rw [h6]
      intro h7
      refine h5 ((P.neg_mem_iff).1 ?_)
      simpa using h7
  have hcons : ∀ (Z : Multiset (G → (kl p)ˣ)) (φ : G), ev (ψ0 ::ₘ Z) φ = ((ψ0 φ : (kl p)ˣ) : kl p) + ev Z φ :=
    fun Z φ => by simp [TwistedCountIntegrality.ev]
  rcases hsx with h1 | h1
  · refine contra art h4 hp4 norms_le_uniformBound g0 w0 Y X (by omega) (fun ψ hψ => hz ψ (by rwa [add_comm])) B'
      fun P φ a1 a2 a3 a4 => ?_
    have hh := hB P φ a1 a2 a3 a4
    have k := key P φ hh
    rw [h1, one_mul, (hval P φ hh).2] at k
    rw [hcons, k]; ring
  · refine contra art h4 hp4 norms_le_uniformBound g0 w0 X Y hc hz B' fun P φ a1 a2 a3 a4 => ?_
    have hh := hB P φ a1 a2 a3 a4
    have k := key P φ hh
    rw [h1, neg_one_mul, residueMap_embedding_neg (hval P φ hh).1, (hval P φ hh).2] at k
    rw [hcons]
    linear_combination (-1 : kl p) * k
end TotallyRealModularity.D
