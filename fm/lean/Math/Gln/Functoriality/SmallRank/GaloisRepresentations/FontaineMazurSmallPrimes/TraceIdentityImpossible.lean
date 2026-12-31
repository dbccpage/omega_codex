import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromyAllRanks.TraceIdentityImpossible
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurSmallPrimes.TraceIdentity
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurSmallPrimes.BrauerNesbitt
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromyAllRanks.BigImage
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.CharacterSums
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open scoped Classical

set_option linter.unusedSectionVars false
noncomputable section
namespace DworkFamily.FontaineMazurCoprimeCase
open DworkFamily.M DworkFamily.DworkMonodromyAllRanks DworkFamily.DworkMonodromyAllRanks.TwistedCountIntegralityAnyRank
attribute [local instance] Ideal.Quotient.field

def TraceIdentityExclusionNonDvd : Prop := ∀ (N n u p : ℕ) [Fact p.Prime] (j : Qb →+* Ql p) (J : Jac p j)
  (θ : Fin n → G → (kl p)ˣ) (e : Fin n → ZMod N) (b : Fin n → ZMod (2 * N)) (B : Finset ℕ),
  IsDworkParameterAnyRank N n u → ¬ p ∣ 2 * N → ¬ (p - 1) ∣ (n - 1) → ¬ (p - 1) ∣ n →
  (∀ i, IsHom (Gal (cyc N)) (θ i) ∧ Sm (Gal (cyc N)) (θ i) ∧ e i ≠ 0 ∧
    ∀ c, PolarisedDeformation.GreenbergWilesCohomology.Conj c → ∀ g ∈ Gal (cyc N), ((θ i g * θ i (c * g * c⁻¹) : (kl p)ˣ) : kl p) * om p g ^ (N - 2) = 1) →
  (∀ (P : Ideal Zb) (φ : G), P.IsMaximal → Off B P → (GaloisComparison.qq (cyc N) P).Prime → IsFrob (cyc N) P φ →
    ∀ s ∈ FQx P (GaloisComparison.qq (cyc N) P), s ≠ 1 →
      rs p (j ((-1) ^ (N - 2) * cnt N n u P (s ^ (GaloisComparison.qq (cyc N) P - 2)) 1 (GaloisComparison.qq (cyc N) P))) =
        ∑ i, ((θ i φ⁻¹ : (kl p)ˣ) : kl p) * rs p (j (chr N P (GaloisComparison.qq (cyc N) P) s)) ^ (e i).val *
          rs p (j (chr (2 * N) P (GaloisComparison.qq (cyc N) P) (1 - s))) ^ (b i).val) → False

namespace TraceIdentityContradictionNonDvd
variable {p : ℕ} [Fact p.Prime] {N n u : ℕ}

lemma exists_mem_gal_order_sub_one {p : ℕ} [Fact p.Prime] {N : ℕ} (hN : 0 < N) (hp : ¬ p ∣ N) :
    ∃ g ∈ Gal (AutomorphyLiftingStatement.cyc N), ∀ k, omU p g ^ k = 1 → (p - 1) ∣ k := by
  have hpp : p.Prime := Fact.out
  have hcop : N.Coprime p := ((Nat.Prime.coprime_iff_not_dvd hpp).2 hp).symm
  obtain ⟨a0, ha0⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf a0 = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers ha0, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime hpp]
  obtain ⟨a, ha1, ha2⟩ := Nat.chineseRemainder hcop 1 (a0 : ZMod p).val
  have hc1 : a.Coprime N := by
    have := ha1.gcd_eq
    rw [Nat.Coprime, this]; simp
  have hc2 : a.Coprime p := by
    have := ha2.gcd_eq
    rw [Nat.Coprime, this]; exact ZMod.val_coe_unit_coprime a0
  have hNp : 0 < N * p := Nat.mul_pos hN hpp.pos
  have : NeZero (N * p) := ⟨hNp.ne'⟩
  have : NeZero ((N * p : ℕ) : Qb) := ⟨Nat.cast_ne_zero.2 hNp.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb (N * p)
  have hζa : IsPrimitiveRoot (ζ ^ a) (N * p) := hζ.pow_of_coprime a (Nat.Coprime.mul_right hc1 hc2)
  have hmin : minpoly ℚ (ζ ^ a) = minpoly ℚ ζ := by
    rw [← Polynomial.cyclotomic_eq_minpoly_rat hζ hNp, ← Polynomial.cyclotomic_eq_minpoly_rat hζa hNp]
  obtain ⟨g, hg⟩ := IsConjRoot.exists_algEquiv (K := ℚ) (L := Qb) (x := ζ ^ a) (y := ζ) hmin
  have hact : ∀ z : Qb, z ^ (N * p) = 1 → g z = z ^ a := fun z hz => by
    obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
    rw [map_pow, hg, ← pow_mul, ← pow_mul, mul_comm]
  refine ⟨g, root_gal fun z hz => ?_, fun k h1 => ?_⟩
  · rw [hact z (by rw [pow_mul, hz, one_pow]), pow_eq_pow_mod _ hz, ha1, ← pow_eq_pow_mod _ hz, pow_one]
  · have h2 : ((omU p g : (kl p)ˣ) : kl p) = (a : kl p) :=
      modCyclotomic_eq_of_action_on_roots fun z hz => hact z (by rw [mul_comm, pow_mul, hz, one_pow])
    have h3 := congrArg Units.val h1
    rw [Units.val_pow_eq_pow_val, h2, Units.val_one] at h3
    have := PolarisedDeformation.hf.char_kl (l := p)
    let ι : ZMod p →+* kl p := ZMod.castHom (dvd_refl p) (kl p)
    have hι : Function.Injective ι := ι.injective
    have h4 : ((a : ZMod p)) ^ k = 1 := hι (by rw [map_pow, map_natCast, h3, map_one])
    have h5 : (a : ZMod p) = a0 := by
      rw [(ZMod.natCast_eq_natCast_iff _ _ _).2 ha2, ZMod.natCast_zmod_val]
    have h6 : a0 ^ k = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, ← h5, h4, Units.val_one])
    have h7 := orderOf_dvd_of_pow_eq_one h6
    rwa [hord] at h7

theorem contraS (art : CharacterMultiplicityAgreementModP) (hpar : IsDworkParameterAnyRank N n u) (hp : ¬ p ∣ 2 * N) (hd1 : ¬ (p - 1) ∣ (n - 1)) (hd2 : ¬ (p - 1) ∣ n)
    {r : ℕ} (hr : r + (n + 1) = N) {ψ0 : G → (kl p)ˣ} (g0 : Gd (AutomorphyLiftingStatement.cyc N) ψ0) (w0 : HasCyclotomicWeight (AutomorphyLiftingStatement.cyc N) ψ0 r)
    (Z1 Z2 : Multiset (G → (kl p)ˣ))
    (hz : ∀ ψ ∈ Z1 + Z2, Gd (AutomorphyLiftingStatement.cyc N) ψ ∧ ∃ w ∈ ({N - 2, N - 1} : Set ℕ), HasCyclotomicWeight (AutomorphyLiftingStatement.cyc N) ψ w) (B : Finset ℕ)
    (hid : ∀ (P : Ideal Zb) (φ : G), P.IsMaximal → Off B P → (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P).Prime →
      IsFrob (AutomorphyLiftingStatement.cyc N) P φ → ev (ψ0 ::ₘ Z1) φ = ev Z2 φ) : False := by
  have hN0 : 0 < N := hpar.odd.pos
  have hfd := DworkFamily.DworkMonodromyAllRanks.TwistedCountIntegralityAnyRank.fd_cyc hN0
  have hcnt := art p (AutomorphyLiftingStatement.cyc N) (ψ0 ::ₘ Z1) Z2 hfd (fun θ hθ => by
    rw [Multiset.cons_add, Multiset.mem_cons] at hθ
    rcases hθ with rfl | hθ
    · exact g0
    · exact (hz θ hθ).1) ⟨B, hid⟩ ψ0 (Multiset.mem_add.2 (Or.inl (Multiset.mem_cons_self _ _)))
  obtain ⟨y, hyz, hy⟩ : ∃ y ∈ Z1 + Z2, ∀ g ∈ Gal (AutomorphyLiftingStatement.cyc N), y g = ψ0 g := by
    by_contra hno
    have hf : ∀ Z : Multiset (G → (kl p)ˣ), (∀ a ∈ Z, a ∈ Z1 + Z2) →
        Z.filter (fun θ => ∀ g ∈ Gal (AutomorphyLiftingStatement.cyc N), θ g = ψ0 g) = 0 := fun Z hZ =>
      Multiset.filter_eq_nil.2 fun a ha h => hno ⟨a, hZ a ha, h⟩
    rw [Multiset.filter_cons_of_pos _ (fun g _ => rfl),
      hf Z1 (fun a ha => Multiset.mem_add.2 (Or.inl ha)),
      hf Z2 (fun a ha => Multiset.mem_add.2 (Or.inr ha))] at hcnt
    simp at hcnt
  obtain ⟨-, w, hw, wy⟩ := hz y hyz
  obtain ⟨c, hc'⟩ : ∃ c : G, PolarisedDeformation.GreenbergWilesCohomology.Conj c := by
    obtain ⟨f⟩ : Nonempty (Qb →+* ℂ) := ⟨(IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom⟩
    obtain ⟨c, hc⟩ := CharactersWithLocalConditions.exists_conj f
    exact ⟨c, f, hc⟩
  have hpN : ¬ p ∣ N := fun h => hp (Dvd.dvd.mul_left h 2)
  obtain ⟨g, hg, hgen⟩ := exists_mem_gal_order_sub_one (p := p) hN0 hpN
  have e1 := w0 c hc' g hg
  have e2 := wy c hc' g hg
  rw [← hy g hg, ← hy _ (conj_gal hg)] at e1
  rw [e2] at e1
  have hnn : 3 ≤ n := hpar.n3
  have hN3 := hpar.three
  have hwr : r ≤ w ∧ (w - r = n - 1 ∨ w - r = n) := by
    rcases hw with rfl | rfl <;> omega
  have e3 : omU p g ^ w = omU p g ^ r * omU p g ^ (w - r) := by
    rw [← pow_add]; congr 1; omega
  rw [e3] at e1
  have e4 : omU p g ^ (w - r) = 1 := mul_left_cancel (a := omU p g ^ r) (by rw [e1, mul_one])
  have e5 := hgen _ e4
  rcases hwr.2 with h | h
  · exact hd1 (h ▸ e5)
  · exact hd2 (h ▸ e5)
end TraceIdentityContradictionNonDvd

open TwistedCountIntegralityAnyRank in
theorem traceIdentityExclusionNonDvd_of_charSum (sb : CharSumIdentityAnyRank) (sc : DworkCharacterSumEvaluation) (sd : PowerResidueJacobiSumChar) (art : CharacterMultiplicityAgreementModP) : TraceIdentityExclusionNonDvd := by
  intro N n u p _ j J θ e b B hpar hp hd1 hd2 hθ H
  have hN := hpar.odd
  have hN0 : 0 < N := hN.pos
  have hN3 := hpar.three
  have : NeZero N := ⟨hN0.ne'⟩
  have hpN : ¬ p ∣ N := fun h => hp (Dvd.dvd.mul_left h 2)
  obtain ⟨r, a, hnz, hr, hr2, ha0, hasum⟩ := exists_nonzero_label_list hpar
  obtain ⟨ε1, w1, hw1, hY1⟩ := sb N n u r a hpar hnz
  obtain ⟨ε2, c, w2, hw2, hY2⟩ := sc N n u hpar
  let Pr : Ideal Zb → G → Prop := fun P φ => IsDegreeOnePrimeWithFrobenius₂ N p P φ ∧ Off B P ∧ (c ≠ 0 → (c : Zb) ∉ P)
  have hPr : ∀ P φ, Pr P φ → IsDegreeOnePrimeWithFrobenius₂ N p P φ := fun _ _ h => h.1
  have gθ : ∀ i, Gd (AutomorphyLiftingStatement.cyc N) (iv (θ i)) := fun i => Gd.iv ⟨(hθ i).1, (hθ i).2.1⟩
  have wθ : ∀ i, HasCyclotomicWeight (AutomorphyLiftingStatement.cyc N) (iv (θ i)) (N - 2) := fun i => weight_inv_of_dual fun c' hc' g hg => by
    apply Units.ext
    have := (hθ i).2.2.2 c' hc' g hg
    rw [Units.val_mul, Units.val_pow_eq_pow_val, modCyclotomicUnit_val, Units.val_one]
    exact this
  have hα : ∀ i, (((2 * (e i).val : ℕ)) : ZMod (2 * N)) ≠ 0 := fun i h0 => by
    rw [ZMod.natCast_eq_zero_iff] at h0
    have h1 : N ∣ (e i).val := Nat.dvd_of_mul_dvd_mul_left two_pos h0
    have h2 : (e i).val = 0 := Nat.eq_zero_of_dvd_of_lt h1 (ZMod.val_lt _)
    exact (hθ i).2.2.1 ((ZMod.val_eq_zero _).1 h2)
  have hαN : ∀ i, (((2 * (e i).val : ℕ)) : ZMod (2 * N)) + (N : ZMod (2 * N)) ≠ 0 := fun i h0 => by
    rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff] at h0
    obtain ⟨x, hx⟩ := h0
    obtain ⟨y, hy⟩ := hN
    have : 2 * (e i).val + N = 2 * (N * x) := by rw [hx]; ring
    omega
  let W : Set ℕ := {N - 2, N - 1}
  have R1 := isVirtualCharacterSum_sum (W := (· + (N - 2)) '' ({0, 1} : Set ℕ)) (k := 1 + 1) (M := AutomorphyLiftingStatement.cyc N) (Pr := Pr) (fun i : Fin n =>
    ((isVirtualCharacterSum_residueJacobiSum sd J hN hp hPr _ (b i) (hα i)).add (isVirtualCharacterSum_residueJacobiSum sd J hN hp hPr _ (b i) (hαN i)).neg).mul_character (gθ i) (wθ i))
  have R2 := isVirtualCharacterSum_quadratic_fermatTwistedCount (n := n) (u := u) J hpar hp hPr ε2 c w2 hw2 fun P φ h => h.2.2
  have hW1 : (· + (N - 2)) '' ({0, 1} : Set ℕ) ⊆ W := by
    rintro _ ⟨x, hx, rfl⟩
    rcases hx with rfl | rfl
    · exact Or.inl (by simp)
    · exact Or.inr (by show 1 + (N - 2) = N - 1; omega)
  have hW2 : ({N - 1} : Set ℕ) ⊆ W := fun x hx => Or.inr hx
  obtain ⟨X, Y, hc, hz, hv⟩ := (R1.mono hW1 le_rfl).add (R2.mono hW2 le_rfl)
  have hj : IsAdmissibleJacobiExponent₂ p N r (fun i => w1 * a i) := by
    refine ⟨hN0, hpN, hr2, fun i => ?_, by rw [← Finset.mul_sum, hasum, mul_zero]⟩
    rcases hw1 with rfl | rfl
    · simpa using ha0 i
    · simpa using ha0 i
  let ψ0 : G → (kl p)ˣ := fun g => omU p g * thU J N r (fun i => w1 * a i) g
  have g0 : Gd (AutomorphyLiftingStatement.cyc N) ψ0 := (smoothCharacter_modCyclotomic _).mul (smoothCharacter_jacobi J hj)
  have w0 : HasCyclotomicWeight (AutomorphyLiftingStatement.cyc N) ψ0 r := by
    have h1 := (weight_modCyclotomic_two (p := p) (AutomorphyLiftingStatement.cyc N) (fun c' _ g _ => by
      rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm])).mul (wt_th J hj)
    rwa [show 2 + (r - 2) = r by omega] at h1
  have hsx := neg_one_pow_mul_unit_mul_eq_one_or_neg_one (N - 2) r ε1
  have key : ∀ P φ, Pr P φ → rs p (j ((-1) ^ (N - 2) * ((ε1 : ℤ) : Qb) * (-1) ^ r *
      ((GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P : Qb) * ((-1) ^ r * fermatJacobiTwistedCount N r (fun i => w1 * a i) P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P))))) =
        ev X φ - ev Y φ := fun P φ hh => by
    have hk := hh.1
    have hs := hk.std hN
    have hI := ident (j := j) (u := u) hN hpN hs hk.qp hk.q_mem e b (fun i => ((θ i φ⁻¹ : (kl p)ˣ) : kl p))
      (H P φ hk.max hh.2.1 hk.qp hk.fr)
    have e2 : ∑ᶠ (s : Zb ⧸ P) (_ : s ∈ FQx P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P)), chr 2 P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P) s *
        cnt N n u P (s ^ (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P - 2)) 1 (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P) =
        ((ε2 : ℤ) : Qb) * chr 2 P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P) ((c : ℤ) : Zb ⧸ P) *
          fermatJacobiTwistedCount (2 * N) (N + 1) (vx N n u w2) P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P) := hY2 P _ hs
    rw [hY1 P _ hs, e2] at hI
    have h3 := hv P φ hh
    beta_reduce at h3
    have hs2 : ((-1 : Qb) ^ r) * (-1) ^ r = 1 := by rw [← mul_pow]; simp
    have e3 : (-1) ^ (N - 2) * ((ε1 : ℤ) : Qb) * (-1) ^ r *
        ((GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P : Qb) * ((-1) ^ r * fermatJacobiTwistedCount N r (fun i => w1 * a i) P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P))) =
        (-1) ^ (N - 2) * (((ε1 : ℤ) : Qb) * (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P : Qb) *
          fermatJacobiTwistedCount N r (fun i => w1 * a i) P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P)) := by
      linear_combination ((-1 : Qb) ^ (N - 2) * ((ε1 : ℤ) : Qb) * (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P : Qb) *
        fermatJacobiTwistedCount N r (fun i => w1 * a i) P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P)) * hs2
    rw [e3, ← h3, sub_eq_iff_eq_add.1 hI]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [sub_eq_add_neg]; rfl
  have hval : ∀ P φ, Pr P φ →
      In j ((GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P : Qb) * ((-1) ^ r * fermatJacobiTwistedCount N r (fun i => w1 * a i) P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P))) ∧
      rs p (j ((GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P : Qb) * ((-1) ^ r * fermatJacobiTwistedCount N r (fun i => w1 * a i) P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P)))) =
        ((ψ0 φ : (kl p)ˣ) : kl p) := fun P φ hh => by
    have hk := hh.1
    obtain ⟨i1, i2⟩ := jc J hj hk.max hk.pp hk.N_notMem hk.fr
    have i3 : In j ((-1) ^ r * fermatJacobiTwistedCount N r (fun i => w1 * a i) P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P)) := (in_one.neg.pow r).mul i1
    refine ⟨(in_nat _).mul i3, ?_⟩
    have h3 : ((-1 : kl p) ^ r) * (-1) ^ r = 1 := by rw [← mul_pow]; simp
    have h4 : ((omU p φ : (kl p)ˣ) : kl p) = (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P : kl p) := by
      rw [modCyclotomicUnit_val, om, LocalLiftingRing.B.eps_frob hk.max hk.pp hk.fr, ← map_natCast j, residue_embedding_natCast]
    rw [residue_embedding_mul (in_nat _) i3, residue_embedding_natCast, residue_embedding_mul (in_one.neg.pow r) i1, residue_embedding_neg_one_pow, i2, ← mul_assoc ((-1) ^ r), h3, one_mul,
      ← h4]
    rfl
  let B' : Finset ℕ := B ∪ (2 * N).primeFactors ∪ p.primeFactors ∪ c.natAbs.primeFactors
  have hB : ∀ (P : Ideal Zb) (φ : G), P.IsMaximal → Off B' P → (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P).Prime →
      IsFrob (AutomorphyLiftingStatement.cyc N) P φ → Pr P φ := fun P φ a1 a2 a3 a4 => by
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
    fun Z φ => by simp [TwistedCountIntegralityAnyRank.ev]
  rcases hsx with h1 | h1
  · refine TraceIdentityContradictionNonDvd.contraS art hpar hp hd1 hd2 hr g0 w0 Y X (fun ψ hψ => hz ψ (by rwa [add_comm])) B'
      fun P φ a1 a2 a3 a4 => ?_
    have hh := hB P φ a1 a2 a3 a4
    have k := key P φ hh
    rw [h1, one_mul, (hval P φ hh).2] at k
    rw [hcons, k]; ring
  · refine TraceIdentityContradictionNonDvd.contraS art hpar hp hd1 hd2 hr g0 w0 X Y hz B' fun P φ a1 a2 a3 a4 => ?_
    have hh := hB P φ a1 a2 a3 a4
    have k := key P φ hh
    rw [h1, neg_one_mul, residue_embedding_neg (hval P φ hh).1, (hval P φ hh).2] at k
    rw [hcons]
    linear_combination (-1 : kl p) * k


end DworkFamily.FontaineMazurCoprimeCase

end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open scoped Classical

set_option linter.unusedSectionVars false
noncomputable section
namespace DworkFamily.DworkTraceIdentitySmallPrimes
open DworkFamily.M DworkFamily.DworkMonodromyAllRanks DworkFamily.DworkMonodromyAllRanks.TwistedCountIntegralityAnyRank DworkFamily.FontaineMazurCoprimeCase
attribute [local instance] Ideal.Quotient.field

namespace TraceIdentityContradictionSmall
variable {p : ℕ} [Fact p.Prime] {N n u : ℕ}

lemma DD_zero_eq_neg_one {m : ℕ} (hm : 1 < m) {P : Ideal Zb} {Q : ℕ} (hs : Std m P Q) {α : ZMod m} (hα : α ≠ 0) :
    DD m P Q α 0 = -1 :=
  (powerResidueJacobiSumChar_holds m α 0 hm hα P Q hs).2.1 rfl

theorem contraT (art : CharacterMultiplicityAgreementModP) (hpar : IsDworkParameterAnyRank N n u) (hp : ¬ p ∣ 2 * N) (hd2 : ¬ (p - 1) ∣ n)
    {r : ℕ} (hr : r + (n + 1) = N) {ψ0 : G → (kl p)ˣ} (g0 : Gd (AutomorphyLiftingStatement.cyc N) ψ0) (w0 : HasCyclotomicWeight (AutomorphyLiftingStatement.cyc N) ψ0 r)
    (Z1 Z2 : Multiset (G → (kl p)ˣ))
    (hz : ∀ ψ ∈ Z1 + Z2, Gd (AutomorphyLiftingStatement.cyc N) ψ ∧ ∃ w ∈ ({N - 1} : Set ℕ), HasCyclotomicWeight (AutomorphyLiftingStatement.cyc N) ψ w) (B : Finset ℕ)
    (hid : ∀ (P : Ideal Zb) (φ : G), P.IsMaximal → Off B P → (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P).Prime →
      IsFrob (AutomorphyLiftingStatement.cyc N) P φ → ev (ψ0 ::ₘ Z1) φ = ev Z2 φ) : False := by
  have hN0 : 0 < N := hpar.odd.pos
  have hfd := DworkFamily.DworkMonodromyAllRanks.TwistedCountIntegralityAnyRank.fd_cyc hN0
  have hcnt := art p (AutomorphyLiftingStatement.cyc N) (ψ0 ::ₘ Z1) Z2 hfd (fun θ hθ => by
    rw [Multiset.cons_add, Multiset.mem_cons] at hθ
    rcases hθ with rfl | hθ
    · exact g0
    · exact (hz θ hθ).1) ⟨B, hid⟩ ψ0 (Multiset.mem_add.2 (Or.inl (Multiset.mem_cons_self _ _)))
  obtain ⟨y, hyz, hy⟩ : ∃ y ∈ Z1 + Z2, ∀ g ∈ Gal (AutomorphyLiftingStatement.cyc N), y g = ψ0 g := by
    by_contra hno
    have hf : ∀ Z : Multiset (G → (kl p)ˣ), (∀ a ∈ Z, a ∈ Z1 + Z2) →
        Z.filter (fun θ => ∀ g ∈ Gal (AutomorphyLiftingStatement.cyc N), θ g = ψ0 g) = 0 := fun Z hZ =>
      Multiset.filter_eq_nil.2 fun a ha h => hno ⟨a, hZ a ha, h⟩
    rw [Multiset.filter_cons_of_pos _ (fun g _ => rfl),
      hf Z1 (fun a ha => Multiset.mem_add.2 (Or.inl ha)),
      hf Z2 (fun a ha => Multiset.mem_add.2 (Or.inr ha))] at hcnt
    simp at hcnt
  obtain ⟨-, w, hw, wy⟩ := hz y hyz
  obtain ⟨c, hc'⟩ : ∃ c : G, PolarisedDeformation.GreenbergWilesCohomology.Conj c := by
    obtain ⟨f⟩ : Nonempty (Qb →+* ℂ) := ⟨(IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom⟩
    obtain ⟨c, hc⟩ := CharactersWithLocalConditions.exists_conj f
    exact ⟨c, f, hc⟩
  have hpN : ¬ p ∣ N := fun h => hp (Dvd.dvd.mul_left h 2)
  obtain ⟨g, hg, hgen⟩ := DworkFamily.FontaineMazurCoprimeCase.TraceIdentityContradictionNonDvd.exists_mem_gal_order_sub_one (p := p) hN0 hpN
  have e1 := w0 c hc' g hg
  have e2 := wy c hc' g hg
  rw [← hy g hg, ← hy _ (conj_gal hg)] at e1
  rw [e2] at e1
  have hw' : w = N - 1 := hw
  have hwr : r ≤ w ∧ w - r = n := by omega
  have e3 : omU p g ^ w = omU p g ^ r * omU p g ^ (w - r) := by
    rw [← pow_add]; congr 1; omega
  rw [e3] at e1
  have e4 : omU p g ^ (w - r) = 1 := mul_left_cancel (a := omU p g ^ r) (by rw [e1, mul_one])
  exact hd2 (hwr.2 ▸ hgen _ e4)
end TraceIdentityContradictionSmall

theorem killX0 : KillX0 := by
  intro N n u p _ j J θ e B hpar hp hd2 he H
  have hN := hpar.odd
  have hN0 : 0 < N := hN.pos
  have hN3 := hpar.three
  have : NeZero N := ⟨hN0.ne'⟩
  have hpN : ¬ p ∣ N := fun h => hp (Dvd.dvd.mul_left h 2)
  obtain ⟨r, a, hnz, hr, hr2, ha0, hasum⟩ := exists_nonzero_label_list hpar
  obtain ⟨ε1, w1, hw1, hY1⟩ := DworkFamily.DworkMonodromyAllRanks.charSumIdentityAnyRank_holds N n u r a hpar hnz
  obtain ⟨ε2, c, w2, hw2, hY2⟩ := DworkFamily.DworkMonodromyAllRanks.dworkCharacterSumEvaluation_holds N n u hpar
  let Pr : Ideal Zb → G → Prop := fun P φ => IsDegreeOnePrimeWithFrobenius₂ N p P φ ∧ Off B P ∧ (c ≠ 0 → (c : Zb) ∉ P)
  have hPr : ∀ P φ, Pr P φ → IsDegreeOnePrimeWithFrobenius₂ N p P φ := fun _ _ h => h.1
  have hα : ∀ i, (((2 * (e i).val : ℕ)) : ZMod (2 * N)) ≠ 0 := fun i h0 => by
    rw [ZMod.natCast_eq_zero_iff] at h0
    have h1 : N ∣ (e i).val := Nat.dvd_of_mul_dvd_mul_left two_pos h0
    have h2 : (e i).val = 0 := Nat.eq_zero_of_dvd_of_lt h1 (ZMod.val_lt _)
    exact he i ((ZMod.val_eq_zero _).1 h2)
  have hαN : ∀ i, (((2 * (e i).val : ℕ)) : ZMod (2 * N)) + (N : ZMod (2 * N)) ≠ 0 := fun i h0 => by
    rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff] at h0
    obtain ⟨x, hx⟩ := h0
    obtain ⟨y, hy⟩ := hN
    have : 2 * (e i).val + N = 2 * (N * x) := by rw [hx]; ring
    omega
  obtain ⟨X, Y, hc, hz, hv⟩ := isVirtualCharacterSum_quadratic_fermatTwistedCount (n := n) (u := u) J hpar hp hPr ε2 c w2 hw2 fun P φ h => h.2.2
  have hj : IsAdmissibleJacobiExponent₂ p N r (fun i => w1 * a i) := by
    refine ⟨hN0, hpN, hr2, fun i => ?_, by rw [← Finset.mul_sum, hasum, mul_zero]⟩
    rcases hw1 with rfl | rfl
    · simpa using ha0 i
    · simpa using ha0 i
  let ψ0 : G → (kl p)ˣ := fun g => omU p g * thU J N r (fun i => w1 * a i) g
  have g0 : Gd (AutomorphyLiftingStatement.cyc N) ψ0 := (smoothCharacter_modCyclotomic _).mul (smoothCharacter_jacobi J hj)
  have w0 : HasCyclotomicWeight (AutomorphyLiftingStatement.cyc N) ψ0 r := by
    have h1 := (weight_modCyclotomic_two (p := p) (AutomorphyLiftingStatement.cyc N) (fun c' _ g _ => by
      rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm])).mul (wt_th J hj)
    rwa [show 2 + (r - 2) = r by omega] at h1
  have hsx := neg_one_pow_mul_unit_mul_eq_one_or_neg_one (N - 2) r ε1
  have key : ∀ P φ, Pr P φ → rs p (j ((-1) ^ (N - 2) * ((ε1 : ℤ) : Qb) * (-1) ^ r *
      ((GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P : Qb) * ((-1) ^ r * fermatJacobiTwistedCount N r (fun i => w1 * a i) P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P))))) =
        ev X φ - ev Y φ := fun P φ hh => by
    have hk := hh.1
    have hs := hk.std hN
    have hI := ident (j := j) (u := u) hN hpN hs hk.qp hk.q_mem e (fun _ => 0)
      (fun i => ((θ i φ⁻¹ : (kl p)ˣ) : kl p)) (fun s hs1 hs2 => by
        rw [H P φ hk.max hh.2.1 hk.qp hk.fr s hs1 hs2]
        exact Finset.sum_congr rfl fun i _ => by simp)
    have h2N : 1 < 2 * N := by omega
    have hzero : ∑ i : Fin n, ((θ i φ⁻¹ : (kl p)ˣ) : kl p) *
        (rs p (j (DD (2 * N) P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P) ((2 * (e i).val : ℕ) : ZMod (2 * N)) 0)) -
          rs p (j (DD (2 * N) P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P)
            (((2 * (e i).val : ℕ) : ZMod (2 * N)) + (N : ZMod (2 * N))) 0))) = 0 :=
      Finset.sum_eq_zero fun i _ => by
        rw [TraceIdentityContradictionSmall.DD_zero_eq_neg_one h2N hs (hα i), TraceIdentityContradictionSmall.DD_zero_eq_neg_one h2N hs (hαN i), sub_self, mul_zero]
    have hI' := hI.trans hzero
    have e2 : ∑ᶠ (s : Zb ⧸ P) (_ : s ∈ FQx P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P)), chr 2 P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P) s *
        cnt N n u P (s ^ (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P - 2)) 1 (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P) =
        ((ε2 : ℤ) : Qb) * chr 2 P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P) ((c : ℤ) : Zb ⧸ P) *
          fermatJacobiTwistedCount (2 * N) (N + 1) (vx N n u w2) P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P) := hY2 P _ hs
    rw [hY1 P _ hs, e2] at hI'
    have h3 := hv P φ hh
    beta_reduce at h3
    have hs2 : ((-1 : Qb) ^ r) * (-1) ^ r = 1 := by rw [← mul_pow]; simp
    have e3 : (-1) ^ (N - 2) * ((ε1 : ℤ) : Qb) * (-1) ^ r *
        ((GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P : Qb) * ((-1) ^ r * fermatJacobiTwistedCount N r (fun i => w1 * a i) P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P))) =
        (-1) ^ (N - 2) * (((ε1 : ℤ) : Qb) * (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P : Qb) *
          fermatJacobiTwistedCount N r (fun i => w1 * a i) P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P)) := by
      linear_combination ((-1 : Qb) ^ (N - 2) * ((ε1 : ℤ) : Qb) * (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P : Qb) *
        fermatJacobiTwistedCount N r (fun i => w1 * a i) P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P)) * hs2
    rw [e3, ← h3]
    exact sub_eq_zero.1 hI'
  have hval : ∀ P φ, Pr P φ →
      In j ((GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P : Qb) * ((-1) ^ r * fermatJacobiTwistedCount N r (fun i => w1 * a i) P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P))) ∧
      rs p (j ((GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P : Qb) * ((-1) ^ r * fermatJacobiTwistedCount N r (fun i => w1 * a i) P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P)))) =
        ((ψ0 φ : (kl p)ˣ) : kl p) := fun P φ hh => by
    have hk := hh.1
    obtain ⟨i1, i2⟩ := jc J hj hk.max hk.pp hk.N_notMem hk.fr
    have i3 : In j ((-1) ^ r * fermatJacobiTwistedCount N r (fun i => w1 * a i) P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P)) := (in_one.neg.pow r).mul i1
    refine ⟨(in_nat _).mul i3, ?_⟩
    have h3 : ((-1 : kl p) ^ r) * (-1) ^ r = 1 := by rw [← mul_pow]; simp
    have h4 : ((omU p φ : (kl p)ˣ) : kl p) = (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P : kl p) := by
      rw [modCyclotomicUnit_val, om, LocalLiftingRing.B.eps_frob hk.max hk.pp hk.fr, ← map_natCast j, residue_embedding_natCast]
    rw [residue_embedding_mul (in_nat _) i3, residue_embedding_natCast, residue_embedding_mul (in_one.neg.pow r) i1, residue_embedding_neg_one_pow, i2, ← mul_assoc ((-1) ^ r), h3, one_mul,
      ← h4]
    rfl
  let B' : Finset ℕ := B ∪ (2 * N).primeFactors ∪ p.primeFactors ∪ c.natAbs.primeFactors
  have hB : ∀ (P : Ideal Zb) (φ : G), P.IsMaximal → Off B' P → (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P).Prime →
      IsFrob (AutomorphyLiftingStatement.cyc N) P φ → Pr P φ := fun P φ a1 a2 a3 a4 => by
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
    fun Z φ => by simp [TwistedCountIntegralityAnyRank.ev]
  rcases hsx with h1 | h1
  · refine TraceIdentityContradictionSmall.contraT DworkFamily.FontaineMazurCoprimeCase.characterMultiplicityAgreementModP_holds hpar hp hd2 hr g0 w0 Y X (fun ψ hψ => hz ψ (by rwa [add_comm])) B'
      fun P φ a1 a2 a3 a4 => ?_
    have hh := hB P φ a1 a2 a3 a4
    have k := key P φ hh
    rw [h1, one_mul, (hval P φ hh).2] at k
    rw [hcons, k]; ring
  · refine TraceIdentityContradictionSmall.contraT DworkFamily.FontaineMazurCoprimeCase.characterMultiplicityAgreementModP_holds hpar hp hd2 hr g0 w0 X Y hz B' fun P φ a1 a2 a3 a4 => ?_
    have hh := hB P φ a1 a2 a3 a4
    have k := key P φ hh
    rw [h1, neg_one_mul, residue_embedding_neg (hval P φ hh).1, (hval P φ hh).2] at k
    rw [hcons]
    linear_combination (-1 : kl p) * k

end DworkFamily.DworkTraceIdentitySmallPrimes

end
end
