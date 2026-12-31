import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.TwistedCountsIntegral
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.CharacterSums
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.Statement
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField
open scoped Classical

set_option linter.unusedSectionVars false
noncomputable section
namespace DworkFamily.M
open TwistedCountIntegrality
attribute [local instance] Ideal.Quotient.field

namespace TwistedCountIntegrality
variable {p : ℕ} [Fact p.Prime] {N n u : ℕ}

lemma fd_cyc (hN : 0 < N) : FiniteDimensional ℚ (AutomorphyLiftingStatement.cyc N) := by
  have hf : Set.Finite {z : Qb | z ^ N = 1} :=
    ((Polynomial.nthRoots N (1 : Qb)).toFinset.finite_toSet).subset fun x hx => by
      rw [Finset.mem_coe, Multiset.mem_toFinset]
      exact (Polynomial.mem_nthRoots hN).2 hx
  have := hf.to_subtype
  exact IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x

theorem contra (art : ART) (hpar : Par N n u) (hp : ¬ p ∣ 2 * N) (norms_le_uniformBound : 8 * n + 8 < p) {r : ℕ}
    (hr : r + (n + 1) = N) {ψ0 : G → (kl p)ˣ} (g0 : Gd (AutomorphyLiftingStatement.cyc N) ψ0) (w0 : Wt (AutomorphyLiftingStatement.cyc N) ψ0 r)
    (Z1 Z2 : Multiset (G → (kl p)ˣ)) (hc : Multiset.card Z1 + Multiset.card Z2 ≤ n * (1 + 1) + 1)
    (hz : ∀ ψ ∈ Z1 + Z2, Gd (AutomorphyLiftingStatement.cyc N) ψ ∧ ∃ w ∈ ({N - 2, N - 1} : Set ℕ), Wt (AutomorphyLiftingStatement.cyc N) ψ w) (B : Finset ℕ)
    (hid : ∀ (P : Ideal Zb) (φ : G), P.IsMaximal → Off B P → (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P).Prime →
      IsFrob (AutomorphyLiftingStatement.cyc N) P φ → ev (ψ0 ::ₘ Z1) φ = ev Z2 φ) : False := by
  have hN0 : 0 < N := hpar.odd.pos
  have hfd := fd_cyc hN0
  have hrel := art p (AutomorphyLiftingStatement.cyc N) (ψ0 ::ₘ Z1) Z2 hfd (fun θ hθ => by
    rw [Multiset.cons_add, Multiset.mem_cons] at hθ
    rcases hθ with rfl | hθ
    · exact g0
    · exact (hz θ hθ).1) (by
      rw [Multiset.card_cons]; omega) ⟨B, hid⟩
  obtain ⟨y, ys, hy, -, rfl⟩ := Multiset.rel_cons_left.1 hrel
  obtain ⟨-, w, hw, wy⟩ := hz y (Multiset.mem_add.2 (Or.inr (Multiset.mem_cons_self _ _)))
  obtain ⟨c, hc'⟩ : ∃ c : G, PolarisedDeformation.GreenbergWilesCohomology.Conj c := by
    obtain ⟨f⟩ : Nonempty (Qb →+* ℂ) := ⟨(IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom⟩
    obtain ⟨c, hc⟩ := CharactersWithLocalConditions.exists_conj f
    exact ⟨c, f, hc⟩
  have hpN : ¬ p ∣ N := fun h => hp (Dvd.dvd.mul_left h 2)
  obtain ⟨g, hg, hgen⟩ := exists_gen (p := p) hN0 hpN
  have e1 := w0 c hc' g hg
  have e2 := wy c hc' g hg
  rw [hy g hg, hy _ (conj_gal hg)] at e1
  rw [e2] at e1
  have hnn : 3 ≤ n := by
    have h1 := hpar.np.two_le
    have h2 := hpar.n2
    have h3 := hpar.np.odd_of_ne_two h2
    obtain ⟨a, ha⟩ := h3
    omega
  have hN3 := hpar.three
  have hwr : r < w ∧ w - r < p - 1 := by
    rcases hw with rfl | rfl <;> omega
  refine hgen (w - r) (by omega) hwr.2 ?_
  have e3 : omU p g ^ w = omU p g ^ r * omU p g ^ (w - r) := by
    rw [← pow_add]; congr 1; omega
  rw [e3] at e1
  exact mul_left_cancel (a := omU p g ^ r) (by rw [e1, mul_one])
end TwistedCountIntegrality

theorem kill (sb : FibreCountSumJacobi) (sc : QuadraticWeightedCountSumJacobi) (sd : PowerResidueJacobiSumChar) (art : ART) : Kill := by
  intro N n u p _ j J θ e b B hpar hp norms_le_uniformBound hθ H
  have hN := hpar.odd
  have hN0 : 0 < N := hN.pos
  have hN3 := hpar.three
  have : NeZero N := ⟨hN0.ne'⟩
  have hpN : ¬ p ∣ N := fun h => hp (Dvd.dvd.mul_left h 2)
  obtain ⟨r, a, hnz, hr, hr2, ha0, hasum⟩ := exists_listsNonzeroLabels hpar
  obtain ⟨ε1, w1, hw1, hY1⟩ := sb N n u r a hpar hnz
  obtain ⟨ε2, c, w2, hw2, hY2⟩ := sc N n u hpar
  let Pr : Ideal Zb → G → Prop := fun P φ => IsDegreeOnePrimeWithFrobenius N p P φ ∧ Off B P ∧ (c ≠ 0 → (c : Zb) ∉ P)
  have hPr : ∀ P φ, Pr P φ → IsDegreeOnePrimeWithFrobenius N p P φ := fun _ _ h => h.1
  have gθ : ∀ i, Gd (AutomorphyLiftingStatement.cyc N) (iv (θ i)) := fun i => Gd.iv ⟨(hθ i).1, (hθ i).2.1⟩
  have wθ : ∀ i, Wt (AutomorphyLiftingStatement.cyc N) (iv (θ i)) (N - 2) := fun i => weight_inv_of_mul_conj_eq_one fun c' hc' g hg => by
    apply Units.ext
    have := (hθ i).2.2.2 c' hc' g hg
    rw [Units.val_mul, Units.val_pow_eq_pow_val, coe_modCyclotomicCharacterUnit, Units.val_one]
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
  have R1 := isDifferenceOfCharacterSums_sum (W := (· + (N - 2)) '' ({0, 1} : Set ℕ)) (k := 1 + 1) (M := AutomorphyLiftingStatement.cyc N) (Pr := Pr) (fun i : Fin n =>
    ((isDifferenceOfCharacterSums_jacobiSum sd J hN hp hPr _ (b i) (hα i)).add (isDifferenceOfCharacterSums_jacobiSum sd J hN hp hPr _ (b i) (hαN i)).neg).differenceOfCharacterSums_mul_character (gθ i) (wθ i))
  have R2 := isDifferenceOfCharacterSums_fermatTwistedCount (n := n) (u := u) J hpar hp hPr ε2 c w2 hw2 fun P φ h => h.2.2
  have hW1 : (· + (N - 2)) '' ({0, 1} : Set ℕ) ⊆ W := by
    rintro _ ⟨x, hx, rfl⟩
    rcases hx with rfl | rfl
    · exact Or.inl (by simp)
    · exact Or.inr (by show 1 + (N - 2) = N - 1; omega)
  have hW2 : ({N - 1} : Set ℕ) ⊆ W := fun x hx => Or.inr hx
  obtain ⟨X, Y, hc, hz, hv⟩ := (R1.mono hW1 le_rfl).add (R2.mono hW2 le_rfl)
  have hj : IsAdmissibleJacobiExponent p N r (fun i => w1 * a i) := by
    refine ⟨hN0, hpN, hr2, fun i => ?_, by rw [← Finset.mul_sum, hasum, mul_zero]⟩
    rcases hw1 with rfl | rfl
    · simpa using ha0 i
    · simpa using ha0 i
  let ψ0 : G → (kl p)ˣ := fun g => omU p g * thU J N r (fun i => w1 * a i) g
  have g0 : Gd (AutomorphyLiftingStatement.cyc N) ψ0 := (smooth_modCyclotomicCharacter _).mul (smooth_jacobiCharacter J hj)
  have w0 : Wt (AutomorphyLiftingStatement.cyc N) ψ0 r := by
    have h1 := (weight_modCyclotomicCharacter_two (p := p) (AutomorphyLiftingStatement.cyc N) (fun c' _ g _ => by
      rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm])).mul (wt_th J hj)
    rwa [show 2 + (r - 2) = r by omega] at h1
  have hsx := sign_mul_unit_mul_sign_eq_one_or_neg_one (N - 2) r ε1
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
      rw [coe_modCyclotomicCharacterUnit, om, LocalLiftingRing.B.eps_frob hk.max hk.pp hk.fr, ← map_natCast j, residueMap_embedding_natCast]
    rw [residueMap_embedding_mul (in_nat _) i3, residueMap_embedding_natCast, residueMap_embedding_mul (in_one.neg.pow r) i1, residueMap_embedding_neg_one_pow, i2, ← mul_assoc ((-1) ^ r), h3, one_mul,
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
    fun Z φ => by simp [TwistedCountIntegrality.ev]
  rcases hsx with h1 | h1
  · refine contra art hpar hp norms_le_uniformBound hr g0 w0 Y X (by omega) (fun ψ hψ => hz ψ (by rwa [add_comm])) B'
      fun P φ a1 a2 a3 a4 => ?_
    have hh := hB P φ a1 a2 a3 a4
    have k := key P φ hh
    rw [h1, one_mul, (hval P φ hh).2] at k
    rw [hcons, k]; ring
  · refine contra art hpar hp norms_le_uniformBound hr g0 w0 X Y hc hz B' fun P φ a1 a2 a3 a4 => ?_
    have hh := hB P φ a1 a2 a3 a4
    have k := key P φ hh
    rw [h1, neg_one_mul, residueMap_embedding_neg (hval P φ hh).1, (hval P φ hh).2] at k
    rw [hcons]
    linear_combination (-1 : kl p) * k

end DworkFamily.M

end
end
section
set_option linter.unusedSectionVars false
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DworkFamily.M
def SumB₂ : Prop := ∀ (N n u r : ℕ) (a : Fin r → ZMod N), Par₂ N n u → ListsNonzeroLabels N n u r a → ∃ (ε : ℤˣ) (w : ZMod N), (w = 1 ∨ w = -1) ∧
  ∀ (P : Ideal Zb) (Q : ℕ), Std (2 * N) P Q →
    ∑ᶠ (s : Zb ⧸ P) (_ : s ∈ FQx P Q), cnt N n u P (s ^ (Q - 2)) 1 Q =
      (ε : ℤ) * (Q : Qb) * fermatJacobiTwistedCount N r (fun i => w * a i) P Q
def SumC₂ : Prop := ∀ (N n u : ℕ), Par₂ N n u → ∃ (ε : ℤˣ) (c : ℤ) (w : ZMod (2 * N)), (w = 1 ∨ w = -1) ∧
  ∀ (P : Ideal Zb) (Q : ℕ), Std (2 * N) P Q →
    ∑ᶠ (s : Zb ⧸ P) (_ : s ∈ FQx P Q), chr 2 P Q s * cnt N n u P (s ^ (Q - 2)) 1 Q =
      (ε : ℤ) * chr 2 P Q (c : Zb ⧸ P) * fermatJacobiTwistedCount (2 * N) (N + 1)
        (fun i : Fin (N + 1) => w * if i.val < N then 2 * ((lab N n u (i.val : ZMod N)).val : ZMod (2 * N)) + N
          else -(N : ZMod (2 * N))) P Q
end DworkFamily.M
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial
noncomputable section
namespace DworkFamily.M
def CaseI₂ : Prop := ∀ (N n u p : ℕ) [Fact p.Prime] (j : Qb →+* Ql p) (J : Jac p j) (F : Fam N n u p j J)
  (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) (X0 : GL (Fin n) (kl p)), Par₂ N n u → ¬ p ∣ 2 * N → 8 * n + 8 < p → IsAdaptedBasisAtZero F p0 X0 →
  (∀ g, Geo g → IsDiagonalGL (X0⁻¹ * F.rhob g * X0)) → False
def TrId₂ : Prop := ∀ (N n u p : ℕ) [Fact p.Prime] (j : Qb →+* Ql p) (J : Jac p j) (F : Fam N n u p j J)
  (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) (X0 : GL (Fin n) (kl p)), Par₂ N n u → ¬ p ∣ 2 * N → 8 * n + 8 < p → IsAdaptedBasisAtZero F p0 X0 →
  (∀ g, Geo g → IsDiagonalGL (X0⁻¹ * F.rhob g * X0)) →
  ∃ (θ : Fin n → G → (kl p)ˣ) (e : Fin n → ZMod N) (b : Fin n → ZMod (2 * N)) (B : Finset ℕ),
    (∀ i, IsHom (Gal (cyc N)) (θ i) ∧ Sm (Gal (cyc N)) (θ i) ∧ e i ≠ 0 ∧
      ∀ c, PolarisedDeformation.GreenbergWilesCohomology.Conj c → ∀ g ∈ Gal (cyc N), ((θ i g * θ i (c * g * c⁻¹) : (kl p)ˣ) : kl p) * om p g ^ (N - 2) = 1) ∧
    ∀ (P : Ideal Zb) (φ : G), P.IsMaximal → Off B P → (GaloisComparison.qq (cyc N) P).Prime → IsFrob (cyc N) P φ →
      ∀ s ∈ FQx P (GaloisComparison.qq (cyc N) P), s ≠ 1 →
        rs p (j ((-1) ^ (N - 2) * cnt N n u P (s ^ (GaloisComparison.qq (cyc N) P - 2)) 1 (GaloisComparison.qq (cyc N) P))) =
          ∑ i, ((θ i φ⁻¹ : (kl p)ˣ) : kl p) * rs p (j (chr N P (GaloisComparison.qq (cyc N) P) s)) ^ (e i).val *
            rs p (j (chr (2 * N) P (GaloisComparison.qq (cyc N) P) (1 - s))) ^ (b i).val
def Kill₂ : Prop := ∀ (N n u p : ℕ) [Fact p.Prime] (j : Qb →+* Ql p) (J : Jac p j)
  (θ : Fin n → G → (kl p)ˣ) (e : Fin n → ZMod N) (b : Fin n → ZMod (2 * N)) (B : Finset ℕ),
  Par₂ N n u → ¬ p ∣ 2 * N → 8 * n + 8 < p →
  (∀ i, IsHom (Gal (cyc N)) (θ i) ∧ Sm (Gal (cyc N)) (θ i) ∧ e i ≠ 0 ∧
    ∀ c, PolarisedDeformation.GreenbergWilesCohomology.Conj c → ∀ g ∈ Gal (cyc N), ((θ i g * θ i (c * g * c⁻¹) : (kl p)ˣ) : kl p) * om p g ^ (N - 2) = 1) →
  (∀ (P : Ideal Zb) (φ : G), P.IsMaximal → Off B P → (GaloisComparison.qq (cyc N) P).Prime → IsFrob (cyc N) P φ →
    ∀ s ∈ FQx P (GaloisComparison.qq (cyc N) P), s ≠ 1 →
      rs p (j ((-1) ^ (N - 2) * cnt N n u P (s ^ (GaloisComparison.qq (cyc N) P - 2)) 1 (GaloisComparison.qq (cyc N) P))) =
        ∑ i, ((θ i φ⁻¹ : (kl p)ˣ) : kl p) * rs p (j (chr N P (GaloisComparison.qq (cyc N) P) s)) ^ (e i).val *
          rs p (j (chr (2 * N) P (GaloisComparison.qq (cyc N) P) (1 - s))) ^ (b i).val) → False
end DworkFamily.M
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement Finset
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace DworkFamily.M.TwistedCountIntegrality
variable {N n u : ℕ}
section
variable (h : Par₂ N n u) [NeZero N]
include h
lemma par_pos₂ : 0 < N := by have := h.three; omega
lemma nt₂ : Nontrivial (ZMod N) := by
  have : Fact (1 < N) := ⟨by have := h.three; omega⟩
  infer_instance
lemma zmod_cast_pow_rank_eq_one : (u : ZMod N) ^ n = 1 := by
  rw [← h.ord]; exact pow_orderOf_eq_one _
lemma zero_notin₂ : (0 : ZMod N) ∉ (range n).image fun i => (u : ZMod N) ^ i := by
  have := nt₂ h
  intro h0
  obtain ⟨i, hi, e⟩ := mem_image.1 h0
  have hi' : i < n := mem_range.1 hi
  have h1 : (u : ZMod N) ^ n = 0 := by
    rw [show n = i + (n - i) by omega, pow_add, e, zero_mul]
  rw [zmod_cast_pow_rank_eq_one h] at h1
  exact one_ne_zero h1
lemma card_A₂ : ((range n).image fun i => (u : ZMod N) ^ i).card = n := by
  rw [card_image_of_injOn, card_range]
  intro a ha b hb e
  have h1 := pow_injOn_Iio_orderOf (x := (u : ZMod N))
  rw [h.ord] at h1
  exact h1 (by simpa using ha) (by simpa using hb) e
lemma card_Sa₂ : (ZeroAndPowersFinset N n u).card = n + 1 := by
  rw [ZeroAndPowersFinset, card_insert_of_notMem (zero_notin₂ h), card_A₂ h]
lemma sum_A₂ : ∑ k ∈ (range n).image (fun i => (u : ZMod N) ^ i), k = 0 := by
  have hinj : Set.InjOn (fun i => (u : ZMod N) ^ i) (range n : Set ℕ) := by
    intro a ha b hb e
    have h1 := pow_injOn_Iio_orderOf (x := (u : ZMod N))
    rw [h.ord] at h1
    exact h1 (by simpa using ha) (by simpa using hb) e
  rw [sum_image hinj]
  have h1 := mul_neg_geom_sum (u : ZMod N) n
  rw [zmod_cast_pow_rank_eq_one h, sub_self] at h1
  have hn1 : 1 < n := h.np.one_lt
  exact (h.unit 1 one_pos hn1).mul_right_eq_zero.1 (by simpa using h1)
lemma sum_all₂ : ∑ k : ZMod N, k = 0 := by
  have h1 : ∑ k : ZMod N, k = - ∑ k : ZMod N, k := by
    rw [← sum_neg_distrib]
    exact (Equiv.sum_comp (Equiv.neg (ZMod N)) (fun k => k)).symm
  have h2 : (2 : ZMod N) * ∑ k : ZMod N, k = 0 := by
    rw [two_mul]; nth_rw 1 [h1]; simp
  have h3 : IsUnit (2 : ZMod N) := by
    have := (ZMod.isUnit_iff_coprime 2 N).2 (Nat.coprime_two_left.2 h.odd)
    simpa using this
  exact h3.mul_right_eq_zero.1 h2
lemma sum_univ_label_eq_zero : ∑ k : ZMod N, lab N n u k = 0 := by
  simp only [label_eq_ite_zeroAndPowersFinset]
  have h1 : ∑ k : ZMod N, (if k ∈ ZeroAndPowersFinset N n u then (0 : ZMod N) else k) =
      ∑ k : ZMod N, k - ∑ k ∈ ZeroAndPowersFinset N n u, k := by
    have e : ∀ k : ZMod N, (if k ∈ ZeroAndPowersFinset N n u then (0 : ZMod N) else k) = k - (if k ∈ ZeroAndPowersFinset N n u then k else 0) := by
      intro k; split_ifs <;> simp
    simp only [e]
    rw [sum_sub_distrib, sum_ite_mem, univ_inter]
  rw [h1, sum_all₂ h, ZeroAndPowersFinset, sum_insert (zero_notin₂ h), sum_A₂ h]; simp
lemma fin_bij₂ : Function.Bijective fun k : Fin N => ((k.val : ℕ) : ZMod N) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun a b e => Fin.ext ?_, by simp [ZMod.card]⟩
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 e
  rwa [Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] at this
lemma sum_fin₂ : ∑ k : Fin N, lab N n u ((k.val : ℕ) : ZMod N) = 0 := by
  rw [(fin_bij₂ h).sum_comp (fun k => lab N n u k)]
  exact sum_univ_label_eq_zero h
lemma card_nz₂ : (univ.filter fun k : Fin N => lab N n u ((k.val : ℕ) : ZMod N) ≠ 0).card = N - (n + 1) := by
  have e : (univ.filter fun k : Fin N => lab N n u ((k.val : ℕ) : ZMod N) ≠ 0).card =
      (univ.filter fun k : ZMod N => lab N n u k ≠ 0).card := by
    refine card_bij (fun k _ => ((k.val : ℕ) : ZMod N)) (fun k hk => by simpa using hk) ?_ ?_
    · exact fun a _ b _ e => (fin_bij₂ h).1 e
    · intro b hb
      obtain ⟨a, rfl⟩ := (fin_bij₂ h).2 b
      exact ⟨a, by simpa using hb, rfl⟩
  have e2 : (univ.filter fun k : ZMod N => lab N n u k ≠ 0) = (ZeroAndPowersFinset N n u)ᶜ := by
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_compl, label_eq_ite_zeroAndPowersFinset]
    by_cases hk : k ∈ ZeroAndPowersFinset N n u
    · simp [hk]
    · have : k ≠ 0 := fun h0 => hk (h0 ▸ mem_insert_self _ _)
      simp [hk, this]
  rw [e, e2, card_compl, card_Sa₂ h, ZMod.card]
lemma exists_nonzero_labels_sum_eq_zero : ∃ (r : ℕ) (a : Fin r → ZMod N), ListsNonzeroLabels N n u r a ∧ r + (n + 1) = N ∧ 2 ≤ r ∧ (∀ i, a i ≠ 0) ∧
    ∑ i, a i = 0 := by
  set Ms : Multiset (ZMod N) := ((univ : Finset (Fin N)).val.filter
    (fun k => lab N n u (k.val : ZMod N) ≠ 0)).map (fun k => lab N n u (k.val : ZMod N)) with hMs
  have hlen : Ms.toList.length = N - (n + 1) := by
    rw [Multiset.length_toList, hMs, Multiset.card_map]
    exact card_nz₂ h
  have hmap : (univ : Finset (Fin Ms.toList.length)).val.map Ms.toList.get = Ms := by
    rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]
  have hle : n + 1 ≤ N := by
    have := card_le_univ (ZeroAndPowersFinset N n u)
    rwa [card_Sa₂ h, ZMod.card] at this
  have hsum : ∑ i, Ms.toList.get i = 0 := by
    have h1 : ∑ i, Ms.toList.get i = ((univ : Finset (Fin Ms.toList.length)).val.map Ms.toList.get).sum := rfl
    rw [h1, hmap, hMs]
    have h2 := sum_fin₂ h
    rw [← sum_filter_add_sum_filter_not univ (fun k : Fin N => lab N n u ((k.val : ℕ) : ZMod N) ≠ 0)] at h2
    have h3 : ∑ k ∈ univ.filter (fun k : Fin N => ¬ lab N n u ((k.val : ℕ) : ZMod N) ≠ 0),
        lab N n u ((k.val : ℕ) : ZMod N) = 0 := sum_eq_zero fun k hk => by
      simpa using (mem_filter.1 hk).2
    rw [h3, add_zero] at h2
    exact h2
  have hne : ∀ i, Ms.toList.get i ≠ 0 := fun i => by
    have h1 : Ms.toList.get i ∈ Ms := by
      rw [← Multiset.mem_toList]; exact List.get_mem _ _
    obtain ⟨k, hk, e⟩ := Multiset.mem_map.1 h1
    rw [← e]
    exact (Multiset.mem_filter.1 hk).2
  have norms_le_uniformBound := h.big
  exact ⟨Ms.toList.length, Ms.toList.get, hmap, by omega, by omega, hne, hsum⟩
lemma vx_ne_zero {w : ZMod (2 * N)} (hw : w = 1 ∨ w = -1) (i : Fin (N + 1)) : vx N n u w i ≠ 0 := by
  have hpos := par_pos₂ h
  have h1 : (if i.val < N then 2 * ((lab N n u (i.val : ZMod N)).val : ZMod (2 * N)) + N
      else -(N : ZMod (2 * N))) ≠ 0 := by
    split_ifs
    · intro e
      have e' : (((2 * (lab N n u (i.val : ZMod N)).val + N : ℕ)) : ZMod (2 * N)) = 0 := by
        push_cast; exact e
      rw [ZMod.natCast_eq_zero_iff] at e'
      obtain ⟨a, ha⟩ := h.odd
      obtain ⟨b, hb⟩ := e'
      have : 2 * (lab N n u (i.val : ZMod N)).val + N = 2 * (N * b) := by rw [hb]; ring
      omega
    · intro e
      have e' : ((N : ℕ) : ZMod (2 * N)) = 0 := neg_eq_zero.1 e
      rw [ZMod.natCast_eq_zero_iff] at e'
      have := Nat.le_of_dvd hpos e'
      omega
  unfold vx
  rcases hw with rfl | rfl
  · rw [one_mul]; exact h1
  · rw [neg_one_mul]; exact neg_ne_zero.2 h1
lemma sum_vx_eq_zero (w : ZMod (2 * N)) : ∑ i, vx N n u w i = 0 := by
  have hpos := par_pos₂ h
  unfold vx
  rw [← mul_sum, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, Fin.is_lt, if_true, lt_irrefl, if_false]
  set T := ∑ k : Fin N, (lab N n u ((k.val : ℕ) : ZMod N)).val with hT
  have hd : N ∣ T := by
    rw [← ZMod.natCast_eq_zero_iff, hT, Nat.cast_sum]
    simp only [ZMod.natCast_val, ZMod.cast_id', id]
    exact sum_fin₂ h
  obtain ⟨t, ht⟩ := hd
  obtain ⟨c, hc⟩ := h.odd
  have h1 : ∑ k : Fin N, (2 * ((lab N n u ((k.val : ℕ) : ZMod N)).val : ZMod (2 * N)) + (N : ZMod (2 * N))) =
      ((2 * T + N * N : ℕ) : ZMod (2 * N)) := by
    rw [sum_add_distrib, ← mul_sum, hT]
    simp
  have h2 : ((2 * T + N * N : ℕ) : ZMod (2 * N)) = ((N : ℕ) : ZMod (2 * N)) := by
    rw [show 2 * T + N * N = N + 2 * N * (t + c) by rw [ht]; nth_rw 3 [hc]; ring]
    simp
  rw [h1, h2]
  simp
end
end DworkFamily.M.TwistedCountIntegrality
end
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField DworkFamily DworkFamily.M DworkFamily.M.TwistedCountIntegrality
open scoped Classical
noncomputable section
namespace TotallyRealModularity.D.l
attribute [local instance] Ideal.Quotient.field
variable {p : ℕ} [Fact p.Prime] {j : Qb →+* Ql p} {N n u m : ℕ} {Pq : Ideal Zb → G → Prop} {P : Ideal Zb} {φ : G}

omit [Fact p.Prime] in
lemma dvd_residueCard_sub_one (h : IsDegreeOnePrimeWithFrobenius m p P φ) (hN0 : 0 < m) : m ∣ GaloisComparison.qq (AutomorphyLiftingStatement.cyc m) P - 1 := by
  set Q := GaloisComparison.qq (AutomorphyLiftingStatement.cyc m) P with hQ
  have hq := h.qp
  have hm := h.N_notMem
  have : NeZero m := ⟨hN0.ne'⟩
  have : NeZero (m : Qb) := ⟨Nat.cast_ne_zero.2 hN0.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb m
  let z : Zb := ⟨ζ, FiniteSubfieldCharSum.int_of_pow hN0 hζ.pow_eq_one⟩
  have hinj : Function.Injective (algebraMap Zb Qb) := RingOfIntegers.coe_injective
  have hz : IsPrimitiveRoot z m := IsPrimitiveRoot.of_map_of_injective (f := algebraMap Zb Qb) (hf := hinj) hζ
  have hfix : φ • z = z := RingOfIntegers.ext (fix_root h.fr.1 hζ.pow_eq_one)
  have h1 := h.fr.2 z
  rw [hfix] at h1
  have h2 : Ideal.Quotient.mk P z = Ideal.Quotient.mk P (z ^ Q) := Ideal.Quotient.eq.2 h1
  have h3 : z = z ^ Q := FiniteSubfieldCharSum.mk_inj P hm hz.pow_eq_one
    (by rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]) h2
  have hq1 := hq.one_lt
  refine hz.dvd_of_pow_eq_one _ (mul_left_cancel₀ (hz.ne_zero hN0.ne') ?_)
  rw [← pow_succ', Nat.sub_add_cancel hq1.le, mul_one]
  exact h3.symm

omit [Fact p.Prime] in
lemma frobeniusPlace_std (h : IsDegreeOnePrimeWithFrobenius m p P φ) (h0 : 0 < m) : Std m P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc m) P) :=
  ⟨h.max, h.N_notMem, h.qp.one_lt, ((Nat.modEq_iff_dvd' h.qp.one_lt.le).2 (dvd_residueCard_sub_one h h0)).symm, _, 1, h.qp, h.q_mem,
    (pow_one _).symm⟩

omit [Fact p.Prime] in
lemma residueCard_cyclotomic_eq_four_mul (h : IsDegreeOnePrimeWithFrobenius (4 * N) p P φ) : GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P = GaloisComparison.qq (AutomorphyLiftingStatement.cyc (4 * N)) P ∧ IsDegreeOnePrimeWithFrobenius N p P φ := by
  have := h.max.isPrime
  have hφ : φ ∈ Gal (AutomorphyLiftingStatement.cyc N) := gal_anti' (cyc_mono (Dvd.intro_left 4 rfl)) h.fr.1
  have hfix : ∀ y : 𝓞 (AutomorphyLiftingStatement.cyc N), φ • algebraMap _ Zb y = algebraMap _ Zb y := fun y => by
    apply NumberField.RingOfIntegers.ext
    show φ ((y : AutomorphyLiftingStatement.cyc N) : Qb) = ((y : AutomorphyLiftingStatement.cyc N) : Qb)
    exact (IntermediateField.mem_fixingSubgroup_iff _ φ).1 hφ _ (y : AutomorphyLiftingStatement.cyc N).2
  have hc : GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P = GaloisComparison.qq (AutomorphyLiftingStatement.cyc (4 * N)) P := MonodromyResidueSums.card_res _ P _ h.qp h.q_mem fun y => by
    have := P.neg_mem_iff.2 (h.fr.2 (algebraMap (𝓞 (AutomorphyLiftingStatement.cyc N)) Zb y))
    rwa [neg_sub, hfix] at this
  refine ⟨hc, h.max, nat_notMem_of_mul (b := 4) (by rw [show 2 * N * 4 = 2 * (4 * N) by ring]; exact h.two), h.pp,
    hc ▸ h.qp, hφ, fun x => ?_⟩
  show φ • x - x ^ GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P ∈ P
  rw [hc]; exact h.fr.2 x

lemma chr_m (h0 : 0 < m) (hk : IsDegreeOnePrimeWithFrobenius m p P φ) {γ : Qb} (hγ : γ ^ m = ((-1 : ℤ) : Qb)) :
    rs p (j (chr m P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc m) P) (-1))) = ((kummerCharacter₃ j γ φ : (kl p)ˣ) : kl p) := by
  have ha : (((-1 : ℤ)) : Zb) ∉ P := fun h => hk.max.ne_top ((Ideal.eq_top_iff_one P).2 (by
    have := P.neg_mem_iff.2 h
    simpa using this))
  have := chr_val (j := j) hk.max hk.N_notMem h0 (dvd_residueCard_sub_one hk h0) hk.qp.one_lt (φ := φ) (fun x => hk.fr.2 x) ha
    (by norm_num) hγ
  simpa using this

theorem rp_cyc_residue_DD (sd : PowerResidueJacobiSumChar) (J : Jac p j) (hm : 1 < m) (hp : ¬ p ∣ m) (hPq : ∀ P φ, Pq P φ → IsDegreeOnePrimeWithFrobenius m p P φ)
    (α β : ZMod m) (hα : α ≠ 0) :
    IsDifferenceOfCharacterSums (AutomorphyLiftingStatement.cyc m) Pq (fun P φ => rs p (j (DD m P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc m) P) α β))) {0, 1} 1 := by
  have h0 : 0 < m := by omega
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq (((-1 : ℤ)) : Qb) h0
  have h1 : (-1 : ℤ) ≠ 0 := by norm_num
  have gk : Gd (AutomorphyLiftingStatement.cyc m) (kummerCharacter₃ j γ) := smooth_kummerCharacter h1 h0 hγ
  have wk : Wt (AutomorphyLiftingStatement.cyc m) (kummerCharacter₃ j γ) 0 := weight_kummerCharacter_zero h1 h0 hγ
  have hsd : ∀ P φ, Pq P φ →
      (β ≠ 0 → α + β ≠ 0 → DD m P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc m) P) α β =
        chr m P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc m) P) (-1) ^ (α + β).val *
          fermatJacobiTwistedCount m 3 ![-α, -β, α + β] P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc m) P)) ∧
      (β = 0 → DD m P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc m) P) α β = -1) ∧
      (α + β = 0 → DD m P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc m) P) α β =
        -(chr m P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc m) P) (-1)) ^ α.val) := fun P φ hh =>
    sd m α β hm hα P _ (frobeniusPlace_std (hPq P φ hh) h0)
  by_cases hβ : β = 0
  · exact (isDifferenceOfCharacterSums_character (v := fun _ _ => (1 : kl p)) (w := 0) smooth_character_one wt_one (by simp) (fun _ _ _ => by simp)).neg.congr
      fun P φ hh => by rw [(hsd P φ hh).2.1 hβ, residueMap_embedding_neg in_one, residueMap_embedding_one]
  by_cases hs : α + β = 0
  · refine (isDifferenceOfCharacterSums_character (v := fun _ φ => ((kummerCharacter₃ j γ φ : (kl p)ˣ) : kl p) ^ α.val) (w := 0) (gk.pow α.val) (wk.weight_zero_pow α.val)
      (by simp) (fun _ _ _ => by simp)).neg.congr fun P φ hh => ?_
    rw [(hsd P φ hh).2.2 hs, residueMap_embedding_neg ((in_chr _ _ _ _).pow _), residueMap_embedding_pow (in_chr _ _ _ _), chr_m h0 (hPq P φ hh) hγ]
  · have hj : IsAdmissibleJacobiExponent p m 3 ![-α, -β, α + β] := by
      refine ⟨h0, hp, by omega, fun i => ?_, ?_⟩
      · fin_cases i
        · simpa using hα
        · simpa using hβ
        · simpa using hs
      · simp [Fin.sum_univ_three]; ring
    refine (isDifferenceOfCharacterSums_character (v := fun _ φ => ((kummerCharacter₃ j γ φ : (kl p)ˣ) : kl p) ^ (α + β).val *
        ((thU J m 3 ![-α, -β, α + β] φ : (kl p)ˣ) : kl p)) (w := 0 + (3 - 2))
      ((gk.pow (α + β).val).mul (smooth_jacobiCharacter J hj)) ((wk.weight_zero_pow (α + β).val).mul (wt_th J hj))
      (by simp) (fun _ _ _ => by simp)).neg.congr fun P φ hh => ?_
    have hk := hPq P φ hh
    obtain ⟨i1, i2⟩ := jc J hj hk.max hk.pp hk.N_notMem hk.fr
    rw [(hsd P φ hh).1 hβ hs, residueMap_embedding_mul ((in_chr _ _ _ _).pow _) i1, residueMap_embedding_pow (in_chr _ _ _ _), chr_m h0 hk hγ, i2]
    ring

theorem isDifferenceOfCharacterSums_quadratic_fermatTwistedCount (J : Jac p j) (hpar : Par₂ N n u) (hp : ¬ p ∣ 2 * N) (hPq : ∀ P φ, Pq P φ → IsDegreeOnePrimeWithFrobenius N p P φ)
    (ε : ℤˣ) (c : ℤ) (w : ZMod (2 * N)) (hw : w = 1 ∨ w = -1)
    (hc : ∀ P φ, Pq P φ → c ≠ 0 → (c : Zb) ∉ P) :
    IsDifferenceOfCharacterSums (AutomorphyLiftingStatement.cyc N) Pq (fun P φ => rs p (j ((-1) ^ (N - 2) * (((ε : ℤ) : Qb) *
      chr 2 P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P) ((c : ℤ) : Zb ⧸ P) *
        fermatJacobiTwistedCount (2 * N) (N + 1) (vx N n u w) P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P))))) {N - 1} 1 := by
  have hN := hpar.odd
  have hN3 := hpar.three
  have h2N : 0 < 2 * N := by omega
  by_cases hc0 : c = 0
  · subst hc0
    refine ((isDifferenceOfCharacterSums_zero (W := {N - 1})).mono subset_rfl (Nat.zero_le 1)).congr fun P φ hh => ?_
    have hk := hPq P φ hh
    have hd := hk.dvd hN
    have hq := hk.qp.one_lt
    have hle := Nat.le_of_dvd (by
      have := hk.qp.one_lt
      by_contra hcon
      have : GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P = 2 := by omega
      exact hk.two_notMem (by have := hk.q_mem; rw [‹GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P = 2›] at this; simpa using this)) hd
    have e : chr 2 P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P) (((0 : ℤ) : ℤ) : Zb ⧸ P) = 0 := by
      rw [Int.cast_zero]
      exact chr_zero hk.max (by omega) (Dvd.dvd.trans (Dvd.intro N rfl) hd) two_pos
    rw [e]
    simpa using (residueMap_embedding_zero (j := j))
  · have h2 : (0 : ℕ) < 2 := two_pos
    obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq ((c : ℤ) : Qb) h2
    have hle : AutomorphyLiftingStatement.cyc 2 ≤ AutomorphyLiftingStatement.cyc N := by
      rw [← cyc_two hN]; exact cyc_mono (Dvd.intro N rfl)
    have gk : Gd (AutomorphyLiftingStatement.cyc N) (kummerCharacter₃ j γ) := Gd.anti hle (smooth_kummerCharacter hc0 h2 hγ)
    have wk : Wt (AutomorphyLiftingStatement.cyc N) (kummerCharacter₃ j γ) 0 := Wt.anti hle (weight_kummerCharacter_zero hc0 h2 hγ)
    have : NeZero N := ⟨hN.pos.ne'⟩
    have hj : IsAdmissibleJacobiExponent p (2 * N) (N + 1) (vx N n u w) := ⟨h2N, hp, by omega, vx_ne_zero hpar hw, sum_vx_eq_zero hpar w⟩
    have hx := sign_mul_unit_mul_sign_eq_one_or_neg_one (N - 2) (N + 1) ε
    let y : Ideal Zb → G → Qb := fun P _ => chr 2 P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P) ((c : ℤ) : Zb ⧸ P) *
      ((-1) ^ (N + 1) * fermatJacobiTwistedCount (2 * N) (N + 1) (vx N n u w) P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P))
    refine (IsDifferenceOfCharacterSums.scale (j := j) (y := y) _ hx (isDifferenceOfCharacterSums_character (v := fun _ φ => ((kummerCharacter₃ j γ φ : (kl p)ˣ) : kl p) *
        ((thU J (2 * N) (N + 1) (vx N n u w) φ : (kl p)ˣ) : kl p)) (w := 0 + (N + 1 - 2))
      (gk.mul (gd2 hN (smooth_jacobiCharacter J hj))) (wk.mul (wt2 hN (wt_th J hj)))
      (by show 0 + (N + 1 - 2) = N - 1; omega) (fun _ _ _ => by simp)) ?_ ?_).congr ?_
    · intro P φ hh
      exact (in_chr _ _ _ _).mul ((in_one.neg.pow _).mul (jc2 J hN hj (hPq P φ hh)).1)
    · intro P φ hh
      have hk := hPq P φ hh
      have hd2 : 2 ∣ GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P - 1 := Dvd.dvd.trans (Dvd.intro N rfl) (hk.dvd hN)
      have h2P : ((2 : ℕ) : Zb) ∉ P := by simpa using hk.two_notMem
      beta_reduce
      simp only [y]
      rw [residueMap_embedding_mul (in_chr _ _ _ _) ((in_one.neg.pow _).mul (jc2 J hN hj hk).1), residueMap_signed_fermatTwistedCount J hN hj hk,
        chr_val hk.max h2P h2 hd2 hk.qp.one_lt (fun x => hk.fr.2 x) (hc P φ hh hc0) hc0 hγ]
    · intro P φ hh
      have hs2 : ((-1 : Qb) ^ (N + 1)) * (-1) ^ (N + 1) = 1 := by rw [← mul_pow]; simp
      beta_reduce
      simp only [y]
      congr 2
      linear_combination (-((-1 : Qb) ^ (N - 2) * ((ε : ℤ) : Qb) * chr 2 P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P) ((c : ℤ) : Zb ⧸ P) *
        fermatJacobiTwistedCount (2 * N) (N + 1) (vx N n u w) P (GaloisComparison.qq (AutomorphyLiftingStatement.cyc N) P))) * hs2

theorem contra (art : ART) (hm : 0 < m) (hp : ¬ p ∣ m) (norms_le_uniformBound : 24 < p) {r : ℕ}
    {ψ0 : G → (kl p)ˣ} (g0 : Gd (AutomorphyLiftingStatement.cyc m) ψ0) (w0 : Wt (AutomorphyLiftingStatement.cyc m) ψ0 r)
    (Z1 Z2 : Multiset (G → (kl p)ˣ)) (hc : Multiset.card Z1 + Multiset.card Z2 ≤ 6)
    (hz : ∀ ψ ∈ Z1 + Z2, Gd (AutomorphyLiftingStatement.cyc m) ψ ∧ ∃ w, (w = r + 1 ∨ w = r + 2) ∧ Wt (AutomorphyLiftingStatement.cyc m) (fun g => ψ g * ψ g) (w + w))
    (B : Finset ℕ) (hid : ∀ (P : Ideal Zb) (φ : G), P.IsMaximal → Off B P → (GaloisComparison.qq (AutomorphyLiftingStatement.cyc m) P).Prime →
      IsFrob (AutomorphyLiftingStatement.cyc m) P φ → ev (ψ0 ::ₘ Z1) φ = ev Z2 φ) : False := by
  have hrel := art p (AutomorphyLiftingStatement.cyc m) (ψ0 ::ₘ Z1) Z2 (TwistedCountIntegrality.fd_cyc hm) (fun θ hθ => by
    rw [Multiset.cons_add, Multiset.mem_cons] at hθ
    rcases hθ with rfl | hθ
    · exact g0
    · exact (hz θ hθ).1) (by
      rw [Multiset.card_cons]; omega) ⟨B, hid⟩
  obtain ⟨y, ys, hy, -, rfl⟩ := Multiset.rel_cons_left.1 hrel
  obtain ⟨-, w, hw, wy⟩ := hz y (Multiset.mem_add.2 (Or.inr (Multiset.mem_cons_self _ _)))
  obtain ⟨c, hc'⟩ : ∃ c : G, PolarisedDeformation.GreenbergWilesCohomology.Conj c := by
    obtain ⟨f⟩ : Nonempty (Qb →+* ℂ) := ⟨(IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom⟩
    obtain ⟨c, hc⟩ := CharactersWithLocalConditions.exists_conj f
    exact ⟨c, f, hc⟩
  obtain ⟨g, hg, hgen⟩ := exists_gen (p := p) hm hp
  have e1 := w0.mul w0 c hc' g hg
  have e2 := wy c hc' g hg
  beta_reduce at e1 e2
  rw [hy g hg, hy _ (conj_gal hg), e2] at e1
  refine hgen (w + w - (r + r)) (by omega) (by omega) ?_
  have e3 : omU p g ^ (w + w) = omU p g ^ (r + r) * omU p g ^ (w + w - (r + r)) := by
    rw [← pow_add]; congr 1; omega
  rw [e3] at e1
  exact mul_left_cancel (a := omU p g ^ (r + r)) (by rw [e1, mul_one])
end TotallyRealModularity.D.l
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing NumberField DworkFamily DworkFamily.M DworkFamily.M.TwistedCountIntegrality DworkFamily.M.FiniteSubfieldCharSum Finset
open scoped Classical
noncomputable section
namespace TotallyRealModularity.D.l
attribute [local instance] Ideal.Quotient.field
variable {p : ℕ} [Fact p.Prime] {j : Qb →+* Ql p} {N n u Q : ℕ} {P : Ideal Zb}

lemma mem_S [hP : P.IsMaximal] (hQ : 1 < Q) {x : Zb ⧸ P} : x ∈ rt (Zb ⧸ P) (Q - 1) ↔ x ∈ FQx P Q := by
  rw [mem_rootsFinset (by omega)]
  refine ⟨fun h => ⟨?_, fun h0 => ?_⟩, root_of_mem hP hQ⟩
  · rw [show Q = Q - 1 + 1 by omega, pow_succ, h, one_mul]
  · rw [h0, zero_pow (by omega)] at h; exact zero_ne_one h

lemma x_div (hs : Std (4 * N) P Q) {d e : ℕ} (hde : 4 * N = d * e) (he : 0 < e) {x : Zb ⧸ P} (hx : x ∈ FQx P Q) :
    rs p (j (chr d P Q x)) = rs p (j (chr (4 * N) P Q x)) ^ e := by
  rw [chr_div hs hde he hx, residueMap_embedding_pow (in_chr _ _ _ _)]

lemma ch [hP : P.IsMaximal] (hN : 0 < N) (hs : Std (4 * N) P Q) :
    Ch N Q fun x : Zb ⧸ P => rs p (j (chr (4 * N) P Q x)) := by
  have D := dat P (by omega : 1 < 4 * N) hs
  have hQ := hs.2.2.1
  have h2 : ((2 : ℕ) : Zb) ∉ P := nat_notMem_of_mul (b := 2 * N) (by rw [← mul_assoc]; exact hs.2.1)
  have e : ∀ x ∈ rt (Zb ⧸ P) (Q - 1), rs p (j (chr (4 * N) P Q x)) ^ (2 * N) =
      rs p (j (tch 2 P (x ^ ((Q - 1) / 2)))) := fun x hx =>
    (x_div hs (d := 2) (by ring) (by omega) ((mem_S hQ).1 hx)).symm
  refine ⟨fun h => h2 (Ideal.Quotient.eq_zero_iff_mem.1 (by rw [map_natCast]; exact_mod_cast h)), fun x hx y hy => ?_, fun x hx => ?_,
    fun x hx h => ?_, fun x hx h => ?_⟩
  · rw [← residueMap_embedding_mul (in_chr _ _ _ _) (in_chr _ _ _ _)]
    exact congrArg (fun z => rs p (j z)) (D.chi_mul hx hy)
  · rw [← residueMap_embedding_pow (in_chr _ _ _ _), chr_pow_m hs ((mem_S hQ).1 hx), residueMap_embedding_one]
  · have := teichmuller_mk_eq P h2 (z := 1) (by simp)
    rw [map_one] at this
    rw [e x hx, h, this]; simpa using (residueMap_embedding_one (j := j))
  · have := teichmuller_mk_eq P h2 (z := -1) (by simp)
    rw [map_neg, map_one] at this
    rw [e x hx, h, this, ← residueMap_embedding_one (j := j), ← residueMap_embedding_neg in_one]; simp

def ResidualJacobiSum (j : Qb →+* Ql p) (N : ℕ) (P : Ideal Zb) (Q a b : ℕ) : kl p :=
  rs p (j (DD (4 * N) P Q (a : ZMod (4 * N)) (b : ZMod (4 * N))))

lemma residualJacobiSum_eq_sum [hP : P.IsMaximal] (hN : 0 < N) (hs : Std (4 * N) P Q) (a b : ℕ) : ResidualJacobiSum j N P Q a b =
    ∑ y ∈ (rt (Zb ⧸ P) (Q - 1)).erase 1, rs p (j (chr (4 * N) P Q y)) ^ a * rs p (j (chr (4 * N) P Q (1 - y))) ^ b := by
  have D := dat P (by omega : 1 < 4 * N) hs
  have C := ch (j := j) hN hs
  have hQ := hs.2.2.1
  have hF : (finite_frobeniusFixedUnits₂ hP hQ).toFinset = rt (Zb ⧸ P) (Q - 1) := by
    ext x; rw [mem_S hQ, Set.Finite.mem_toFinset]
  rw [ResidualJacobiSum, jacobiSum_eq_sum_powerResidueSymbol hP hQ, hF, residueMap_embedding_sum _ _ fun s _ => ((in_chr _ _ _ _).pow _).mul ((in_chr _ _ _ _).pow _)]
  refine sum_congr rfl fun s hs' => ?_
  rw [residueMap_embedding_mul ((in_chr _ _ _ _).pow _) ((in_chr _ _ _ _).pow _), residueMap_embedding_pow (in_chr _ _ _ _), residueMap_embedding_pow (in_chr _ _ _ _),
    ZMod.val_natCast, ZMod.val_natCast, ← pow_eq_pow_mod _ (C.pow s (mem_of_mem_erase hs')),
    ← pow_eq_pow_mod _ (C.pow _ (D.S_sub (mem_of_mem_erase hs') (ne_of_mem_erase hs')))]

theorem ident (hN0 : 0 < N) (hp : ¬ p ∣ N) (hs : Std (4 * N) P Q) (hq : Q.Prime) (hqP : (Q : Zb) ∈ P)
    (e c : ℕ) (t : kl p)
    (H : ∀ s ∈ FQx P Q, s ≠ 1 → rs p (j ((-1) ^ (N - 2) * cnt N n u P (s ^ (Q - 2)) 1 Q)) =
      ∑ᶠ (w : Zb ⧸ P) (_ : w ∈ FQx P Q) (_ : w ^ 2 = 1 - s), t *
        rs p (j (chr N P Q ((1 - w) * (1 + w) ^ (Q - 2)))) ^ e * rs p (j (chr 2 P Q w)) ^ c) :
    rs p (j ((-1) ^ (N - 2) * ∑ᶠ (s : Zb ⧸ P) (_ : s ∈ FQx P Q), cnt N n u P (s ^ (Q - 2)) 1 Q)) =
      t * (ResidualJacobiSum j N P Q (2 * e) (2 * N * c) + -ResidualJacobiSum j N P Q (2 * e + N) (2 * N * c) +
        (ResidualJacobiSum j N P Q (2 * e + 2 * N) (2 * N * c) + -ResidualJacobiSum j N P Q (2 * e + 3 * N) (2 * N * c))) +
      rs p (j ((-1) ^ (N - 2) * ∑ᶠ (s : Zb ⧸ P) (_ : s ∈ FQx P Q), chr 2 P Q s * cnt N n u P (s ^ (Q - 2)) 1 Q)) := by
  have hP : P.IsMaximal := hs.1
  have hQ : 1 < Q := hq.one_lt
  have D := dat P (by omega : 1 < 4 * N) hs
  have C := ch (j := j) hN0 hs
  have h2o : ((2 : ℕ) : Zb) ∉ P := nat_notMem_of_mul (b := 2 * N) (by rw [← mul_assoc]; exact hs.2.1)
  have hF : (finite_frobeniusFixedUnits₂ hP hQ).toFinset = rt (Zb ⧸ P) (Q - 1) := by
    ext x; rw [mem_S hQ, Set.Finite.mem_toFinset]
  have T := tsum D C e c
  set FF := rt (Zb ⧸ P) (Q - 1) with hFF
  have h1F : (1 : Zb ⧸ P) ∈ FF := D.S_one
  have hsg : In j ((-1 : Qb) ^ (N - 2)) := in_one.neg.pow _
  let c' : (Zb ⧸ P) → Qb := fun s => (-1) ^ (N - 2) * cnt N n u P (s ^ (Q - 2)) 1 Q
  have hc : ∀ s, In j (c' s) := fun s => hsg.mul (in_cnt hN0 hp hq P hP hqP _ _)
  let A : (Zb ⧸ P) → kl p := fun s => rs p (j (c' s))
  have e1 : rs p (j ((-1) ^ (N - 2) * ∑ᶠ (s : Zb ⧸ P) (_ : s ∈ FQx P Q), cnt N n u P (s ^ (Q - 2)) 1 Q)) =
      A 1 + ∑ s ∈ FF.erase 1, A s := by
    rw [finsum_mem_eq_finite_toFinset_sum _ (finite_frobeniusFixedUnits₂ hP hQ), hF, mul_sum, residueMap_embedding_sum _ _ fun s _ => hc s]
    exact (add_sum_erase FF A h1F).symm
  have e2 : rs p (j ((-1) ^ (N - 2) * ∑ᶠ (s : Zb ⧸ P) (_ : s ∈ FQx P Q), chr 2 P Q s * cnt N n u P (s ^ (Q - 2)) 1 Q)) =
      A 1 + ∑ s ∈ FF.erase 1, rs p (j (chr 2 P Q s)) * A s := by
    have hm : ∀ s, (-1) ^ (N - 2) * (chr 2 P Q s * cnt N n u P (s ^ (Q - 2)) 1 Q) = chr 2 P Q s * c' s := fun s => by
      simp only [c']; ring
    rw [finsum_mem_eq_finite_toFinset_sum _ (finite_frobeniusFixedUnits₂ hP hQ), hF, mul_sum]
    simp only [hm]
    rw [residueMap_embedding_sum _ _ fun s _ => (in_chr 2 P Q s).mul (hc s)]
    simp only [residueMap_embedding_mul (in_chr 2 P Q _) (hc _)]
    rw [← add_sum_erase FF _ h1F, chr_one_eq h2o, residueMap_embedding_one, one_mul]
  have e3 : ∀ s ∈ FF.erase 1, A s - rs p (j (chr 2 P Q s)) * A s = t * ((1 - rs p (j (chr (4 * N) P Q s)) ^ (2 * N)) *
      ∑ w ∈ FF.filter (fun w => w ^ 2 = 1 - s), rs p (j (chr (4 * N) P Q ((1 - w) * (1 + w)⁻¹))) ^ (4 * e) *
        rs p (j (chr (4 * N) P Q w)) ^ (2 * N * c)) := fun s hs' => by
    have hs1 := (mem_S hQ).1 (mem_of_mem_erase hs')
    have : A s = t * ∑ w ∈ FF.filter (fun w => w ^ 2 = 1 - s),
        rs p (j (chr (4 * N) P Q ((1 - w) * (1 + w)⁻¹))) ^ (4 * e) * rs p (j (chr (4 * N) P Q w)) ^ (2 * N * c) := by
      rw [show A s = _ from H s hs1 (ne_of_mem_erase hs'), mul_sum, ← finsum_mem_coe_finset]
      refine finsum_congr fun w => ?_
      by_cases h1 : w ∈ FF
      · by_cases h2 : w ^ 2 = 1 - s
        · obtain ⟨h3, h4⟩ := S_add D h1 fun h => hs1.2 (by linear_combination h2 - h)
          have h5 : (1 + w) ^ (Q - 2) = (1 + w)⁻¹ := eq_inv_of_mul_eq_one_left (by
            rw [← pow_succ, show Q - 2 + 1 = Q - 1 by omega]; exact (mem_rootsFinset D.Q0).1 h3)
          rw [finsum_eq_if, finsum_eq_if, finsum_eq_if, if_pos ((mem_S hQ).1 h1), if_pos h2,
            if_pos (mem_coe.2 (mem_filter.2 ⟨h1, h2⟩)), h5,
            x_div hs (d := N) (e := 4) (by ring) (by omega) ((mem_S hQ).1 (D.S_mul h4 (D.S_inv h3))),
            x_div hs (d := 2) (e := 2 * N) (by ring) (by omega) ((mem_S hQ).1 h1), ← pow_mul, ← pow_mul, mul_assoc]
        · simp [h2]
      · simp [h1, mt (mem_S hQ).2 h1]
    rw [x_div hs (d := 2) (e := 2 * N) (by ring) (by omega) hs1, this]
    ring
  rw [← sub_eq_iff_eq_add, e1, e2, add_sub_add_left_eq_sub, ← sum_sub_distrib, sum_congr rfl e3, ← mul_sum, T]
  simp only [residualJacobiSum_eq_sum hN0 hs, ← hFF, ← sum_neg_distrib, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun y _ => by ring
end TotallyRealModularity.D.l
end
end
