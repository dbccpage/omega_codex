import Mathlib
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.LieAlgebraForm
import Gln.Functoriality.SmallRank.TraceFormula.FundamentalLemma.CyclicVectors
section
open Polynomial
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.CayleyTransform
theorem univ_field {E : Type} [Field E] [Finite E] (B D s : E) (hd : B ^ 2 - 4 * D ≠ 0) (hs : s ≠ 0) :
    ∃ x y : E, x ^ 2 + B * x * y + D * y ^ 2 = s := by
  haveI := Fintype.ofFinite E
  obtain ⟨p, hp⟩ := CharP.exists E
  haveI := hp
  have hp1 : Fact p.Prime := ⟨CharP.char_is_prime E p⟩
  let m : Fin 3 → MvPolynomial (Fin 3) E := MvPolynomial.X
  let f : MvPolynomial (Fin 3) E :=
    MvPolynomial.C 1 * m 0 * m 0 + MvPolynomial.C B * m 0 * m 1 + MvPolynomial.C D * m 1 * m 1 - MvPolynomial.C s * m 2 * m 2
  have mon : ∀ (c : E) (i j : Fin 3), (MvPolynomial.C c * m i * m j).totalDegree ≤ 2 := by
    intro c i j
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 := MvPolynomial.totalDegree_mul (MvPolynomial.C c) (m i)
    simp only [MvPolynomial.totalDegree_C, m, MvPolynomial.totalDegree_X] at h1 ⊢
    omega
  have hdeg : f.totalDegree < Fintype.card (Fin 3) := by
    have : f.totalDegree ≤ 2 := by
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (mon _ _ _))
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (mon _ _ _))
      exact (MvPolynomial.totalDegree_add _ _).trans (max_le (mon _ _ _) (mon _ _ _))
    simpa using Nat.lt_succ_of_le this
  have hdvd := char_dvd_card_solutions p hdeg
  have hval : ∀ x : Fin 3 → E, MvPolynomial.eval x f = x 0 ^ 2 + B * x 0 * x 1 + D * x 1 ^ 2 - s * x 2 ^ 2 := by
    intro x
    simp only [f, m, map_sub, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    ring
  have hz : MvPolynomial.eval (0 : Fin 3 → E) f = 0 := by rw [hval]; simp
  haveI : Nonempty {x : Fin 3 → E // MvPolynomial.eval x f = 0} := ⟨⟨0, hz⟩⟩
  have hpos : 0 < Fintype.card {x : Fin 3 → E // MvPolynomial.eval x f = 0} := Fintype.card_pos
  have h2 : 1 < Fintype.card {x : Fin 3 → E // MvPolynomial.eval x f = 0} :=
    lt_of_lt_of_le hp1.out.one_lt (Nat.le_of_dvd hpos hdvd)
  obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.1 h2
  have : ∃ x : Fin 3 → E, x ≠ 0 ∧ MvPolynomial.eval x f = 0 := by
    by_cases ha : a.1 = 0
    · refine ⟨b.1, fun hb => hab (Subtype.ext (ha.trans hb.symm)), b.2⟩
    · exact ⟨a.1, ha, a.2⟩
  obtain ⟨x, hx0, hx⟩ := this
  rw [hval] at hx
  by_cases hz2 : x 2 = 0
  ·
    have hx' : x 0 ^ 2 + B * x 0 * x 1 + D * x 1 ^ 2 = 0 := by simpa [hz2] using hx
    have hxy : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra hc
      push Not at hc
      apply hx0
      ext i
      fin_cases i
      · exact hc.1
      · exact hc.2
      · exact hz2
    set p1 := 2 * x 0 + B * x 1 with hp1'
    set r1 := B * x 0 + 2 * D * x 1 with hr1'
    have hpr : p1 ≠ 0 ∨ r1 ≠ 0 := by
      by_contra hc
      push Not at hc
      have e1 : (4 * D - B ^ 2) * x 0 = 2 * D * p1 - B * r1 := by rw [hp1', hr1']; ring
      have e2 : (4 * D - B ^ 2) * x 1 = 2 * r1 - B * p1 := by rw [hp1', hr1']; ring
      rw [hc.1, hc.2] at e1 e2
      have hd' : 4 * D - B ^ 2 ≠ 0 := fun e => hd (by linear_combination -e)
      rcases hxy with h | h
      · exact h (by simpa [hd'] using e1)
      · exact h (by simpa [hd'] using e2)
    have fin : ∀ a b : E, a * p1 + b * r1 = 1 → ∃ x y : E, x ^ 2 + B * x * y + D * y ^ 2 = s := by
      intro a b hab
      set t := s - (a ^ 2 + B * a * b + D * b ^ 2) with ht
      refine ⟨t * x 0 + a, t * x 1 + b, ?_⟩
      have : (t * x 0 + a) ^ 2 + B * (t * x 0 + a) * (t * x 1 + b) + D * (t * x 1 + b) ^ 2 =
          t ^ 2 * (x 0 ^ 2 + B * x 0 * x 1 + D * x 1 ^ 2) + t * (a * p1 + b * r1) + (a ^ 2 + B * a * b + D * b ^ 2) := by
        rw [hp1', hr1']; ring
      rw [this, hx', hab, ht]; ring
    rcases hpr with h | h
    · exact fin p1⁻¹ 0 (by field_simp; simp)
    · exact fin 0 r1⁻¹ (by field_simp; simp)
  · refine ⟨x 0 / x 2, x 1 / x 2, ?_⟩
    have : x 0 ^ 2 + B * x 0 * x 1 + D * x 1 ^ 2 = s * x 2 ^ 2 := by linear_combination hx
    field_simp
    linear_combination this
theorem univ_ring {R : Type} [CommRing R] [IsReduced R] [Finite R] (B D s : R) (hd : IsUnit (B ^ 2 - 4 * D)) (hs : IsUnit s) :
    ∃ x y : R, x ^ 2 + B * x * y + D * y ^ 2 = s := by
  have key : ∀ I : MaximalSpectrum R, ∃ p : (R ⧸ I.asIdeal) × (R ⧸ I.asIdeal),
      p.1 ^ 2 + Ideal.Quotient.mk I.asIdeal B * p.1 * p.2 + Ideal.Quotient.mk I.asIdeal D * p.2 ^ 2 = Ideal.Quotient.mk I.asIdeal s := by
    intro I
    haveI := I.isMaximal
    letI := Ideal.Quotient.field I.asIdeal
    haveI : Finite (R ⧸ I.asIdeal) := Finite.of_surjective (Ideal.Quotient.mk I.asIdeal) Ideal.Quotient.mk_surjective
    have h1 : IsUnit (Ideal.Quotient.mk I.asIdeal (B ^ 2 - 4 * D)) := hd.map _
    rw [map_sub, map_mul, map_pow, map_ofNat] at h1
    have h2 : IsUnit (Ideal.Quotient.mk I.asIdeal s) := hs.map _
    obtain ⟨x, y, e⟩ := univ_field (Ideal.Quotient.mk I.asIdeal B) (Ideal.Quotient.mk I.asIdeal D) (Ideal.Quotient.mk I.asIdeal s)
      h1.ne_zero h2.ne_zero
    exact ⟨(x, y), e⟩
  choose p hp using key
  haveI : IsArtinianRing R := inferInstance
  let e := IsArtinianRing.equivPi R
  refine ⟨e.symm fun I => (p I).1, e.symm fun I => (p I).2, ?_⟩
  apply e.injective
  ext I
  have e1 : ∀ r : R, e r I = Ideal.Quotient.mk I.asIdeal r := fun r => IsArtinianRing.equivPi_apply R r I
  have x1 : e (e.symm fun I => (p I).1) = fun I => (p I).1 := e.apply_symm_apply _
  have y1 : e (e.symm fun I => (p I).2) = fun I => (p I).2 := e.apply_symm_apply _
  rw [map_add, map_add, map_mul, map_mul, map_mul, map_pow, map_pow, x1, y1]
  simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, e1]
  exact hp I
end UnitaryTraceFormula.CayleyTransform
end
end
section
open Polynomial Matrix Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.CayleyTransform
variable {K : Type} [NormedField K] [IsUltrametricDist K] [StarRing K] {N : ℕ}
def IR (r : ℝ) {m n : Type} (M : Matrix m n K) : Prop := ∀ i j, ‖M i j‖ ≤ r
lemma IR.mul {r s : ℝ} {m n l : Type} [Fintype n] {A : Matrix m n K} {B : Matrix n l K} (hr : 0 ≤ r) (hs : 0 ≤ s) (ha : IR r A) (hb : IR s B) :
    IR (r * s) (A * B) := by
  intro i j
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hr hs) fun k _ => ?_
  rw [norm_mul]
  exact mul_le_mul (ha i k) (hb k j) (norm_nonneg _) hr
lemma IR.add {r : ℝ} {m n : Type} {A B : Matrix m n K} (ha : IR r A) (hb : IR r B) : IR r (A + B) := fun i j =>
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ha i j) (hb i j))
lemma IR.neg {r : ℝ} {m n : Type} {A : Matrix m n K} (ha : IR r A) : IR r (-A) := fun i j => by
  simpa using ha i j
lemma IR.smul {r : ℝ} {m n : Type} {A : Matrix m n K} {c : K} (hc : ‖c‖ ≤ 1) (hr : 0 ≤ r) (ha : IR r A) : IR r (c • A) := fun i j => by
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
  calc ‖c‖ * ‖A i j‖ ≤ 1 * r := mul_le_mul hc (ha i j) (norm_nonneg _) zero_le_one
    _ = r := one_mul r
lemma IR.ct (iso : ∀ x : K, ‖star x‖ = ‖x‖) {r : ℝ} {m n : Type} {A : Matrix m n K} (ha : IR r A) : IR r Aᴴ := fun i j => by
  rw [Matrix.conjTranspose_apply, iso]; exact ha j i
lemma IR.mono {r s : ℝ} {m n : Type} {A : Matrix m n K} (h : r ≤ s) (ha : IR r A) : IR s A := fun i j => (ha i j).trans h
lemma cont_star (iso : ∀ x : K, ‖star x‖ = ‖x‖) : ContinuousStar K := by
  refine ⟨?_⟩
  have : Isometry (star : K → K) := Isometry.of_dist_eq fun x y => by
    rw [dist_eq_norm, dist_eq_norm, ← star_sub, iso]
  exact this.continuous
def nw (τ : K) (S : Matrix (Fin N) (Fin N) K) : ℕ → Matrix (Fin N) (Fin N) K
  | 0 => 1
  | n + 1 => nw τ S n + τ • (S - (nw τ S n)ᴴ * nw τ S n)
theorem sqrt_unit [CompleteSpace K] (iso : ∀ x : K, ‖star x‖ = ‖x‖) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) {τ : K} (ht : ‖τ‖ ≤ 1) (ht' : τ + star τ = 1)
    {S g : Matrix (Fin N) (Fin N) K} (hS : Sᴴ = S) (hr : IR ρ (S - 1)) (hg : S * g = g * S) (hg' : S * gᴴ = gᴴ * S) :
    ∃ u : Matrix (Fin N) (Fin N) K, uᴴ * u = S ∧ IR ρ (u - 1) ∧ u * g = g * u := by
  have hst : ‖star τ‖ ≤ 1 := by rwa [iso]
  set u := nw τ S with hu
  set r : ℕ → Matrix (Fin N) (Fin N) K := fun n => S - (u n)ᴴ * u n with hrd
  have hsucc : ∀ n, u (n + 1) = u n + τ • r n := fun n => rfl
  have rH : ∀ n, (r n)ᴴ = r n := by
    intro n
    simp only [hrd, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hS]
  have rstep : ∀ n, r (n + 1) = -(τ • ((u n - 1)ᴴ * r n)) - star τ • (r n * (u n - 1)) - (τ * star τ) • (r n * r n) := by
    intro n
    have e1 : (u (n + 1))ᴴ = (u n)ᴴ + star τ • r n := by
      rw [hsucc, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, rH]
    have e2 : r (n + 1) = S - (u (n + 1))ᴴ * u (n + 1) := rfl
    have e3 : r n + -(τ • r n) - star τ • r n = 0 := by
      have : r n = (τ + star τ) • r n := by rw [ht', one_smul]
      calc r n + -(τ • r n) - star τ • r n = (τ + star τ) • r n - τ • r n - star τ • r n := by rw [← this]; abel
        _ = 0 := by rw [add_smul]; abel
    have e4 : S = r n + (u n)ᴴ * u n := by simp only [hrd]; abel
    rw [e2, e1, hsucc, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, e4]
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, smul_sub, smul_smul]
    have key : ∀ a b c d e t s : Matrix (Fin N) (Fin N) K, a = t + s → a + b - (b + c + (d + e)) = -(c - t) - (d - s) - e := by
      intro a b c d e t s h; subst h; abel
    exact key _ _ _ _ _ _ _ (by rw [← add_smul, ht', one_smul])
  have inv : ∀ n, IR ρ (u n - 1) ∧ IR (ρ ^ (n + 1)) (r n) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun i j => ?_, ?_⟩
      · simp [hu, nw, h0]
      · simpa [hrd, hu, nw] using hr
    | succ n ih =>
      obtain ⟨i1, i2⟩ := ih
      have hp : 0 ≤ ρ ^ (n + 1) := pow_nonneg h0 _
      have hle : ρ ^ (n + 1) ≤ ρ := pow_le_of_le_one h0 h1.le (by omega)
      refine ⟨?_, ?_⟩
      · have : u (n + 1) - 1 = (u n - 1) + τ • r n := by rw [hsucc]; abel
        rw [this]
        exact i1.add ((i2.smul ht hp).mono hle)
      · rw [rstep]
        have b1 : IR (ρ ^ (n + 1 + 1)) ((u n - 1)ᴴ * r n) := by
          have := (i1.ct iso).mul h0 hp i2
          rwa [show ρ * ρ ^ (n + 1) = ρ ^ (n + 1 + 1) by ring] at this
        have b2 : IR (ρ ^ (n + 1 + 1)) (r n * (u n - 1)) := by
          have := i2.mul hp h0 i1
          rwa [show ρ ^ (n + 1) * ρ = ρ ^ (n + 1 + 1) by ring] at this
        have b3 : IR (ρ ^ (n + 1 + 1)) (r n * r n) := by
          have := i2.mul hp hp i2
          refine this.mono ?_
          calc ρ ^ (n + 1) * ρ ^ (n + 1) ≤ ρ ^ (n + 1) * ρ := mul_le_mul_of_nonneg_left hle hp
            _ = ρ ^ (n + 1 + 1) := by ring
        have hp2 : 0 ≤ ρ ^ (n + 1 + 1) := pow_nonneg h0 _
        have hm : ‖τ * star τ‖ ≤ 1 := (oK K).mul_mem ht hst
        rw [sub_eq_add_neg, sub_eq_add_neg]
        exact (((b1.smul ht hp2).neg).add ((b2.smul hst hp2).neg)).add ((b3.smul hm hp2).neg)
  have cSg : Commute S g := hg
  have cSg' : Commute S gᴴ := hg'
  have cH : ∀ A : Matrix (Fin N) (Fin N) K, Commute A g → Commute A gᴴ → Commute Aᴴ g ∧ Commute Aᴴ gᴴ := by
    intro A a1 a2
    constructor
    · have := congrArg Matrix.conjTranspose a2.eq
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at this
      exact this.symm
    · have := congrArg Matrix.conjTranspose a1.eq
      simp only [Matrix.conjTranspose_mul] at this
      exact this.symm
  have cu : ∀ n, Commute (u n) g ∧ Commute (u n) gᴴ := by
    intro n
    induction n with
    | zero => simp [hu, nw]
    | succ n ih =>
      obtain ⟨i1, i2⟩ := ih
      obtain ⟨j1, j2⟩ := cH _ i1 i2
      rw [hsucc]
      exact ⟨i1.add_left ((cSg.sub_left (j1.mul_left i1)).smul_left _),
        i2.add_left ((cSg'.sub_left (j2.mul_left i2)).smul_left _)⟩
  have cau : ∀ i j, CauchySeq (fun n => u n i j) := by
    intro i j
    refine cauchySeq_of_le_geometric ρ 1 h1 fun n => ?_
    rw [dist_eq_norm, hsucc, Matrix.add_apply, sub_add_cancel_left, norm_neg, one_mul]
    refine (((inv n).2.smul ht (pow_nonneg h0 _)) i j).trans ?_
    exact pow_le_pow_of_le_one h0 h1.le (by omega)
  choose U hU using fun i j => cauchySeq_tendsto_of_complete (cau i j)
  let Uf : Matrix (Fin N) (Fin N) K := Matrix.of U
  have hT : Tendsto u atTop (𝓝 Uf) := tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => hU i j
  haveI := cont_star iso
  have h2 : Tendsto (fun n => (u n)ᴴ * u n) atTop (𝓝 (Ufᴴ * Uf)) :=
    (((continuous_id.matrix_conjTranspose).matrix_mul continuous_id).tendsto Uf).comp hT
  have hr0 : Tendsto r atTop (𝓝 0) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    refine squeeze_zero_norm (a := fun n => ρ ^ (n + 1)) (fun n => (inv n).2 i j) ?_
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).comp (tendsto_add_atTop_nat 1)
  have h3 : Tendsto (fun n => (u n)ᴴ * u n) atTop (𝓝 (S - 0)) := by
    have : (fun n => (u n)ᴴ * u n) = fun n => S - r n := by ext1 n; simp only [hrd]; abel
    rw [this]
    exact tendsto_const_nhds.sub hr0
  refine ⟨Uf, ?_, ?_, ?_⟩
  · rw [tendsto_nhds_unique h2 h3, sub_zero]
  · intro i j
    have h4 : Tendsto (fun n => ‖u n i j - (1 : Matrix (Fin N) (Fin N) K) i j‖) atTop (𝓝 ‖Uf i j - (1 : Matrix (Fin N) (Fin N) K) i j‖) :=
      ((hU i j).sub tendsto_const_nhds).norm
    exact le_of_tendsto h4 (Eventually.of_forall fun n => (inv n).1 i j)
  · have h5 : Tendsto (fun n => u n * g) atTop (𝓝 (Uf * g)) :=
      ((continuous_id.matrix_mul continuous_const).tendsto Uf).comp hT
    have h6 : Tendsto (fun n => g * u n) atTop (𝓝 (g * Uf)) :=
      ((continuous_const.matrix_mul continuous_id).tendsto Uf).comp hT
    have : (fun n => u n * g) = fun n => g * u n := by ext1 n; exact (cu n).1.eq
    rw [this] at h5
    exact tendsto_nhds_unique h5 h6
lemma exists_tau {q : ℕ} {ϖ : K} (h : IsUnramifiedQuadratic₂ K q ϖ) : ∃ τ : K, ‖τ‖ ≤ 1 ∧ τ + star τ = 1 := by
  obtain ⟨ω, w1, w2⟩ := h.unr
  have iso := h.iso
  have hw' : ‖star ω‖ ≤ 1 := by rwa [iso]
  by_cases hs : ‖ω + star ω‖ = 1
  · have h0 : ω + star ω ≠ 0 := by intro e; simp [e] at hs
    refine ⟨ω / (ω + star ω), ?_, ?_⟩
    · rw [norm_div, hs, div_one]; exact w1
    · rw [star_div₀, star_add, star_star, add_comm (star ω) ω]
      field_simp
  · have hlt : ‖ω + star ω‖ < 1 := lt_of_le_of_ne ((oK K).add_mem w1 hw') hs
    have e1 : ‖(2 : K) * ω‖ = 1 := by
      have e2 : (2 : K) * ω = (ω - star ω) + (ω + star ω) := by ring
      have := norm_one_of (a := ω - star ω) (b := (2 : K) * ω) w2 (by
        rw [show ω - star ω - 2 * ω = -(ω + star ω) by ring, norm_neg]; exact hlt)
      exact this
    have h2 : ‖(2 : K)‖ = 1 := by
      have l1 : ‖(2 : K)‖ ≤ 1 := by
        have : (2 : K) = 1 + 1 := by norm_num
        rw [this]; exact (oK K).add_mem (by simp [oK]) (by simp [oK])
      rw [norm_mul] at e1
      nlinarith [norm_nonneg (2 : K), norm_nonneg ω]
    have h20 : (2 : K) ≠ 0 := by intro e; simp [e] at h2
    refine ⟨2⁻¹, by simp [h2], ?_⟩
    rw [star_inv₀, star_ofNat]
    field_simp
    norm_num
end UnitaryTraceFormula.CayleyTransform
end
end
section
open Polynomial Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.CayleyTransform
variable {K : Type} [NormedField K] [IsUltrametricDist K]
def mK (K : Type) [NormedField K] [IsUltrametricDist K] : Ideal (oK K) where
  carrier := {x | ‖(x : K)‖ < 1}
  add_mem' := fun {a b} ha hb => lt_add ha hb
  zero_mem' := by simp
  smul_mem' := fun c x hx => by
    show ‖((c * x : oK K) : K)‖ < 1
    rw [Subring.coe_mul, mul_comm]
    exact lt_mul hx c.2
lemma mem_maximalIdeal_iff_norm_lt_one₃ {x : oK K} : x ∈ mK K ↔ ‖(x : K)‖ < 1 := Iff.rfl
instance : (mK K).IsMaximal := by
  refine Ideal.isMaximal_iff.2 ⟨fun h => by simpa [mem_maximalIdeal_iff_norm_lt_one₃] using h, ?_⟩
  intro J x hJ hx hxJ
  have h1 : ‖(x : K)‖ = 1 := le_antisymm x.2 (not_lt.1 hx)
  have h0 : (x : K) ≠ 0 := by intro e; simp [e] at h1
  have hy : ‖(x : K)⁻¹‖ ≤ 1 := by rw [norm_inv, h1]; simp
  have : (1 : oK K) = ⟨(x : K)⁻¹, hy⟩ * x := by
    apply Subtype.ext
    show (1 : K) = (x : K)⁻¹ * x
    field_simp
  rw [this]
  exact J.mul_mem_left _ hxJ
abbrev kK (K : Type) [NormedField K] [IsUltrametricDist K] := oK K ⧸ mK K
instance : Field (kK K) := Ideal.Quotient.field _
def red : oK K →+* kK K := Ideal.Quotient.mk _
lemma red_surj : Function.Surjective (red : oK K → kK K) := Ideal.Quotient.mk_surjective
lemma red_eq {a b : oK K} : red a = red b ↔ ‖(a : K) - b‖ < 1 := by
  rw [red, Ideal.Quotient.eq, mem_maximalIdeal_iff_norm_lt_one₃]; rfl
lemma red_zero {a : oK K} : red a = 0 ↔ ‖(a : K)‖ < 1 := by
  rw [← map_zero red, red_eq]; simp
lemma finite_k {q : ℕ} {ϖ : K} [StarRing K] (h : IsUnramifiedQuadratic₂ K q ϖ) : Finite (kK K) := by
  obtain ⟨s, -, h1, -, h3⟩ := h.card
  haveI : Finite s := inferInstance
  refine Finite.of_surjective (fun y : s => red (⟨y.1, h1 y.1 y.2⟩ : oK K)) fun a => ?_
  obtain ⟨x, rfl⟩ := red_surj a
  obtain ⟨y, hy, e⟩ := h3 x.1 x.2
  exact ⟨⟨y, hy⟩, red_eq.2 (by show ‖y - x.1‖ < 1; rw [norm_sub_rev]; exact e)⟩
def rd (x : K) : kK K := if h : ‖x‖ ≤ 1 then red ⟨x, h⟩ else 0
lemma residueMap_of_norm_le_one {x : K} (h : ‖x‖ ≤ 1) : rd x = red ⟨x, h⟩ := dif_pos h
lemma residueMap_coe₃ (x : oK K) : rd (x : K) = red x := residueMap_of_norm_le_one x.2
lemma residueMap_zero₂ : rd (0 : K) = 0 := by
  have := residueMap_coe₃ (0 : oK K)
  simpa using this
variable {m n l : Type} [Fintype m] [Fintype l] [Fintype n] [DecidableEq n]
def rM (A : Matrix m l K) : Matrix m l (kK K) := A.map rd
lemma rM_eq_map_lift {A : Matrix m l K} (h : IsIntegralMatrix₁₁ A) : rM A = (lift h).map red := by
  ext i j; exact residueMap_of_norm_le_one (h i j)
lemma rM_eq_iff_norm_sub_lt_one {A B : Matrix m l K} (ha : IsIntegralMatrix₁₁ A) (hb : IsIntegralMatrix₁₁ B) : rM A = rM B ↔ ∀ i j, ‖A i j - B i j‖ < 1 := by
  constructor
  · intro e i j
    have := congrFun (congrFun e i) j
    simp only [rM, Matrix.map_apply, residueMap_of_norm_le_one (ha i j), residueMap_of_norm_le_one (hb i j)] at this
    exact red_eq.1 this
  · intro e
    ext i j
    simp only [rM, Matrix.map_apply, residueMap_of_norm_le_one (ha i j), residueMap_of_norm_le_one (hb i j)]
    exact red_eq.2 (e i j)
lemma residueMatrix_mul {A : Matrix m n K} {B : Matrix n l K} (ha : IsIntegralMatrix₁₁ A) (hb : IsIntegralMatrix₁₁ B) : rM (A * B) = rM A * rM B := by
  have e : A * B = (lift ha * lift hb).map (oK K).subtype := by
    rw [Matrix.map_mul, lift_map, lift_map]
  rw [rM_eq_map_lift (ha.mul hb), rM_eq_map_lift ha, rM_eq_map_lift hb, ← Matrix.map_mul]
  ext i j
  have : (lift (ha.mul hb)) i j = (lift ha * lift hb) i j := by
    apply Subtype.ext
    show (A * B) i j = _
    rw [e]; rfl
  simp only [Matrix.map_apply, this]
lemma residueMatrix_add {A B : Matrix m l K} (ha : IsIntegralMatrix₁₁ A) (hb : IsIntegralMatrix₁₁ B) : rM (A + B) = rM A + rM B := by
  ext i j
  have h3 : ‖A i j + B i j‖ ≤ 1 := (ha.add hb) i j
  simp only [rM, Matrix.map_apply, Matrix.add_apply]
  rw [residueMap_of_norm_le_one (ha i j), residueMap_of_norm_le_one (hb i j), residueMap_of_norm_le_one h3, ← map_add]
  rfl
lemma residueMatrix_one : rM (1 : Matrix n n K) = 1 := by
  have e : (lift IsIntegralMatrix₁₁.one : Matrix n n (oK K)) = 1 := by
    ext i j
    by_cases h : i = j
    · subst h; simp [lift]
    · simp [lift, h]
  rw [rM_eq_map_lift IsIntegralMatrix₁₁.one, e]; simp
lemma residueMatrix_smul {A : Matrix m l K} {c : K} (hc : ‖c‖ ≤ 1) (ha : IsIntegralMatrix₁₁ A) : rM (c • A) = rd c • rM A := by
  ext i j
  have h3 : ‖c * A i j‖ ≤ 1 := (ha.smul hc) i j
  simp only [rM, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  rw [residueMap_of_norm_le_one (ha i j), residueMap_of_norm_le_one hc, residueMap_of_norm_le_one h3, ← map_mul]
  rfl
lemma rM_map_pow {A : Matrix n n K} (ha : IsIntegralMatrix₁₁ A) (k : ℕ) : rM (A ^ k) = rM A ^ k := by
  induction k with
  | zero => simpa using residueMatrix_one
  | succ k ih => rw [pow_succ, residueMatrix_mul (ha.pow k) ha, ih, pow_succ]
lemma det_residueMatrix {A : Matrix n n K} (ha : IsIntegralMatrix₁₁ A) : (rM A).det = rd A.det := by
  have e : A.det = ((lift ha).det : oK K) := by
    have := RingHom.map_det (oK K).subtype (lift ha)
    rw [RingHom.mapMatrix_apply] at this
    rw [show (lift ha).map (oK K).subtype = A from lift_map ha] at this
    exact this.symm
  rw [e, residueMap_coe₃, rM_eq_map_lift ha]
  exact (RingHom.map_det red (lift ha)).symm
lemma residueMap_ne_zero_iff₃ {x : K} (hx : ‖x‖ ≤ 1) : rd x ≠ 0 ↔ ‖x‖ = 1 := by
  rw [residueMap_of_norm_le_one hx, Ne, red_zero]
  exact ⟨fun h => le_antisymm hx (not_lt.1 h), fun h => by simp [h]⟩
lemma det_unit {A : Matrix n n K} (ha : IsIntegralMatrix₁₁ A) : ‖A.det‖ = 1 ↔ (rM A).det ≠ 0 := by
  rw [det_residueMatrix ha, residueMap_ne_zero_iff₃ ha.det]
lemma near_one {A : Matrix n n K} (h : ∀ i j, ‖A i j - (1 : Matrix n n K) i j‖ < 1) : IsIntegralMatrix₁₁ A ∧ ‖A.det‖ = 1 := by
  have hA : IsIntegralMatrix₁₁ A := by
    intro i j
    have : A i j = (A i j - (1 : Matrix n n K) i j) + (1 : Matrix n n K) i j := by ring
    rw [this]
    exact (oK K).add_mem (h i j).le (IsIntegralMatrix₁₁.one i j)
  refine ⟨hA, ?_⟩
  rw [det_unit hA, (rM_eq_iff_norm_sub_lt_one hA IsIntegralMatrix₁₁.one).2 h, residueMatrix_one, Matrix.det_one]
  exact one_ne_zero
lemma rM_aeval_map {A : Matrix n n K} (ha : IsIntegralMatrix₁₁ A) {f : (oK K)[X]} :
    rM (aeval A (f.map (oK K).subtype)) = aeval (rM A) (f.map red) := by
  have hI : ∀ i, IsIntegralMatrix₁₁ ((f.coeff i : K) • A ^ i) := fun i => (ha.pow i).smul (f.coeff i).2
  have hsum : ∀ s : Finset ℕ, IsIntegralMatrix₁₁ (∑ i ∈ s, (f.coeff i : K) • A ^ i) ∧
      rM (∑ i ∈ s, (f.coeff i : K) • A ^ i) = ∑ i ∈ s, red (f.coeff i) • rM A ^ i := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨fun i j => by simp, ?_⟩
      ext i j; simp [rM, residueMap_zero₂]
    | insert a s has ih =>
      rw [Finset.sum_insert has, Finset.sum_insert has]
      refine ⟨(hI a).add ih.1, ?_⟩
      rw [residueMatrix_add (hI a) ih.1, ih.2, residueMatrix_smul (f.coeff a).2 (ha.pow a), rM_map_pow ha, residueMap_coe₃]
  have e1 : aeval A (f.map (oK K).subtype) = ∑ i ∈ Finset.range (f.natDegree + 1), (f.coeff i : K) • A ^ i := by
    rw [aeval_eq_sum_range' (n := f.natDegree + 1)]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [coeff_map]; rfl
    · exact Nat.lt_succ_of_le natDegree_map_le
  have e2 : aeval (rM A) (f.map red) = ∑ i ∈ Finset.range (f.natDegree + 1), red (f.coeff i) • rM A ^ i := by
    rw [aeval_eq_sum_range' (n := f.natDegree + 1)]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [coeff_map]
    · exact Nat.lt_succ_of_le natDegree_map_le
  rw [e1, e2]; exact (hsum _).2
end UnitaryTraceFormula.CayleyTransform
end
end
section
open Polynomial Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.CayleyTransform
variable {K : Type} [NormedField K] [IsUltrametricDist K] [StarRing K] [hf : Fact (∀ x : K, ‖star x‖ = ‖x‖)]
def sO : oK K →+* oK K where
  toFun x := ⟨star x.1, by rw [mem_integerRing_iff_norm_le_one₃, hf.out]; exact x.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp [mul_comm])
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)
def sk : kK K →+* kK K := Ideal.Quotient.lift (mK K) (red.comp sO) (fun a ha => by
  rw [RingHom.comp_apply, red_zero]
  show ‖star (a : K)‖ < 1
  rw [hf.out]; exact ha)
lemma sk_red (x : oK K) : sk (red x) = red (sO x) := rfl
instance : StarRing (kK K) where
  star := sk
  star_involutive a := by
    obtain ⟨x, rfl⟩ := red_surj a
    show sk (sk (red x)) = _
    rw [sk_red, sk_red]
    congr 1
    exact Subtype.ext (by simp [sO])
  star_mul a b := by
    show sk (a * b) = sk b * sk a
    rw [map_mul, mul_comm]
  star_add a b := map_add sk a b
lemma star_residueMap {x : K} (h : ‖x‖ ≤ 1) : star (rd x) = rd (star x) := by
  have h' : ‖star x‖ ≤ 1 := by rwa [hf.out]
  rw [residueMap_of_norm_le_one h, residueMap_of_norm_le_one h']
  exact sk_red _
variable {m l : Type} [Fintype m] [Fintype l]
lemma conjTranspose_rM {A : Matrix m l K} (ha : IsIntegralMatrix₁₁ A) : (rM A)ᴴ = rM Aᴴ := by
  ext i j
  simp only [rM, Matrix.conjTranspose_apply, Matrix.map_apply]
  exact star_residueMap (ha j i)
variable {N : ℕ}
def D0 (Γ : Matrix (Fin N) (Fin N) (kK K)) : Subring (Matrix (Fin N) (Fin N) (kK K)) where
  carrier := {d | dᴴ = d ∧ ∃ f : (kK K)[X], d = aeval Γ f}
  mul_mem' := by
    rintro a b ⟨a1, f, rfl⟩ ⟨b1, g, rfl⟩
    refine ⟨?_, f * g, by rw [map_mul]⟩
    rw [Matrix.conjTranspose_mul, a1, b1, ← map_mul, ← map_mul, mul_comm]
  one_mem' := ⟨by simp, 1, by simp⟩
  add_mem' := by
    rintro a b ⟨a1, f, rfl⟩ ⟨b1, g, rfl⟩
    exact ⟨by rw [Matrix.conjTranspose_add, a1, b1], f + g, by rw [map_add]⟩
  zero_mem' := ⟨by simp, 0, by simp⟩
  neg_mem' := by
    rintro a ⟨a1, f, rfl⟩
    exact ⟨by rw [Matrix.conjTranspose_neg, a1], -f, by rw [map_neg]⟩
abbrev D0c (Γ : Matrix (Fin N) (Fin N) (kK K)) : CommRing (D0 Γ) :=
  { (inferInstance : Ring (D0 Γ)) with
    mul_comm := by
      rintro ⟨a, a1, f, rfl⟩ ⟨b, b1, g, rfl⟩
      apply Subtype.ext
      show aeval Γ f * aeval Γ g = aeval Γ g * aeval Γ f
      rw [← map_mul, ← map_mul, mul_comm] }
theorem D0_reduced (Γ : Matrix (Fin N) (Fin N) (kK K)) (hs : Γ.charpoly.Separable) :
    @IsReduced (D0 Γ) _ _ := by
  refine ⟨?_⟩
  rintro ⟨d, d1, f, rfl⟩ ⟨k, hk⟩
  apply Subtype.ext
  have h0 : (aeval Γ f) ^ k = 0 := congrArg Subtype.val hk
  by_cases hk0 : k = 0
  · subst hk0
    have : (1 : Matrix (Fin N) (Fin N) (kK K)) = 0 := by simpa using h0
    show aeval Γ f = 0
    rw [← Matrix.one_mul (aeval Γ f), this, Matrix.zero_mul]
  have h1 : aeval Γ (f ^ k) = 0 := by rw [map_pow]; exact h0
  have h2 := charpoly_dvd_pow_of_aeval_eq_zero h1
  by_cases hN : Fintype.card (Fin N) = 0
  · have hN0 : N = 0 := by simpa using hN
    subst hN0
    exact Subsingleton.elim _ _
  have h3 : Γ.charpoly ∣ f ^ k := (hs.squarefree.dvd_pow_iff_dvd hN).1 h2 |> fun h => h
  have h4 : Γ.charpoly ∣ f := (hs.squarefree.dvd_pow_iff_dvd hk0).1 h3
  obtain ⟨r, rfl⟩ := h4
  show aeval Γ (Γ.charpoly * r) = 0
  rw [map_mul, Matrix.aeval_self_charpoly, zero_mul]
end UnitaryTraceFormula.CayleyTransform
end
end
section
open Polynomial Matrix
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.CayleyTransform
variable {K : Type} [NormedField K] [IsUltrametricDist K] [StarRing K] [hf : Fact (∀ x : K, ‖star x‖ = ‖x‖)] {N : ℕ}
theorem res_norm [Finite (kK K)] {ω : K} (hw : ‖ω‖ ≤ 1) (hd : ‖ω - star ω‖ = 1) (Γ : Matrix (Fin N) (Fin N) (kK K))
    (hs : Γ.charpoly.Separable) {s : Matrix (Fin N) (Fin N) (kK K)} (hsh : sᴴ = s) (hsd : s.det ≠ 0) {f : (kK K)[X]} (hf' : s = aeval Γ f) :
    ∃ f₁ f₂ : (kK K)[X], (aeval Γ f₁)ᴴ = aeval Γ f₁ ∧ (aeval Γ f₂)ᴴ = aeval Γ f₂ ∧
      (aeval Γ f₁) ^ 2 + (rd ω + star (rd ω)) • (aeval Γ f₁ * aeval Γ f₂) + (rd ω * star (rd ω)) • (aeval Γ f₂) ^ 2 = s := by
  letI := D0c Γ
  haveI := D0_reduced Γ hs
  haveI : Finite (D0 Γ) := Subtype.finite
  set κ := rd ω with hκ
  have hw' : ‖star ω‖ ≤ 1 := by rwa [hf.out]
  have hκ0 : κ - star κ ≠ 0 := by
    rw [hκ, star_residueMap hw]
    have e : rd ω - rd (star ω) = rd (ω - star ω) := by
      rw [residueMap_of_norm_le_one hw, residueMap_of_norm_le_one hw', residueMap_of_norm_le_one ((oK K).sub_mem hw hw'), ← map_sub]; rfl
    rw [e]
    exact (residueMap_ne_zero_iff₃ ((oK K).sub_mem hw hw')).2 hd
  have sc : ∀ c : kK K, star c = c → c • (1 : Matrix (Fin N) (Fin N) (kK K)) ∈ D0 Γ := by
    intro c hc
    refine ⟨?_, C c, ?_⟩
    · rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hc]
    · rw [aeval_C, Algebra.algebraMap_eq_smul_one]
  have sst : star (κ + star κ) = κ + star κ := by rw [star_add, star_star, add_comm]
  have spr : star (κ * star κ) = κ * star κ := by rw [star_mul', star_star, mul_comm]
  let B : D0 Γ := ⟨_, sc _ sst⟩
  let D : D0 Γ := ⟨_, sc _ spr⟩
  let σ : D0 Γ := ⟨s, hsh, f, hf'⟩
  have hdisc : IsUnit (B ^ 2 - 4 * D) := by
    have hθ : star ((κ - star κ) ^ 2)⁻¹ = ((κ - star κ) ^ 2)⁻¹ := by
      rw [star_inv₀, star_pow, star_sub, star_star, ← neg_sub, neg_pow_two]
    let I : D0 Γ := ⟨_, sc _ hθ⟩
    refine IsUnit.of_mul_eq_one I ?_
    have h4 : (4 : D0 Γ) = 1 + 1 + 1 + 1 := by norm_num
    rw [pow_two, h4]
    apply Subtype.ext
    show (((κ + star κ) • (1 : Matrix (Fin N) (Fin N) (kK K))) * ((κ + star κ) • (1 : Matrix (Fin N) (Fin N) (kK K))) -
      (1 + 1 + 1 + 1) * ((κ * star κ) • (1 : Matrix (Fin N) (Fin N) (kK K)))) *
        (((κ - star κ) ^ 2)⁻¹ • (1 : Matrix (Fin N) (Fin N) (kK K))) = 1
    simp only [← Algebra.algebraMap_eq_smul_one]
    have e1 : (1 : Matrix (Fin N) (Fin N) (kK K)) = algebraMap (kK K) _ 1 := (map_one _).symm
    rw [e1]
    simp only [← map_mul, ← map_sub, ← map_add]
    congr 1
    have : (κ - star κ) ^ 2 ≠ 0 := pow_ne_zero 2 hκ0
    field_simp
    ring
  have hσ : IsUnit σ := by
    have inj : Function.Injective (fun a : D0 Γ => σ * a) := by
      intro a b e
      have e1 : s * a.1 = s * b.1 := congrArg Subtype.val e
      apply Subtype.ext
      calc a.1 = (s⁻¹ * s) * a.1 := by rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hsd), Matrix.one_mul]
        _ = (s⁻¹ * s) * b.1 := by rw [Matrix.mul_assoc, e1, Matrix.mul_assoc]
        _ = b.1 := by rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hsd), Matrix.one_mul]
    obtain ⟨x, hx⟩ := (Finite.injective_iff_surjective.1 inj) 1
    exact IsUnit.of_mul_eq_one x hx
  obtain ⟨⟨x, x1, f₁, rfl⟩, ⟨y, y1, f₂, rfl⟩, e⟩ := univ_ring B D σ hdisc hσ
  refine ⟨f₁, f₂, x1, y1, ?_⟩
  rw [pow_two, pow_two] at e
  have e2 := congrArg Subtype.val e
  have e3 : aeval Γ f₁ * aeval Γ f₁ + ((κ + star κ) • (1 : Matrix (Fin N) (Fin N) (kK K))) * aeval Γ f₁ * aeval Γ f₂ +
      ((κ * star κ) • (1 : Matrix (Fin N) (Fin N) (kK K))) * (aeval Γ f₂ * aeval Γ f₂) = s := e2
  rw [pow_two, pow_two, ← e3]
  simp only [Matrix.smul_mul, Matrix.one_mul]
lemma mv {A : Matrix (Fin N) (Fin N) K} (ha : IsIntegralMatrix₁₁ A) {x : Fin N → K} (hx : ∀ i, ‖x i‖ ≤ 1) (i : Fin N) : ‖(A.mulVec x) i‖ ≤ 1 :=
  by
  have : (A.mulVec x) i = ∑ j, A i j * x j := rfl
  rw [this]
  exact (oK K).sum_mem fun j _ => (oK K).mul_mem (ha i j) (hx j)
lemma IsIntegralMatrix₁₁.IsIntegralMatrix_krylovMatrix {γ : Matrix (Fin N) (Fin N) K} (hγ : IsIntegralMatrix₁₁ γ) {v : Fin N → K} (hv : ∀ i, ‖v i‖ ≤ 1) : IsIntegralMatrix₁₁ (KrylovMatrix₃ γ v) :=
  fun i j => mv (hγ.pow _) hv i
lemma comm_of_inv {A B g : Matrix (Fin N) (Fin N) K} (h1 : A * B = 1) (h : A * g = g * A) : B * g = g * B := by
  have h2 : B * A = 1 := mul_eq_one_comm.1 h1
  calc B * g = B * g * (A * B) := by rw [h1, Matrix.mul_one]
    _ = B * (g * A) * B := by simp only [Matrix.mul_assoc]
    _ = (B * A) * g * B := by rw [← h]; simp only [Matrix.mul_assoc]
    _ = g * B := by rw [h2, Matrix.one_mul]
lemma aeval_comm (g : Matrix (Fin N) (Fin N) K) (p : K[X]) : aeval g p * g = g * aeval g p := by
  calc aeval g p * g = aeval g (p * X) := by rw [map_mul, aeval_X]
    _ = aeval g (X * p) := by rw [mul_comm]
    _ = g * aeval g p := by rw [map_mul, aeval_X]
theorem exists_commuting_hermitian_norm {q : ℕ} {ϖ : K} (h : IsUnramifiedQuadratic₂ K q ϖ) {γ : Matrix (Fin N) (Fin N) K} (hγ : IsIntegralMatrix₁₁ γ) (hU : γᴴ * γ = 1) {v : Fin N → K}
    (hv : ∀ i, ‖v i‖ ≤ 1) (hW : ‖(KrylovMatrix₃ γ v).det‖ = 1) (hs : (rM γ).charpoly.Separable) {S : Matrix (Fin N) (Fin N) K}
    (hS : Sᴴ = S) (hSi : IsIntegralMatrix₁₁ S) (hSd : ‖S.det‖ = 1) (hc : S * γ = γ * S) :
    ∃ u : Matrix (Fin N) (Fin N) K, IsIntegralMatrix₁₁ u ∧ ‖u.det‖ = 1 ∧ uᴴ * u = S ∧ u * γ = γ * u := by
  haveI := finite_k h
  haveI := h.proper
  have iso := hf.out
  obtain ⟨ω, hw, hdw⟩ := h.unr
  obtain ⟨τ, t1, t2⟩ := exists_tau h
  have hIW := hγ.IsIntegralMatrix_krylovMatrix hv
  have hW0 : (KrylovMatrix₃ γ v).det ≠ 0 := by intro e; simp [e] at hW
  set c := (KrylovMatrix₃ γ v)⁻¹.mulVec (S.mulVec v) with hcd
  have hcI : ∀ j, ‖c j‖ ≤ 1 := mv (hIW.inv hW) (mv hSi hv)
  have eS := comm_poly hW0 hc
  rw [← hcd] at eS
  set F : (oK K)[X] := ∑ j : Fin N, C (⟨c j, hcI j⟩ : oK K) * X ^ (j : ℕ) with hF
  have hFS : aeval γ (F.map (oK K).subtype) = S := by
    rw [hF, Polynomial.map_sum, map_sum]
    conv_rhs => rw [eS]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, map_mul, aeval_C, map_pow, aeval_X,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
    rfl
  set Γ := rM γ with hΓ
  have hsS : rM S = aeval Γ (F.map red) := by rw [← hFS]; exact rM_aeval_map hγ
  have hsh : (rM S)ᴴ = rM S := by rw [conjTranspose_rM hSi, hS]
  have hsd : (rM S).det ≠ 0 := (det_unit hSi).1 hSd
  obtain ⟨f₁, f₂, a1, a2, a3⟩ := res_norm hw hdw Γ hs hsh hsd hsS
  obtain ⟨F₁, rfl⟩ := Polynomial.map_surjective red red_surj f₁
  obtain ⟨F₂, rfl⟩ := Polynomial.map_surjective red red_surj f₂
  set X₁ := aeval γ (F₁.map (oK K).subtype) with hX₁
  set X₂ := aeval γ (F₂.map (oK K).subtype) with hX₂
  have ipm : ∀ G : (oK K)[X], IsIntegralPolynomial (G.map (oK K).subtype) := fun G k => by rw [coeff_map]; exact (G.coeff k).2
  have iX₁ : IsIntegralMatrix₁₁ X₁ := (ipm F₁).aeval hγ
  have iX₂ : IsIntegralMatrix₁₁ X₂ := (ipm F₂).aeval hγ
  have r₁ : rM X₁ = aeval Γ (F₁.map red) := rM_aeval_map hγ
  have r₂ : rM X₂ = aeval Γ (F₂.map red) := rM_aeval_map hγ
  set u₀ := X₁ + ω • X₂ with hu₀
  have iu : IsIntegralMatrix₁₁ u₀ := iX₁.add (iX₂.smul hw)
  have ru : rM u₀ = rM X₁ + rd ω • rM X₂ := by rw [hu₀, residueMatrix_add iX₁ (iX₂.smul hw), residueMatrix_smul hw iX₂]
  have cu : u₀ * γ = γ * u₀ := by
    rw [hu₀, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, hX₁, hX₂, aeval_comm, aeval_comm]
  have iuh : IsIntegralMatrix₁₁ u₀ᴴ := IsIntegralMatrix₁₁.ct iso iu
  have hmul : rM (u₀ᴴ * u₀) = rM S := by
    rw [residueMatrix_mul iuh iu, ← conjTranspose_rM iu, ru, ← a3, r₁, r₂]
    set a := aeval Γ (F₁.map red) with ha
    set b := aeval Γ (F₂.map red) with hb
    have hab : a * b = b * a := by rw [ha, hb, ← map_mul, ← map_mul, mul_comm]
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, a1, a2, pow_two, pow_two, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, add_smul, smul_smul, ← hab,
      mul_comm (star (rd ω))]
    abel
  have hclose := (rM_eq_iff_norm_sub_lt_one (iuh.mul iu) hSi).1 hmul
  have hdu : ‖u₀.det‖ = 1 := by
    have e1 : ‖(u₀ᴴ * u₀).det‖ = 1 := by
      rw [det_unit (iuh.mul iu), hmul]; exact hsd
    rw [Matrix.det_mul, Matrix.det_conjTranspose, norm_mul, iso] at e1
    nlinarith [norm_nonneg u₀.det, iu.det]
  have hdu0 : u₀.det ≠ 0 := by intro e; simp [e] at hdu
  set Ui := u₀⁻¹ with hUi
  have iUi : IsIntegralMatrix₁₁ Ui := iu.inv hdu
  have iUih : IsIntegralMatrix₁₁ Uiᴴ := IsIntegralMatrix₁₁.ct iso iUi
  have m1 : u₀ * Ui = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdu0)
  have m2 : Ui * u₀ = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdu0)
  have m3 : u₀ᴴ * Uiᴴ = 1 := by rw [← Matrix.conjTranspose_mul, m2, Matrix.conjTranspose_one]
  have m4 : Uiᴴ * u₀ᴴ = 1 := by rw [← Matrix.conjTranspose_mul, m1, Matrix.conjTranspose_one]
  set S' := Uiᴴ * S * Ui with hS'
  have hS'h : S'ᴴ = S' := by
    rw [hS', Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hS, Matrix.mul_assoc]
  set ρ := ‖ϖ‖ with hρ
  have ρ0 : 0 ≤ ρ := norm_nonneg _
  have ρ1 : ρ < 1 := h.lt
  have hR : IR ρ (S - u₀ᴴ * u₀) := fun i j => by
    refine h.disc _ ?_
    rw [Matrix.sub_apply, norm_sub_rev]; exact hclose i j
  have hS1 : IR ρ (S' - 1) := by
    have e : S' - 1 = Uiᴴ * (S - u₀ᴴ * u₀) * Ui := by
      have e1 : Uiᴴ * (u₀ᴴ * u₀) * Ui = 1 := by
        calc _ = (Uiᴴ * u₀ᴴ) * (u₀ * Ui) := by simp only [Matrix.mul_assoc]
          _ = 1 := by rw [m4, m1, Matrix.mul_one]
      rw [Matrix.mul_sub, Matrix.sub_mul, e1]
    rw [e]
    have := ((show IR 1 Uiᴴ from iUih).mul zero_le_one ρ0 hR).mul (by simpa using ρ0) zero_le_one (show IR 1 Ui from iUi)
    simpa using this
  have hU' : γ * γᴴ = 1 := mul_eq_one_comm.1 hU
  have cuh : u₀ᴴ * γ = γ * u₀ᴴ := by
    have e1 := congrArg Matrix.conjTranspose cu
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul] at e1
    exact (comm_of_inv hU e1).symm
  have cUi : Ui * γ = γ * Ui := comm_of_inv m1 cu
  have cUih : Uiᴴ * γ = γ * Uiᴴ := comm_of_inv m3 cuh
  have cS' : S' * γ = γ * S' := by
    calc S' * γ = Uiᴴ * S * (Ui * γ) := by rw [hS', Matrix.mul_assoc]
      _ = Uiᴴ * (S * γ) * Ui := by rw [cUi]; simp only [Matrix.mul_assoc]
      _ = (Uiᴴ * γ) * S * Ui := by rw [hc]; simp only [Matrix.mul_assoc]
      _ = γ * S' := by rw [cUih, hS']; simp only [Matrix.mul_assoc]
  have cS'h : S' * γᴴ = γᴴ * S' := (comm_of_inv hU' cS'.symm).symm
  obtain ⟨w, w1, w2, w3⟩ := sqrt_unit iso ρ0 ρ1 t1 t2 hS'h hS1 cS' cS'h
  obtain ⟨iw, dw⟩ := near_one (A := w) (fun i j => (w2 i j).trans_lt ρ1)
  refine ⟨w * u₀, iw.mul iu, by rw [Matrix.det_mul, norm_mul, dw, hdu, one_mul], ?_, ?_⟩
  · rw [Matrix.conjTranspose_mul]
    calc _ = u₀ᴴ * (wᴴ * w) * u₀ := by simp only [Matrix.mul_assoc]
      _ = (u₀ᴴ * Uiᴴ) * S * (Ui * u₀) := by rw [w1, hS']; simp only [Matrix.mul_assoc]
      _ = S := by rw [m3, m2, Matrix.one_mul, Matrix.mul_one]
  · calc w * u₀ * γ = w * γ * u₀ := by rw [Matrix.mul_assoc, cu, ← Matrix.mul_assoc]
      _ = γ * (w * u₀) := by rw [w3, Matrix.mul_assoc]
end UnitaryTraceFormula.CayleyTransform
end
end
section
open Polynomial Matrix Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.CayleyTransform
variable {K : Type} [NormedField K] [IsUltrametricDist K] [StarRing K] [hf : Fact (∀ x : K, ‖star x‖ = ‖x‖)] {N : ℕ}
lemma cont_coeff (n : ℕ) : Continuous fun A : Matrix (Fin N) (Fin N) K => A.charpoly.coeff n := by
  have e : ∀ A : Matrix (Fin N) (Fin N) K, A.charpoly.coeff n =
      MvPolynomial.eval (fun p : Fin N × Fin N => A p.1 p.2) ((Matrix.charpoly.univ K (Fin N)).coeff n) := by
    intro A
    have := Matrix.charpoly.univ_coeff_eval₂Hom (Fin N) (RingHom.id K) (fun p : Fin N × Fin N => A p.1 p.2) n
    have e1 : Matrix.of (Function.curry (fun p : Fin N × Fin N => A p.1 p.2)) = A := by ext i j; rfl
    rw [e1] at this
    exact this.symm
  simp only [e]
  have h1 := MvPolynomial.continuous_eval ((Matrix.charpoly.univ K (Fin N)).coeff n)
  refine h1.comp ?_
  refine continuous_pi fun p => ?_
  exact (continuous_apply_apply p.1 p.2)
lemma compact_gl (iso : ∀ x : K, ‖star x‖ = ‖x‖) {𝒮 : Set (Matrix (Fin N) (Fin N) K)} (hc : IsCompact 𝒮) (hu : ∀ A ∈ 𝒮, Aᴴ * A = 1) :
    IsCompact {g : GL (Fin N) K | g.val ∈ 𝒮} := by
  haveI := cont_star iso
  haveI : CompactSpace 𝒮 := isCompact_iff_compactSpace.1 hc
  let f : 𝒮 → GL (Fin N) K := fun A => ⟨A.1, A.1ᴴ, right_unit (hu A.1 A.2), hu A.1 A.2⟩
  have hf : Continuous f := by
    refine Units.continuous_iff.2 ⟨continuous_subtype_val, ?_⟩
    exact continuous_subtype_val.matrix_conjTranspose
  have : {g : GL (Fin N) K | g.val ∈ 𝒮} = Set.range f := by
    ext g
    constructor
    · intro hg
      refine ⟨⟨g.val, hg⟩, ?_⟩
      apply Units.ext; rfl
    · rintro ⟨A, rfl⟩; exact A.2
  rw [this]
  exact isCompact_range hf
lemma IP_charpoly_conjTranspose (A : Matrix (Fin N) (Fin N) K) (h : IsIntegralPolynomial A.charpoly) : IsIntegralPolynomial Aᴴ.charpoly := by
  have e : Aᴴ.charpoly = A.charpoly.map (starRingEnd K) := by
    rw [← Matrix.charpoly_map, ← Matrix.charpoly_transpose]
    rfl
  intro n
  rw [e, coeff_map, starRingEnd_apply, hf.out]
  exact h n
def TS (M : Matrix (Fin N) (Fin N) K) : Set (GL (Fin N) K) :=
  {t | t.valᴴ * t.val = 1 ∧ t.val * M = M * t.val ∧ ∀ n, ‖t.val.charpoly.coeff n‖ ≤ 1}
def TSg (M : Matrix (Fin N) (Fin N) K) {v : Fin N → K} (hv : (KrylovMatrix₃ M v).det ≠ 0) : Subgroup (GL (Fin N) K) where
  carrier := TS M
  mul_mem' := by
    rintro a b ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
    have hc : a.val * b.val = b.val * a.val := comm_comm hv a2 b2
    refine ⟨?_, ?_, ?_⟩
    · rw [Units.val_mul, Matrix.conjTranspose_mul]
      calc _ = b.valᴴ * (a.valᴴ * a.val) * b.val := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [a1, Matrix.mul_one, b1]
    · rw [Units.val_mul, Matrix.mul_assoc, b2, ← Matrix.mul_assoc, a2, Matrix.mul_assoc]
    · rw [Units.val_mul]
      exact (IsIntegralMatrixRoot.mul hc (IsIntegralMatrixRoot.isIntegralMatrixRoot_of_charpoly a3) (IsIntegralMatrixRoot.isIntegralMatrixRoot_of_charpoly b3)).cp
  one_mem' := ⟨by simp, by simp, by rw [Units.val_one]; exact (IsIntegralMatrixRoot.of_IM IsIntegralMatrix₁₁.one).cp⟩
  inv_mem' := by
    rintro a ⟨a1, a2, a3⟩
    have e := inv_val a1
    refine ⟨?_, ?_, ?_⟩
    · rw [e, Matrix.conjTranspose_conjTranspose]; exact right_unit a1
    · exact comm_of_inv (Units.mul_inv a) a2
    · rw [e]; exact IP_charpoly_conjTranspose _ a3
lemma mem_hermitianCompactCentraliser_iff_of_cyclic (M : Matrix (Fin N) (Fin N) K) {v : Fin N → K} (hv : (KrylovMatrix₃ M v).det ≠ 0) {t : GL (Fin N) K} :
    t ∈ T0H M ↔ t ∈ TS M := by
  have : T0H M = TSg M hv := Subgroup.closure_eq (TSg M hv)
  rw [this]; rfl
lemma isOpen_IM : IsOpen {A : Matrix (Fin N) (Fin N) K | IsIntegralMatrix₁₁ A} := by
  have : {A : Matrix (Fin N) (Fin N) K | IsIntegralMatrix₁₁ A} = ⋂ i, ⋂ j, (fun A : Matrix (Fin N) (Fin N) K => A i j) ⁻¹' Metric.closedBall 0 1 := by
    ext A
    simp [IsIntegralMatrix₁₁]
  rw [this]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  exact (IsUltrametricDist.isOpen_closedBall _ one_ne_zero).preimage (continuous_apply_apply i j)
theorem idx_ne {T : Subgroup (GL (Fin N) K)} (hc : IsCompact (T : Set (GL (Fin N) K))) (hu : ∀ t ∈ T, t.valᴴ * t.val = 1) :
    (IntegralUnitaryGroup₂ K N).relIndex T ≠ 0 := by
  haveI : CompactSpace T := isCompact_iff_compactSpace.1 hc
  set U := (IntegralUnitaryGroup₂ K N).subgroupOf T with hU
  have hop : IsOpen (U : Set T) := by
    have : (U : Set T) = (fun x : T => x.1.val) ⁻¹' {A : Matrix (Fin N) (Fin N) K | IsIntegralMatrix₁₁ A} := by
      ext x
      simp only [SetLike.mem_coe, hU, Subgroup.mem_subgroupOf, Set.mem_preimage, Set.mem_setOf_eq, mem_integralUnitaryGroup_iff hf.out]
      exact ⟨fun h => h.2, fun h => ⟨hu _ x.2, h⟩⟩
    rw [this]
    exact isOpen_IM.preimage (Units.continuous_val.comp continuous_subtype_val)
  haveI := Subgroup.quotient_finite_of_isOpen U hop
  exact Subgroup.index_ne_zero_of_finite
end UnitaryTraceFormula.CayleyTransform
end
end
section
open Polynomial Matrix Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.CayleyTransform
variable {K : Type} [NormedField K] [IsUltrametricDist K] [StarRing K] [hf : Fact (∀ x : K, ‖star x‖ = ‖x‖)] {N : ℕ}
lemma exists_scale {q : ℕ} {ϖ : K} (h : IsUnramifiedQuadratic₂ K q ϖ) (M : Matrix (Fin N) (Fin N) K) : ∃ s : K, s ≠ 0 ∧ ‖s‖ ≤ 1 ∧ IsIntegralMatrix₁₁ (s • M) := by
  set Cn : ℝ := ∑ i, ∑ j, ‖M i j‖ + 1 with hC
  have hC0 : 0 < Cn := by positivity
  have hρ : ‖ϖ‖ < 1 := h.lt
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hC0) hρ
  refine ⟨ϖ ^ k, pow_ne_zero _ h.ne, by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hρ.le, fun i j => ?_⟩
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_pow]
  have e1 : ‖M i j‖ ≤ Cn := by
    have a1 : ‖M i j‖ ≤ ∑ j, ‖M i j‖ := Finset.single_le_sum (f := fun j => ‖M i j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
    have a2 : ∑ j, ‖M i j‖ ≤ ∑ i, ∑ j, ‖M i j‖ := Finset.single_le_sum (f := fun i => ∑ j, ‖M i j‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    rw [hC]; linarith
  calc ‖ϖ‖ ^ k * ‖M i j‖ ≤ Cn⁻¹ * Cn := mul_le_mul hk.le e1 (norm_nonneg _) (inv_nonneg.2 hC0.le)
    _ = 1 := inv_mul_cancel₀ hC0.ne'
theorem isCompact_TS_of_separable_charpoly {q : ℕ} {ϖ : K} (h : IsUnramifiedQuadratic₂ K q ϖ) {M : Matrix (Fin N) (Fin N) K} (hM : M * Mᴴ = 1) (hs : M.charpoly.Separable) :
    IsCompact (TS M) := by
  haveI := h.proper
  have iso := hf.out
  haveI := cont_star iso
  obtain ⟨v, hv⟩ := exists_cyclic hs
  obtain ⟨g1, -, -⟩ := gram_data hM hs
  obtain ⟨s, s0, s1, s2⟩ := exists_scale h M
  set Bd : ℝ := (‖s‖⁻¹) ^ N with hBd
  have hs0 : 0 < ‖s‖ := norm_pos_iff.2 s0
  have hinv1 : 1 ≤ ‖s‖⁻¹ := (one_le_inv₀ hs0).2 s1
  set 𝒮 : Set (Matrix (Fin N) (Fin N) K) := {A | Aᴴ * A = 1 ∧ A * M = M * A ∧ ∀ n, ‖A.charpoly.coeff n‖ ≤ 1} with h𝒮
  have hclosed : IsClosed 𝒮 := by
    have c1 : IsClosed {A : Matrix (Fin N) (Fin N) K | Aᴴ * A = 1} :=
      isClosed_eq (continuous_id.matrix_conjTranspose.matrix_mul continuous_id) continuous_const
    have c2 : IsClosed {A : Matrix (Fin N) (Fin N) K | A * M = M * A} :=
      isClosed_eq (continuous_id.matrix_mul continuous_const) (continuous_const.matrix_mul continuous_id)
    have c3 : IsClosed {A : Matrix (Fin N) (Fin N) K | ∀ n, ‖A.charpoly.coeff n‖ ≤ 1} := by
      have : {A : Matrix (Fin N) (Fin N) K | ∀ n, ‖A.charpoly.coeff n‖ ≤ 1} = ⋂ n, {A | ‖A.charpoly.coeff n‖ ≤ 1} := by
        ext A; simp
      rw [this]
      exact isClosed_iInter fun n => isClosed_le (cont_coeff n).norm continuous_const
    exact c1.inter (c2.inter c3)
  let L : (Fin N → K) → Matrix (Fin N) (Fin N) K := fun b => ∑ j : Fin N, ((TraceHankelMatrix M)⁻¹.mulVec b) j • M ^ (j : ℕ)
  have hL : Continuous L := by
    refine continuous_finset_sum _ fun j _ => ?_
    have : Continuous fun b : Fin N → K => ((TraceHankelMatrix M)⁻¹.mulVec b) j :=
      (continuous_apply j).comp (continuous_const.matrix_mulVec continuous_id)
    exact this.smul continuous_const
  have hB : IsCompact (Set.pi Set.univ (fun _ : Fin N => Metric.closedBall (0 : K) Bd)) :=
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hsub : 𝒮 ⊆ L '' (Set.pi Set.univ (fun _ : Fin N => Metric.closedBall (0 : K) Bd)) := by
    rintro A ⟨a1, a2, a3⟩
    set b : Fin N → K := fun i => (M ^ (i : ℕ) * A).trace with hb
    refine ⟨b, ?_, ?_⟩
    · intro i _
      rw [mem_closedBall_zero_iff]
      have hc : (s • M) ^ (i : ℕ) * A = A * (s • M) ^ (i : ℕ) := by
        have : Commute A (s • M) := (show Commute A M from a2).smul_right s
        exact (this.pow_right _).symm.eq
      have h1 := (IsIntegralMatrixRoot.mul hc (IsIntegralMatrixRoot.of_IM (s2.pow _)) (IsIntegralMatrixRoot.isIntegralMatrixRoot_of_charpoly a3)).trace
      have e : (s • M) ^ (i : ℕ) * A = s ^ (i : ℕ) • (M ^ (i : ℕ) * A) := by
        rw [_root_.smul_pow, Matrix.smul_mul]
      rw [e, Matrix.trace_smul, smul_eq_mul, norm_mul, norm_pow] at h1
      have h2 : ‖b i‖ ≤ (‖s‖⁻¹) ^ (i : ℕ) := by
        rw [inv_pow]
        have hp : 0 < ‖s‖ ^ (i : ℕ) := pow_pos hs0 _
        calc ‖b i‖ = (‖s‖ ^ (i : ℕ))⁻¹ * (‖s‖ ^ (i : ℕ) * ‖b i‖) := by field_simp
          _ ≤ (‖s‖ ^ (i : ℕ))⁻¹ * 1 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hp.le)
          _ = _ := mul_one _
      exact h2.trans (pow_le_pow_right₀ hinv1 i.2.le)
    · have e1 := comm_poly hv a2
      set c := (KrylovMatrix₃ M v)⁻¹.mulVec (A.mulVec v) with hc
      have e2 : (TraceHankelMatrix M).mulVec c = b := by
        ext i
        have : b i = ∑ j : Fin N, c j * (M ^ ((i : ℕ) + j)).trace := by
          simp only [hb]
          conv_lhs => rw [e1]
          rw [Finset.mul_sum, Matrix.trace_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← pow_add]
        rw [this]
        show ∑ j : Fin N, (M ^ ((i : ℕ) + j)).trace * c j = _
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      have e3 : (TraceHankelMatrix M)⁻¹.mulVec b = c := by
        rw [← e2, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 g1), Matrix.one_mulVec]
      show ∑ j : Fin N, ((TraceHankelMatrix M)⁻¹.mulVec b) j • M ^ (j : ℕ) = A
      rw [e3]; exact e1.symm
  have hcomp : IsCompact 𝒮 := (hB.image hL).of_isClosed_subset hclosed hsub
  exact compact_gl iso hcomp (fun A hA => hA.1)
end UnitaryTraceFormula.CayleyTransform
end
end
section
open Polynomial Matrix Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.haveILetI false
noncomputable section
namespace UnitaryTraceFormula.CayleyTransform
variable {K : Type} [NormedField K] [IsUltrametricDist K] [StarRing K] [hf : Fact (∀ x : K, ‖star x‖ = ‖x‖)] {N : ℕ}
lemma conj_of_T {M M' T u : Matrix (Fin N) (Fin N) K} (hM : Mᴴ * M = 1) (hM' : M'ᴴ * M' = 1)
    (hT : IsIntegralMatrix₁₁ T) (hTd : ‖T.det‖ = 1) (hI : M' * T = T * M) (hu : IsIntegralMatrix₁₁ u) (hud : ‖u.det‖ = 1)
    (h1 : uᴴ * u = Tᴴ * T) (h2 : u * M = M * u) :
    ∃ k ∈ IntegralUnitaryGroup₂ K N, k.val * M * (k⁻¹ : GL (Fin N) K).val = M' := by
  have iso := hf.out
  have hu0 : u.det ≠ 0 := by intro e; simp [e] at hud
  set Ui := u⁻¹ with hUi
  have m1 : u * Ui = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hu0)
  have m2 : Ui * u = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hu0)
  have m4 : Uiᴴ * uᴴ = 1 := by rw [← Matrix.conjTranspose_mul, m1, Matrix.conjTranspose_one]
  set k := T * Ui with hk
  have kI : IsIntegralMatrix₁₁ k := hT.mul (hu.inv hud)
  have ku : kᴴ * k = 1 := by
    rw [hk, Matrix.conjTranspose_mul]
    calc _ = Uiᴴ * (Tᴴ * T) * Ui := by simp only [Matrix.mul_assoc]
      _ = (Uiᴴ * uᴴ) * (u * Ui) := by rw [← h1]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [m4, m1, Matrix.mul_one]
  have cUi : Ui * M = M * Ui := comm_of_inv m1 h2
  have hk1 : k * M = M' * k := by
    rw [hk, Matrix.mul_assoc, cUi, ← Matrix.mul_assoc, ← hI, Matrix.mul_assoc]
  refine ⟨glOf ku, (mem_integralUnitaryGroup_iff iso).2 ⟨ku, kI⟩, ?_⟩
  show k * M * kᴴ = M'
  rw [hk1, Matrix.mul_assoc, right_unit ku, Matrix.mul_one]
lemma S_comm {M M' T : Matrix (Fin N) (Fin N) K} (hM : Mᴴ * M = 1) (hM' : M'ᴴ * M' = 1) (hI : M' * T = T * M) :
    (Tᴴ * T) * M = M * (Tᴴ * T) := by
  have e1 := congrArg Matrix.conjTranspose hI
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul] at e1
  have e2 : M * Tᴴ = Tᴴ * M' := by
    calc M * Tᴴ = M * Tᴴ * (M'ᴴ * M') := by rw [hM', Matrix.mul_one]
      _ = M * (Tᴴ * M'ᴴ) * M' := by simp only [Matrix.mul_assoc]
      _ = (M * Mᴴ) * Tᴴ * M' := by rw [e1]; simp only [Matrix.mul_assoc]
      _ = Tᴴ * M' := by rw [right_unit hM, Matrix.one_mul]
  rw [Matrix.mul_assoc, ← hI, ← Matrix.mul_assoc, ← e2, Matrix.mul_assoc]
lemma near_conj {q : ℕ} {ϖ : K} (h : IsUnramifiedQuadratic₂ K q ϖ) {M M' : Matrix (Fin N) (Fin N) K} (hM : Mᴴ * M = 1) (hM' : M'ᴴ * M' = 1)
    (hc : M.charpoly = M'.charpoly) {v : Fin N → K} (hv : (KrylovMatrix₃ M v).det ≠ 0)
    (hn : ∀ i j, ‖(KrylovMatrix₃ M' v * (KrylovMatrix₃ M v)⁻¹) i j - (1 : Matrix (Fin N) (Fin N) K) i j‖ < 1) :
    ∃ k ∈ IntegralUnitaryGroup₂ K N, k.val * M * (k⁻¹ : GL (Fin N) K).val = M' := by
  haveI := h.proper
  have iso := hf.out
  obtain ⟨τ, t1, t2⟩ := exists_tau h
  set T := KrylovMatrix₃ M' v * (KrylovMatrix₃ M v)⁻¹ with hT
  have hI : M' * T = T * M := sim hc hv
  obtain ⟨iT, dT⟩ := near_one hn
  set ρ := ‖ϖ‖ with hρ
  have ρ0 : 0 ≤ ρ := norm_nonneg _
  have ρ1 : ρ < 1 := h.lt
  have hr : IR ρ (T - (1 : Matrix (Fin N) (Fin N) K)) := fun i j => h.disc _ (hn i j)
  have hS1 : IR ρ (Tᴴ * T - (1 : Matrix (Fin N) (Fin N) K)) := by
    have e : Tᴴ * T - (1 : Matrix (Fin N) (Fin N) K) = Tᴴ * (T - (1 : Matrix (Fin N) (Fin N) K)) + (T - (1 : Matrix (Fin N) (Fin N) K))ᴴ := by
      rw [Matrix.mul_sub, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.mul_one]; abel
    rw [e]
    have := (show IR 1 Tᴴ from IsIntegralMatrix₁₁.ct iso iT).mul zero_le_one ρ0 hr
    rw [one_mul] at this
    exact this.add (hr.ct iso)
  have hSh : (Tᴴ * T)ᴴ = Tᴴ * T := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have cS := S_comm hM hM' hI
  have cS' : (Tᴴ * T) * Mᴴ = Mᴴ * (Tᴴ * T) := (comm_of_inv (right_unit hM) cS.symm).symm
  obtain ⟨u, u1, u2, u3⟩ := sqrt_unit iso ρ0 ρ1 t1 t2 hSh hS1 cS cS'
  obtain ⟨iu, du⟩ := near_one (A := u) (fun i j => (u2 i j).trans_lt ρ1)
  exact conj_of_T hM hM' iT dT hI iu du u1 u3
lemma continuous_cyclicVectorMatrix (v : Fin N → K) : Continuous fun A : Matrix (Fin N) (Fin N) K => KrylovMatrix₃ A v := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have : Continuous fun A : Matrix (Fin N) (Fin N) K => (A ^ (j : ℕ)).mulVec v :=
    (continuous_id.pow _).matrix_mulVec continuous_const
  exact (continuous_apply i).comp this
theorem cls_fin {q : ℕ} {ϖ : K} (h : IsUnramifiedQuadratic₂ K q ϖ) {P : K[X]} (hP : P.Separable) : (Cls N P).Finite := by
  haveI := h.proper
  have iso := hf.out
  haveI := cont_star iso
  set 𝒮 : Set (Matrix (Fin N) (Fin N) K) := {A | Aᴴ * A = 1 ∧ IsIntegralMatrix₁₁ A ∧ ∀ n, A.charpoly.coeff n = P.coeff n} with h𝒮
  have hcomp : IsCompact 𝒮 := by
    have cB : IsCompact {A : Matrix (Fin N) (Fin N) K | IsIntegralMatrix₁₁ A} := by
      have : IsCompact (Set.pi Set.univ (fun _ : Fin N => Set.pi Set.univ (fun _ : Fin N => Metric.closedBall (0 : K) 1))) :=
        isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
      have e : {A : Matrix (Fin N) (Fin N) K | IsIntegralMatrix₁₁ A} = (Set.pi Set.univ (fun _ : Fin N => Set.pi Set.univ (fun _ : Fin N => Metric.closedBall (0 : K) 1)) : Set (Fin N → Fin N → K)) := by
        ext A
        constructor
        · intro h i _ j _; simpa using h i j
        · intro h i j; simpa using h i (Set.mem_univ _) j (Set.mem_univ _)
      rw [e]; exact this
    have c1 : IsClosed {A : Matrix (Fin N) (Fin N) K | Aᴴ * A = 1} :=
      isClosed_eq (continuous_id.matrix_conjTranspose.matrix_mul continuous_id) continuous_const
    have c3 : IsClosed {A : Matrix (Fin N) (Fin N) K | ∀ n, A.charpoly.coeff n = P.coeff n} := by
      have : {A : Matrix (Fin N) (Fin N) K | ∀ n, A.charpoly.coeff n = P.coeff n} = ⋂ n, {A | A.charpoly.coeff n = P.coeff n} := by
        ext A; simp
      rw [this]
      exact isClosed_iInter fun n => isClosed_eq (cont_coeff n) continuous_const
    have e : 𝒮 = {A : Matrix (Fin N) (Fin N) K | IsIntegralMatrix₁₁ A} ∩ ({A | Aᴴ * A = 1} ∩ {A | ∀ n, A.charpoly.coeff n = P.coeff n}) := by
      ext A
      simp only [h𝒮, Set.mem_setOf_eq, Set.mem_inter_iff]
      tauto
    rw [e]
    exact cB.inter_right (c1.inter c3)
  have hG := compact_gl iso hcomp (fun A hA => hA.1)
  set SP := {g : GL (Fin N) K | g.val ∈ 𝒮} with hSP
  have hnear : ∀ g ∈ SP, ∃ O ∈ 𝓝 g, ∀ g' ∈ O, g' ∈ SP → ∃ k ∈ IntegralUnitaryGroup₂ K N, k.val * g.val * (k⁻¹ : GL (Fin N) K).val = g'.val := by
    rintro g ⟨g1, g2, g3⟩
    have cpg : g.val.charpoly = P := Polynomial.ext g3
    obtain ⟨v, hv⟩ := exists_cyclic (M := g.val) (by rw [cpg]; exact hP)
    set f : GL (Fin N) K → Matrix (Fin N) (Fin N) K := fun g' => KrylovMatrix₃ g'.val v * (KrylovMatrix₃ g.val v)⁻¹ - (1 : Matrix (Fin N) (Fin N) K) with hfd
    have fc : Continuous f :=
      (((continuous_cyclicVectorMatrix v).comp Units.continuous_val).matrix_mul continuous_const).sub continuous_const
    have fg : f g = 0 := by
      simp only [hfd]
      rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hv), sub_self]
    have op : IsOpen {B : Matrix (Fin N) (Fin N) K | ∀ i j, ‖B i j‖ < 1} := by
      have : {B : Matrix (Fin N) (Fin N) K | ∀ i j, ‖B i j‖ < 1} =
          ⋂ i, ⋂ j, (fun B : Matrix (Fin N) (Fin N) K => B i j) ⁻¹' Metric.ball 0 1 := by
        ext B; simp
      rw [this]
      exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => Metric.isOpen_ball.preimage (continuous_apply_apply i j)
    refine ⟨f ⁻¹' {B | ∀ i j, ‖B i j‖ < 1}, (op.preimage fc).mem_nhds (by simp [fg]), ?_⟩
    rintro g' hg' ⟨b1, b2, b3⟩
    exact near_conj h g1 b1 (cpg.trans (Polynomial.ext b3).symm) hv (fun i j => hg' i j)
  choose! O hO1 hO2 using hnear
  obtain ⟨t, ht1, ht2⟩ := hG.elim_nhds_subcover O hO1
  let cl : GL (Fin N) K → ConjClasses (IntegralUnitaryGroup₂ K N) := fun g => if hg : g ∈ IntegralUnitaryGroup₂ K N then ConjClasses.mk ⟨g, hg⟩ else 1
  refine ((t.finite_toSet.image cl)).subset ?_
  intro c hc'
  have hcp : c.out.1.val.charpoly = P := hc'
  have hk := (mem_integralUnitaryGroup_iff iso).1 c.out.2
  have hin : c.out.1 ∈ SP := ⟨hk.1, hk.2, fun n => by rw [hcp]⟩
  obtain ⟨g, hg, hgO⟩ := Set.mem_iUnion₂.1 (ht2 hin)
  obtain ⟨k, hkK, e⟩ := hO2 g (ht1 g hg) _ hgO hin
  have hgSP := ht1 g hg
  have hgK : g ∈ IntegralUnitaryGroup₂ K N := (mem_integralUnitaryGroup_iff iso).2 ⟨hgSP.1, hgSP.2.1⟩
  refine ⟨g, hg, ?_⟩
  simp only [cl, dif_pos hgK]
  rw [← Quotient.out_eq c]
  show ConjClasses.mk _ = ConjClasses.mk _
  rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
  refine ⟨⟨k, hkK⟩, ?_⟩
  apply Subtype.ext; apply Units.ext
  exact e
end UnitaryTraceFormula.CayleyTransform
end
end
