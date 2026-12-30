import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.WeierstrassScheme
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.LiftingWithBounds
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.Main
import Gln.Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.Main
section
open Matrix Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace ModularityOverCMFields.FrobeniusPolynomialPairs
lemma res_pos (p t a b m : ℤ) (hp : 0 < p) (ht : 2 ≤ t) (ha : a ^ 2 ≤ 4 * p) (hb : b ^ 2 ≤ 4 * p)
    (hm : m = a * b ∨ m = -(a * b)) :
    0 < p * (t ^ 2 - 1) ^ 2 - m * t * (t ^ 2 + 1) + t ^ 2 * (a ^ 2 + b ^ 2) ∧
      p * (t ^ 2 - 1) ^ 2 - m * t * (t ^ 2 + 1) + t ^ 2 * (a ^ 2 + b ^ 2) ≤ 7 * p * t ^ 4 := by
  have m2 : m ^ 2 = a ^ 2 * b ^ 2 := by rcases hm with rfl | rfl <;> ring
  have m3 : m ^ 2 ≤ (4 * p) ^ 2 := by
    rw [m2]; nlinarith [sq_nonneg a, sq_nonneg b]
  have m4 : |m| ≤ 4 * p := abs_le_of_sq_le_sq m3 (by linarith)
  obtain ⟨m5, m6⟩ := abs_le.1 m4
  have n1 : 2 * m ≤ a ^ 2 + b ^ 2 := by
    rcases hm with rfl | rfl <;> nlinarith [sq_nonneg (a - b), sq_nonneg (a + b)]
  have n2 : a ^ 2 + b ^ 2 ≤ 8 * p := by linarith
  have t0 : 0 ≤ t := by linarith
  constructor
  · have h1 : t ^ 2 * (2 * m) ≤ t ^ 2 * (a ^ 2 + b ^ 2) := mul_le_mul_of_nonneg_left n1 (by positivity)
    have h2 : (4 * p - m) * (t * (t - 1) ^ 2) ≥ 0 := mul_nonneg (by linarith) (by positivity)
    have h3 : 0 < p * (t - 1) ^ 4 := by
      have : 0 < t - 1 := by linarith
      positivity
    nlinarith
  · have h1 : t ^ 2 * (a ^ 2 + b ^ 2) ≤ t ^ 2 * (8 * p) := mul_le_mul_of_nonneg_left n2 (by positivity)
    have h2 : (4 * p + m) * (t * (t ^ 2 + 1)) ≥ 0 := mul_nonneg (by linarith) (by positivity)
    have h3 : 0 ≤ 6 * t ^ 4 - 4 * t ^ 3 - 6 * t ^ 2 - 4 * t - 1 := by
      have : t = (t - 2) + 2 := by ring
      obtain ⟨u, hu⟩ : ∃ u, t = u + 2 := ⟨t - 2, by ring⟩
      have u0 : 0 ≤ u := by linarith
      subst hu
      have : 0 ≤ u ^ 2 := by positivity
      have : 0 ≤ u ^ 3 := by positivity
      have : 0 ≤ u ^ 4 := by positivity
      nlinarith
    nlinarith [mul_nonneg hp.le h3]

lemma first_pos (p a : ℤ) (hp : 2 ≤ p) (ha : a ^ 2 ≤ 4 * p) : 0 < (p + 1) ^ 2 - a ^ 2 ∧ (p + 1) ^ 2 - a ^ 2 ≤ (p + 1) ^ 2 := by
  constructor
  · nlinarith [sq_nonneg (p - 1)]
  · nlinarith [sq_nonneg a]

section
variable {K : Type} [Field K]

lemma first_eq {A B a p : K} (hp : p ≠ 0) (h1 : A + B = a) (h2 : A * B = p) (h : A = p * B) :
    (p + 1) ^ 2 - a ^ 2 = 0 := by
  subst h h1
  have hB : B ^ 2 = 1 := by
    apply mul_left_cancel₀ hp
    linear_combination h2
  linear_combination (-(p + 1) ^ 2) * hB

lemma second_eq {A B A' B' a b p t : K} (hp : p ≠ 0) (h1 : A + B = a) (h2 : A * B = p) (h3 : A' + B' = b)
    (h4 : A' * B' = p) (h5 : A * A' = t ^ 2 * (B * B')) :
    p * (t ^ 2 - 1) ^ 2 - (a * b) * t * (t ^ 2 + 1) + t ^ 2 * (a ^ 2 + b ^ 2) = 0 ∨
      p * (t ^ 2 - 1) ^ 2 - (-(a * b)) * t * (t ^ 2 + 1) + t ^ 2 * (a ^ 2 + b ^ 2) = 0 := by
  subst h1 h3
  have I : (A * A' + B * B') ^ 2 - (A + B) * (A' + B') * (A * A' + B * B') + p * ((A + B) ^ 2 + (A' + B') ^ 2)
      - 4 * p ^ 2 = 0 := by
    linear_combination (2 * p - (A' ^ 2 + B' ^ 2)) * h2 + (2 * p - (A ^ 2 + B ^ 2)) * h4
  have V : (t * (B * B') - p) * (t * (B * B') + p) = 0 := by
    linear_combination (B * B') * (-h5) + (A' * B') * h2 + p * h4
  rcases mul_eq_zero.1 V with v | v
  · left
    have hS : t * (A * A' + B * B') = (t ^ 2 + 1) * p := by
      linear_combination t * h5 + (t ^ 2 + 1) * v
    apply mul_left_cancel₀ hp
    rw [mul_zero]
    linear_combination t ^ 2 * I - ((t ^ 2 + 1) * p + t * (A * A' + B * B') - (A + B) * (A' + B') * t) * hS
  · right
    have hS : t * (A * A' + B * B') = -((t ^ 2 + 1) * p) := by
      linear_combination t * h5 + (t ^ 2 + 1) * v
    apply mul_left_cancel₀ hp
    rw [mul_zero]
    linear_combination t ^ 2 * I - (-((t ^ 2 + 1) * p) + t * (A * A' + B * B') - (A + B) * (A' + B') * t) * hS

lemma roots_add_mul_of_charpoly_eq {N : Matrix (Fin 2) (Fin 2) K} {α β : K} (h : N.charpoly = (X - C α) * (X - C β)) :
    α + β = N.trace ∧ α * β = N.det := by
  rw [Matrix.charpoly_fin_two] at h
  have h0 := congrArg (eval 0) h
  have h1 := congrArg (eval 1) h
  simp at h0 h1
  exact ⟨by linear_combination h1 - h0, by linear_combination -h0⟩
end

lemma trace_mul_det_of_mul_eq_one {A : Type} [CommRing A] {m n : Matrix (Fin 2) (Fin 2) A} (h : m * n = 1) :
    m.trace * n.det = n.trace := by
  have e00 := congrFun (congrFun h 0) 0
  have e01 := congrFun (congrFun h 0) 1
  have e10 := congrFun (congrFun h 1) 0
  have e11 := congrFun (congrFun h 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] at e00 e01 e10 e11
  simp at e00 e01 e10 e11
  rw [Matrix.trace_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  linear_combination n 1 1 * e00 - n 1 0 * e01 + n 0 0 * e11 - n 0 1 * e10

lemma inv_tr {A : Type} [CommRing A] (g : GL (Fin 2) A) :
    g⁻¹.val.trace * g.val.det = g.val.trace ∧ g⁻¹.val.det * g.val.det = 1 := by
  have h : g⁻¹.val * g.val = 1 := by simp
  exact ⟨trace_mul_det_of_mul_eq_one h, by rw [← det_mul, h, det_one]⟩

lemma scaled_roots_add_and_mul {l : ℕ} [Fact l.Prime] (ρ : Rep 2 ℤ_[l]) (g : G) (a : ℤ) (d : ℕ) {α β : kl l}
    (ht : (ρ g).val.trace = a) (hd : (ρ g).val.det = d)
    (h : (AutomorphyLiftingStatement.red (EllipticTateModule.du ρ) g).val.charpoly = (X - C α) * (X - C β)) :
    (d : kl l) * α + d * β = a ∧ ((d : kl l) * α) * (d * β) = d := by
  obtain ⟨h1, h2⟩ := roots_add_mul_of_charpoly_eq h
  let f : ℤ_[l] →+* kl l := (IsLocalRing.residue (Ol l)).comp (EllipticTateModule.zO l)
  have e : (AutomorphyLiftingStatement.red (EllipticTateModule.du ρ) g).val = (((ρ g)⁻¹.val)ᵀ).map f := rfl
  have t1 : ((((ρ g)⁻¹.val)ᵀ).map f).trace = f (ρ g)⁻¹.val.trace := by
    simp [Matrix.trace_fin_two]
  have d1 : ((((ρ g)⁻¹.val)ᵀ).map f).det = f (ρ g)⁻¹.val.det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, det_transpose]
  rw [e, t1] at h1
  rw [e, d1] at h2
  obtain ⟨i1, i2⟩ := inv_tr (ρ g)
  rw [ht, hd] at i1
  rw [hd] at i2
  have j1 := congrArg f i1
  have j2 := congrArg f i2
  simp only [map_mul, map_natCast, map_intCast, map_one] at j1 j2
  exact ⟨by linear_combination (d : kl l) * h1 + j1, by linear_combination (d : kl l) ^ 2 * h2 + (d : kl l) * j2⟩

lemma nz {l : ℕ} [Fact l.Prime] {R : ℤ} (h0 : 0 < R) (hl : R < l) : (R : kl l) ≠ 0 := by
  intro h
  have h1 : (R : ZMod l) = 0 := by
    apply (EllipticTateModule.InertiaUnipotent.io l).injective
    rw [map_intCast, h, map_zero]
  have h2 := Int.le_of_dvd h0 ((ZMod.intCast_zmod_eq_zero_iff_dvd R l).1 h1)
  omega
end ModularityOverCMFields.FrobeniusPolynomialPairs
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement EllipticTateModule NumberField Polynomial
open scoped Pointwise Classical
noncomputable section
namespace ModularityOverCMFields
namespace FrobeniusPolynomialPairs
variable {F : Fld} {p : ℕ} {P : Ideal Zb}

lemma q_over (hS : SplC p F) (hp : p.Prime) (hd : FiniteDimensional ℚ F) (hm : P.IsMaximal) (pP : (p : Zb) ∈ P) :
    normOfPlaceUnder F P = p :=
  have := hm
  (GoodReductionValuationRing.placeNorm_eq_of_local_le_gal (k := ⊥) bot_le fun _ hg => hS P hm pP hg.1).trans (card_bot hp hm pP)

lemma frob_x {φ : G} (hφ : IsFrob F P φ) (g : G) (m : g * φ * g⁻¹ ∈ Gal F)
    (qe : normOfPlaceUnder F (g • P) = normOfPlaceUnder F P) : IsFrob F (g • P) (g * φ * g⁻¹) := by
  refine ⟨m, fun x => ?_⟩
  show (g * φ * g⁻¹) • x - x ^ normOfPlaceUnder F (g • P) ∈ g • P
  rw [qe]
  have := Ideal.smul_mem_pointwise_smul g _ P (hφ.2 (g⁻¹ • x))
  have e : g • (φ • g⁻¹ • x - (g⁻¹ • x) ^ Nat.card (𝓞 F ⧸ P.under (𝓞 F))) = (g * φ * g⁻¹) • x - x ^ normOfPlaceUnder F P := by
    rw [smul_sub, smul_pow', smul_inv_smul, mul_smul, mul_smul]
    rfl
  rwa [e] at this

lemma mem_x (pP : (p : Zb) ∈ P) (x : G) : (p : Zb) ∈ x • P := by
  have := Ideal.smul_mem_pointwise_smul x _ P pP
  rwa [show x • (p : Zb) = p from map_natCast (MulSemiringAction.toRingHom G Zb x) p] at this

lemma max_x (hm : P.IsMaximal) (x : G) : (x • P).IsMaximal :=
  Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb x)

lemma data {l : ℕ} [Fact l.Prime] {A : WeierstrassCurve Qb} {e} {ρ : Rep 2 ℤ_[l]} (hp : p.Prime) (hl : p < l)
    (hO : IsEllipticCurveOver F A) (hT : Tate F A e ρ) (hS : SplC p F)
    (hG : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∃ a, GoodAt F A P a) {σ : G} (hm : P.IsMaximal)
    (pP : (p : Zb) ∈ P) (hσ : IsFrob F P σ) (x : G) :
    x * σ * x⁻¹ ∈ Gal F ∧ ∃ a : ℤ, a ^ 2 ≤ 4 * p ∧ (ρ (x * σ * x⁻¹)).val.trace = a ∧ (ρ (x * σ * x⁻¹)).val.det = p := by
  have := hO.fd
  have mx := max_x hm x
  have px := mem_x pP x
  have q1 := q_over hS hp hO.fd mx px
  have q0 := q_over hS hp hO.fd hm pP
  have md : x * σ * x⁻¹ ∈ Gal F := hS _ mx px (by
    have : σ • P = P := (WeilDeligneTheory.frob_loc hσ).1
    show (x * σ * x⁻¹) • (x • P) = x • P
    rw [mul_smul, mul_smul, inv_smul_smul, this])
  have fr := frob_x hσ x md (q1.trans q0.symm)
  obtain ⟨a, ha⟩ := hG _ mx px
  have lP : (l : Zb) ∉ x • P := fun c => by
    have h1 := Int.natCast_dvd_natCast.1 ((int_mem hp mx px l).1 (by simpa using c))
    have := (Nat.prime_dvd_prime_iff_eq hp (Fact.out : l.Prime)).1 h1
    omega
  have t := (L.tateModuleGoodReduction₂ l F A e ρ _ a hO hT mx ha lP).2 _ fr
  have b := ((L.goodReductionBasics₂ F A hO).2 _ a mx ha).2.2.1
  rw [q1] at b t
  exact ⟨md, a, b, t.1, t.2.1⟩
end FrobeniusPolynomialPairs
open FrobeniusPolynomialPairs

theorem genericTorsionForLargePrimes_holds : GenericTorsionForLargePrimes := by
  intro p₀ hp
  refine ⟨7 * p₀ ^ 9 + (p₀ + 1) ^ 2 + p₀ ^ 12, ?_⟩
  intro l _ F A e ρ hC hO hT hS hG
  have := hO.fd
  have p2 := hp.two_le
  have b0 : 0 < p₀ ^ 12 := by positivity
  have b1 : 0 < (p₀ + 1) ^ 2 := by positivity
  have b2 : 0 < p₀ ^ 9 := by positivity
  have hl : p₀ < l := by
    have : p₀ ≤ p₀ ^ 12 := Nat.le_self_pow (by norm_num) _
    omega
  obtain ⟨P₀, hm, pP⟩ := EllipticTateModule.CMCurveGaloisSide.ex_P hp
  have := hm
  obtain ⟨σ, hσ⟩ := WeilDeligneTheory.ex_frob F P₀
  have D := fun x => data hp hl hO hT hS hG hm pP hσ x
  obtain ⟨-, a₁, -, -, d₁⟩ := D 1
  simp only [one_mul, inv_one, mul_one] at d₁
  have heb : eb l σ = (p₀ : kl l) := by
    have hez : ((EllipticTateModule.ez l σ : ℤ_[l]ˣ) : ℤ_[l]) = p₀ := (L.tateDeterminantCyclotomic_holds l F A e ρ hO hT σ hσ.1).symm.trans d₁
    unfold eb
    rw [hez, map_natCast, map_natCast]
  have hp0 : (p₀ : kl l) ≠ 0 := by
    have := nz (l := l) (R := p₀) (by exact_mod_cast hp.pos) (by exact_mod_cast hl)
    exact_mod_cast this
  refine ⟨σ, fun x => (D x).1, ?_, fun x s α β α' β' _ h1 h2 => ?_⟩
  · rw [heb]
    intro c
    have := nz (l := l) (R := (p₀ : ℤ) ^ 12 - 1) (by
      have : (1 : ℤ) < (p₀ : ℤ) ^ 12 := one_lt_pow₀ (by exact_mod_cast p2) (by norm_num)
      omega) (by
      have : ((p₀ ^ 12 : ℕ) : ℤ) < l := by exact_mod_cast (by omega : p₀ ^ 12 < l)
      push_cast at this
      omega)
    exact this (by push_cast; rw [c]; ring)
  rw [show s * (x * σ * x⁻¹) * s⁻¹ = (s * x) * σ * (s * x)⁻¹ by group] at h2
  obtain ⟨-, a, ha, ta, da⟩ := D x
  obtain ⟨-, b, hb, tb, db⟩ := D (s * x)
  obtain ⟨r1, r2⟩ := scaled_roots_add_and_mul ρ _ a p₀ ta da h1
  obtain ⟨r3, r4⟩ := scaled_roots_add_and_mul ρ _ b p₀ tb db h2
  have key : ∀ t : ℕ, 2 ≤ t → t ≤ p₀ ^ 2 → α * α' ≠ (t : kl l) ^ 2 * (β * β') := by
    intro t t2 t3 c
    have hR := second_eq (t := (t : kl l)) hp0 r1 r2 r3 r4 (by linear_combination (p₀ : kl l) ^ 2 * c)
    have B : 7 * (p₀ : ℤ) * (t : ℤ) ^ 4 < l := by
      have h4 : t ^ 4 ≤ (p₀ ^ 2) ^ 4 := Nat.pow_le_pow_left t3 4
      have h5 : 7 * p₀ * t ^ 4 ≤ 7 * p₀ ^ 9 := by
        calc 7 * p₀ * t ^ 4 ≤ 7 * p₀ * (p₀ ^ 2) ^ 4 := Nat.mul_le_mul_left _ h4
          _ = 7 * p₀ ^ 9 := by ring
      have h6 : 7 * p₀ * t ^ 4 < l := by omega
      exact_mod_cast h6
    have P0 : (0 : ℤ) < p₀ := by exact_mod_cast hp.pos
    have T2 : (2 : ℤ) ≤ t := by exact_mod_cast t2
    rcases hR with hR | hR
    · obtain ⟨u, v⟩ := res_pos p₀ t a b (a * b) P0 T2 ha hb (Or.inl rfl)
      exact nz (l := l) u (v.trans_lt B) (by push_cast; exact hR)
    · obtain ⟨u, v⟩ := res_pos p₀ t a b (-(a * b)) P0 T2 ha hb (Or.inr rfl)
      exact nz (l := l) u (v.trans_lt B) (by push_cast; exact hR)
  refine ⟨fun c => ?_, fun c => ?_, fun c => ?_⟩
  · have h := first_eq hp0 r1 r2 (by rw [c, heb])
    obtain ⟨u, v⟩ := first_pos p₀ a (by exact_mod_cast p2) ha
    refine nz (l := l) u (v.trans_lt ?_) (by push_cast; exact h)
    have : (p₀ + 1) ^ 2 < l := by omega
    exact_mod_cast this
  · exact key p₀ p2 (Nat.le_self_pow (by norm_num) _) (by rw [c, heb])
  · exact key (p₀ ^ 2) (by nlinarith) le_rfl (by rw [c, heb]; push_cast; ring)
end ModularityOverCMFields
end
end
