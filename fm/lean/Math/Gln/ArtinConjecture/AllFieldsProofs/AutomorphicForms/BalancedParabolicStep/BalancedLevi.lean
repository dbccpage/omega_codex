import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BalancedParabolicStep.BalancedLeviStatement
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Satake.Integrality
set_option autoImplicit false
open Filter
open AdelicSymplecticBasics (Pl)
open scoped Classical
noncomputable section
namespace ArtinAllFieldsLemmas.SatakeParamLeviSplit

theorem exists_esymm (b : ℕ) (e : ℕ → ℂ) :
    ∃ A : Multiset ℂ, A.card = b ∧ ∀ j ∈ Finset.Icc 1 b, A.esymm j = e j := by
  let Q : Polynomial ℂ := ∑ i : Fin b, Polynomial.C ((-1) ^ (b - (i : ℕ)) * e (b - i)) * Polynomial.X ^ (i : ℕ)
  have hQ : Q.degree < b := Polynomial.degree_sum_fin_lt _
  have hm : (Polynomial.X ^ b + Q).Monic := Polynomial.monic_X_pow_add hQ
  have hd : (Polynomial.X ^ b + Q).natDegree = b := by
    apply Polynomial.natDegree_eq_of_degree_eq_some
    rw [Polynomial.degree_add_eq_left_of_degree_lt (by rw [Polynomial.degree_X_pow]; exact hQ),
      Polynomial.degree_X_pow]
  have hr : Multiset.card (Polynomial.X ^ b + Q).roots = (Polynomial.X ^ b + Q).natDegree :=
    IsAlgClosed.card_roots_eq_natDegree
  refine ⟨(Polynomial.X ^ b + Q).roots, hr.trans hd, fun j hj => ?_⟩
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hj
  have h := Polynomial.coeff_eq_esymm_roots_of_card hr (k := b - j) (by omega)
  rw [hm.leadingCoeff, hd, one_mul, show b - (b - j) = j by omega, Polynomial.coeff_add,
    Polynomial.coeff_X_pow, if_neg (by omega), zero_add] at h
  have hc : Q.coeff (b - j) = (-1) ^ j * e j := by
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single (⟨b - j, by omega⟩ : Fin b)]
    · simp only [Polynomial.coeff_C_mul_X_pow]
      rw [if_true, show b - (b - j) = j by omega]
    · intro i _ hi
      rw [Polynomial.coeff_C_mul_X_pow, if_neg (fun h' => hi (Fin.ext h'.symm))]
    · simp
  rw [hc] at h
  exact (mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) h).symm

variable {E : CharactersWithLocalConditions.Fld} [NumberField E]

theorem q_ne (v : Pl E) : (SymplecticTransfer.qv v : ℂ) ≠ 0 := by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ v).ne'

theorem exists_param (v : Pl E) (n : ℕ) (c : ℕ → ℂ) :
    ∃ A : Multiset ℂ, A.card = n ∧ ∀ j ∈ Finset.Icc 1 n, c j = UnitaryTraceFormula.ev v n j A := by
  obtain ⟨A, hA, he⟩ := exists_esymm n (fun j => c j / (SymplecticTransfer.qv v : ℂ) ^ (((j * (n - j) : ℕ) : ℂ) / 2))
  refine ⟨A, hA, fun j hj => ?_⟩
  rw [UnitaryTraceFormula.ev, he j hj, mul_div_cancel₀]
  exact fun h => q_ne v ((Complex.cpow_eq_zero_iff _ _).1 h).1

theorem prod_scale (B : Multiset ℂ) (c : ℂ) : (B.map (c * ·)).prod = c ^ B.card * B.prod := by
  rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, Multiset.map_id']

theorem regularAlgebraic_twist_abs (ω : AutomorphicTensorProduct.CF E) (m : ℤ) (h : ω.f.IsRegularAlgebraic) : (ω.f.twAbs (m : ℂ)).IsRegularAlgebraic := by
  obtain ⟨a, ha⟩ := h
  refine ⟨fun τ i => a τ i - m, fun τ => ⟨fun i j hij => sub_le_sub_right ((ha τ).1 hij) _, ?_⟩⟩
  rw [TwistedTraceFormula.S.twInf E ω.rk ω.f m τ ω.2, (ha τ).2, Multiset.map_map]
  refine Multiset.map_congr rfl fun i _ => ?_
  simp only [Function.comp_apply]
  push_cast; ring

theorem split {S : Finset (Pl E)} {a b : ℕ}
    (φ : AutomorphicCohomology.TS S (a + b) →ₐ[ℂ] MvPolynomial ({v : Pl E // v ∉ S} × (Fin a ⊕ Fin b)) ℂ) (h : AutomorphicCohomology.IsSat φ)
    (θ' : MvPolynomial ({v : Pl E // v ∉ S} × (Fin a ⊕ Fin b)) ℂ →ₐ[ℂ] ℂ) (v : Pl E) (hv : v ∉ S)
    (A₁ A₂ : Multiset ℂ) (c1 : A₁.card = a) (c2 : A₂.card = b)
    (e1 : ∀ i ∈ Finset.Icc 1 a,
      AutomorphicCohomology.heckeEigensystemOfHom (θ'.comp (MvPolynomial.rename (Prod.map id Sum.inl))) v i = UnitaryTraceFormula.ev v a i A₁)
    (e2 : ∀ j ∈ Finset.Icc 1 b,
      AutomorphicCohomology.heckeEigensystemOfHom (θ'.comp (MvPolynomial.rename (Prod.map id Sum.inr))) v j = UnitaryTraceFormula.ev v b j A₂)
    (k : ℕ) (hk : k ∈ Finset.Icc 1 (a + b)) :
    AutomorphicCohomology.heckeEigensystemOfHom (θ'.comp φ) v k = UnitaryTraceFormula.ev v (a + b) k
      (A₁.map ((SymplecticTransfer.qv v : ℂ) ^ ((b : ℂ) / 2) * ·) + A₂.map ((SymplecticTransfer.qv v : ℂ) ^ (-((a : ℂ) / 2)) * ·)) := by
  set q : ℂ := (SymplecticTransfer.qv v : ℂ) with hqd
  have qn : q ≠ 0 := q_ne v
  set r : ℂ := q ^ (1 / 2 : ℂ) with hrd
  have hn : ∀ n : ℕ, q ^ ((n : ℂ) / 2) = r ^ n := fun n => by
    rw [hrd, ← Complex.cpow_nat_mul]; congr 1; ring
  have hq2 : r ^ 2 = q := by rw [← hn 2]; simp
  have hr : r ≠ 0 := fun h => qn (by rw [← hq2, h]; simp)
  have es0 : ∀ s : Multiset ℂ, s.esymm 0 = 1 := fun s => by simp [Multiset.esymm]
  have f1e : ∀ i ≤ a, θ' (if h : 1 ≤ i ∧ i ≤ a then MvPolynomial.X (⟨v, hv⟩, .inl ⟨i - 1, by omega⟩) else 1) =
      r ^ (i * (a - i)) * A₁.esymm i := fun i hi => by
    rcases Nat.eq_zero_or_pos i with rfl | hp
    · simp [es0]
    · have e := e1 i (Finset.mem_Icc.2 ⟨hp, hi⟩)
      have c : v ∉ S ∧ 1 ≤ i ∧ i ≤ a := ⟨hv, hp, hi⟩
      rw [UnitaryTraceFormula.ev, hn, AutomorphicCohomology.heckeEigensystemOfHom, dif_pos c] at e
      rw [dif_pos c.2, ← e]
      simp
  have f2e : ∀ i ≤ b, θ' (if h : 1 ≤ i ∧ i ≤ b then MvPolynomial.X (⟨v, hv⟩, .inr ⟨i - 1, by omega⟩) else 1) =
      r ^ (i * (b - i)) * A₂.esymm i := fun i hi => by
    rcases Nat.eq_zero_or_pos i with rfl | hp
    · simp [es0]
    · have e := e2 i (Finset.mem_Icc.2 ⟨hp, hi⟩)
      have c : v ∉ S ∧ 1 ≤ i ∧ i ≤ b := ⟨hv, hp, hi⟩
      rw [UnitaryTraceFormula.ev, hn, AutomorphicCohomology.heckeEigensystemOfHom, dif_pos c] at e
      rw [dif_pos c.2, ← e]
      simp
  have hk' := Finset.mem_Icc.1 hk
  have c : v ∉ S ∧ 1 ≤ k ∧ k ≤ a + b := ⟨hv, hk'⟩
  rw [AutomorphicCohomology.heckeEigensystemOfHom, dif_pos c, AlgHom.comp_apply]
  have hφ := h ⟨v, hv⟩ ⟨k - 1, by omega⟩
  simp only [Nat.sub_add_cancel hk'.1] at hφ
  rw [hφ, map_sum, UnitaryTraceFormula.ev, hn, Complex.cpow_neg, hn, hn,
    AutomorphicCohomology.SatakeIntegralityIsobaric.esymm_add _ _ (a := a) (b := b) (by rw [Multiset.card_map, c1])
      (by rw [Multiset.card_map, c2]) hk'.2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
  have p1 := Finset.mem_range.1 (Finset.mem_product.1 h1).1
  have p2 := Finset.mem_range.1 (Finset.mem_product.1 h1).2
  have s := AutomorphicCohomology.SatakeIntegralityIsobaric.sc r hr (i := p.1) (j := p.2) (a := a) (b := b) (by omega) (by omega)
  rw [h2, hq2] at s
  rw [map_mul, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, f1e _ (by omega), f2e _ (by omega),
    AutomorphicCohomology.SatakeIntegralityIsobaric.esymm_map_mul, AutomorphicCohomology.SatakeIntegralityIsobaric.esymm_map_mul, Algebra.algebraMap_self, RingHom.id_apply, ← hqd]
  linear_combination (A₁.esymm p.1 * A₂.esymm p.2) * s

end ArtinAllFieldsLemmas.SatakeParamLeviSplit

open ArtinAllFieldsLemmas.SatakeParamLeviSplit in
theorem ArtinAllFieldsProofs.P3_11.balancedLeviFactors_holds : ArtinAllFieldsProofs.P3_11.BalancedLeviFactors := by
  unfold ArtinAllFieldsProofs.P3_11.BalancedLeviFactors
  intro E _ S a b φ θ' w hφ hbal
  constructor
  · intro a0 ω ha0 hrk hra hev
    set z : ℂ := ((-((a0 * b : ℕ) : ℤ) : ℤ) : ℂ) with hzd
    have key := hbal a0 (AutomorphicCohomology.SatakeIntegralityIsobaric.twC z ω) ha0 hrk (regularAlgebraic_twist_abs ω _ hra) ?_
    · filter_upwards [key, hev] with v hv ⟨hsph, _⟩ x hx
      have hm : x * (SymplecticTransfer.qv v : ℂ) ^ (-z) ∈ AutomorphicTensorProduct.sat ((AutomorphicCohomology.SatakeIntegralityIsobaric.twC z ω).f.loc v) := by
        show _ ∈ AutomorphicTensorProduct.sat ((ω.f.twAbs z).loc v)
        rw [TwistedTraceFormula.S.twSat E ω.rk ω.f z v ω.2 hsph]
        exact Multiset.mem_map.2 ⟨x, hx, rfl⟩
      have hn := hv _ hm
      have qp : (0 : ℝ) < (SymplecticTransfer.qv v : ℝ) := by exact_mod_cast SymplecticTransfer.residueCard_pos₃ v
      rw [show -z = ((a0 * b : ℕ) : ℂ) by rw [hzd]; push_cast; ring, Complex.cpow_natCast, norm_mul,
        norm_pow, Complex.norm_real, Real.norm_of_nonneg qp.le] at hn
      rw [show (a0 : ℝ) * (w - 2 * (b : ℝ)) / 2 = (a0 : ℝ) * w / 2 - ((a0 * b : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_sub qp, Real.rpow_natCast, ← hn]
      rw [mul_div_cancel_right₀]
      exact pow_ne_zero _ qp.ne'
    · filter_upwards [hev, S.finite_toSet.eventually_cofinite_notMem] with v
        ⟨hsph, A, hA, hc, B, hB, hBc, hsat⟩ hvS
      obtain ⟨A₂, hA₂, hc₂⟩ := exists_param v b
        (AutomorphicCohomology.heckeEigensystemOfHom (θ'.comp (MvPolynomial.rename (Prod.map id Sum.inr))) v)
      refine ⟨AutomorphicTensorProduct.Sl.sph_abs z hsph, A.map ((SymplecticTransfer.qv v : ℂ) ^ ((b : ℂ) / 2) * ·) +
        A₂.map ((SymplecticTransfer.qv v : ℂ) ^ (-((a : ℂ) / 2)) * ·), by simp [hA, hA₂],
        split φ hφ θ' v hvS A A₂ hA hA₂ hc hc₂, B.map ((SymplecticTransfer.qv v : ℂ) ^ ((b : ℂ) / 2) * ·),
        (Multiset.map_le_map hB).trans (Multiset.le_add_right _ _), by simp [hBc], ?_⟩
      show AutomorphicTensorProduct.sat ((ω.f.twAbs z).loc v) = _
      rw [TwistedTraceFormula.S.twSat E ω.rk ω.f z v ω.2 hsph, hsat, Multiset.map_singleton, prod_scale, hBc,
        ← Complex.cpow_nat_mul, ← mul_assoc, ← Complex.cpow_add _ _ (q_ne v),
        mul_right_comm, ← Complex.cpow_add _ _ (q_ne v)]
      congr 3
      rw [hzd]; push_cast; ring
  · intro a0 ω ha0 hrk hra hev
    refine hbal a0 ω ha0 hrk hra ?_
    filter_upwards [hev, S.finite_toSet.eventually_cofinite_notMem] with v
      ⟨hsph, A, hA, hc, B, hB, hBc, hsat⟩ hvS
    obtain ⟨A₁, hA₁, hc₁⟩ := exists_param v a
      (AutomorphicCohomology.heckeEigensystemOfHom (θ'.comp (MvPolynomial.rename (Prod.map id Sum.inl))) v)
    refine ⟨hsph, A₁.map ((SymplecticTransfer.qv v : ℂ) ^ ((b : ℂ) / 2) * ·) +
      A.map ((SymplecticTransfer.qv v : ℂ) ^ (-((a : ℂ) / 2)) * ·), by simp [hA, hA₁],
      split φ hφ θ' v hvS A₁ A hA₁ hA hc₁ hc, B.map ((SymplecticTransfer.qv v : ℂ) ^ (-((a : ℂ) / 2)) * ·),
      (Multiset.map_le_map hB).trans (Multiset.le_add_left _ _), by simp [hBc], ?_⟩
    rw [hsat, prod_scale, hBc, ← Complex.cpow_nat_mul, ← mul_assoc, ← Complex.cpow_add _ _ (q_ne v)]
    congr 3
    push_cast; ring
