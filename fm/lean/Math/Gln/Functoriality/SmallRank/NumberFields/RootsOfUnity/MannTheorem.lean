import Mathlib
import Gln.Functoriality.SmallRank.Statements.SatoTate.Defs
section
open Polynomial IntermediateField
noncomputable section
namespace SchurFunctorLifts
namespace MannCyclotomicDegrees

theorem finrank_prim {μ : ℂ} {n : ℕ} (h : IsPrimitiveRoot μ n) (hn : 0 < n) :
    Module.finrank ℚ ℚ⟮μ⟯ = n.totient := by
  rw [IntermediateField.adjoin.finrank ((h.isIntegral hn).tower_top), ← cyclotomic_eq_minpoly_rat h hn,
    natDegree_cyclotomic]

theorem intg {K : IntermediateField ℚ ℂ} {ω : ℂ} {N : ℕ} (hN : 0 < N) (hω : ω ^ N = 1) : IsIntegral K ω :=
  ⟨X ^ N - C 1, monic_X_pow_sub_C 1 hN.ne', by simp [hω]⟩

theorem deg_tower {ζ ω : ℂ} {N p M : ℕ} (hζ : IsPrimitiveRoot ζ N) (hN : N = p * M) (hM : 0 < M)
    (hp : 0 < p) (hω : ω ^ N = 1) (hgen : ζ ∈ ℚ⟮ζ ^ p, ω⟯) (hωm : ω ∈ ℚ⟮ζ⟯) :
    N.totient = M.totient * (minpoly ℚ⟮ζ ^ p⟯ ω).natDegree := by
  have hN0 : 0 < N := by rw [hN]; positivity
  have hβ : IsPrimitiveRoot (ζ ^ p) M := hζ.pow hN0 hN
  rw [← finrank_prim hβ hM, ← IntermediateField.adjoin.finrank (intg hN0 hω),
    Module.finrank_mul_finrank ℚ ℚ⟮ζ ^ p⟯ (ℚ⟮ζ ^ p⟯⟮ω⟯), ← finrank_prim hζ hN0]
  have he : (ℚ⟮ζ ^ p⟯⟮ω⟯).restrictScalars ℚ = ℚ⟮ζ⟯ := by
    refine (adjoin_simple_adjoin_simple (F := ℚ) (α := ζ ^ p) ω).trans ?_
    apply le_antisymm
    · rw [adjoin_le_iff]
      intro x hx
      rcases hx with rfl | hx
      · exact pow_mem (mem_adjoin_simple_self ℚ ζ) _
      · rw [Set.mem_singleton_iff.mp hx]; exact hωm
    · rw [adjoin_simple_le_iff]; exact hgen
  rw [← he]
  rfl

theorem coeff_eq_zero_of_sum_pow_eq_zero_of_le_natDegree {K : IntermediateField ℚ ℂ} {ω : ℂ} {d : ℕ} (hd : d ≤ (minpoly K ω).natDegree) (A : ℕ → K)
    (h : ∑ r ∈ Finset.range d, (A r : ℂ) * ω ^ r = 0) : ∀ r < d, A r = 0 := by
  classical
  rcases Nat.eq_zero_or_pos d with hd0 | hd0
  · intro r hr; omega
  set P : K[X] := ∑ r ∈ Finset.range d, C (A r) * X ^ r with hP
  have hev : aeval ω P = 0 := by
    rw [hP, map_sum]
    simpa using h
  have hP0 : P = 0 := by
    by_contra hne
    have h1 := natDegree_le_natDegree (minpoly.degree_le_of_ne_zero K ω hne hev)
    have h2 : P.natDegree ≤ d - 1 := by
      apply natDegree_sum_le_of_forall_le
      intro i hi
      exact (natDegree_C_mul_X_pow_le _ _).trans (by simp at hi; omega)
    omega
  intro r hr
  have := congrArg (fun Q => Q.coeff r) hP0
  simpa [hP, finsetSum_coeff, coeff_C_mul_X_pow, hr] using this

end MannCyclotomicDegrees
end SchurFunctorLifts
end
end
section
open Polynomial IntermediateField
noncomputable section
namespace SchurFunctorLifts
namespace MannCyclotomicDegrees

theorem om {ζ : ℂ} {p M : ℕ} (hp : p.Prime) (hM : 0 < M) (hζ : IsPrimitiveRoot ζ (p * M)) :
    ∃ ω : ℂ, IsPrimitiveRoot (ω ^ M) p ∧ ω ^ (p * M) = 1 ∧ ζ ∈ ℚ⟮ζ ^ p, ω⟯ ∧ ω ∈ ℚ⟮ζ⟯ ∧
      (¬ p ∣ M → IsPrimitiveRoot ω p) := by
  have hN0 : 0 < p * M := Nat.mul_pos hp.pos hM
  have hz : IsPrimitiveRoot (ζ ^ M) p := hζ.pow hN0 (mul_comm p M)
  by_cases hpM : p ∣ M
  · exact ⟨ζ, hz, hζ.pow_eq_one, subset_adjoin _ _ (by simp), mem_adjoin_simple_self _ _,
      fun h => (h hpM).elim⟩
  · have hcop : M.Coprime p := Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpM)
    refine ⟨ζ ^ M, hz.pow_of_coprime M hcop, ?_, ?_, pow_mem (mem_adjoin_simple_self _ _) _, fun _ => hz⟩
    · rw [← pow_mul, show M * (p * M) = (p * M) * M by ring, pow_mul, hζ.pow_eq_one, one_pow]
    · have hb := Nat.gcd_eq_gcd_ab p M
      rw [Nat.Coprime.gcd_eq_one hcop.symm] at hb
      have hζ0 : ζ ≠ 0 := hζ.ne_zero hN0.ne'
      have e : (ζ ^ p) ^ (Nat.gcdA p M) * (ζ ^ M) ^ (Nat.gcdB p M) = ζ := by
        rw [← zpow_natCast ζ p, ← zpow_natCast ζ M, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hζ0, ← hb,
          Nat.cast_one, zpow_one]
      have hm : (ζ ^ p) ^ (Nat.gcdA p M) * (ζ ^ M) ^ (Nat.gcdB p M) ∈ ℚ⟮ζ ^ p, ζ ^ M⟯ :=
        mul_mem (zpow_mem (subset_adjoin _ _ (by simp)) _) (zpow_mem (subset_adjoin _ _ (by simp)) _)
      rwa [e] at hm

theorem step {ι : Type} (s : Finset ι) (c : ι → ℤ) (ξ : ι → ℂ) (i0 : ι) (hi0 : i0 ∈ s) (h1 : ξ i0 = 1)
    (hsum : ∑ i ∈ s, (c i : ℂ) * ξ i = 0)
    (hmin : ∀ u ⊆ s, u.Nonempty → ∑ i ∈ u, (c i : ℂ) * ξ i = 0 → u = s)
    {p M : ℕ} (hp : p.Prime) (hM : 0 < M) (hN : ∀ i ∈ s, ξ i ^ (p * M) = 1) (hc : p ∣ M ∨ s.card < p) :
    ∀ i ∈ s, ξ i ^ M = 1 := by
  classical
  have hN0 : 0 < p * M := Nat.mul_pos hp.pos hM
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ (p * M) :=
    ⟨_, Complex.isPrimitiveRoot_exp (p * M) hN0.ne'⟩
  obtain ⟨ω, hωM, hωN, hgen, hωm, hωp⟩ := om hp hM hζ
  have hdeg := deg_tower hζ rfl hM hp.pos hωN hgen hωm
  have hβ : IsPrimitiveRoot (ζ ^ p) M := hζ.pow hN0 rfl
  have hω0 : ω ≠ 0 := by
    intro h; have := hωM.pow_eq_one
    rw [h, zero_pow hM.ne', zero_pow hp.ne_zero] at this; exact zero_ne_one this
  have hdec : ∀ t ∈ s, ∃ r < p, ∃ η : ℚ⟮ζ ^ p⟯, (η : ℂ) ^ M = 1 ∧ ξ t = ω ^ r * η := by
    intro t ht
    have : NeZero p := ⟨hp.ne_zero⟩
    have : NeZero M := ⟨hM.ne'⟩
    have hξ0 : ξ t ≠ 0 := by
      intro h; have := hN t ht; rw [h, zero_pow hN0.ne'] at this; exact zero_ne_one this
    obtain ⟨k, hk, hkeq⟩ := hωM.eq_pow_of_pow_eq_one (ξ := ξ t ^ M) (by rw [← pow_mul, mul_comm, hN t ht])
    have hηM : (ξ t * (ω ^ k)⁻¹) ^ M = 1 := by
      rw [mul_pow, inv_pow, ← pow_mul, mul_comm k M, pow_mul, hkeq, mul_inv_cancel₀ (pow_ne_zero _ hξ0)]
    obtain ⟨j, -, hj⟩ := hβ.eq_pow_of_pow_eq_one hηM
    refine ⟨k, hk, ⟨(ζ ^ p) ^ j, pow_mem (mem_adjoin_simple_self ℚ (ζ ^ p)) j⟩, ?_, ?_⟩
    · show ((ζ ^ p) ^ j) ^ M = 1
      rw [hj]; exact hηM
    · show ξ t = ω ^ k * (ζ ^ p) ^ j
      rw [hj, mul_comm, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hω0), mul_one]
  choose! r hr η hηM hξ using hdec
  obtain ⟨A, hAdef⟩ : ∃ A : ℕ → ℚ⟮ζ ^ p⟯, ∀ q, A q = ∑ t ∈ s.filter (fun t => r t = q), (c t : ℚ⟮ζ ^ p⟯) * η t :=
    ⟨_, fun _ => rfl⟩
  have hcl : ∀ q, ∑ t ∈ s.filter (fun t => r t = q), (c t : ℂ) * ξ t = ω ^ q * (A q : ℂ) := by
    intro q
    rw [hAdef q]; push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.mem_filter] at ht
    rw [hξ t ht.1, ht.2]; ring
  have htot : ∑ q ∈ Finset.range p, (A q : ℂ) * ω ^ q = 0 := by
    rw [← hsum, ← Finset.sum_fiberwise_of_maps_to (g := r) (t := Finset.range p)
      (fun t ht => Finset.mem_range.mpr (hr t ht))]
    apply Finset.sum_congr rfl; intro q _; rw [hcl q, mul_comm]
  have hr0 : r i0 = 0 := by
    have : ξ i0 ^ M = (ω ^ r i0 * η i0) ^ M := by rw [← hξ i0 hi0]
    rw [h1, one_pow, mul_pow, hηM i0 hi0, mul_one, ← pow_mul, mul_comm, pow_mul] at this
    exact Nat.eq_zero_of_dvd_of_lt ((hωM.pow_eq_one_iff_dvd _).mp this.symm) (hr i0 hi0)
  have finishL : (∀ q < p, A q = 0) → ∀ i ∈ s, ξ i ^ M = 1 := by
    intro hA
    have hs : s.filter (fun t => r t = 0) = s := by
      apply hmin _ (Finset.filter_subset _ _) ⟨i0, Finset.mem_filter.mpr ⟨hi0, hr0⟩⟩
      rw [hcl 0, hA 0 hp.pos]; simp
    intro i hi
    rw [← hs] at hi
    have hri := (Finset.mem_filter.mp hi).2
    have hi' := (Finset.mem_filter.mp hi).1
    rw [hξ i hi', hri, pow_zero, one_mul]; exact hηM i hi'
  rcases Classical.em (p ∣ M) with hpM | hpM
  · have hd : (minpoly ℚ⟮ζ ^ p⟯ ω).natDegree = p := by
      rw [Nat.totient_mul_of_prime_of_dvd hp hpM, mul_comm] at hdeg
      exact (Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr hM) hdeg).symm
    exact finishL (coeff_eq_zero_of_sum_pow_eq_zero_of_le_natDegree hd.ge A htot)
  · have hd : (minpoly ℚ⟮ζ ^ p⟯ ω).natDegree = p - 1 := by
      rw [Nat.totient_mul_of_prime_of_not_dvd hp hpM, mul_comm] at hdeg
      exact (Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr hM) hdeg).symm
    have hg : ∑ q ∈ Finset.range p, ω ^ q = 0 := (hωp hpM).geom_sum_eq_zero hp.one_lt
    have e : ∑ q ∈ Finset.range p, ((A q - A (p - 1) : ℚ⟮ζ ^ p⟯) : ℂ) * ω ^ q = 0 := by
      push_cast
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, htot, hg, mul_zero, sub_zero]
    have e2 := Finset.sum_range_succ (fun q => ((A q - A (p - 1) : ℚ⟮ζ ^ p⟯) : ℂ) * ω ^ q) (p - 1)
    rw [Nat.sub_add_cancel hp.one_le, e, sub_self] at e2
    simp only [ZeroMemClass.coe_zero, zero_mul, add_zero] at e2
    have hAq := coeff_eq_zero_of_sum_pow_eq_zero_of_le_natDegree hd.ge (fun q => A q - A (p - 1)) e2.symm
    have hAeq : ∀ q < p, A q = A (p - 1) := by
      intro q hq
      rcases Nat.lt_or_ge q (p - 1) with h | h
      · exact sub_eq_zero.mp (hAq q h)
      · rw [show q = p - 1 by omega]
    by_cases hB : A (p - 1) = 0
    · exact finishL (fun q hq => (hAeq q hq).trans hB)
    · exfalso
      have hcard : p ≤ s.card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := r) (t := Finset.range p)
          (fun t ht => Finset.mem_range.mpr (hr t ht))]
        calc p = ∑ q ∈ Finset.range p, 1 := by simp
          _ ≤ _ := Finset.sum_le_sum (fun q hq => ?_)
        have hq' := Finset.mem_range.mp hq
        apply Finset.card_pos.mpr
        by_contra hne
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        apply hB; rw [← hAeq q hq', hAdef q, hne, Finset.sum_empty]
      rcases hc with h | h
      · exact hpM h
      · omega

end MannCyclotomicDegrees
end SchurFunctorLifts
end
end
section
open Filter MeasureTheory Equiv Topology
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
def MannMinimalVanishingSum : Prop := ∀ (ι : Type) (s : Finset ι) (c : ι → ℤ) (ζ : ι → ℂ), (∀ i ∈ s, IsOfFinOrder (ζ i)) →
  ∑ i ∈ s, c i * ζ i = 0 → (∀ u ⊆ s, u.Nonempty → ∑ i ∈ u, c i * ζ i = 0 → u = s) →
  ∀ i ∈ s, ∀ j ∈ s, ζ i ^ primorial s.card = ζ j ^ primorial s.card
def MannPartnerTerm : Prop := ∀ (ι : Type) (s : Finset ι) (c : ι → ℤ) (ζ : ι → ℂ), (∀ i ∈ s, IsOfFinOrder (ζ i)) →
  ∑ i ∈ s, c i * ζ i = 0 → ∀ i ∈ s, c i ≠ 0 → ∃ j ∈ s, j ≠ i ∧ ζ i ^ primorial s.card = ζ j ^ primorial s.card
def MannTwoSumsRootsOfUnity : Prop := ∀ (n : ℕ) (z x : Fin n → ℂˣ), (∀ i, IsOfFinOrder (z i)) → (∀ i, IsOfFinOrder (x i)) →
  ∑ i, (z i : ℂ) = ∑ i, (x i : ℂ) →
  ((∃ s : Perm (Fin n), z = x ∘ s) ∨ ((∃ i j, i ≠ j ∧ (x i / x j) ^ M0 n = 1) ∧ ∃ i j, i ≠ j ∧ (z i / z j) ^ M0 n = 1)) ∧
  ((∀ i j, (x i / x j) ^ M0 n = 1 → x i = x j) → ∃ s : Perm (Fin n), z = x ∘ s)
def KroneckerTorsionPoints : Prop := ∀ (n : ℕ) (P : Polynomial (IntLaurentPolynomialRing n)) (A : Set (T n)), P.Monic → (∀ t ∈ A, ∀ j : ℕ, j • t ∈ A) →
  (∀ t ∈ A, ∀ η : ℂ, P.eval₂ (ev t) η = 0 → ‖η‖ ≤ 1) →
  ∀ t ∈ A, IsOfFinAddOrder t → ∀ η : ℂ, η ≠ 0 → P.eval₂ (ev t) η = 0 → IsOfFinOrder η
def Ch {n : ℕ} (α : Fin n → ℂˣ) : Set (T n) := {t | ∀ w, evC α (laurentMonomial₃ w) = 1 → ev t (laurentMonomial₃ w) = 1}
def TorsionCharactersDense : Prop := ∀ (n : ℕ) (α : Fin n → ℂˣ), (∀ i, ‖(α i : ℂ)‖ = 1) → ∀ S : Finset (W n),
  (∀ w ∈ S, ¬ IsOfFinOrder (evC α (laurentMonomial₃ w))) →
  Ch α ⊆ closure {t | t ∈ Ch α ∧ IsOfFinAddOrder t ∧ ∀ w ∈ S, ev t (laurentMonomial₃ w) ≠ 1}
def PS : Prop := ∀ s u : Multiset ℂ, s.card = u.card →
  (∀ j : ℕ, 1 ≤ j → j ≤ s.card → (s.map (· ^ j)).sum = (u.map (· ^ j)).sum) → s = u
def es (n r : ℕ) : IntLaurentPolynomialRing n := ∑ I ∈ Finset.univ.powersetCard r, laurentMonomial₃ (∑ i ∈ I, er i)
def Symm {n : ℕ} (f : IntLaurentPolynomialRing n) : Prop := ∀ s, act s f = f
def SymmetricLaurentGeneratedByEsymm : Prop := ∀ (n : ℕ) (f : IntLaurentPolynomialRing n), Symm f →
  f ∈ Subring.closure ({g | ∃ r, r ≤ n ∧ g = es n r} ∪ {bar (es n n)})
abbrev OneBlockDominantWeight (n : ℕ) := {l : W n // Dom (fun _ : Fin n => (0 : ℕ)) l}
abbrev aa {n : ℕ} (μ : W n) : IntLaurentPolynomialRing n := alt (fun _ => 0) μ
abbrev dd (n : ℕ) : W n := del fun _ => 0
def ForAllDominantIndexedData (P : ∀ (n : ℕ) (R B : Type) [CommRing R] (_ : Dat R B) (_ : R →+* IntLaurentPolynomialRing n) (_ : B ≃ OneBlockDominantWeight n), Prop) : Prop :=
  ForAllBasedRingData fun n R B _ D => ∀ (k : R →+* IntLaurentPolynomialRing n) (lam : B ≃ OneBlockDominantWeight n), IsSch D k _ lam → P n R B D k lam
def AlternantBasicProperties : Prop := ∀ n : ℕ, aa (dd n) ≠ 0 ∧ (∀ i, dd n i = (n : ℤ) - 1 - i.val) ∧
  (∀ (s : Perm (Fin n)) (μ : W n), act s (aa μ) = (s.sign : ℤ) • aa μ ∧ aa (pw s μ) = (s.sign : ℤ) • aa μ) ∧
  (∀ (f : IntLaurentPolynomialRing n) (μ : W n), Symm f → f * aa μ = f.coeff.sum fun w c => c • aa (μ + w)) ∧
  (∀ μ : W n, aa μ = 0 ∨ ∃ l : OneBlockDominantWeight n, (∃ s, l.1 + dd n = pw s μ) ∧ (aa μ = aa (l.1 + dd n) ∨ aa μ = -aa (l.1 + dd n))) ∧
  (∀ l l' : OneBlockDominantWeight n, (aa (l.1 + dd n)).coeff (l'.1 + dd n) = if l = l' then 1 else 0) ∧
  (∀ l l' : OneBlockDominantWeight n, (aa (l.1 + dd n) * bar (aa (l'.1 + dd n))).coeff 0 = if l = l' then (n.factorial : ℤ) else 0) ∧
  (∀ (x : Fin n → ℂˣ) (μ : W n), evC x (aa μ) = (Matrix.of fun i j => (x i : ℂ) ^ μ j).det) ∧
  (∀ x : Fin n → ℂˣ, evC x (aa (dd n)) = ∏ i, ∏ j ∈ Finset.Ioi i, ((x i : ℂ) - x j)) ∧
  ∀ r, r ≤ n → es n r * aa (dd n) = aa ((fun i => if i.val < r then 1 else 0) + dd n)
def SchurBasisProperties : Prop := ForAllDominantIndexedData fun n R _ _ D k lam =>
  (∀ y, Symm (k y)) ∧ (∀ f, Symm f → ∃ y, k y = f) ∧ (lam D.o).1 = 0 ∧
  (∀ r, r ≤ n → ∃ ρ, k (D.b ρ) = es n r ∧ (lam ρ).1 = fun i => if i.val < r then 1 else 0) ∧
  (∃ ρ, k (D.b ρ) = bar (es n n)) ∧
  Subring.closure ({y | ∃ r, r ≤ n ∧ k y = es n r} ∪ {y | k y = bar (es n n)}) = ⊤ ∧
  (∀ (χ χ' : R →+* ℂ), (∀ y r, r ≤ n → k y = es n r → χ y = χ' y) → χ = χ') ∧
  (∀ ρ w, (k (D.b ρ)).coeff w ≠ 0 → ∑ i, w i = ∑ i, (lam ρ).1 i) ∧
  (∀ ρ, (lam ρ).1 ≠ 0 → ∑ i, (lam ρ).1 i = 0 → 2 ≤ mass (k (D.b ρ))) ∧
  ∀ ρ, ∫ t, ev t (k (D.b ρ)) * (‖ev t (aa (dd n))‖ ^ 2 : ℝ) ∂dz n = if (lam ρ).1 = 0 then (n.factorial : ℂ) else 0
def BoundedCharacterIsUnitaryPoint : Prop := ForAllDominantIndexedData fun n R _ _ D k _ => ∀ χ : R →+* ℂ, (∀ ρ, ‖χ (D.b ρ)‖ ≤ mass (k (D.b ρ))) →
  ∃ z : Fin n → ℂˣ, (∀ i, ‖(z i : ℂ)‖ = 1) ∧ ∀ y, χ y = evC z (k y)
def PowerSumsBoundRoots : Prop := ∀ (n : ℕ) (z : Fin n → ℂ) (C r : ℝ), 0 < r → (∀ j : ℕ, ‖∑ i, z i ^ j‖ ≤ C * r ^ j) → ∀ i, ‖z i‖ ≤ r
def MannKroneckerReduction : Prop := KroneckerTorsionPoints → MannPartnerTerm → UnitDiscRootsMonomialPower
def SchurPropertiesReduction : Prop := AlternantBasicProperties → SymmetricLaurentGeneratedByEsymm → SchurBasisProperties
def TorusPointReduction : Prop := SchurBasisProperties → AlternantBasicProperties → PowerSumsBoundRoots → BoundedCharacterIsUnitaryPoint
def DiscriminantPointReduction : Prop := MannTwoSumsRootsOfUnity → KroneckerTorsionPoints → TorsionCharactersDense → PS → SchurBasisProperties → BoundedCharacterIsUnitaryPoint → N9
end SchurFunctorLifts
end
end
section
open Polynomial UnitAddTorus
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace KroneckerTorsionTorus
variable {n : ℕ}

theorem torusEval_monomial (t : T n) (w : W n) : ev t (laurentMonomial₃ w) = UnitAddTorus.mFourier w t := by
  simp [ev, laurentMonomial₃, AddMonoidAlgebra.lift_single]

theorem ev_nsmul (t : T n) (w : W n) (j : ℕ) : ev (j • t) (laurentMonomial₃ w) = ev t (laurentMonomial₃ w) ^ j := by
  rw [torusEval_monomial, torusEval_monomial]
  simp only [mFourier, ContinuousMap.coe_mk, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, fourier_apply, smul_comm (w i) j (t i), AddCircle.toCircle_nsmul,
    Circle.coe_pow]

theorem ev_pow_order (t : T n) (w : W n) : ev t (laurentMonomial₃ w) ^ addOrderOf t = 1 := by
  rw [← ev_nsmul, addOrderOf_nsmul_eq_zero, torusEval_monomial]
  simp [mFourier, fourier_apply]

theorem int_of_pow {R : Type} [CommRing R] {x : R} {l : ℕ} (hl : 0 < l) (h : x ^ l = 1) :
    IsIntegral ℤ x :=
  ⟨X ^ l - C 1, monic_X_pow_sub_C _ hl.ne', by simp [h]⟩

theorem intg {L : Type} [Field L] (ψ : IntLaurentPolynomialRing n →+* L) (hψ : ∀ w, IsIntegral ℤ (ψ (laurentMonomial₃ w)))
    {P : Polynomial (IntLaurentPolynomialRing n)} (hP : P.Monic) {x : L} (hx : P.eval₂ ψ x = 0) : IsIntegral ℤ x := by
  let S := integralClosure ℤ L
  have hm : ∀ f, ψ f ∈ S := fun f => by
    induction f using IntLaurentPolynomialRing.ind with
    | h0 => simp
    | hadd f g hf hg => rw [map_add]; exact add_mem hf hg
    | hm w c => rw [map_zsmul]; exact zsmul_mem (hψ w) c
  let ψ' : IntLaurentPolynomialRing n →+* S := ψ.codRestrict S hm
  have hc : (algebraMap S L).comp ψ' = ψ := RingHom.ext fun f => rfl
  have h1 : IsIntegral S x := ⟨P.map ψ', hP.map _, by rw [eval₂_map, hc, hx]⟩
  exact isIntegral_trans x h1

end KroneckerTorsionTorus

theorem kr : KroneckerTorsionPoints := by
  intro n P A hP hA hbd t ht hto η hη0 hη
  set l := addOrderOf t with hl
  have hl0 : 0 < l := hto.addOrderOf_pos
  haveI : NeZero l := ⟨hl0.ne'⟩
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / l) with hωd
  have hω : IsPrimitiveRoot ω l := Complex.isPrimitiveRoot_exp l hl0.ne'
  have hroot : ∀ w, ∃ i, ω ^ i = ev t (laurentMonomial₃ w) := fun w => by
    obtain ⟨i, -, hi⟩ := hω.eq_pow_of_pow_eq_one (KroneckerTorsionTorus.ev_pow_order t w)
    exact ⟨i, hi⟩
  have hηi : IsIntegral ℤ η :=
    KroneckerTorsionTorus.intg (ev t) (fun w => KroneckerTorsionTorus.int_of_pow hl0 (KroneckerTorsionTorus.ev_pow_order t w)) hP hη
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {η, ω}
  haveI : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin (by
    intro x hx
    rcases hx with rfl | hx
    · exact hηi.tower_top
    · rw [Set.mem_singleton_iff] at hx; subst hx; exact (hω.isIntegral hl0).tower_top)
  haveI : NumberField K := ⟨⟩
  have hωK : ω ∈ K := IntermediateField.subset_adjoin _ _ (by simp)
  have hηK : η ∈ K := IntermediateField.subset_adjoin _ _ (by simp)
  have hmK : ∀ f, ev t f ∈ K := fun f => by
    induction f using IntLaurentPolynomialRing.ind with
    | h0 => simp
    | hadd f g hf hg => rw [map_add]; exact add_mem hf hg
    | hm w c =>
      obtain ⟨i, hi⟩ := hroot w
      rw [map_zsmul, ← hi]; exact zsmul_mem (pow_mem hωK i) c
  let ψ : IntLaurentPolynomialRing n →+* K := (ev t).codRestrict K hmK
  let η' : K := ⟨η, hηK⟩
  have hη' : P.eval₂ ψ η' = 0 := by
    have h1 := hom_eval₂ P ψ (algebraMap K ℂ) η'
    exact Subtype.ext (h1.trans hη)
  have hpsi : ∀ w, ψ (laurentMonomial₃ w) ^ l = 1 := fun w =>
    Subtype.ext (by rw [SubmonoidClass.coe_pow]; exact KroneckerTorsionTorus.ev_pow_order t w)
  obtain ⟨m, hm, hpow⟩ := NumberField.Embeddings.pow_eq_one_of_norm_le_one K ℂ (x := η')
    (fun h => hη0 (congrArg Subtype.val h))
    (KroneckerTorsionTorus.intg ψ (fun w => KroneckerTorsionTorus.int_of_pow hl0 (hpsi w)) hP hη') (by
      intro φ
      have hωl : (⟨ω, hωK⟩ : K) ^ l = 1 := Subtype.ext (by rw [SubmonoidClass.coe_pow]; exact hω.pow_eq_one)
      obtain ⟨j, -, hj⟩ := hω.eq_pow_of_pow_eq_one (show (φ ⟨ω, hωK⟩) ^ l = 1 by rw [← map_pow, hωl, map_one])
      have hc : φ.comp ψ = ev (j • t) := laurent_ringHom_ext_monomial fun w => by
        obtain ⟨i, hi⟩ := hroot w
        have : ψ (laurentMonomial₃ w) = (⟨ω, hωK⟩ : K) ^ i := Subtype.ext (by rw [SubmonoidClass.coe_pow]; exact hi.symm)
        rw [RingHom.comp_apply, this, map_pow, ← hj, KroneckerTorsionTorus.ev_nsmul, ← hi, ← pow_mul, ← pow_mul, mul_comm]
      apply hbd (j • t) (hA t ht j)
      rw [← hc, ← hom_eval₂, hη', map_zero])
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, congrArg Subtype.val hpow⟩

end SchurFunctorLifts
end
end
section
noncomputable section
namespace SchurFunctorLifts
namespace MannCyclotomicDegrees

theorem prim_dvd {m k : ℕ} (h : m ≤ k) : primorial m ∣ primorial k := by
  unfold primorial
  apply Finset.prod_dvd_prod_of_subset
  intro q hq
  simp only [Finset.mem_filter, Finset.mem_range] at hq ⊢
  exact ⟨by omega, hq.2⟩

theorem sq_dvd_prim {N k : ℕ} (h : ∀ p, p.Prime → p ∣ N → ¬ p ∣ N / p ∧ p ≤ k) : N ∣ primorial k := by
  have hsq : Squarefree N := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    exact (h q hq (dvd_trans (dvd_mul_right q q) hqq)).1 (Nat.dvd_div_of_mul_dvd hqq)
  rw [← Nat.prod_primeFactors_of_squarefree hsq]
  unfold primorial
  apply Finset.prod_dvd_prod_of_subset
  intro q hq
  rw [Nat.mem_primeFactors] at hq
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨by have := (h q hq.1 hq.2.1).2; omega, hq.1⟩

theorem pow_primorial_eq_one_of_minimal_vanishing_sum {ι : Type} (s : Finset ι) (c : ι → ℤ) (ξ : ι → ℂ) (i0 : ι) (hi0 : i0 ∈ s) (h1 : ξ i0 = 1)
    (hsum : ∑ i ∈ s, (c i : ℂ) * ξ i = 0)
    (hmin : ∀ u ⊆ s, u.Nonempty → ∑ i ∈ u, (c i : ℂ) * ξ i = 0 → u = s) :
    ∀ N, 0 < N → (∀ i ∈ s, ξ i ^ N = 1) → ∀ i ∈ s, ξ i ^ primorial s.card = 1 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro hN hx
  by_cases hd : N ∣ primorial s.card
  · intro i hi; obtain ⟨k, hk⟩ := hd; rw [hk, pow_mul, hx i hi, one_pow]
  · have : ∃ p, p.Prime ∧ p ∣ N ∧ (p ∣ N / p ∨ s.card < p) := by
      by_contra hne
      push Not at hne
      exact hd (sq_dvd_prim hne)
    obtain ⟨p, hp, hpN, hc⟩ := this
    have hNe : N = p * (N / p) := (Nat.mul_div_cancel' hpN).symm
    have hM : 0 < N / p := Nat.div_pos (Nat.le_of_dvd hN hpN) hp.pos
    apply ih (N / p) (Nat.div_lt_self hN hp.one_lt) hM
    exact step s c ξ i0 hi0 h1 hsum hmin hp hM (fun i hi => by rw [← hNe]; exact hx i hi) hc

theorem ne0 {w : ℂ} (h : IsOfFinOrder w) : w ≠ 0 := by
  intro hw
  obtain ⟨k, hk, hk1⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  rw [hw, zero_pow hk.ne'] at hk1; exact zero_ne_one hk1

end MannCyclotomicDegrees

theorem MannCyclotomicDegrees.mann_minimal_vanishing_sum : MannMinimalVanishingSum := by
  intro ι s c ζ hfin hsum hmin i hi j hj
  have hzi := MannCyclotomicDegrees.ne0 (hfin i hi)
  have hsum' : ∀ u : Finset ι, ∑ t ∈ u, (c t : ℂ) * (ζ t * (ζ i)⁻¹) = (∑ t ∈ u, (c t : ℂ) * ζ t) * (ζ i)⁻¹ := by
    intro u; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro t _; ring
  have hN : 0 < ∏ t ∈ s, orderOf (ζ t) := Finset.prod_pos (fun t ht => (hfin t ht).orderOf_pos)
  have hpow : ∀ t ∈ s, ζ t ^ (∏ t ∈ s, orderOf (ζ t)) = 1 := fun t ht =>
    orderOf_dvd_iff_pow_eq_one.mp (Finset.dvd_prod_of_mem _ ht)
  have key := MannCyclotomicDegrees.pow_primorial_eq_one_of_minimal_vanishing_sum s c (fun t => ζ t * (ζ i)⁻¹) i hi (by simp [hzi]) (by rw [hsum', hsum, zero_mul])
    (fun u hu hne h0 => hmin u hu hne (by
      rw [hsum'] at h0; exact (mul_eq_zero.mp h0).resolve_right (inv_ne_zero hzi)))
    _ hN (fun t ht => by rw [mul_pow, hpow t ht, inv_pow, hpow i hi, inv_one, one_mul]) j hj
  rw [mul_pow, inv_pow, mul_inv_eq_one₀ (pow_ne_zero _ hzi)] at key
  exact key.symm

theorem MannCyclotomicDegrees.mann_partner_term : MannPartnerTerm := by
  intro ι s c ζ hfin hsum i hi hci
  classical
  have hz := MannCyclotomicDegrees.ne0 (hfin i hi)
  obtain ⟨u, hu, hmin⟩ := (s.powerset.filter (fun u => i ∈ u ∧ ∑ t ∈ u, (c t : ℂ) * ζ t = 0)).exists_min_image
    Finset.card ⟨s, by simp [hi, hsum]⟩
  simp only [Finset.mem_filter, Finset.mem_powerset, and_imp] at hu hmin
  obtain ⟨hus, hiu, hu0⟩ := hu
  have hminu : ∀ v ⊆ u, v.Nonempty → ∑ t ∈ v, (c t : ℂ) * ζ t = 0 → v = u := by
    intro v hv hne hv0
    by_cases hiv : i ∈ v
    · exact Finset.eq_of_subset_of_card_le hv (hmin v (hv.trans hus) hiv hv0)
    · exfalso
      have h2 : ∑ t ∈ u \ v, (c t : ℂ) * ζ t = 0 := by
        have := Finset.sum_sdiff hv (f := fun t => (c t : ℂ) * ζ t)
        rw [hv0, add_zero, hu0] at this; exact this
      have h3 := hmin (u \ v) (Finset.sdiff_subset.trans hus) (Finset.mem_sdiff.mpr ⟨hiu, hiv⟩) h2
      have h4 := Finset.card_sdiff_add_card_eq_card hv
      have h5 := hne.card_pos
      omega
  have hM := MannCyclotomicDegrees.mann_minimal_vanishing_sum ι u c ζ (fun t ht => hfin t (hus ht)) hu0 hminu
  have h1 : 1 < u.card := by
    by_contra hle
    have : u = {i} := by
      rw [Finset.eq_singleton_iff_unique_mem]
      exact ⟨hiu, fun t ht => Finset.card_le_one.mp (by omega) t ht i hiu⟩
    rw [this, Finset.sum_singleton] at hu0
    rcases mul_eq_zero.mp hu0 with h | h
    · exact hci (by exact_mod_cast h)
    · exact hz h
  obtain ⟨j, hj, hji⟩ := Finset.exists_mem_ne h1 i
  refine ⟨j, hus hj, hji, ?_⟩
  obtain ⟨k, hk⟩ := MannCyclotomicDegrees.prim_dvd (Finset.card_le_card hus)
  rw [hk, pow_mul, pow_mul, hM i hiu j hj]

end SchurFunctorLifts
end
end
section
noncomputable section
namespace SchurFunctorLifts
namespace MannCyclotomicDegrees

def vv {n : ℕ} (z x : Fin n → ℂˣ) : Fin n ⊕ Fin n → ℂ := Sum.elim (fun i => (z i : ℂ)) (fun i => (x i : ℂ))
def cc {n : ℕ} : Fin n ⊕ Fin n → ℤ := Sum.elim (fun _ => 1) (fun _ => -1)
def LL {n : ℕ} : Fin n ⊕ Fin n → ℕ := Sum.elim (fun _ => 1) (fun _ => 0)
def RR {n : ℕ} : Fin n ⊕ Fin n → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)

theorem re_lt {w : ℂ} (h1 : ‖w‖ = 1) (hw : w ≠ 1) : w.re < 1 := by
  rcases lt_or_eq_of_le ((Complex.re_le_norm w).trans h1.le) with h | h
  · exact h
  · exfalso; apply hw
    have h2 := Complex.normSq_eq_norm_sq w
    rw [h1, Complex.normSq_apply, h] at h2
    have him : w.im = 0 := by nlinarith
    exact Complex.ext h (by simp [him])

theorem nrm {w : ℂˣ} (h : IsOfFinOrder w) : ‖(w : ℂ)‖ = 1 := by
  obtain ⟨k, hk, hk1⟩ := isOfFinOrder_iff_pow_eq_one.mp ((Units.coeHom ℂ).isOfFinOrder h)
  exact Complex.norm_eq_one_of_pow_eq_one hk1 hk.ne'

theorem block {n : ℕ} (z x : Fin n → ℂˣ) (hz : ∀ i, IsOfFinOrder (z i)) (hx : ∀ i, IsOfFinOrder (x i))
    (hxc : ∀ i j, (x i / x j) ^ M0 n = 1 → x i = x j) (u : Finset (Fin n ⊕ Fin n)) (hne : u.Nonempty)
    (hu0 : ∑ i ∈ u, (cc i : ℂ) * vv z x i = 0)
    (hmin : ∀ v ⊆ u, v.Nonempty → ∑ i ∈ v, (cc i : ℂ) * vv z x i = 0 → v = u)
    (hnm : ∀ a b, Sum.inl a ∈ u → Sum.inr b ∈ u → (z a : ℂ) ≠ x b) :
    ∑ i ∈ u, RR i < ∑ i ∈ u, LL i := by
  have hfin : ∀ i, IsOfFinOrder (vv z x i) := by
    intro i
    cases i with
    | inl a => exact (Units.coeHom ℂ).isOfFinOrder (hz a)
    | inr a => exact (Units.coeHom ℂ).isOfFinOrder (hx a)
  have hM := mann_minimal_vanishing_sum _ u cc (vv z x) (fun i _ => hfin i) hu0 hmin
  have hP : primorial u.card ∣ M0 n := by
    have h : u.card ≤ 2 * n := by
      have := Finset.card_le_univ u
      simpa [Fintype.card_sum, two_mul] using this
    exact dvd_mul_of_dvd_right (prim_dvd h) 2
  have hxeq : ∀ a b, Sum.inr a ∈ u → Sum.inr b ∈ u → x a = x b := by
    intro a b ha hb
    apply hxc
    obtain ⟨k, hk⟩ := hP
    have h := hM _ ha _ hb
    simp only [vv, Sum.elim_inr] at h
    apply Units.ext
    rw [hk]; push_cast
    rw [pow_mul, div_pow, h, div_self (pow_ne_zero _ (x b).ne_zero), one_pow]
  by_cases hr : ∃ b, Sum.inr b ∈ u
  · obtain ⟨b, hb⟩ := hr
    have hv0 : (x b : ℂ) ≠ 0 := (x b).ne_zero
    have hterm : ∀ i ∈ u, (cc i : ℂ) * vv z x i = (LL i : ℂ) * vv z x i - (RR i : ℂ) * (x b : ℂ) := by
      intro i hi
      cases i with
      | inl a => simp [cc, vv, LL, RR]
      | inr a => simp [cc, vv, LL, RR, hxeq a b hi hb]
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, sub_eq_zero] at hu0
    have hs : ∑ i ∈ u, (LL i : ℂ) * (vv z x i / x b) = ∑ i ∈ u, (RR i : ℂ) := by
      have e : ∑ i ∈ u, (LL i : ℂ) * (vv z x i / x b) = (∑ i ∈ u, (LL i : ℂ) * vv z x i) / x b := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl (fun i _ => by ring)
      rw [e, hu0, ← Finset.sum_mul, mul_div_cancel_right₀ _ hv0]
    have hre : ∑ i ∈ u, (LL i : ℝ) * (vv z x i / x b).re = ∑ i ∈ u, (RR i : ℝ) := by
      have := congrArg Complex.re hs
      simpa [Complex.re_sum] using this
    have hle : ∀ i ∈ u, (LL i : ℝ) * (vv z x i / x b).re ≤ (LL i : ℝ) := by
      intro i hi
      cases i with
      | inl a =>
        have h1 : ‖(z a : ℂ) / x b‖ = 1 := by rw [norm_div, nrm (hz a), nrm (hx b), div_one]
        have := re_lt h1 (fun h => hnm a b hi hb ((div_eq_one_iff_eq hv0).mp h))
        simp only [vv, LL, Sum.elim_inl, Nat.cast_one, one_mul]
        exact this.le
      | inr a => simp [LL]
    have hleft : ∃ a, Sum.inl a ∈ u := by
      by_contra hno
      have h0 : ∑ i ∈ u, (LL i : ℝ) * (vv z x i / x b).re = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        cases i with
        | inl a => exact (hno ⟨a, hi⟩).elim
        | inr a => simp [LL]
      have h1 : (RR (Sum.inr b : Fin n ⊕ Fin n) : ℝ) ≤ ∑ i ∈ u, (RR i : ℝ) :=
        Finset.single_le_sum (f := fun i => (RR i : ℝ)) (fun i _ => Nat.cast_nonneg _) hb
      rw [← hre, h0] at h1
      simp [RR] at h1
      linarith
    obtain ⟨a, ha⟩ := hleft
    have hlt : ∑ i ∈ u, (LL i : ℝ) * (vv z x i / x b).re < ∑ i ∈ u, (LL i : ℝ) := by
      apply Finset.sum_lt_sum hle
      refine ⟨_, ha, ?_⟩
      have h1 : ‖(z a : ℂ) / x b‖ = 1 := by rw [norm_div, nrm (hz a), nrm (hx b), div_one]
      have := re_lt h1 (fun h => hnm a b ha hb ((div_eq_one_iff_eq hv0).mp h))
      simp only [vv, LL, Sum.elim_inl, Nat.cast_one, one_mul]
      exact this
    rw [hre] at hlt
    exact_mod_cast hlt
  · have h0 : ∑ i ∈ u, RR i = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      cases i with
      | inl a => rfl
      | inr a => exact (hr ⟨a, hi⟩).elim
    rw [h0]
    obtain ⟨i, hi⟩ := hne
    have h1 : LL i ≤ ∑ i ∈ u, LL i := Finset.single_le_sum (f := LL) (fun i _ => Nat.zero_le _) hi
    cases i with
    | inl a => simp only [LL, Sum.elim_inl] at h1; exact h1
    | inr a => exact (hr ⟨a, hi⟩).elim

theorem qq {n : ℕ} (z x : Fin n → ℂˣ) (hz : ∀ i, IsOfFinOrder (z i)) (hx : ∀ i, IsOfFinOrder (x i))
    (hxc : ∀ i j, (x i / x j) ^ M0 n = 1 → x i = x j) : ∀ (k : ℕ) (S : Finset (Fin n ⊕ Fin n)), S.card = k →
    S.Nonempty → ∑ i ∈ S, (cc i : ℂ) * vv z x i = 0 →
    (∀ a b, Sum.inl a ∈ S → Sum.inr b ∈ S → (z a : ℂ) ≠ x b) → ∑ i ∈ S, RR i < ∑ i ∈ S, LL i := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro S hk hne h0 hnm
  obtain ⟨u, hu, hmin⟩ := (S.powerset.filter (fun u => u.Nonempty ∧ ∑ i ∈ u, (cc i : ℂ) * vv z x i = 0)).exists_min_image
    Finset.card ⟨S, by simp [hne, h0]⟩
  simp only [Finset.mem_filter, Finset.mem_powerset, and_imp] at hu hmin
  obtain ⟨huS, hune, hu0⟩ := hu
  have hb := block z x hz hx hxc u hune hu0
    (fun v hv hvne hv0 => Finset.eq_of_subset_of_card_le hv (hmin v (hv.trans huS) hvne hv0))
    (fun a b ha hb => hnm a b (huS ha) (huS hb))
  have hrest : ∑ i ∈ S \ u, (cc i : ℂ) * vv z x i = 0 := by
    have := Finset.sum_sdiff huS (f := fun i => (cc i : ℂ) * vv z x i)
    rw [hu0, add_zero, h0] at this; exact this
  have hle : ∑ i ∈ S \ u, RR i ≤ ∑ i ∈ S \ u, LL i := by
    by_cases hre : (S \ u).Nonempty
    · have hc := Finset.card_sdiff_add_card_eq_card huS
      have hp := hune.card_pos
      exact (ih (S \ u).card (by omega) (S \ u) rfl hre hrest
        (fun a b ha hb => hnm a b (Finset.sdiff_subset ha) (Finset.sdiff_subset hb))).le
    · rw [Finset.not_nonempty_iff_eq_empty] at hre
      rw [hre]; simp
  rw [← Finset.sum_sdiff huS (f := RR), ← Finset.sum_sdiff huS (f := LL)]
  omega

theorem match_ex {n : ℕ} (z x : Fin n → ℂˣ) (hz : ∀ i, IsOfFinOrder (z i)) (hx : ∀ i, IsOfFinOrder (x i))
    (hxc : ∀ i j, (x i / x j) ^ M0 n = 1 → x i = x j) (hsum : ∑ i, (z i : ℂ) = ∑ i, (x i : ℂ)) (hn : 0 < n) :
    ∃ a b, z a = x b := by
  by_contra hno
  have : Nonempty (Fin n ⊕ Fin n) := ⟨Sum.inl ⟨0, hn⟩⟩
  have h := qq z x hz hx hxc _ Finset.univ rfl Finset.univ_nonempty
    (by simp [Fintype.sum_sum_type, cc, vv, hsum])
    (fun a b _ _ h => hno ⟨a, b, Units.ext h⟩)
  simp [Fintype.sum_sum_type, LL, RR] at h

end MannCyclotomicDegrees
end SchurFunctorLifts
end
end
section
noncomputable section
namespace SchurFunctorLifts
namespace MannCyclotomicDegrees

theorem m0_dvd (n : ℕ) : M0 n ∣ M0 (n + 1) := Nat.mul_dvd_mul_left 2 (prim_dvd (by omega))

theorem p2 : ∀ (n : ℕ) (z x : Fin n → ℂˣ), (∀ i, IsOfFinOrder (z i)) → (∀ i, IsOfFinOrder (x i)) →
    ∑ i, (z i : ℂ) = ∑ i, (x i : ℂ) → (∀ i j, (x i / x j) ^ M0 n = 1 → x i = x j) →
    ∃ s : Equiv.Perm (Fin n), z = x ∘ s := by
  intro n
  induction n with
  | zero => intro z x _ _ _ _; exact ⟨1, funext fun i => i.elim0⟩
  | succ m ih =>
    intro z x hz hx hsum hxc
    obtain ⟨a, b, hab⟩ := match_ex z x hz hx hxc hsum (Nat.succ_pos m)
    have e1 : ∑ i, ((z (Equiv.swap 0 a i) : ℂˣ) : ℂ) = ∑ i, ((x (Equiv.swap 0 b i) : ℂˣ) : ℂ) := by
      rw [Equiv.sum_comp (Equiv.swap 0 a) (fun i => (z i : ℂ)),
        Equiv.sum_comp (Equiv.swap 0 b) (fun i => (x i : ℂ))]
      exact hsum
    have h0 : z (Equiv.swap 0 a 0) = x (Equiv.swap 0 b 0) := by simp [hab]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, h0, add_right_inj] at e1
    obtain ⟨σ, hσ⟩ := ih (fun i => z (Equiv.swap 0 a i.succ)) (fun i => x (Equiv.swap 0 b i.succ))
      (fun i => hz _) (fun i => hx _) e1 (fun i j h => hxc _ _ (by
        obtain ⟨k, hk⟩ := m0_dvd m
        rw [hk, pow_mul, h, one_pow]))
    refine ⟨(Equiv.swap 0 a).trans ((Equiv.Perm.decomposeFin.symm (0, σ)).trans (Equiv.swap 0 b)), ?_⟩
    have key : ∀ i, z (Equiv.swap 0 a i) = x (Equiv.swap 0 b (Equiv.Perm.decomposeFin.symm (0, σ) i)) := by
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using h0
      · have := congrFun hσ j
        simpa using this
    funext i
    have := key (Equiv.swap 0 a i)
    simpa using this

end MannCyclotomicDegrees

theorem mannMinimalVanishingSum_holds : MannMinimalVanishingSum := MannCyclotomicDegrees.mann_minimal_vanishing_sum

theorem mannPartnerTerm_holds : MannPartnerTerm := MannCyclotomicDegrees.mann_partner_term

theorem mann_two_sums_roots_of_unity : MannTwoSumsRootsOfUnity := by
  intro n z x hz hx hsum
  have hB := fun h => MannCyclotomicDegrees.p2 n z x hz hx hsum h
  refine ⟨?_, hB⟩
  by_cases h1 : ∃ i j, i ≠ j ∧ (x i / x j) ^ M0 n = 1
  · by_cases h2 : ∃ i j, i ≠ j ∧ (z i / z j) ^ M0 n = 1
    · exact Or.inr ⟨h1, h2⟩
    · left
      obtain ⟨s, hs⟩ := MannCyclotomicDegrees.p2 n x z hx hz hsum.symm (fun i j h => by
        by_cases hij : i = j
        · rw [hij]
        · exact (h2 ⟨i, j, hij, h⟩).elim)
      refine ⟨s.symm, ?_⟩
      funext i
      rw [Function.comp_apply, hs]
      simp
  · left
    exact hB (fun i j h => by
      by_cases hij : i = j
      · rw [hij]
      · exact (h1 ⟨i, j, hij, h⟩).elim)

end SchurFunctorLifts

end
end
