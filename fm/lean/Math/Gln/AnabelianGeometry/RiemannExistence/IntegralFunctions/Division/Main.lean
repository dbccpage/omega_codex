import Gln.AnabelianGeometry.RiemannExistence.PrimitiveElementStatements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.RiemannExistence.IntegralFunctions.Extension
import Gln.AnabelianGeometry.RiemannExistence.IntegralFunctions.FibreCardinality
import Gln.AnabelianGeometry.RiemannExistence.IntegralFunctions.Division.Lemmas

noncomputable section

namespace NonPolarizableAndCovers

open MvPolynomial

theorem division_lemma3 {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] (h B A : R) (hA : A ≠ 0)
    (hrel : ∀ q : R, Irreducible q → q ∣ A → q ∣ B → q ∣ h) :
    ∀ X : R, A ∣ B * X → ∃ M : ℕ, A ∣ X * h ^ M := by
  induction A using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hA
  | h₂ u hu => intro X _; exact ⟨0, hu.dvd⟩
  | h₃ a q ha hq ih =>
    intro X hdiv
    have hrel' : ∀ r : R, Irreducible r → r ∣ a → r ∣ B → r ∣ h :=
      fun r hr h1 h2 => hrel r hr (h1.trans (dvd_mul_left a q)) h2
    by_cases hqh : q ∣ h
    · obtain ⟨M, hM⟩ := ih ha hrel' X (dvd_of_mul_left_dvd hdiv)
      refine ⟨M + 1, ?_⟩
      rw [pow_succ, ← mul_assoc, mul_comm q a]
      exact mul_dvd_mul hM hqh
    · have hqB : ¬ q ∣ B := fun hqB => hqh (hrel q hq.irreducible (dvd_mul_right q a) hqB)
      have hqX : q ∣ X := (hq.dvd_or_dvd (dvd_of_mul_right_dvd hdiv)).resolve_left hqB
      obtain ⟨X1, rfl⟩ := hqX
      have e : B * (q * X1) = q * (B * X1) := mul_left_comm B q X1
      rw [e] at hdiv
      obtain ⟨M, hM⟩ := ih ha hrel' X1 ((mul_dvd_mul_iff_left hq.ne_zero).1 hdiv)
      exact ⟨M, by rw [mul_assoc]; exact mul_dvd_mul_left q hM⟩

theorem division_lemma2 {n : ℕ} (h : MvPolynomial (Fin n) ℂ) (hh : h ≠ 0) (D D' : MvPolynomial (Fin n) ℂ) (hD : D ≠ 0)
    (hrel : RelPrimeAway h D D') (e : ℕ) (num num' : MvPolynomial (Fin n) ℂ) (N N' : ℕ)
    (hw : ∀ w : Fin n → ℂ, eval w h ≠ 0 →
      eval w D' ^ e * (eval w num / eval w h ^ N) = eval w D ^ e * (eval w num' / eval w h ^ N')) :
    ∃ (c : MvPolynomial (Fin n) ℂ) (K : ℕ), ∀ w : Fin n → ℂ, eval w h ≠ 0 → eval w D ≠ 0 →
      eval w num / eval w h ^ N / eval w D ^ e = eval w c / eval w h ^ K := by
  have hpoly : D' ^ e * (num * h ^ N') = D ^ e * (num' * h ^ N) := by
    apply eq_of_eval_eq_of_eval_ne_zero hh
    intro w hwh
    have := hw w hwh
    have h1 : eval w h ^ N ≠ 0 := pow_ne_zero _ hwh
    have h2 : eval w h ^ N' ≠ 0 := pow_ne_zero _ hwh
    simp only [map_mul, map_pow]
    field_simp at this
    linear_combination this
  have hrel' : ∀ q : MvPolynomial (Fin n) ℂ, Irreducible q → q ∣ D ^ e → q ∣ D' ^ e → q ∣ h := by
    intro q hq h1 h2
    have hp : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.1 hq
    exact hrel q hq (hp.dvd_of_dvd_pow h1) (hp.dvd_of_dvd_pow h2)
  obtain ⟨M, hM⟩ := division_lemma3 h (D' ^ e) (D ^ e) (pow_ne_zero _ hD) hrel' (num * h ^ N') ⟨num' * h ^ N, hpoly⟩
  obtain ⟨c, hc⟩ := hM
  refine ⟨c, N + (N' + M), fun w hwh hwD => ?_⟩
  have hc' : eval w num * eval w h ^ N' * eval w h ^ M = eval w D ^ e * eval w c := by
    have := congrArg (eval w) hc
    simpa only [map_mul, map_pow] using this
  have h1 : eval w h ^ N ≠ 0 := pow_ne_zero _ hwh
  have h2 : eval w h ^ N' ≠ 0 := pow_ne_zero _ hwh
  have h3 : eval w D ^ e ≠ 0 := pow_ne_zero _ hwD
  have h4 : eval w h ^ M ≠ 0 := pow_ne_zero _ hwh
  rw [pow_add, pow_add]
  field_simp
  linear_combination hc'

theorem division_lemma1 : DivisionReduction := by
  intro hA4 n h hh Y _ p hp hfin b b' hb hb' D D' hD hrel hbb
  obtain ⟨d, hd⟩ := fibreCard_const h p hp
  set fib : NonvanishingLocus₃ h → Multiset Y := fun x => (hfin x).toFinset.val with exists_place_above₆
  have hcard : ∀ x, Multiset.card ((fib x).map b) = d := fun x => by
    rw [Multiset.card_map, exists_place_above₆, Finset.card_val, ← Nat.card_eq_card_finite_toFinset, hd x]
  have hmem : ∀ x y, y ∈ fib x ↔ p y = x := fun x y => by
    rw [exists_place_above₆, Finset.mem_val, Set.Finite.mem_toFinset]; rfl
  set s : ℕ → NonvanishingLocus₃ h → ℂ := fun k w =>
    ((fib w).map (fun y => Polynomial.X - Polynomial.C (b y))).prod.coeff k with hs_def
  set s' : ℕ → NonvanishingLocus₃ h → ℂ := fun k w =>
    ((fib w).map (fun y => Polynomial.X - Polynomial.C (b' y))).prod.coeff k with hs'_def
  have hsA : ∀ k, s k ∈ LocalizationAwayFunctions h := (hA4 h p hp hfin hh d hd b b hb hb).1
  have hs'A : ∀ k, s' k ∈ LocalizationAwayFunctions h := (hA4 h p hp hfin hh d hd b' b' hb' hb').1
  have hs_map : ∀ k w, s k w = (((fib w).map b).map (fun t => Polynomial.X - Polynomial.C t)).prod.coeff k :=
    fun k w => by rw [Multiset.map_map]; rfl
  have hs'_map : ∀ k w, s' k w = (((fib w).map b').map (fun t => Polynomial.X - Polynomial.C t)).prod.coeff k :=
    fun k w => by rw [Multiset.map_map]; rfl
  have hrelk : ∀ k (w : NonvanishingLocus₃ h), eval (w : Fin n → ℂ) D' ^ (d - k) * s k w =
      eval (w : Fin n → ℂ) D ^ (d - k) * s' k w := by
    intro k w
    have e1 := coeff_prod_X_sub_C_scale ((fib w).map b) (eval (w : Fin n → ℂ) D') k
    have e2 := coeff_prod_X_sub_C_scale ((fib w).map b') (eval (w : Fin n → ℂ) D) k
    rw [hcard w] at e1
    have hcard' : Multiset.card ((fib w).map b') = d := by
      rw [Multiset.card_map, ← Multiset.card_map b, hcard w]
    rw [hcard'] at e2
    rw [hs_map, hs'_map, ← e1, ← e2]
    simp only [Multiset.map_map]
    congr 3
    apply Multiset.map_congr rfl
    intro y hy
    have hpy : p y = w := (hmem w y).1 hy
    have := hbb y
    rw [hpy] at this
    simp only [Function.comp_apply, this]
  choose num N hnum using hsA
  choose num' N' hnum' using hs'A
  have hdiv : ∀ k, ∃ (c : MvPolynomial (Fin n) ℂ) (K : ℕ), ∀ w : Fin n → ℂ, eval w h ≠ 0 → eval w D ≠ 0 →
      eval w (num k) / eval w h ^ N k / eval w D ^ (d - k) = eval w c / eval w h ^ K := by
    intro k
    apply division_lemma2 h hh D D' hD hrel (d - k) (num k) (num' k) (N k) (N' k)
    intro w hw
    have := hrelk k ⟨w, hw⟩
    rw [hnum k ⟨w, hw⟩, hnum' k ⟨w, hw⟩] at this
    exact this
  choose c K hc using hdiv
  set L : ℕ := ∑ k ∈ Finset.range d, (K k) with hL
  have hLk : ∀ k : Fin d, K k ≤ L := fun k =>
    Finset.single_le_sum (f := fun k => K k) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 k.2)
  set a : Fin d → MvPolynomial (Fin n) ℂ := fun k => c k * h ^ (L - (K k)) with ha
  set γ0 : Y → ℂ := fun y => b y / eval (p y : Fin n → ℂ) D with hγ0
  have hDc : Continuous (fun y => eval (p y : Fin n → ℂ) D) :=
    (MvPolynomial.continuous_eval D).comp (continuous_subtype_val.comp hp.continuous)
  have hcont : ContinuousOn γ0 {y | eval (p y : Fin n → ℂ) D ≠ 0} :=
    hb.1.continuousOn.div hDc.continuousOn (fun y hy => hy)
  have hint : IntegralOverLocalizationAway h (fun y : {y : Y // eval (p y : Fin n → ℂ) D ≠ 0} => (p y.1 : Fin n → ℂ))
      (fun y => γ0 y.1) := by
    refine ⟨d, L, a, ?_⟩
    rintro ⟨y, hy⟩
    simp only
    set x := p y with hx
    have hxh : eval (x : Fin n → ℂ) h ≠ 0 := x.2
    have hroot := scaled_root_prod_X_sub_C_of_mem ((fib x).map b) d (hcard x) (b y)
      (Multiset.mem_map.2 ⟨y, (hmem x y).2 rfl, rfl⟩) (eval (x : Fin n → ℂ) D)⁻¹
    have hγ : γ0 y = (eval (x : Fin n → ℂ) D)⁻¹ * b y := by
      show b y / eval (x : Fin n → ℂ) D = _
      exact div_eq_inv_mul _ _
    have hcoef : ∀ k : Fin d, eval (x : Fin n → ℂ) (a k) / eval (x : Fin n → ℂ) h ^ L =
        ((eval (x : Fin n → ℂ) D)⁻¹) ^ (d - (k : ℕ)) * s k x := by
      intro k
      have hk := hc k (x : Fin n → ℂ) hxh hy
      have hpow : eval (x : Fin n → ℂ) h ^ L =
          eval (x : Fin n → ℂ) h ^ (L - (K k)) * eval (x : Fin n → ℂ) h ^ (K k) := by
        rw [← pow_add, Nat.sub_add_cancel (hLk k)]
      have h1 : eval (x : Fin n → ℂ) h ^ (L - (K k)) ≠ 0 := pow_ne_zero _ hxh
      have h2 : eval (x : Fin n → ℂ) h ^ (K k) ≠ 0 := pow_ne_zero _ hxh
      rw [hnum k x, inv_pow, inv_mul_eq_div, hk, ha]
      simp only [map_mul, map_pow]
      rw [hpow]
      field_simp
    rw [hγ]
    simp only [hcoef, hs_map]
    exact hroot
  obtain ⟨γ, hγB, hγ⟩ := extend h p hp hfin D hD γ0 hcont hint
  refine ⟨γ, hγB, ?_⟩
  have hdense : Dense {y : Y | eval (p y : Fin n → ℂ) D ≠ 0} := by
    have h1 : Dense {x : NonvanishingLocus₃ h | eval (x : Fin n → ℂ) D ≠ 0} :=
      (dense_eval_ne_zero D hD).preimage
        (IsOpen.isOpenMap_subtype_val (isOpen_ne_fun (MvPolynomial.continuous_eval h) continuous_const))
    exact h1.preimage hp.isOpenMap
  have heq := Continuous.ext_on hdense hb.1 (hDc.mul hγB.1) (fun y hy => by
    show b y = eval (p y : Fin n → ℂ) D * γ y
    have hy' : eval (p y : Fin n → ℂ) D ≠ 0 := hy
    rw [hγ y hy, hγ0]
    field_simp)
  exact fun y => congrFun heq y

end NonPolarizableAndCovers

end
