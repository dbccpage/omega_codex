import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.StatementPart03

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Steinberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Main.Top
open GeneralLinearForms.WhittakerRays (IsUnramifiedCharacterOff)
open Polynomial
namespace Field

theorem two (c c' : ℕ) : ∃ (k : Type) (_ : Field k) (_ : NumberField k) (t t' : 𝓞 k),
    IsGalois ℚ k ∧ t * (1 - t) = c ∧ t' * (1 - t') = c' ∧ IntermediateField.adjoin ℚ {(t : k), (t' : k)} = ⊤ := by
  let f (c : ℕ) : ℚ[X] := X ^ 2 - X + C (c : ℚ)
  have mo (c : ℕ) : (f c).Monic ∧ (f c).degree = 2 := by constructor <;> (simp only [f]; first | monicity! | compute_degree!)
  let p := f c * f c'
  let k := p.SplittingField
  have sp : (p.map (algebraMap ℚ k)).Splits := SplittingField.splits p
  have p0 : p ≠ 0 := ((mo c).1.mul (mo c').1).ne_zero
  have : NumberField k := {}
  have root (d : ℕ) (h : f d ∣ p) : ∃ t : 𝓞 k, t * (1 - t) = d := by
    obtain ⟨t, ht⟩ := (sp.of_dvd (map_ne_zero p0) (Polynomial.map_dvd _ h)).exists_eval_eq_zero (by rw [degree_map, (mo d).2]; simp)
    have e : t ^ 2 - t + d = 0 := by simpa [f] using ht
    refine ⟨⟨t, X ^ 2 - X + C (d : ℤ), by monicity!, by simpa using e⟩, RingOfIntegers.ext ?_⟩
    change t * (1 - t) = d
    linear_combination -e
  obtain ⟨t, ht⟩ := root c (dvd_mul_right _ _)
  obtain ⟨t', ht'⟩ := root c' (dvd_mul_left _ _)
  have : Normal ℚ k := Normal.of_isSplittingField p
  refine ⟨k, inferInstance, inferInstance, t, t', {}, ht, ht', ?_⟩
  have e : (t : k) * (1 - t) = c := by exact_mod_cast congrArg (algebraMap (𝓞 k) k) ht
  have e' : (t' : k) * (1 - t') = c' := by exact_mod_cast congrArg (algebraMap (𝓞 k) k) ht'
  have m := IntermediateField.subset_adjoin ℚ {(t : k), (t' : k)} (Set.mem_insert _ _)
  have m' := IntermediateField.subset_adjoin ℚ {(t : k), (t' : k)} (Set.mem_insert_of_mem _ rfl)
  refine IntermediateField.toSubalgebra_injective (top_unique ?_)
  rw [← SplittingField.adjoin_rootSet p]
  refine Algebra.adjoin_le fun x hx => ?_
  have hx := (mem_rootSet.1 hx).2
  have : (x - t) * (x - (1 - t)) * ((x - t') * (x - (1 - t'))) = 0 := by
    have : (x ^ 2 - x + c) * (x ^ 2 - x + c') = 0 := by simpa [p, f] using hx
    rw [← e, ← e'] at this
    linear_combination this
  simp only [mul_eq_zero, sub_eq_zero] at this
  rcases this with (rfl | rfl) | rfl | rfl
  exacts [m, sub_mem (one_mem _) m, m', sub_mem (one_mem _) m']

variable {k : Type} [Field k] [NumberField k]

theorem big {x y : k} {a : ℕ} (ha : a % 4 = 3) (hx : x ^ 2 = -a) (hy : y ^ 2 = -(2 * a + 1 : ℕ)) : 2 < Module.finrank ℚ k := by
  have a0 : (0 : ℚ) < a := by exact_mod_cast (by omega : 0 < a)
  have li : LinearIndependent ℚ ![1, x, y] := by
    refine Fintype.linearIndependent_iff.2 fun g hg => ?_
    have h : (g 0 : k) + g 1 * x + g 2 * y = 0 := by simpa [Fin.sum_univ_three, Rat.smul_def] using hg
    have h1 : ((2 * g 0 * g 1 : ℚ) : k) * x = ((g 1 ^ 2 * a - g 0 ^ 2 - g 2 ^ 2 * (2 * a + 1) : ℚ) : k) := by
      push_cast at hy ⊢
      linear_combination (g 0 + g 1 * x - g 2 * y) * h - (g 1 : k) ^ 2 * hx + (g 2 : k) ^ 2 * hy
    have h2 : (2 * g 0 * g 1) ^ 2 * a + (g 1 ^ 2 * a - g 0 ^ 2 - g 2 ^ 2 * (2 * a + 1)) ^ 2 = 0 := by
      apply Rat.cast_injective (α := k)
      rw [Rat.cast_add, Rat.cast_pow, ← h1, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Rat.cast_zero]
      linear_combination ((2 * g 0 * g 1 : ℚ) : k) ^ 2 * hx
    obtain ⟨h3, h4⟩ := (add_eq_zero_iff_of_nonneg (by positivity) (by positivity)).1 h2
    replace h4 := pow_eq_zero_iff two_ne_zero |>.1 h4
    have s0 : g 1 = 0 := by
      by_contra s0
      have r0 : g 0 = 0 := by simpa [s0, a0.ne'] using h3
      have u0 : g 2 ≠ 0 := fun u0 => by simp [r0, u0, s0, a0.ne'] at h4
      have sq : IsSquare ((a * (2 * a + 1) : ℕ) : ℚ) := ⟨g 1 * a / g 2, by
        push_cast; field_simp; rw [r0] at h4; linear_combination -h4⟩
      obtain ⟨z, hz⟩ := Rat.isSquare_natCast_iff.1 sq
      obtain ⟨w, hw⟩ := exists_eq_pow_of_mul_eq_pow (a := a) (b := 2 * a + 1) (by simp [gcd_eq_nat_gcd]) (hz.trans (pow_two z).symm)
      have := Nat.pow_mod w 2 4
      have : w % 4 < 4 := Nat.mod_lt _ (by omega)
      interval_cases w % 4 <;> omega
    rw [s0] at h4
    have r0 : g 0 = 0 := by nlinarith [sq_nonneg (g 0), sq_nonneg (g 2), mul_nonneg (sq_nonneg (g 2)) a0.le]
    have u0 : g 2 = 0 := by nlinarith [sq_nonneg (g 0), sq_nonneg (g 2), mul_nonneg (sq_nonneg (g 2)) a0.le]
    intro i; fin_cases i; exacts [r0, s0, u0]
  have := li.fintype_card_le_finrank
  rwa [Fintype.card_fin] at this

theorem alt {t : k} {c : ℕ} (h : t * (1 - t) = c) (σ : k ≃ₐ[ℚ] k) : σ t = t ∨ σ t = 1 - t := by
  have := congrArg σ h
  rw [map_mul, map_sub, map_one, map_natCast, ← h] at this
  have : (σ t - t) * (σ t - (1 - t)) = 0 := by linear_combination -this
  simpa only [mul_eq_zero, sub_eq_zero] using this

theorem ext2 {t t' : k} (g : IntermediateField.adjoin ℚ {t, t'} = ⊤) {σ τ : k ≃ₐ[ℚ] k} (h : σ t = τ t) (h' : σ t' = τ t') : σ = τ := by
  ext x
  have hx : x ∈ IntermediateField.adjoin ℚ {t, t'} := g ▸ IntermediateField.mem_top
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => rcases hx with rfl | rfl <;> assumption
  | algebraMap x => simp
  | add x y _ _ a b => simp [a, b]
  | inv x _ a => simp [a]
  | mul x y _ _ a b => simp [a, b]

theorem same {t : 𝓞 k} {c : ℕ} (h : t * (1 - t) = c) {w : Pl k} (hc : (c : 𝓞 k) ∈ w.asIdeal) {σ τ : k ≃ₐ[ℚ] k}
    (e : ∀ x, RingOfIntegers.mapRingEquiv σ.toRingEquiv x ∈ w.asIdeal ↔ RingOfIntegers.mapRingEquiv τ.toRingEquiv x ∈ w.asIdeal) : σ t = τ t := by
  have h' : (t : k) * (1 - t) = c := by exact_mod_cast congrArg (algebraMap (𝓞 k) k) h
  have no : ¬(t ∈ w.asIdeal ↔ 1 - t ∈ w.asIdeal) := fun i => by
    have : t ∈ w.asIdeal := (w.isPrime.mem_or_mem (h ▸ hc)).elim id i.2
    exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using add_mem this (i.1 this)))
  have v (ρ : k ≃ₐ[ℚ] k) (y : 𝓞 k) (r : ρ t = y) : RingOfIntegers.mapRingEquiv ρ.toRingEquiv t = y := RingOfIntegers.ext r
  rcases alt h' σ with a | a <;> rcases alt h' τ with b | b
  · rw [a, b]
  · exact (no (by have := e t; rwa [v σ t a, v τ (1 - t) b] at this)).elim
  · exact (no (by have := (e t).symm; rwa [v τ t b, v σ (1 - t) a] at this)).elim
  · rw [a, b]

theorem splits [IsGalois ℚ k] {t t' : 𝓞 k} {c c' : ℕ} (h : t * (1 - t) = c) (h' : t' * (1 - t') = c')
    (g : IntermediateField.adjoin ℚ {(t : k), (t' : k)} = ⊤) {p : Pl ℚ} (hc : (c : 𝓞 ℚ) ∈ p.asIdeal) (hc' : (c' : 𝓞 ℚ) ∈ p.asIdeal) :
    Descent.Splits k p := by
  intro w hw
  obtain ⟨T, hT, s, e, -⟩ := s_GodementJacquet_St_fib ℚ k p
  have up (d : ℕ) (hd : (d : 𝓞 ℚ) ∈ p.asIdeal) : (d : 𝓞 k) ∈ w.asIdeal := by
    rw [← hw] at hd
    have : algebraMap (𝓞 ℚ) (𝓞 k) (d : 𝓞 ℚ) ∈ w.asIdeal := hd
    rwa [map_natCast] at this
  let F (σ : k ≃ₐ[ℚ] k) : Pl k := HeightOneSpectrum.comap (RingOfIntegers.mapRingEquiv σ.toRingEquiv).toRingHom
    (RingOfIntegers.mapRingEquiv σ.toRingEquiv).surjective w
  have c' : Module.finrank ℚ k ≤ T.card := by
    rw [← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]
    refine Finset.card_le_card_of_injOn F (fun σ _ => Finset.mem_coe.2 ((hT _).2 (hw ▸ ?_))) fun σ _ τ _ E => ?_
    · ext x
      have : RingOfIntegers.mapRingEquiv σ.toRingEquiv (algebraMap (𝓞 ℚ) (𝓞 k) x) = algebraMap (𝓞 ℚ) (𝓞 k) x :=
        RingOfIntegers.ext (σ.commutes (x : ℚ))
      change RingOfIntegers.mapRingEquiv σ.toRingEquiv (algebraMap (𝓞 ℚ) (𝓞 k) x) ∈ w.asIdeal ↔ algebraMap (𝓞 ℚ) (𝓞 k) x ∈ w.asIdeal
      rw [this]
    · have E' (x : 𝓞 k) : x ∈ (F σ).asIdeal ↔ x ∈ (F τ).asIdeal := by rw [E]
      exact ext2 g (same h (up _ hc) E') (same h' (up _ hc') E')
  have o : ∀ w ∈ T, 1 ≤ w.asIdeal.ramificationIdx (𝓞 ℚ) * w.asIdeal.inertiaDeg (𝓞 ℚ) := fun w hw =>
    Nat.mul_pos (e w hw) (have := w.isPrime; Ideal.inertiaDeg_pos w.asIdeal (𝓞 ℚ))
  have := (Finset.sum_eq_sum_iff_of_le o).1 (le_antisymm (Finset.sum_le_sum o) (by rw [s]; simpa using c'))
  exact mul_eq_one.1 (this w ((hT w).2 hw)).symm

end Field

theorem s_field : St_field := by
  intro P
  obtain ⟨c, hc⟩ : ∃ c, ∏ v ∈ P, Ideal.absNorm v.asIdeal = c + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Finset.prod_ne_zero_iff.2 fun v _ => by have := NumberField.HeightOneSpectrum.one_lt_absNorm v; omega)
  obtain ⟨k, _, _, t, t', G, h, h', g⟩ := Field.two (c + 1) (2 * (c + 1))
  have e : (t : k) * (1 - t) = (c + 1 : ℕ) := by exact_mod_cast congrArg (algebraMap (𝓞 k) k) h
  have e' : (t' : k) * (1 - t') = (2 * (c + 1) : ℕ) := by
    generalize 2 * (c + 1) = d at h'; exact_mod_cast congrArg (algebraMap (𝓞 k) k) h'
  have hx : (2 * t - 1 : k) ^ 2 = -(4 * c + 3 : ℕ) := by push_cast at e ⊢; linear_combination -4 * e
  have hy : (2 * t' - 1 : k) ^ 2 = -(2 * (4 * c + 3) + 1 : ℕ) := by push_cast at e' ⊢; linear_combination -4 * e'
  refine ⟨k, inferInstance, inferInstance, ⟨Field.big (by omega) hx hy, _, _, _, _, by omega, by omega, hx, hy, top_unique ?_⟩, ?_, fun v hv => ?_⟩
  · have half (x : k) (S : IntermediateField ℚ k) (m : 2 * x - 1 ∈ S) : x ∈ S := by
      have := div_mem (add_mem m (one_mem S)) (natCast_mem S 2)
      rwa [show (2 * x - 1 + 1) / ((2 : ℕ) : k) = x by push_cast; ring] at this
    rw [← g, IntermediateField.adjoin_le_iff]
    rintro x (rfl | rfl)
    exacts [half _ _ (IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)), half _ _ (IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ rfl))]
  · rw [← IsGalois.card_aut_eq_finrank]
    refine (Nat.card_le_card_of_injective (fun σ : k ≃ₐ[ℚ] k => (σ t = t, σ t' = t')) fun σ τ E => ?_).trans (by simp)
    have key {x : k} {d : ℕ} (hx : x * (1 - x) = d) (i : (σ x = x) = (τ x = x)) : σ x = τ x := by
      rcases Field.alt hx σ with a | a
      · rw [a, (i ▸ a : τ x = x)]
      · rcases Field.alt hx τ with b | b
        · rw [b, (i ▸ b : σ x = x)]
        · rw [a, b]
    exact Field.ext2 g (key e (congrArg Prod.fst E)) (key e' (congrArg Prod.snd E))
  · have m : ((c + 1 : ℕ) : 𝓞 ℚ) ∈ v.asIdeal := by
      rw [← hc]
      exact Ideal.mem_of_dvd _ (Nat.cast_dvd_cast (Finset.dvd_prod_of_mem (fun v : Pl ℚ => Ideal.absNorm v.asIdeal) hv)) (Ideal.absNorm_mem _)
    exact Field.splits h h' g m (by rw [Nat.cast_mul]; exact Ideal.mul_mem_left _ _ m)

end GeneralLinearForms.Steinberg
