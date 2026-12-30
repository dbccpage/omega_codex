import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.ResidueFormulas.LocalResidues.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.ResidueFormulas.Residues.RegularFormResidue
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Derivation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.DiscretePlaces
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.VisiblePoints.GeometricComponents

open MvPolynomial

noncomputable section

namespace AbsoluteGrothendieck.ResiduesAndForms.P.LocalResidues

open AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂ AbsoluteGrothendieck.ResiduesAndForms.C.Res

theorem isHomogeneous_eval2_const_mul {R S : Type*} [CommRing R] [CommRing S] {n : ℕ} (f : R →+* S)
    (g : Fin n → S) (c : S) (m : ℕ) (P : MvPolynomial (Fin n) R) (hP : P.IsHomogeneous m) :
    eval₂ f (fun j => c * g j) P = c ^ m * eval₂ f g P := by
  rw [eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hdeg : ∑ i, s i = m := by
    have h1 := hP (mem_support_iff.mp hs)
    rw [← h1, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

theorem exists_forall_of_finite_of_mono {ι : Type*} (S : Set ι) (hS : S.Finite) (P : ι → ℕ → Prop)
    (hmono : ∀ i N N', N ≤ N' → P i N → P i N') (h : ∀ i ∈ S, ∃ N, P i N) :
    ∃ N, ∀ i ∈ S, P i N := by
  classical
  choose! f hf using h
  exact ⟨hS.toFinset.sup f, fun i hi =>
    hmono i _ _ (Finset.le_sup (f := f) (hS.mem_toFinset.2 hi)) (hf i hi)⟩

section Place

variable {k : Type*} [Field k] [CharZero k] {G : Type*} [Field G] [Algebra (RatFunc k) G]
  [FiniteDimensional (RatFunc k) G] [Algebra k G] [IsScalarTower k (RatFunc k) G]

def placeIntegralEval (V : Place k G) {n : ℕ} (t : Fin n → G) (ht : ∀ j, t j ∈ V.1) :
    MvPolynomial (Fin n) k →+* V.1 :=
  eval₂Hom ((algebraMap k G).codRestrict V.1 V.2.1) fun j => ⟨t j, ht j⟩

theorem coe_placeIntegralEval (V : Place k G) {n : ℕ} (t : Fin n → G) (ht : ∀ j, t j ∈ V.1)
    (P : MvPolynomial (Fin n) k) : (placeIntegralEval V t ht P : G) = eval₂ (algebraMap k G) t P := by
  have e : (V.1.subtype).comp (placeIntegralEval V t ht) = eval₂Hom (algebraMap k G) t :=
    MvPolynomial.ringHom_ext (fun c => by simp [placeIntegralEval]) (fun j => by simp [placeIntegralEval])
  exact RingHom.congr_fun e P

theorem valuation_eval2_sub_eval_lt_one (V : Place k G) {n : ℕ} (t : Fin n → G) (c : Fin n → k) (ht : ∀ j, t j ∈ V.1)
    (hc : ∀ j, V.1.valuation (t j - algebraMap k G (c j)) < 1) (P : MvPolynomial (Fin n) k) :
    V.1.valuation (eval₂ (algebraMap k G) t P - algebraMap k G (eval c P)) < 1 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    have e : eval₂ (algebraMap k G) t (p + q) - algebraMap k G (eval c (p + q)) =
        (eval₂ (algebraMap k G) t p - algebraMap k G (eval c p)) +
          (eval₂ (algebraMap k G) t q - algebraMap k G (eval c q)) := by
      rw [eval₂_add, map_add, map_add]; ring
    rw [e]
    exact Valuation.map_add_lt _ hp hq
  | mul_X p j hp =>
    have e : eval₂ (algebraMap k G) t (p * X j) - algebraMap k G (eval c (p * X j)) =
        (eval₂ (algebraMap k G) t p - algebraMap k G (eval c p)) * t j +
          algebraMap k G (eval c p) * (t j - algebraMap k G (c j)) := by
      rw [eval₂_mul, eval₂_X, map_mul, eval_X, map_mul]; ring
    rw [e]
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' ((V.1.valuation_le_one_iff _).2 (ht j))) hp
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((V.1.valuation_le_one_iff _).2 (V.2.1 _))) (hc j)

theorem eval2_div_mul_mem_place_of_mem_pointIdeal_pow (V : Place k G) {n : ℕ} (t : Fin n → G) (q : Fin n → k) (a : Fin n)
    (hqa : q a ≠ 0) (hta : t a = 1)
    (hV : ∀ j, t j ∈ V.1 ∧ V.1.valuation (t j - algebraMap k G (q j / q a)) < 1) (z : G) :
    ∃ N₀ : ℕ, ∀ (m : ℕ) (A' B' : MvPolynomial (Fin n) k), B'.IsHomogeneous m → eval q B' ≠ 0 →
      A' ∈ Ideal.span (Set.range fun j => C (q a) * X j - C (q j) * X a) ^ N₀ →
      eval₂ (algebraMap k G) t A' / eval₂ (algebraMap k G) t B' * z ∈ V.1 := by
  classical
  have ht : ∀ j, t j ∈ V.1 := fun j => (hV j).1
  set e := placeIntegralEval V t ht with he
  set g : Fin n → G := fun j => t j - algebraMap k G (q j / q a) with hg
  have hg1 : ∀ j, V.1.valuation (g j) < 1 := fun j => (hV j).2
  have hgV : ∀ j, g j ∈ V.1 := fun j => (V.1.valuation_le_one_iff _).1 (le_of_lt (hg1 j))
  obtain ⟨js, -, hjs⟩ := Finset.exists_max_image Finset.univ (fun j => V.1.valuation (g j))
    ⟨a, Finset.mem_univ a⟩
  set ρ : V.1 := ⟨g js, hgV js⟩ with hρ
  have hgen : ∀ j, e (C (q a) * X j - C (q j) * X a) ∈ Ideal.span ({ρ} : Set V.1) := by
    intro j
    have hval : (e (C (q a) * X j - C (q j) * X a) : G) = algebraMap k G (q a) * g j := by
      rw [he, coe_placeIntegralEval]
      simp only [eval₂_sub, eval₂_mul, eval₂_C, eval₂_X, hta, mul_one, hg]
      rw [mul_sub, ← map_mul, mul_div_cancel₀ _ hqa]
    rw [Ideal.mem_span_singleton']
    by_cases h0 : g js = 0
    · have hj0 : g j = 0 := by
        have := hjs j (Finset.mem_univ j)
        simp only [h0, map_zero] at this
        exact (Valuation.zero_iff _).1 (le_antisymm this zero_le)
      refine ⟨0, Subtype.ext ?_⟩
      rw [hval, hj0, mul_zero, zero_mul]
      rfl
    · have hmem : algebraMap k G (q a) * (g j / g js) ∈ V.1 := by
        refine mul_mem (V.2.1 _) ((V.1.valuation_le_one_iff _).1 ?_)
        rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (by simpa using h0))]
        exact hjs j (Finset.mem_univ j)
      refine ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
      rw [hval]
      show algebraMap k G (q a) * (g j / g js) * g js = _
      rw [mul_assoc, div_mul_cancel₀ _ h0]
  have hmap : Ideal.map e (Ideal.span (Set.range fun j => C (q a) * X j - C (q j) * X a)) ≤
      Ideal.span ({ρ} : Set V.1) := by
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact hgen j
  have hpow : ∀ N, ∀ A' ∈ Ideal.span (Set.range fun j => C (q a) * X j - C (q j) * X a) ^ N,
      ∃ s : V.1, eval₂ (algebraMap k G) t A' = (s : G) * g js ^ N := by
    intro N A' hA'
    have h1 : e A' ∈ Ideal.span ({ρ ^ N} : Set V.1) := by
      rw [← Ideal.span_singleton_pow]
      refine Ideal.pow_right_mono hmap N ?_
      rw [← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ hA'
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.1 h1
    refine ⟨s, ?_⟩
    rw [← coe_placeIntegralEval V t ht, ← he, ← hs]
    rfl
  have hB : ∀ (m : ℕ) (B' : MvPolynomial (Fin n) k), B'.IsHomogeneous m → eval q B' ≠ 0 →
      V.1.valuation (eval₂ (algebraMap k G) t B') = 1 := by
    intro m B' hB' hBq
    have hc : eval (fun j => q j / q a) B' ≠ 0 := by
      have e1 := isHomogeneous_eval2_const_mul (RingHom.id k) q (q a)⁻¹ m B' hB'
      have e2 : (fun j => q j / q a) = fun j => (q a)⁻¹ * q j := funext fun j => div_eq_inv_mul _ _
      change eval₂ (RingHom.id k) (fun j => q j / q a) B' ≠ 0
      rw [e2, e1]
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hqa)) hBq
    have hnear := valuation_eval2_sub_eval_lt_one V t (fun j => q j / q a) ht (fun j => (hV j).2) B'
    have e3 : eval₂ (algebraMap k G) t B' = algebraMap k G (eval (fun j => q j / q a) B') +
        (eval₂ (algebraMap k G) t B' - algebraMap k G (eval (fun j => q j / q a) B')) := by ring
    rw [e3, Valuation.map_add_eq_of_lt_left _ (by rw [places_val_const V hc]; exact hnear),
      places_val_const V hc]
  by_cases hz : z = 0
  · exact ⟨0, fun _ _ _ _ _ _ => by rw [hz, mul_zero]; exact zero_mem _⟩
  obtain ⟨N₀, hN₀⟩ := cutex_arch V (g js) z⁻¹ (hg1 js) (inv_ne_zero hz)
  refine ⟨N₀, fun m A' B' hB' hBq hA' => ?_⟩
  obtain ⟨s, hs⟩ := hpow N₀ A' hA'
  rw [← V.1.valuation_le_one_iff, map_mul, map_div₀, hB m B' hB' hBq, div_one, hs, map_mul, map_pow]
  have hs1 : V.1.valuation (s : G) ≤ 1 := (V.1.valuation_le_one_iff _).2 s.2
  have hz0 : V.1.valuation z ≠ 0 := by simpa using hz
  calc V.1.valuation (s : G) * V.1.valuation (g js) ^ N₀ * V.1.valuation z
      ≤ 1 * V.1.valuation z⁻¹ * V.1.valuation z := mul_le_mul' (mul_le_mul' hs1 hN₀) le_rfl
    _ = 1 := by rw [one_mul, map_inv₀, inv_mul_cancel₀ hz0]

end Place

theorem highOrderVanishingResidueSum_holds : highOrderVanishingResidueSum := by
  intro K _ _ _ _ hK d HH _ _ _ _ D' Y _ u M Γ _ x h _ hKH Ω _ _ _ _ hKΩ k _ _ _ _ _ hk N yr hyr
    b i hi G _ _ _ _ _ ι hι w q a hqa r
  classical
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap K k).injective
  set v : Fin (d + 1) → Ω := fun j => algebraMap HH Ω (u (yr r) j) with hvdef
  have hv : ∀ j, v j ≠ 0 := fun j =>
    (map_ne_zero_iff _ (algebraMap HH Ω).injective).2 (h.2.2.2.1 (yr r) j)
  have hv0 : v 0 = 1 := by simp only [hvdef, h.2.2.1 (yr r), map_one]
  have hpre : ∀ j, ∃ s : G r, ι r s = v j / v a := by
    intro j
    have hmem : v j / v a ∈ (IntermediateField.adjoin k (Set.range v) : Set Ω) :=
      div_mem (IntermediateField.subset_adjoin k _ ⟨j, rfl⟩)
        (IntermediateField.subset_adjoin k _ ⟨a, rfl⟩)
    rw [← (hι r).1] at hmem
    exact hmem
  choose t ht using hpre
  have hinj : Function.Injective (ι r) := (ι r).toRingHom.injective
  have hta : t a = 1 := hinj (by rw [ht, div_self (hv a), map_one])
  set cΩ : Ω := algebraMap HH Ω (M (yr r) * (∑ j, algebraMap K HH (w j) * u (yr r) j) *
    u (yr r) (i r) / D' (i r) (u (yr r) (b r))) with hcΩ
  set cG : G r := if hc : cΩ ∈ Set.range (ι r) then hc.choose else 0 with hcG
  set J := Ideal.span (Set.range fun j => C (q a) * X j - C (q j) * X a) with hJ
  set S := {V : Place k (G r) | placeLiesOver v (G r) (ι r) q a V} with hS
  have hSfin : S.Finite := placesOverPointFinite_thm k v hv 0 hv0 (b r) (G r) (ι r) (hι r) q a hqa
  set P : Place k (G r) → ℕ → Prop := fun V N₀ => ∀ (m : ℕ) (A' B' : MvPolynomial (Fin (d + 1)) k),
    B'.IsHomogeneous m → eval q B' ≠ 0 → A' ∈ J ^ N₀ →
      IsRegularAt V (eval₂ (algebraMap k (G r)) t A' / eval₂ (algebraMap k (G r)) t B' * cG)
    with hP
  have hmono : ∀ V N N', N ≤ N' → P V N → P V N' := fun V N N' hNN hPN m A' B' hB' hBq hA' =>
    hPN m A' B' hB' hBq (Ideal.pow_le_pow_right hNN hA')
  have hall : ∀ V ∈ S, ∃ N₀, P V N₀ := by
    intro V hV
    obtain ⟨τ, hτ⟩ := exists_isUnif_thm V
    have hdx := dx_ne_zero_of_uniformiser V hτ
    obtain ⟨N₀, hN₀⟩ := eval2_div_mul_mem_place_of_mem_pointIdeal_pow V t q a hqa hta (fun j => hV j (t j) (ht j))
      (cG / dx k (G r) τ)
    refine ⟨N₀, fun m A' B' hB' hBq hA' => ⟨τ, hτ, hdx, ?_⟩⟩
    rw [mul_div_assoc]
    exact hN₀ m A' B' hB' hBq hA'
  obtain ⟨N₀, hN₀⟩ := exists_forall_of_finite_of_mono S hSfin P hmono hall
  refine ⟨N₀, fun m A' B' hA' hB' hBq hAJ φ' hBv hφ' => ?_⟩
  have hev : ∀ P' : MvPolynomial (Fin (d + 1)) k, P'.IsHomogeneous m →
      ι r (eval₂ (algebraMap k (G r)) t P') = (v a)⁻¹ ^ m * eval₂ (algebraMap k Ω) v P' := by
    intro P' hP'
    rw [← aeval_def, comp_aeval_apply, aeval_def]
    have e2 : (fun j => ι r (t j)) = fun j => (v a)⁻¹ * v j :=
      funext fun j => by rw [ht, div_eq_inv_mul]
    rw [e2, isHomogeneous_eval2_const_mul _ _ _ _ _ hP']
  set fG : G r := eval₂ (algebraMap k (G r)) t A' / eval₂ (algebraMap k (G r)) t B' with hfG
  have hf : ι r fG = eval₂ (algebraMap k Ω) v A' / eval₂ (algebraMap k Ω) v B' := by
    rw [hfG, map_div₀, hev A' hA', hev B' hB',
      mul_div_mul_left _ _ (pow_ne_zero _ (inv_ne_zero (hv a)))]
  have hφ2 : ι r φ' = ι r fG * cΩ := by rw [hf]; exact hφ'
  have hφG : φ' = fG * cG := by
    by_cases hc : cΩ ∈ Set.range (ι r)
    · have hcG' : ι r cG = cΩ := by rw [hcG, dif_pos hc]; exact hc.choose_spec
      exact hinj (by rw [map_mul, hcG', hφ2])
    · have hf0 : fG = 0 := by
        by_contra hf0
        have hι0 : ι r fG ≠ 0 := (map_ne_zero_iff _ hinj).2 hf0
        exact hc ⟨φ' / fG, by rw [map_div₀, hφ2, mul_div_cancel_left₀ _ hι0]⟩
      have : ι r φ' = 0 := by rw [hφ2, hf0, map_zero, zero_mul]
      rw [(map_eq_zero_iff _ hinj).1 this, hf0, zero_mul]
  apply finsum_eq_zero_of_forall_eq_zero
  rintro ⟨V, hV⟩
  rw [hφG]
  exact AbsoluteGrothendieck.ResiduesAndForms.P.Res.placeResidue_eq_zero_of_isRegularAt V (hN₀ V hV m A' B' hB' hBq hAJ)

end AbsoluteGrothendieck.ResiduesAndForms.P.LocalResidues
