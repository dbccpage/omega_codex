import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.TowerEnlargement.PlaceLimit.QuotientLimit

namespace AbsoluteGrothendieck.W82.En
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints
  AbsoluteGrothendieck.TowerFormsPoints.KY AbsoluteGrothendieck.W82.Ff Filter Topology
set_option autoImplicit false
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {F : Type} [Field F] [Algebra (RatFunc (Qb p)) F] [FiniteDimensional (RatFunc (Qb p)) F]
  [Algebra (Qb p) F] [IsScalarTower (Qb p) (RatFunc (Qb p)) F]
  {n : ℕ} (G : GaussField₂ p n) (b : Place (Qb p) F) (𝒰 : Ultrafilter ℕ) (io : ℕ → (F →+* G.CC))
  (hov : ∀ᶠ N in (𝒰 : Filter ℕ), ∀ s : Qb p, io N (algebraMap (Qb p) F s) = G.io (algebraMap (Qb p) ℂ_[p] s))
  (hlim : ∀ z, b.1.valuation z < 1 → Tendsto (fun N => io N z) 𝒰 (𝓝 0))
  {m : ℕ} (ι : Fin m ↪ Fin n) (hU : (𝒰 : Filter ℕ) ≤ atTop)
  (hbd : ∀ z ∈ b.1, ∃ C : ℝ, ∀ᶠ N in (𝒰 : Filter ℕ), ‖io N z‖ ≤ C)
include hov hlim hU hbd

theorem exists_normalisation_at_place {t : F} (ht : IsUnif b t) (Gf : Fin n → F) (hne : ∃ j, Gf (ι j) ≠ 0)
    (hz : ∀ᶠ N in (𝒰 : Filter ℕ), ∑ l, G.θ l * (scalingFactorImage G (Set.range ι) N l * io N (Gf l)) = 0)
    (hpole : ∀ l, Gf l ≠ 0 → -1 ≤ AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord b (Gf l)) :
    ∃ (K : Fin n → F) (nA : ℕ) (L : G.CC), L ≠ 0 ∧
      Tendsto (fun N => ∑ l, G.θ l * (scalingFactorImage G (Set.range ι) N l * io N (t * derivativeWrtParameter p t (K l)))) 𝒰 (𝓝 L) ∧
      (∀ l, Gf l = t ^ nA * K l) ∧ (∀ j, ∃ Lj, Tendsto (fun N => io N (K (ι j))) 𝒰 (𝓝 Lj)) ∧
      ∀ᶠ N in (𝒰 : Filter ℕ), ∑ l, G.θ l * (scalingFactorImage G (Set.range ι) N l * io N (K l)) = 0 := by
  classical
  have hdt : dx (Qb p) F t ≠ 0 := dx_ne_zero_of_uniformiser b ht
  obtain ⟨j0, l0, nA, e, hj0, hl0, hl0n, he, hoj0, hol0, hold, hnew⟩ :=
    exists_leading_order_bound G b 𝒰 io hov hlim ι hU hbd Gf hne hz hpole
  set So := Finset.univ.map ι with hSo
  have hSm : ∀ l, l ∈ So ↔ l ∈ Set.range ι := fun l => by simp [So]
  set K : Fin n → F := fun l => Gf l / t ^ nA with hK
  set mm : Fin n → F := fun l => t ^ e * K l with hmm
  have hGK : ∀ l, Gf l = t ^ nA * K l := fun l => by
    simp only [K]; field_simp [pow_ne_zero nA ht.1]
  have hKo : ∀ l ∈ So, K l ∈ b.1 := by
    intro l hl
    obtain ⟨j, rfl⟩ := (hSm l).1 hl
    refine mem_place_of_ord_nonneg b ?_
    by_cases h0 : Gf (ι j) = 0
    · left; simp [K, h0]
    · right; rw [ord_div_uniformizer_pow b ht nA h0]; linarith [hold j h0]
  have hmn : ∀ l ∈ Soᶜ, mm l ∈ b.1 := by
    intro l hl
    have hl' : l ∉ Set.range ι := fun h => Finset.mem_compl.1 hl ((hSm l).2 h)
    refine mem_place_of_ord_nonneg b ?_
    by_cases h0 : Gf l = 0
    · left; simp [mm, K, h0]
    · right
      rw [AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord_mul b (pow_ne_zero e ht.1) (div_ne_zero h0 (pow_ne_zero nA ht.1)), ord_uniformizer_pow₂ b ht,
        ord_div_uniformizer_pow b ht nA h0]
      linarith [hnew l hl' h0]
  have hK0 : ¬ b.1.valuation (K (ι j0)) < 1 := not_valuation_lt_one_of_ord_eq_zero b (div_ne_zero hj0 (pow_ne_zero nA ht.1))
    (by rw [ord_div_uniformizer_pow b ht nA hj0, hoj0]; ring)
  have hm0 : ¬ b.1.valuation (mm l0) < 1 := not_valuation_lt_one_of_ord_eq_zero b
    (mul_ne_zero (pow_ne_zero e ht.1) (div_ne_zero hl0 (pow_ne_zero nA ht.1)))
    (by rw [AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord_mul b (pow_ne_zero e ht.1) (div_ne_zero hl0 (pow_ne_zero nA ht.1)), ord_uniformizer_pow₂ b ht,
      ord_div_uniformizer_pow b ht nA hl0, hol0]; ring)
  have hfo : ∀ l, (if l ∈ So then K l else 0) ∈ b.1 := fun l => by
    split_ifs with h; exacts [hKo l h, zero_mem _]
  have hfn : ∀ l, (if l ∈ So then 0 else mm l) ∈ b.1 := fun l => by
    split_ifs with h; exacts [zero_mem _, hmn l (Finset.mem_compl.2 h)]
  choose LK hLK htK h0K using fun l => exists_residue_limit G b 𝒰 io hov hlim (hfo l)
  choose Lm hLm htm h0m using fun l => exists_residue_limit G b 𝒰 io hov hlim (hfn l)
  have hj0S : ι j0 ∈ So := (hSm _).2 ⟨j0, rfl⟩
  have hl0S : l0 ∈ Soᶜ := Finset.mem_compl.2 fun h => hl0n ((hSm _).1 h)
  have hσo : ∑ l ∈ So, G.θ l * LK l ≠ 0 := sum_theta_mul_ne_zero G So LK hLK hj0S fun h => hK0 (by
    have := h0K (ι j0) h; rwa [if_pos hj0S] at this)
  have hσn : ∑ l ∈ Soᶜ, G.θ l * Lm l ≠ 0 := sum_theta_mul_ne_zero G Soᶜ Lm hLm hl0S fun h => hm0 (by
    have := h0m l0 h; rwa [if_neg (Finset.mem_compl.1 hl0S)] at this)
  have tA : Tendsto (fun N => ∑ l ∈ So, G.θ l * io N (K l)) 𝒰 (𝓝 (∑ l ∈ So, G.θ l * LK l)) :=
    tendsto_finsetSum _ fun l hl => by
      have := (htK l).const_mul (G.θ l); simp only [if_pos hl] at this; exact this
  have tB : Tendsto (fun N => ∑ l ∈ Soᶜ, G.θ l * io N (mm l)) 𝒰 (𝓝 (∑ l ∈ Soᶜ, G.θ l * Lm l)) :=
    tendsto_finsetSum _ fun l hl => by
      have := (htm l).const_mul (G.θ l); simp only [if_neg (Finset.mem_compl.1 hl)] at this; exact this
  have tC : Tendsto (fun N => ∑ l ∈ Soᶜ, G.θ l * io N (t * derivativeWrtParameter p t (mm l))) 𝒰 (𝓝 0) := by
    have := tendsto_finsetSum (Soᶜ) fun l hl => (hlim _ (valuation_uniformizer_mul_derivative_lt_one b ht (hmn l hl))).const_mul (G.θ l)
    simpa using this
  have tE : Tendsto (fun N => ∑ l ∈ So, G.θ l * io N (t * derivativeWrtParameter p t (K l))) 𝒰 (𝓝 0) := by
    have := tendsto_finsetSum So fun l hl => (hlim _ (valuation_uniformizer_mul_derivative_lt_one b ht (hKo l hl))).const_mul (G.θ l)
    simpa using this
  have tτ : Tendsto (fun N => io N t) 𝒰 (𝓝 0) := hlim t ht.2.1
  have hτ0 : ∀ N, io N t ≠ 0 := fun N => (map_ne_zero _).2 ht.1
  have hB : ∀ N, ∑ l ∈ Soᶜ, G.θ l * io N (mm l) = io N t ^ e * ∑ l ∈ Soᶜ, G.θ l * io N (K l) := fun N => by
    rw [← sum_mul_mul_eq_mul_sum]; exact Finset.sum_congr rfl fun l _ => by simp only [mm, map_mul, map_pow]
  have hZK : ∀ᶠ N in (𝒰 : Filter ℕ),
      ∑ l ∈ So, G.θ l * io N (K l) + (p : G.CC) ^ N * ∑ l ∈ Soᶜ, G.θ l * io N (K l) = 0 := by
    filter_upwards [hz] with N hN
    have e1 : ∀ l, io N (Gf l) = io N t ^ nA * io N (K l) := fun l => by rw [hGK l, map_mul, map_pow]
    simp only [e1] at hN
    have hs := scaled_sum_eq_sum_add_pow_mul_sum G ι (fun l => io N t ^ nA * io N (K l)) N
    rw [hs, sum_mul_mul_eq_mul_sum, sum_mul_mul_eq_mul_sum] at hN
    have h2 : io N t ^ nA * (∑ l ∈ So, G.θ l * io N (K l) +
        (p : G.CC) ^ N * ∑ l ∈ Soᶜ, G.θ l * io N (K l)) = 0 := by rw [← hN]; ring
    exact (mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ (hτ0 N))
  have hterm : ∀ N l, io N (t * derivativeWrtParameter p t (K l)) * io N t ^ e =
      io N (t * derivativeWrtParameter p t (mm l)) - (e : G.CC) * io N (mm l) := fun N l => by
    have := congrArg (io N) (mul_placeDerivative_pow_mul_sub hdt he (K l))
    simp only [map_sub, map_mul, map_pow, map_natCast] at this
    simp only [mm, map_mul, map_pow]
    linear_combination -this
  have hBne : ∀ᶠ N in (𝒰 : Filter ℕ), ∑ l ∈ Soᶜ, G.θ l * io N (mm l) ≠ 0 := tB.eventually_ne hσn
  have hRe : ∀ᶠ N in (𝒰 : Filter ℕ),
      ∑ l, G.θ l * (scalingFactorImage G (Set.range ι) N l * io N (t * derivativeWrtParameter p t (K l))) =
        ∑ l ∈ So, G.θ l * io N (t * derivativeWrtParameter p t (K l)) -
          (∑ l ∈ So, G.θ l * io N (K l)) / (∑ l ∈ Soᶜ, G.θ l * io N (mm l)) *
            (∑ l ∈ Soᶜ, G.θ l * io N (t * derivativeWrtParameter p t (mm l))) + (e : G.CC) * ∑ l ∈ So, G.θ l * io N (K l) := by
    filter_upwards [hZK, hBne] with N hN hBN
    rw [scaled_sum_eq_sum_add_pow_mul_sum]
    have hS : io N t ^ e * ∑ l ∈ Soᶜ, G.θ l * io N (t * derivativeWrtParameter p t (K l)) =
        ∑ l ∈ Soᶜ, G.θ l * io N (t * derivativeWrtParameter p t (mm l)) - (e : G.CC) * ∑ l ∈ Soᶜ, G.θ l * io N (mm l) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ => by linear_combination G.θ l * hterm N l
    rw [hB N] at hBN hS
    have hc : ∑ l ∈ Soᶜ, G.θ l * io N (K l) ≠ 0 := fun h0 => hBN (by rw [h0, mul_zero])
    have hτe : io N t ^ e ≠ 0 := pow_ne_zero _ (hτ0 N)
    rw [hB N]
    have ha : ∑ l ∈ So, G.θ l * io N (K l) = -((p : G.CC) ^ N * ∑ l ∈ Soᶜ, G.θ l * io N (K l)) := by
      linear_combination hN
    rw [ha]
    have hS' : ∑ l ∈ Soᶜ, G.θ l * io N (t * derivativeWrtParameter p t (K l)) = (∑ l ∈ Soᶜ, G.θ l * io N (t * derivativeWrtParameter p t (mm l)) -
        (e : G.CC) * (io N t ^ e * ∑ l ∈ Soᶜ, G.θ l * io N (K l))) / io N t ^ e := by
      rw [eq_div_iff hτe, mul_comm]; exact hS
    rw [hS']
    field_simp
    ring
  have hRne : (e : G.CC) * ∑ l ∈ So, G.θ l * LK l ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) hσo
  have tR := (tE.sub ((tA.div tB hσn).mul tC)).add (tA.const_mul (e : G.CC))
  simp only [mul_zero, sub_zero, zero_add] at tR
  refine ⟨K, nA, _, hRne, tR.congr' (hRe.mono fun N hN => hN.symm), hGK, fun j => ⟨LK (ι j), ?_⟩, ?_⟩
  · have := htK (ι j); simp only [if_pos ((hSm _).2 ⟨j, rfl⟩)] at this; exact this
  · filter_upwards [hZK] with N hN
    rw [scaled_sum_eq_sum_add_pow_mul_sum, hN]

end
end
end AbsoluteGrothendieck.W82.En
