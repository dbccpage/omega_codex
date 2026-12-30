import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.TriangularExtension.Evaluation
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TriangularRepresentationFilling
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal ArtinAllFieldsProofs.CrystallinePath

variable {p : ℕ} [Fact p.Prime] {𝒦 E : PField p}

theorem powerSeriesConst_mul (a b : IntegerSubring₂ E) : cX (a * b) = cX a * cX b := map_mul _ a b

set_option maxHeartbeats 1000000 in
theorem pair_fill {ϖ : IntegerSubring₂ E} (hϖ : ‖(ϖ : PadicAlgCl p)‖ < 1) {e0 e1 : IntegralPowerSeries₄ E →+* IntegerSubring₂ E}
    (he0 : ∀ f, AtX 0 f (e0 f)) (he1 : ∀ f, AtX ϖ f (e1 f))
    (hu0 : ∀ f v, AtX 0 f v → e0 f = v) (hu1 : ∀ f v, AtX ϖ f v → e1 f = v)
    (hC0 : ∀ a, e0 (cX a) = a) (hC1 : ∀ a, e1 (cX a) = a)
    (ψi ψj : 𝒦.fixingSubgroup →* (IntegralPowerSeries₄ E)ˣ)
    (_hi : IsCont (IntegralPowerSeries₄ E) fun g => (ψi g : IntegralPowerSeries₄ E)) (hj : IsCont (IntegralPowerSeries₄ E) fun g => (ψj g : IntegralPowerSeries₄ E))
    {c : IntegerSubring₂ E} (hc : c ≠ 0) (hk : Kills2 (ψi / ψj) 1 c) (hI : Interp (ψi / ψj) ϖ)
    (S : 𝒦.fixingSubgroup → 𝒦.fixingSubgroup → IntegralPowerSeries₄ E)
    (hSc : IsCont (IntegralPowerSeries₄ E) fun q : 𝒦.fixingSubgroup × 𝒦.fixingSubgroup => S q.1 q.2)
    (hS : ∀ g h k, (ψi g : IntegralPowerSeries₄ E) * S h k - S (g * h) k + S g (h * k) - S g h * (ψj k : IntegralPowerSeries₄ E) = 0)
    (T0 T1 : 𝒦.fixingSubgroup → IntegerSubring₂ E) (hT0c : IsCont (IntegerSubring₂ E) T0) (hT1c : IsCont (IntegerSubring₂ E) T1)
    (hT0 : ∀ g h, T0 (g * h) = e0 (ψi g) * T0 h + T0 g * e0 (ψj h) + e0 (S g h))
    (hT1 : ∀ g h, T1 (g * h) = e1 (ψi g) * T1 h + T1 g * e1 (ψj h) + e1 (S g h)) :
    ∃ (a : ℕ) (F : 𝒦.fixingSubgroup → IntegralPowerSeries₄ E), IsCont (IntegralPowerSeries₄ E) F ∧
      (∀ g h, F (g * h) = (ψi g : IntegralPowerSeries₄ E) * F h + F g * (ψj h : IntegralPowerSeries₄ E) + cX (ϖ ^ a) * S g h) ∧
      (∀ g, e0 (F g) = ϖ ^ a * T0 g) ∧ ∀ g, e1 (F g) = ϖ ^ a * T1 g := by
  set w : 𝒦.fixingSubgroup → IntegralPowerSeries₄ E := fun g => (((ψj g)⁻¹ : (IntegralPowerSeries₄ E)ˣ) : IntegralPowerSeries₄ E) with hwdef
  have hw : ∀ g, (ψj g : IntegralPowerSeries₄ E) * w g = 1 := fun g => Units.mul_inv _
  have hwm : ∀ g h, w (g * h) = w g * w h := by
    intro g h
    simp [hwdef, mul_comm]
  have hwc : IsCont (IntegralPowerSeries₄ E) w := cont_char_inv ψj hj
  have hψ : ∀ g, (((ψi / ψj) g : (IntegralPowerSeries₄ E)ˣ) : IntegralPowerSeries₄ E) = ψi g * w g := fun g => by
    simp [hwdef, div_eq_mul_inv]
  let σ : 𝒦.fixingSubgroup → 𝒦.fixingSubgroup → IntegralPowerSeries₄ E := fun g h => S g h * w (g * h)
  have hσ : IsPowerSeriesTwoCocycle (ψi / ψj) σ := by
    refine ⟨cont_mul hSc (hwc.comp continuous_mul), fun g h k => ?_⟩
    simp only [σ, hψ, hwm]
    linear_combination (w g * w h * w k) * hS g h k + (S g h * w g * w h) * hw k
  obtain ⟨τ, hτc, -, hτ⟩ := hk σ hσ fun g h => by simp
  have fibre : ∀ (ev : IntegralPowerSeries₄ E →+* IntegerSubring₂ E) (T : 𝒦.fixingSubgroup → IntegerSubring₂ E), Function.Surjective ev →
      (∀ a, ev (cX a) = a) → IsCont (IntegerSubring₂ E) T →
      (∀ g h, T (g * h) = ev (ψi g) * T h + T g * ev (ψj h) + ev (S g h)) →
      IsIntegralOneCocycle ((Units.map ev.toMonoidHom).comp (ψi / ψj)) fun g => c * ev (w g) * T g + ev (τ g) := by
    intro ev T hev hC hT hTm
    refine ⟨(cont_mul (isCont_const_mul₂ (cont_hom ev hev hwc) c) hT).add (cont_hom ev hev hτc), fun g h => ?_⟩
    have e1' := congrArg ev (hτ g h)
    simp only [σ, hψ, hwm, map_mul, map_add, map_sub, hC] at e1'
    have e2 := congrArg ev (hw h)
    simp only [map_mul, map_one] at e2
    change c * ev (w (g * h)) * T (g * h) + ev (τ (g * h)) =
      ev (((ψi / ψj) g : (IntegralPowerSeries₄ E)ˣ) : IntegralPowerSeries₄ E) * _ + _
    simp only [hψ, hwm, map_mul]
    linear_combination (c * ev (w g) * ev (w h)) * hTm g h + (c * T g * ev (w g)) * e2 + e1'
  have g0 := fibre e0 T0 (fun a => ⟨_, hC0 a⟩) hC0 hT0c hT0
  have g1 := fibre e1 T1 (fun a => ⟨_, hC1 a⟩) hC1 hT1c hT1
  obtain ⟨k, Γ, hΓ, hΓv⟩ := hI _ _ (fun g => he0 _) (fun g => he1 _) _ _ g0 g1
  obtain ⟨n, q, hq⟩ := dvd_pow_of_norm_lt hϖ hc
  refine ⟨k + n, fun g => cX q * ((ψj g : IntegralPowerSeries₄ E) * (Γ g + -(cX (ϖ ^ k) * τ g))), ?_, ?_, ?_, ?_⟩
  · exact isCont_const_mul₂ (cont_mul hj (hΓ.1.add (cont_neg (isCont_const_mul₂ hτc _)))) _
  · intro g h
    have a1 := hΓ.2 g h
    have a2 := hτ g h
    simp only [σ, hψ, hwm] at a1 a2
    beta_reduce
    rw [pow_add, hq, powerSeriesConst_mul, powerSeriesConst_mul, map_mul ψj, Units.val_mul]
    linear_combination (cX q * ψj g * ψj h) * a1 - (cX q * cX (ϖ ^ k) * ψj g * ψj h) * a2
      + (cX q * ψj h * ψi g * (Γ h - cX (ϖ ^ k) * τ h)) * hw g
      + (cX q * cX (ϖ ^ k) * cX c * S g h * ψj h * w h) * hw g
      + (cX q * cX (ϖ ^ k) * cX c * S g h) * hw h
  · intro g
    have e2 := congrArg e0 (hw g)
    simp only [map_mul, map_one] at e2
    simp only [map_mul, map_add, map_neg, hC0, hu0 _ _ (hΓv g).1]
    rw [pow_add, hq]
    linear_combination (q * ϖ ^ k * c * T0 g) * e2
  · intro g
    have e2 := congrArg e1 (hw g)
    simp only [map_mul, map_one] at e2
    simp only [map_mul, map_add, map_neg, hC1, hu1 _ _ (hΓv g).2]
    rw [pow_add, hq]
    linear_combination (q * ϖ ^ k * c * T1 g) * e2

variable {n : ℕ}

structure Good (ϖ : IntegerSubring₂ E) (e0 e1 : IntegralPowerSeries₄ E →+* IntegerSubring₂ E) (ψ : Fin (n + 1) → 𝒦.fixingSubgroup →* (IntegralPowerSeries₄ E)ˣ)
    (vi v0 : 𝒦.fixingSubgroup → Mat n (IntegerSubring₂ E)) (m k : ℕ) (ρ : 𝒦.fixingSubgroup → Mat n (IntegralPowerSeries₄ E)) : Prop where
  zero : ∀ g (i j : Fin (n + 1)), j.val < i.val ∨ i.val + m < j.val → ρ g i j = 0
  diag : ∀ g i, ρ g i i = (ψ i g : IntegralPowerSeries₄ E)
  cont : ∀ i j, IsCont (IntegralPowerSeries₄ E) fun g => ρ g i j
  mul : ∀ g h (i j : Fin (n + 1)), j.val ≤ i.val + m → ρ (g * h) i j = (ρ g * ρ h) i j
  at0 : ∀ g (i j : Fin (n + 1)), i.val ≤ j.val → j.val ≤ i.val + m →
    e0 (ρ g i j) = ϖ ^ (k * (j.val - i.val)) * vi g i j
  atπ : ∀ g (i j : Fin (n + 1)), i.val ≤ j.val → j.val ≤ i.val + m →
    e1 (ρ g i j) = ϖ ^ (k * (j.val - i.val)) * v0 g i j

theorem obstruction_fibre_eq {ϖ : IntegerSubring₂ E} (ev : IntegralPowerSeries₄ E →+* IntegerSubring₂ E) (v : 𝒦.fixingSubgroup → Mat n (IntegerSubring₂ E))
    (hm : ∀ g h, v (g * h) = v g * v h) (ht : ∀ g i j, j < i → v g i j = 0) {m k : ℕ}
    {ρ : 𝒦.fixingSubgroup → Mat n (IntegralPowerSeries₄ E)}
    (hz : ∀ g (i j : Fin (n + 1)), j.val < i.val ∨ i.val + m < j.val → ρ g i j = 0)
    (hv : ∀ g (i j : Fin (n + 1)), i.val ≤ j.val → j.val ≤ i.val + m →
      ev (ρ g i j) = ϖ ^ (k * (j.val - i.val)) * v g i j)
    (g h : 𝒦.fixingSubgroup) (i j : Fin (n + 1)) (hij : i.val + (m + 1) = j.val) :
    ϖ ^ (k * (m + 1)) * v (g * h) i j = ev (ρ g i i) * (ϖ ^ (k * (m + 1)) * v h i j)
      + (ϖ ^ (k * (m + 1)) * v g i j) * ev (ρ h j j) + ev ((ρ g * ρ h) i j) := by
  have hd : ∀ s (l : Fin (n + 1)), ev (ρ s l l) = v s l l := fun s l => by
    simpa using hv s l l le_rfl (Nat.le_add_right _ _)
  have key : ∀ l, ϖ ^ (k * (m + 1)) * (v g i l * v h l j) =
      ((if l = i then ev (ρ g i i) * (ϖ ^ (k * (m + 1)) * v h i j) else 0)
        + (if l = j then (ϖ ^ (k * (m + 1)) * v g i j) * ev (ρ h j j) else 0))
      + ev (ρ g i l) * ev (ρ h l j) := by
    intro l
    by_cases h1 : l = i
    · subst h1
      have hne : ¬ l = j := fun e => by rw [e] at hij; omega
      rw [if_pos rfl, if_neg hne, hz h l j (Or.inr (by omega)), map_zero, hd]
      ring
    by_cases h2 : l = j
    · subst h2
      rw [if_neg h1, if_pos rfl, hz g i l (Or.inr (by omega)), map_zero, hd]
      ring
    rw [if_neg h1, if_neg h2]
    have h1' : l.val ≠ i.val := fun e => h1 (Fin.ext e)
    have h2' : l.val ≠ j.val := fun e => h2 (Fin.ext e)
    by_cases h3 : l.val < i.val
    · rw [hz g i l (Or.inl h3), ht g i l (Fin.lt_def.2 h3), map_zero]
      ring
    by_cases h4 : j.val < l.val
    · rw [hz h l j (Or.inl h4), ht h l j (Fin.lt_def.2 h4), map_zero]
      ring
    rw [hv g i l (by omega) (by omega), hv h l j (by omega) (by omega),
      show k * (m + 1) = k * (l.val - i.val) + k * (j.val - l.val) by rw [← mul_add]; congr 1; omega, pow_add]
    ring
  rw [hm, Matrix.mul_apply, Finset.mul_sum, Finset.sum_congr rfl fun l _ => key l, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i, Finset.sum_ite_eq' Finset.univ j, Matrix.mul_apply,
    map_sum]
  simp only [Finset.mem_univ, if_true, map_mul]

theorem obstruction_isCocycle {m : ℕ} {ρ : 𝒦.fixingSubgroup → Mat n (IntegralPowerSeries₄ E)}
    (hz : ∀ g (i j : Fin (n + 1)), j.val < i.val ∨ i.val + m < j.val → ρ g i j = 0)
    (hm : ∀ g h (i j : Fin (n + 1)), j.val ≤ i.val + m → ρ (g * h) i j = (ρ g * ρ h) i j)
    (g h k : 𝒦.fixingSubgroup) (i j : Fin (n + 1)) (hij : i.val + (m + 1) = j.val) :
    ρ g i i * (ρ h * ρ k) i j - (ρ (g * h) * ρ k) i j + (ρ g * ρ (h * k)) i j
      - (ρ g * ρ h) i j * ρ k j j = 0 := by
  have hl : (ρ g * (ρ h * ρ k)) i j = (ρ g * ρ (h * k)) i j + ρ g i i * (ρ h * ρ k) i j := by
    rw [Matrix.mul_apply, Matrix.mul_apply (M := ρ g) (N := ρ (h * k))]
    have : ∀ l, ρ g i l * (ρ h * ρ k) l j =
        ρ g i l * ρ (h * k) l j + if l = i then ρ g i i * (ρ h * ρ k) i j else 0 := by
      intro l
      by_cases h1 : l = i
      · subst h1
        rw [if_pos rfl, hz (h * k) l j (Or.inr (by omega))]
        ring
      have h1' : l.val ≠ i.val := fun e => h1 (Fin.ext e)
      rw [if_neg h1, add_zero]
      by_cases h3 : l.val < i.val
      · rw [hz g i l (Or.inl h3), zero_mul, zero_mul]
      · rw [hm h k l j (by omega)]
    rw [Finset.sum_congr rfl fun l _ => this l, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  have hr : ((ρ g * ρ h) * ρ k) i j = (ρ (g * h) * ρ k) i j + (ρ g * ρ h) i j * ρ k j j := by
    rw [Matrix.mul_apply (M := ρ g * ρ h), Matrix.mul_apply (M := ρ (g * h))]
    have : ∀ l, (ρ g * ρ h) i l * ρ k l j =
        ρ (g * h) i l * ρ k l j + if l = j then (ρ g * ρ h) i j * ρ k j j else 0 := by
      intro l
      by_cases h1 : l = j
      · subst h1
        rw [if_pos rfl, hz (g * h) i l (Or.inr (by omega))]
        ring
      have h1' : l.val ≠ j.val := fun e => h1 (Fin.ext e)
      rw [if_neg h1, add_zero]
      by_cases h3 : j.val < l.val
      · rw [hz k l j (Or.inl h3), mul_zero, mul_zero]
      · rw [hm g h i l (by omega)]
    rw [Finset.sum_congr rfl fun l _ => this l, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  rw [Matrix.mul_assoc] at hr
  linear_combination hr - hl

theorem fill {ϖ : IntegerSubring₂ E} (hϖ : ‖(ϖ : PadicAlgCl p)‖ < 1) {e0 e1 : IntegralPowerSeries₄ E →+* IntegerSubring₂ E}
    (he0 : ∀ f, AtX 0 f (e0 f)) (he1 : ∀ f, AtX ϖ f (e1 f))
    (hu0 : ∀ f v, AtX 0 f v → e0 f = v) (hu1 : ∀ f v, AtX ϖ f v → e1 f = v)
    (hC0 : ∀ a, e0 (cX a) = a) (hC1 : ∀ a, e1 (cX a) = a)
    (ψ : Fin (n + 1) → 𝒦.fixingSubgroup →* (IntegralPowerSeries₄ E)ˣ) (vi v0 : 𝒦.fixingSubgroup → Mat n (IntegerSubring₂ E))
    (hψ : ∀ i, IsCont (IntegralPowerSeries₄ E) fun g => (ψ i g : IntegralPowerSeries₄ E))
    (hK : ∀ i j, i < j → ∃ c : IntegerSubring₂ E, c ≠ 0 ∧ Kills2 (ψ i / ψ j) 1 c ∧ Interp (ψ i / ψ j) ϖ)
    (hmi : ∀ g h, vi (g * h) = vi g * vi h) (hm0 : ∀ g h, v0 (g * h) = v0 g * v0 h)
    (hci : IsCont (IntegerSubring₂ E) vi) (hc0 : IsCont (IntegerSubring₂ E) v0)
    (hti : ∀ g i j, j < i → vi g i j = 0) (ht0 : ∀ g i j, j < i → v0 g i j = 0)
    (hdi : ∀ g i, AtX 0 (ψ i g : IntegralPowerSeries₄ E) (vi g i i)) (hd0 : ∀ g i, AtX ϖ (ψ i g : IntegralPowerSeries₄ E) (v0 g i i)) (m : ℕ) :
    ∃ k ρ, Good ϖ e0 e1 ψ vi v0 m k ρ := by
  induction m with
  | zero =>
    refine ⟨0, fun g => Matrix.diagonal fun i => (ψ i g : IntegralPowerSeries₄ E), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro g i j h
      exact Matrix.diagonal_apply_ne _ fun e => by subst e; omega
    · intro g i; exact Matrix.diagonal_apply_eq _ i
    · intro i j
      by_cases h : i = j
      · subst h; simpa using hψ i
      · simpa [Matrix.diagonal_apply_ne _ h] using IsCont.const (A := IntegralPowerSeries₄ E) (T := 𝒦.fixingSubgroup) (0 : IntegralPowerSeries₄ E)
    · intro g h i j _
      rw [Matrix.diagonal_mul_diagonal]
      simp
    · intro g i j h1 h2
      obtain rfl : i = j := Fin.ext (by omega)
      simp [hu0 _ _ (hdi g i)]
    · intro g i j h1 h2
      obtain rfl : i = j := Fin.ext (by omega)
      simp [hu1 _ _ (hd0 g i)]
  | succ m ih =>
    obtain ⟨k, ρ, G⟩ := ih
    have ex : ∀ i j : Fin (n + 1), ∃ (a : ℕ) (F : 𝒦.fixingSubgroup → IntegralPowerSeries₄ E), i.val + (m + 1) = j.val →
        IsCont (IntegralPowerSeries₄ E) F ∧ (∀ g h, F (g * h) =
          (ψ i g : IntegralPowerSeries₄ E) * F h + F g * (ψ j h : IntegralPowerSeries₄ E) + cX (ϖ ^ a) * (ρ g * ρ h) i j) ∧
        (∀ g, e0 (F g) = ϖ ^ a * (ϖ ^ (k * (m + 1)) * vi g i j)) ∧
        ∀ g, e1 (F g) = ϖ ^ a * (ϖ ^ (k * (m + 1)) * v0 g i j) := by
      intro i j
      by_cases hij : i.val + (m + 1) = j.val
      · obtain ⟨c, hc, hk, hI⟩ := hK i j (Fin.lt_def.2 (by omega))
        obtain ⟨a, F, hF⟩ := pair_fill hϖ he0 he1 hu0 hu1 hC0 hC1 (ψ i) (ψ j) (hψ i) (hψ j) hc hk hI
          (fun g h => (ρ g * ρ h) i j)
          (by
            simp only [Matrix.mul_apply]
            exact cont_sum _ fun l _ =>
              cont_mul ((G.cont i l).comp continuous_fst) ((G.cont l j).comp continuous_snd))
          (fun g h l => by
            rw [← G.diag g i, ← G.diag l j]
            exact obstruction_isCocycle G.zero G.mul g h l i j hij)
          (fun g => ϖ ^ (k * (m + 1)) * vi g i j) (fun g => ϖ ^ (k * (m + 1)) * v0 g i j)
          (isCont_const_mul₂ (cont_entry hci i j) _) (isCont_const_mul₂ (cont_entry hc0 i j) _)
          (fun g h => by
            rw [← G.diag g i, ← G.diag h j]
            exact obstruction_fibre_eq e0 vi hmi hti G.zero G.at0 g h i j hij)
          (fun g h => by
            rw [← G.diag g i, ← G.diag h j]
            exact obstruction_fibre_eq e1 v0 hm0 ht0 G.zero G.atπ g h i j hij)
        exact ⟨a, F, fun _ => hF⟩
      · exact ⟨0, fun _ => 0, fun h => absurd h hij⟩
    choose a F hF using ex
    let A : ℕ := ∑ i, ∑ j, a i j
    have ha : ∀ i j, a i j ≤ A * (m + 1) := fun i j =>
      (((Finset.single_le_sum (f := fun j => a i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i => ∑ j, a i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))).trans
        (Nat.le_mul_of_pos_right _ (Nat.succ_pos m)))
    let ρ' : 𝒦.fixingSubgroup → Mat n (IntegralPowerSeries₄ E) := fun g => Matrix.of fun i j =>
      if i.val + (m + 1) = j.val then cX (ϖ ^ (A * (m + 1) - a i j)) * F i j g
      else cX (ϖ ^ (A * (j.val - i.val))) * ρ g i j
    have top : ∀ g (i j : Fin (n + 1)), i.val + (m + 1) = j.val →
        ρ' g i j = cX (ϖ ^ (A * (m + 1) - a i j)) * F i j g := fun g i j h => if_pos h
    have low : ∀ g (i j : Fin (n + 1)), ¬ i.val + (m + 1) = j.val →
        ρ' g i j = cX (ϖ ^ (A * (j.val - i.val))) * ρ g i j := fun g i j h => if_neg h
    have dg : ∀ g i, ρ' g i i = (ψ i g : IntegralPowerSeries₄ E) := fun g i => by
      rw [low g i i (by omega), G.diag]
      simp [cX]
    have sc : ∀ g h (i j : Fin (n + 1)), j.val ≤ i.val + (m + 1) → (ρ' g * ρ' h) i j =
        cX (ϖ ^ (A * (j.val - i.val))) * (ρ g * ρ h) i j + if i.val + (m + 1) = j.val then
          (ψ i g : IntegralPowerSeries₄ E) * ρ' h i j + ρ' g i j * (ψ j h : IntegralPowerSeries₄ E) else 0 := by
      intro g h i j hle
      have key : ∀ l, ρ' g i l * ρ' h l j = cX (ϖ ^ (A * (j.val - i.val))) * (ρ g i l * ρ h l j)
          + ((if l = i ∧ i.val + (m + 1) = j.val then (ψ i g : IntegralPowerSeries₄ E) * ρ' h i j else 0)
            + if l = j ∧ i.val + (m + 1) = j.val then ρ' g i j * (ψ j h : IntegralPowerSeries₄ E) else 0) := by
        intro l
        by_cases ht : i.val + (m + 1) = j.val
        · by_cases h1 : l = i
          · subst h1
            have hne : ¬ l = j := fun e => by rw [e] at ht; omega
            simp only [ht, and_true, hne, if_true, if_false, add_zero]
            rw [dg, G.zero h l j (Or.inr (by omega))]
            ring
          by_cases h2 : l = j
          · subst h2
            simp only [ht, and_true, h1, if_true, if_false, zero_add]
            rw [dg, G.zero g i l (Or.inr (by omega))]
            ring
          simp only [ht, and_true, h1, h2, if_false, add_zero]
          have h1' : l.val ≠ i.val := fun e => h1 (Fin.ext e)
          have h2' : l.val ≠ j.val := fun e => h2 (Fin.ext e)
          by_cases h3 : l.val < i.val
          · rw [low g i l (by omega), G.zero g i l (Or.inl h3)]
            ring
          by_cases h4 : j.val < l.val
          · rw [low h l j (by omega), G.zero h l j (Or.inl h4)]
            ring
          rw [low g i l (by omega), low h l j (by omega),
            show A * (j.val - i.val) = A * (l.val - i.val) + A * (j.val - l.val) by
              rw [← mul_add]; congr 1; omega, pow_add, powerSeriesConst_mul]
          ring
        · simp only [ht, and_false, if_false, add_zero]
          by_cases h3 : l.val < i.val
          · rw [low g i l (by omega), G.zero g i l (Or.inl h3)]
            ring
          by_cases h4 : j.val < l.val
          · rw [low h l j (by omega), G.zero h l j (Or.inl h4)]
            ring
          rw [low g i l (by omega), low h l j (by omega),
            show A * (j.val - i.val) = A * (l.val - i.val) + A * (j.val - l.val) by
              rw [← mul_add]; congr 1; omega, pow_add, powerSeriesConst_mul]
          ring
      rw [Matrix.mul_apply, Finset.sum_congr rfl fun l _ => key l, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Matrix.mul_apply]
      congr 1
      by_cases ht : i.val + (m + 1) = j.val <;> simp [ht, Finset.sum_add_distrib]
    refine ⟨k + A, ρ', ?_, dg, ?_, ?_, ?_, ?_⟩
    · intro g i j h
      rw [low g i j (by omega), G.zero g i j (by omega), mul_zero]
    · intro i j
      by_cases h : i.val + (m + 1) = j.val
      · simp only [top _ i j h]
        exact isCont_const_mul₂ (hF i j h).1 _
      · simp only [low _ i j h]
        exact isCont_const_mul₂ (G.cont i j) _
    · intro g h i j hle
      rw [sc g h i j hle]
      by_cases ht : i.val + (m + 1) = j.val
      · rw [if_pos ht, top _ i j ht, top _ i j ht, top _ i j ht, (hF i j ht).2.1 g h,
          show j.val - i.val = m + 1 by omega]
        have e : cX (ϖ ^ (A * (m + 1))) = cX (ϖ ^ (A * (m + 1) - a i j)) * cX (ϖ ^ a i j) := by
          rw [← powerSeriesConst_mul, ← pow_add, Nat.sub_add_cancel (ha i j)]
        rw [e]
        ring
      · rw [if_neg ht, add_zero, low _ i j ht, G.mul g h i j (by omega)]
    · intro g i j h1 h2
      by_cases ht : i.val + (m + 1) = j.val
      · rw [top g i j ht, map_mul, hC0, (hF i j ht).2.2.1 g, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add,
          Nat.sub_add_cancel (ha i j), show j.val - i.val = m + 1 by omega, ← add_mul, add_comm A k]
      · rw [low g i j ht, map_mul, hC0, G.at0 g i j h1 (by omega), ← mul_assoc, ← pow_add, ← add_mul, add_comm A k]
    · intro g i j h1 h2
      by_cases ht : i.val + (m + 1) = j.val
      · rw [top g i j ht, map_mul, hC1, (hF i j ht).2.2.2 g, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add,
          Nat.sub_add_cancel (ha i j), show j.val - i.val = m + 1 by omega, ← add_mul, add_comm A k]
      · rw [low g i j ht, map_mul, hC1, G.atπ g i j h1 (by omega), ← mul_assoc, ← pow_add, ← add_mul, add_comm A k]

end ArtinAllFieldsProofs.TriangularRepresentationFilling
