import Gln.ArtinConjecture.GaloisFields.LFunctions.AsaiGrowth.LocalEulerFactor
set_option autoImplicit false
open NumberField IsDedekindDomain Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_as
open DworkFamily.St ArtinGalois.PW ArtinGalois.AW ArtinGalois.AW.Places

variable {k : Fld} [NumberField k] [IsCMField k]

theorem mem_pairs {A : Multiset ℂ} {c : ℂ} (h : c ∈ pairs A) : ∃ x ∈ A, ∃ y ∈ A, c = x * y := by
  unfold pairs at h
  obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.1 h
  obtain ⟨hle, hc⟩ := Multiset.mem_powersetCard.1 hs
  obtain ⟨x, y, rfl⟩ := Multiset.card_eq_two.1 hc
  refine ⟨x, Multiset.mem_of_le hle (by simp), y, Multiset.mem_of_le hle (by simp), by simp⟩

theorem norm_cpow_nat (N : ℕ) (hN : 0 < N) (z : ℂ) : ‖(N : ℂ) ^ z‖ = (N : ℝ) ^ z.re :=
  Complex.norm_natCast_cpow_of_pos hN z

theorem factor_eq (t : RamanujanSelberg.Pl k → Multiset ℂ) (b : (places k).P → ℂ) (w : (places k).V)
    (hb : ∀ p, pl p = w → b p = psum (t (wOf p)) (deg p) /
      (Real.sqrt ((deg p : ℝ) * (Ideal.absNorm (wOf p).asIdeal : ℝ) ^ deg p) : ℂ))
    (hcls : CMBaseChange.Spl k (ch w) ∨ CMBaseChange.Ine k (ch w))
    (hJS : ∀ w' ∈ AutomorphicRepresentationsGL.placesOver₃ k (ch w), ∀ x ∈ t w', ‖x‖ ^ 2 < SymplecticTransfer.qv w')
    (u : ℂ) (hu : 0 ≤ u.re) :
    ∃ L, HasSum (fun p => if pl p = w then Tm b u p else 0) L ∧
      Complex.exp L = (Polynomial.eval ((SymplecticTransfer.qv (ch w) : ℂ) ^ (-(1 + 2 * u))) (CMBaseChange.asaiEulerPolynomial (AutomorphicRepresentationsGL.placesOver₃ k (ch w)) t))⁻¹ := by
  have hN2 : 2 ≤ Ideal.absNorm w.1.asIdeal := ArtinGaloisProofs.PlaceNormCount.two_le_absNorm w.1
  by_cases hs : (places k).split w
  · obtain ⟨hO, hq⟩ := cls_split w hcls hs
    have hne : w.1 ≠ conjOf w.1 := fun h => hs h.symm
    set N : ℕ := Ideal.absNorm w.1.asIdeal with hNd
    have hqv : (SymplecticTransfer.qv (ch w) : ℂ) = (N : ℂ) := by
      rw [← hq]; rfl
    have hN : (0 : ℝ) < N := by exact_mod_cast lt_of_lt_of_le (by norm_num) hN2
    have hX : ‖((N : ℂ)) ^ (-(1 + 2 * u))‖ ≤ (N : ℝ)⁻¹ := by
      rw [norm_cpow_nat N (by exact_mod_cast hN)]
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ N)) (by simp; linarith)
    obtain ⟨L, hL, hE⟩ := local_split w hs t b hb u (fun x hx y hy => by
      have h1 := hJS w.1 (by rw [hO]; simp) x hx
      have h2 := hJS (conjOf w.1) (by rw [hO]; simp) y hy
      have hqc : SymplecticTransfer.qv (conjOf w.1) = (N : ℝ) := by
        show ((Ideal.absNorm (conjOf w.1).asIdeal : ℕ) : ℝ) = _
        rw [ArtinGaloisProofs.g1true.absNorm_conjOf]
      have hqw : SymplecticTransfer.qv w.1 = (N : ℝ) := rfl
      rw [hqw] at h1; rw [hqc] at h2
      have hx' : ‖x‖ < Real.sqrt N := Real.lt_sqrt (norm_nonneg _) |>.2 h1
      have hy' : ‖y‖ < Real.sqrt N := Real.lt_sqrt (norm_nonneg _) |>.2 h2
      rw [norm_mul, norm_mul]
      calc ‖x‖ * ‖y‖ * ‖((N : ℂ)) ^ (-(1 + 2 * u))‖ ≤ ‖x‖ * ‖y‖ * (N : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_left hX (by positivity)
        _ < Real.sqrt N * Real.sqrt N * (N : ℝ)⁻¹ := by
            apply mul_lt_mul_of_pos_right _ (by positivity)
            exact mul_lt_mul'' hx' hy' (norm_nonneg _) (norm_nonneg _)
        _ = 1 := by rw [Real.mul_self_sqrt hN.le]; field_simp)
    refine ⟨L, hL, ?_⟩
    rw [hE, hO, hqv, eval_asaiEulerPolynomial_pair t w.1 (conjOf w.1) hne]
  · obtain ⟨hO, hq⟩ := cls_inert w hcls hs
    set Nv : ℕ := Ideal.absNorm (ch w).asIdeal with hNvd
    set N : ℕ := Ideal.absNorm w.1.asIdeal with hNd
    have hNN : N = Nv ^ 2 := by
      have : (N : ℝ) = (Nv : ℝ) ^ 2 := hq
      exact_mod_cast this
    have hNv2 : 2 ≤ Nv := ArtinGaloisProofs.PlaceNormCount.two_le_absNorm (ch w)
    have hNv : (0 : ℝ) < Nv := by exact_mod_cast lt_of_lt_of_le (by norm_num) hNv2
    set Xv : ℂ := (Nv : ℂ) ^ (-(1 + 2 * u)) with hXv
    have hY : (((Real.sqrt N : ℝ) : ℂ))⁻¹ * ((N : ℕ) : ℂ) ^ (-u) = Xv := by
      rw [hXv, X_eq Nv (by omega) u, hNN, natpow_cpow]
      congr 2
      rw [Nat.cast_pow, Real.sqrt_sq (by positivity)]
      push_cast; rfl
    have hXn : ‖Xv‖ ≤ (Nv : ℝ)⁻¹ := by
      rw [hXv, norm_cpow_nat Nv (by omega)]
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ Nv)) (by simp; linarith)
    have hJ : ∀ x ∈ t w.1, ‖x‖ < Nv := by
      intro x hx
      have h1 := hJS w.1 (by rw [hO]; simp) x hx
      have hqw : SymplecticTransfer.qv w.1 = (N : ℝ) := rfl
      rw [hqw, hNN] at h1
      push_cast at h1
      nlinarith [norm_nonneg x]
    obtain ⟨L, hL, hE⟩ := local_inert w hs t b hb u (fun x hx => by
        rw [hY, norm_mul]
        calc ‖x‖ * ‖Xv‖ ≤ ‖x‖ * (Nv : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hXn (norm_nonneg _)
          _ < Nv * (Nv : ℝ)⁻¹ := mul_lt_mul_of_pos_right (hJ x hx) (by positivity)
          _ = 1 := by field_simp)
      (fun c hc => by
        obtain ⟨x, hx, y, hy, rfl⟩ := mem_pairs hc
        rw [hY, norm_mul, norm_mul, norm_pow]
        calc ‖x‖ * ‖y‖ * ‖Xv‖ ^ 2 ≤ ‖x‖ * ‖y‖ * ((Nv : ℝ)⁻¹) ^ 2 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hXn 2) (by positivity)
          _ < Nv * Nv * ((Nv : ℝ)⁻¹) ^ 2 := by
              apply mul_lt_mul_of_pos_right _ (by positivity)
              exact mul_lt_mul'' (hJ x hx) (hJ y hy) (norm_nonneg _) (norm_nonneg _)
          _ = 1 := by field_simp)
    refine ⟨L, hL, ?_⟩
    rw [hE, hO, eval_asaiEulerPolynomial_singleton, hY]
    rfl

theorem Tm_eq_zero_of_eq_zero (b : (places k).P → ℂ) (u : ℂ) (p : (places k).P) (hp : b p = 0) (hp' : b (bar p) = 0) :
    Tm b u p = 0 := by
  unfold Tm sh; rw [hp, hp']; simp

theorem euler_global (t : RamanujanSelberg.Pl k → Multiset ℂ) (a : (places k).P → ℂ) (S : Finset (places k).V)
    (S' : Finset (RankinSelbergTheory.Pl (maximalRealSubfield k))) (hS : ∀ w, ch w ∈ S' ↔ w ∈ S)
    (ha : ∀ p, pl p ∉ S → a p = psum (t (wOf p)) (deg p) /
      (Real.sqrt ((deg p : ℝ) * (Ideal.absNorm (wOf p).asIdeal : ℝ) ^ deg p) : ℂ))
    (hcls : ∀ v ∉ S', CMBaseChange.Spl k v ∨ CMBaseChange.Ine k v)
    (hJS : ∀ v ∉ S', ∀ w' ∈ AutomorphicRepresentationsGL.placesOver₃ k v, ∀ x ∈ t w', ‖x‖ ^ 2 < SymplecticTransfer.qv w')
    (u : ℂ) (hu : 0 ≤ u.re)
    (h1 : Summable fun p => mu p * sh (off S a) u p / (Real.sqrt (deg p) : ℂ))
    (h2 : Summable fun p => sh (off S a) u p * sh (off S a) u (bar p)) :
    HasProd (fun v : {v // v ∉ S'} =>
      (Polynomial.eval ((SymplecticTransfer.qv v.1 : ℂ) ^ (-(1 + 2 * u))) (CMBaseChange.asaiEulerPolynomial (AutomorphicRepresentationsGL.placesOver₃ k v.1) t))⁻¹)
      (Complex.exp (∑' p, Tm (off S a) u p)) := by
  set b := off S a with hbd
  have hT : HasSum (Tm b u) (∑' p, Tm b u p) := by
    have := (h1.add (h2.div_const 2)).hasSum
    exact this
  set G : (places k).V → ℂ := fun w => ∑' p, if pl p = w then Tm b u p else 0 with hG
  have hGs : HasSum G (∑' p, Tm b u p) := by
    have := hT.tsum_fiberwise pl
    refine this.congr_fun fun w => ?_
    simp only [hG]
    rw [tsum_subtype (pl ⁻¹' {w}) (Tm b u)]
    exact tsum_congr fun p => by by_cases h : pl p = w <;> simp [Set.indicator_apply, h]
  have hGS : ∀ w ∈ S, G w = 0 := by
    intro w hw
    simp only [hG]
    refine (tsum_congr fun p => ?_).trans tsum_zero
    split_ifs with h
    · apply Tm_eq_zero_of_eq_zero
      · rw [hbd]; unfold off; rw [if_pos (h ▸ hw)]
      · rw [hbd]; unfold off; rw [if_pos (by rw [place_bar₃, h]; exact hw)]
    · rfl
  have hGn : ∀ w ∉ S, Complex.exp (G w) =
      (Polynomial.eval ((SymplecticTransfer.qv (ch w) : ℂ) ^ (-(1 + 2 * u))) (CMBaseChange.asaiEulerPolynomial (AutomorphicRepresentationsGL.placesOver₃ k (ch w)) t))⁻¹ := by
    intro w hw
    have hv : ch w ∉ S' := fun h => hw ((hS w).1 h)
    obtain ⟨L, hL, hE⟩ := factor_eq t b w (fun p hp => by
        rw [hbd]; unfold off; rw [if_neg (by rw [hp]; exact hw)]; exact ha p (by rw [hp]; exact hw))
      (hcls _ hv) (hJS _ hv) u hu
    simp only [hG]
    rw [hL.tsum_eq, hE]
  have hP := hGs.cexp
  set e : (places k).V ≃ RankinSelbergTheory.Pl (maximalRealSubfield k) := Equiv.ofBijective ch ⟨ch_injective₃, ch_surjective⟩ with he
  have hP' : HasProd (fun v => Complex.exp (G (e.symm v))) (Complex.exp (∑' p, Tm b u p)) := by
    refine (e.hasProd_iff (f := fun v => Complex.exp (G (e.symm v)))).1 ?_
    refine hP.congr_fun fun w => ?_
    simp [Function.comp]
  have hsupp : Function.mulSupport (fun v => Complex.exp (G (e.symm v))) ⊆ {v | v ∉ S'} := by
    intro v hv
    simp only [Function.mem_mulSupport] at hv
    intro hvS
    apply hv
    have hw : e.symm v ∈ S := (hS _).1 (by
      have : ch (e.symm v) = v := e.apply_symm_apply v
      rw [this]; exact hvS)
    rw [hGS _ hw, Complex.exp_zero]
  have hR := (hasProd_subtype_iff_of_mulSupport_subset hsupp).2 hP'
  refine hR.congr_fun fun v => ?_
  have hw : e.symm v.1 ∉ S := fun h => v.2 ((hS _).2 h |> fun h' => by
    have : ch (e.symm v.1) = v.1 := e.apply_symm_apply v.1
    rwa [this] at h')
  simp only [Function.comp]
  rw [hGn _ hw]
  have : ch (e.symm v.1) = v.1 := e.apply_symm_apply v.1
  rw [this]

end ArtinGaloisProofs.a12_as
