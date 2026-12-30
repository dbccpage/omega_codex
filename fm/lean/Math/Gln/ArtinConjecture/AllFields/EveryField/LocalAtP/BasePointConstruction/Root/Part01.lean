import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Induction.FirstDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Root.PadicArithmetic
section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}

theorem kindOf_lt (s : Seeds D) {m : ℕ} (h : m < 3 * D.N) : kindOf s m = s.γ' := by simp [kindOf, h]

theorem kindOf_ge (s : Seeds D) {m : ℕ} (h : ¬ m < 3 * D.N) : kindOf s m = s.γ := by simp [kindOf, h]

theorem gamma_tau (s : Seeds D) (v : TamePrime D.K) : s.γ (tau v.1) = 0 :=
  s.anti.unr v.1.place (fun h => v.2 (show v.1.place ∈ pPlaces p by simpa using h)) _
    ⟨s.galois.le (D.K_le_F (tau v.1).2), D.K.le (tau v.1).2⟩ (isTau_tau v.2).1.1.1

theorem gamma'_tau (s : Seeds D) (v : TamePrime D.K) (hv : v.1 ∉ s.S.primes) : s.γ' (tau v.1) = 0 :=
  s.anti'.unr v.1.place (fun h => by
      rcases h with h | h
      · exact v.2 h
      · exact hv ((s.S.mem_primes).2 h)) _
    ⟨s.galois.le (D.K_le_F (tau v.1).2), D.K.le (tau v.1).2⟩ (isTau_tau v.2).1.1.1

theorem fv_eq_of_le_of_lt {a n M : ℕ} {x : Fin (n + 1)} (h1 : 3 * D.N ≤ a + n) (h2 : a + x.1 < 3 * D.N) :
    fv (O := O) D a n M x = MvPowerSeries.X x * mix (O := O) D a n ^ M := by
  rw [fv, if_pos ⟨h1, h2⟩]

theorem fv_eq_of_not_le_and_lt {a n M : ℕ} {x : Fin (n + 1)} (h : ¬ (3 * D.N ≤ a + n ∧ a + x.1 < 3 * D.N)) :
    fv (O := O) D a n M x = MvPowerSeries.X x := by
  rw [fv, if_neg h]

theorem constantCoeff_fv_value (a n M : ℕ) (x : Fin (n + 1)) : MvPowerSeries.constantCoeff (fv (O := O) D a n M x) = 0 := by
  unfold fv; split_ifs <;> simp

theorem X_dvd_mix {a n : ℕ} {y : Fin (n + 1)} (hy : 3 * D.N ≤ a + y.1) :
    (MvPowerSeries.X y : R0 O n) ∣ mix (O := O) D a n := by
  have := Finset.dvd_prod_of_mem (fun y : Fin (n + 1) => if 3 * D.N ≤ a + y.1 then (MvPowerSeries.X y : R0 O n) *
    ∏ y' : Fin (n + 1), (if 3 * D.N ≤ a + y'.1 ∧ y < y' then MvPowerSeries.X y - MvPowerSeries.X y' else 1) else 1)
    (Finset.mem_univ y)
  simp only [if_pos hy] at this
  exact (dvd_mul_right _ _).trans this

theorem sub_dvd_mix {a n : ℕ} {y y' : Fin (n + 1)} (hy : 3 * D.N ≤ a + y.1) (hy' : 3 * D.N ≤ a + y'.1) (hne : y ≠ y') :
    (MvPowerSeries.X y - MvPowerSeries.X y' : R0 O n) ∣ mix (O := O) D a n := by
  have key : ∀ z z' : Fin (n + 1), 3 * D.N ≤ a + z.1 → 3 * D.N ≤ a + z'.1 → z < z' →
      (MvPowerSeries.X z - MvPowerSeries.X z' : R0 O n) ∣ mix (O := O) D a n := by
    intro z z' hz hz' hlt
    have h1 := Finset.dvd_prod_of_mem (fun y' : Fin (n + 1) =>
      (if 3 * D.N ≤ a + y'.1 ∧ z < y' then (MvPowerSeries.X z - MvPowerSeries.X y' : R0 O n) else 1)) (Finset.mem_univ z')
    simp only [if_pos (And.intro hz' hlt)] at h1
    have h2 := Finset.dvd_prod_of_mem (fun y : Fin (n + 1) => if 3 * D.N ≤ a + y.1 then (MvPowerSeries.X y : R0 O n) *
      ∏ y' : Fin (n + 1), (if 3 * D.N ≤ a + y'.1 ∧ y < y' then MvPowerSeries.X y - MvPowerSeries.X y' else 1) else 1)
      (Finset.mem_univ z)
    simp only [if_pos hz] at h2
    exact (h1.trans (dvd_mul_left _ _)).trans h2
  rcases lt_or_gt_of_ne hne with h | h
  · exact key y y' hy hy' h
  · refine (?_ : (MvPowerSeries.X y - MvPowerSeries.X y' : R0 O n) ∣ MvPowerSeries.X y' - MvPowerSeries.X y).trans
      (key y' y hy' hy h)
    exact ⟨-1, by ring⟩

theorem cc_mix {a n : ℕ} (h : 3 * D.N ≤ a + n) : MvPowerSeries.constantCoeff (mix (O := O) D a n) = 0 := by
  unfold mix
  rw [map_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ (Fin.last n)) ?_
  simp only [Fin.val_last, if_pos h, map_mul, MvPowerSeries.constantCoeff_X, zero_mul]


theorem exists_M_main (s : Seeds D) (a n : ℕ) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ v : TamePrime D.K, ∃ e : Fin (n + 1) → R0 O n, (∀ i, MvPowerSeries.constantCoeff (e i) = 0) ∧
      (v.1 ∉ s.S.primes → e = 0) ∧ ∀ x, chr O (kindOf s (a + x.1) (tau v.1)) (fv D a n M x) =
        1 + ∑ i, e i * (chr O (kindOf s (a + x.1) (frob v.1)) (fv D a n M x) - 1) ^ i.1 := by
  classical
  have hcharκ : CharP (ResidueField O) p := BaseChange₃.FormalExpansion.charP_residue O
  have hcharR : CharP (R0 O n) p :=
    charP_of_injective_algebraMap (MvPowerSeries.C_injective (σ := Fin (n + 1)) (R := ResidueField O)) p
  let φ : ℤ_[p] →+* ResidueField O := (residue O).comp (padicIntHom p O)
  have hchr : ∀ (c : ℤ_[p]) (f : R0 O n), chr O c f =
      PowerSeries.subst f ((PowerSeries.binomialSeries ℤ_[p] c).map φ) := fun _ _ => rfl
  let Q : ℕ := ∑ w ∈ s.S.primes, p ^ (s.γ (frob w)).valuation
  refine ⟨Q * (n + 1) + 1, fun M hM v => ?_⟩
  have hfv0 : ∀ x, MvPowerSeries.constantCoeff (fv (O := O) D a n M x) = 0 := fun x => constantCoeff_fv_value a n M x
  have hγτ := gamma_tau s v
  by_cases hv : v.1 ∈ s.S.primes
  swap
  · refine ⟨0, fun i => by simp, fun _ => rfl, fun x => ?_⟩
    have hk : kindOf s (a + x.1) (tau v.1) = 0 := by
      unfold kindOf; split_ifs
      · exact gamma'_tau s v hv
      · exact hγτ
    rw [hk, hchr, binom_subst_zero φ _ (hfv0 x)]; simp
  obtain ⟨hγφ, hγ'φ, hdeep⟩ := s.deep v.1 hv v.2
  have hsec : ∀ x : Fin (n + 1), ¬ a + x.1 < 3 * D.N →
      PowerSeries.subst (fv (O := O) D a n M x) ((PowerSeries.binomialSeries ℤ_[p] (kindOf s (a + x.1) (tau v.1))).map φ) = 1 := by
    intro x hx; rw [kindOf_ge s hx, hγτ, binom_subst_zero φ _ (hfv0 x)]
  by_cases hall : 3 * D.N ≤ a
  · refine ⟨0, fun i => by simp, fun _ => rfl, fun x => ?_⟩
    rw [hchr, hsec x (by omega)]; simp
  have hN : 1 ≤ 3 * D.N := by omega
  obtain ⟨kk, c0, hkk, hc'⟩ := split_tau (p := p) (N3 := 3 * D.N) hN hγ'φ (by exact_mod_cast hdeep)
  have hXN : MvPowerSeries.constantCoeff ((PowerSeries.X : PowerSeries (ResidueField O)) ^ (p ^ kk)) = 0 := by
    show PowerSeries.constantCoeff ((PowerSeries.X : PowerSeries (ResidueField O)) ^ (p ^ kk)) = 0
    rw [map_pow, PowerSeries.constantCoeff_X, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  let G : PowerSeries (ResidueField O) := PowerSeries.subst ((PowerSeries.X : PowerSeries (ResidueField O)) ^ (p ^ kk))
    ((PowerSeries.binomialSeries ℤ_[p] c0).map φ) - 1
  have hG : ∀ j < p ^ kk, PowerSeries.coeff j G = 0 := by
    intro j hj
    obtain ⟨w, -, hw⟩ := binom_subst_sub_one φ c0 hXN
    show PowerSeries.coeff j (PowerSeries.subst _ _ - 1) = 0
    rw [hw]
    show PowerSeries.coeff j ((PowerSeries.X : PowerSeries (ResidueField O)) ^ (p ^ kk) * w) = 0
    rw [PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
  have hAd_sub_mem : ∀ f : R0 O n, MvPowerSeries.constantCoeff f = 0 →
      PowerSeries.subst f ((PowerSeries.binomialSeries ℤ_[p] (s.γ' (tau v.1))).map φ) = 1 +
        PowerSeries.subst (PowerSeries.subst f ((PowerSeries.binomialSeries ℤ_[p] (s.γ' (frob v.1))).map φ) - 1) G := by
    intro f hf
    have hu : MvPowerSeries.constantCoeff
        (PowerSeries.subst f ((PowerSeries.binomialSeries ℤ_[p] (s.γ' (frob v.1))).map φ) - 1) = 0 := by
      obtain ⟨w, -, hw⟩ := binom_subst_sub_one φ (s.γ' (frob v.1)) hf
      rw [hw, map_mul, hf, zero_mul]
    have hus : PowerSeries.HasSubst
        (PowerSeries.subst f ((PowerSeries.binomialSeries ℤ_[p] (s.γ' (frob v.1))).map φ) - 1) :=
      PowerSeries.HasSubst.of_constantCoeff_zero hu
    rw [hc', ← binom_subst_comp φ c0 _ hf, ← binom_subst_comp φ _ (s.γ' (frob v.1)) hf,
      binom_subst_pow_char φ kk hu, add_sub_cancel_left]
    have e : PowerSeries.subst (PowerSeries.subst f ((PowerSeries.binomialSeries ℤ_[p] (s.γ' (frob v.1))).map φ) - 1) G =
        PowerSeries.subst ((PowerSeries.subst f ((PowerSeries.binomialSeries ℤ_[p] (s.γ' (frob v.1))).map φ) - 1) ^ (p ^ kk))
          ((PowerSeries.binomialSeries ℤ_[p] c0).map φ) - 1 := by
      show PowerSeries.subst _ (PowerSeries.subst _ _ - 1) = _
      rw [← PowerSeries.coe_substAlgHom hus, map_sub, map_one, PowerSeries.coe_substAlgHom hus,
        PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero hXN) hus]
      congr 2
      rw [← PowerSeries.coe_substAlgHom hus, map_pow, PowerSeries.coe_substAlgHom hus, PowerSeries.subst_X hus]
    rw [e]; ring
  by_cases hmix : 3 * D.N ≤ a + n
  swap
  ·
    have hfvX : ∀ x, fv (O := O) D a n M x = MvPowerSeries.X x := fun x => fv_eq_of_not_le_and_lt (fun h => hmix h.1)
    obtain ⟨e, hc, -, he⟩ := interp_nodes (m := n) G
      (fun x => PowerSeries.subst (MvPowerSeries.X x : R0 O n) ((PowerSeries.binomialSeries ℤ_[p] (s.γ' (frob v.1))).map φ) - 1)
      (fun x => by
        obtain ⟨w, -, hw⟩ := binom_subst_sub_one φ (s.γ' (frob v.1)) (MvPowerSeries.constantCoeff_X (R := ResidueField O) x)
        rw [hw, map_mul, MvPowerSeries.constantCoeff_X, zero_mul])
    refine ⟨e, fun i => by rw [hc]; exact hG _ (by have := i.2; omega), fun h => absurd hv h, fun x => ?_⟩
    have hx : a + x.1 < 3 * D.N := by have := x.2; omega
    simp only [hchr, kindOf_lt s hx, hfvX x]
    rw [hAd_sub_mem _ (MvPowerSeries.constantCoeff_X x), ← he x]
  ·
    have ht1 : 1 ≤ 3 * D.N - a := by omega
    have htn : 3 * D.N - a ≤ n := by omega
    have hQle : Q ≤ Q * (n + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
    let ι : Fin (3 * D.N - a - 1 + 1) → Fin (n + 1) := fun j => ⟨j.1, by have := j.2; omega⟩
    have hιF : ∀ j, a + (ι j).1 < 3 * D.N := fun j => by have := j.2; simp only [ι]; omega
    let uu : Fin (n + 1) → R0 O n := fun z => PowerSeries.subst (fv (O := O) D a n M z)
      ((PowerSeries.binomialSeries ℤ_[p] (kindOf s (a + z.1) (frob v.1))).map φ) - 1
    have huu0 : ∀ z, MvPowerSeries.constantCoeff (uu z) = 0 := by
      intro z
      obtain ⟨w, -, hw⟩ := binom_subst_sub_one φ (kindOf s (a + z.1) (frob v.1)) (hfv0 z)
      show MvPowerSeries.constantCoeff (PowerSeries.subst _ _ - 1) = 0
      rw [hw, map_mul, hfv0 z, zero_mul]
    obtain ⟨aa, haC, haD, haE⟩ := interp_nodes (m := 3 * D.N - a - 1) G (fun j => uu (ι j)) (fun j => huu0 _)
    have hFdvd : ∀ j, mix (O := O) D a n ^ M ∣ uu (ι j) := by
      intro j
      obtain ⟨w, -, hw⟩ := binom_subst_sub_one φ (kindOf s (a + (ι j).1) (frob v.1)) (hfv0 (ι j))
      show _ ∣ PowerSeries.subst _ _ - 1
      rw [hw, fv_eq_of_le_of_lt hmix (hιF j)]
      exact (dvd_mul_left _ _).mul_right _
    have haM : ∀ i, mix (O := O) D a n ^ M ∣ aa i := fun i =>
      haD i (hG _ (by have := i.2; omega)) _ hFdvd
    let Apol : Polynomial (R0 O n) := ∑ i : Fin (3 * D.N - a - 1 + 1), Polynomial.C (aa i) * Polynomial.X ^ i.1
    have hAeval : ∀ r, Apol.eval r = ∑ i : Fin (3 * D.N - a - 1 + 1), aa i * r ^ i.1 := by
      intro r; simp [Apol, Polynomial.eval_finsetSum]
    have hMeanInnerSubDegree : Apol.natDegree ≤ n := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
      refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
      have := i.2; omega
    have hAcc : ∀ l, MvPowerSeries.constantCoeff (Apol.coeff l) = 0 := by
      intro l
      simp only [Apol, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, map_sum]
      refine Finset.sum_eq_zero fun i _ => ?_
      split_ifs
      · rw [haC, hG _ (by have := i.2; omega)]
      · simp
    have hAdvd : ∀ r, mix (O := O) D a n ^ M ∣ Apol.eval r := by
      intro r; rw [hAeval]; exact Finset.dvd_sum fun i _ => (haM i).mul_right _
    have hq : p ^ (s.γ (frob v.1)).valuation ≤ Q :=
      Finset.single_le_sum (f := fun w => p ^ (s.γ (frob w)).valuation) (fun _ _ => Nat.zero_le _) hv
    set β0 : ℤ_[p] := ((PadicInt.unitCoeff hγφ : ℤ_[p]ˣ) : ℤ_[p]) with hβ0def
    have hβ : s.γ (frob v.1) = β0 * (p : ℤ_[p]) ^ (s.γ (frob v.1)).valuation := PadicInt.unitCoeff_spec hγφ
    have hβ0 : IsUnit β0 := Units.isUnit _
    have hqM : p ^ (s.γ (frob v.1)).valuation ≤ M := hq.trans (hQle.trans (le_trans (Nat.le_succ _) hM))
    have hqn : p ^ (s.γ (frob v.1)).valuation * n < M := by
      have h1 := Nat.mul_le_mul_right n hq
      have h2 := Nat.mul_le_mul_left Q (Nat.le_succ n)
      exact lt_of_le_of_lt (h1.trans h2) (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hM)
    have hXq : ∀ y : Fin (n + 1), MvPowerSeries.constantCoeff ((MvPowerSeries.X y : R0 O n) ^ (p ^ (s.γ (frob v.1)).valuation)) = 0 := by
      intro y
      rw [map_pow, MvPowerSeries.constantCoeff_X, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
    have hsecu : ∀ y : Fin (n + 1), ¬ a + y.1 < 3 * D.N → uu y =
        PowerSeries.subst ((MvPowerSeries.X y : R0 O n) ^ (p ^ (s.γ (frob v.1)).valuation))
          ((PowerSeries.binomialSeries ℤ_[p] β0).map φ) - 1 := by
      intro y hy
      show PowerSeries.subst _ _ - 1 = _
      rw [fv_eq_of_not_le_and_lt (fun h => hy h.2), kindOf_ge s hy]
      conv_lhs => rw [hβ]
      rw [binom_unit_form φ _ _ (MvPowerSeries.constantCoeff_X y)]
    have hD1 : ∀ y : Fin (n + 1), ¬ a + y.1 < 3 * D.N →
        uu y ∣ mix (O := O) D a n ^ (p ^ (s.γ (frob v.1)).valuation) := by
      intro y hy
      have h1 : uu y ∣ (MvPowerSeries.X y : R0 O n) ^ (p ^ (s.γ (frob v.1)).valuation) := by
        show PowerSeries.subst _ _ - 1 ∣ _
        rw [fv_eq_of_not_le_and_lt (fun h => hy h.2), kindOf_ge s hy]
        conv_lhs => rw [hβ]
        exact binom_pow_dvd φ hβ0 _ (MvPowerSeries.constantCoeff_X y)
      exact h1.trans (pow_dvd_pow_of_dvd (X_dvd_mix (by omega)) _)
    have hD2 : ∀ y y' : Fin (n + 1), ¬ a + y.1 < 3 * D.N → ¬ a + y'.1 < 3 * D.N → y ≠ y' →
        uu y - uu y' ∣ mix (O := O) D a n ^ (p ^ (s.γ (frob v.1)).valuation) := by
      intro y y' hy hy' hne
      rw [hsecu y hy, hsecu y' hy', sub_sub_sub_cancel_right]
      have h1 := binom_sub_dvd φ hβ0 (hXq y) (hXq y')
      rw [← sub_pow_char_pow] at h1
      exact h1.trans (pow_dvd_pow_of_dvd (sub_dvd_mix (by omega) (by omega) hne) _)
    have hD3 : ∀ x y : Fin (n + 1), a + x.1 < 3 * D.N → ¬ a + y.1 < 3 * D.N →
        uu y - uu x ∣ mix (O := O) D a n ^ (p ^ (s.γ (frob v.1)).valuation) := by
      intro x y hx hy
      obtain ⟨w, -, hw⟩ := binom_subst_sub_one φ (kindOf s (a + x.1) (frob v.1)) (hfv0 x)
      refine (sub_dvd_of (hD1 y hy)
        (t := mix (O := O) D a n ^ (M - p ^ (s.γ (frob v.1)).valuation) * (MvPowerSeries.X x * w)) ?_ ?_).trans (hD1 y hy)
      · show PowerSeries.subst _ _ - 1 = _
        rw [hw, fv_eq_of_le_of_lt hmix hx]
        have hsp : mix (O := O) D a n ^ M = mix (O := O) D a n ^ (p ^ (s.γ (frob v.1)).valuation) *
            mix (O := O) D a n ^ (M - p ^ (s.γ (frob v.1)).valuation) := by
          rw [← pow_add, Nat.add_sub_cancel' hqM]
        rw [hsp]; ring
      · rw [map_mul, map_mul, MvPowerSeries.constantCoeff_X, zero_mul, mul_zero]
    have hDy : ∀ y : Fin (n + 1), ¬ a + y.1 < 3 * D.N →
        ∏ z ∈ Finset.univ.erase y, (uu y - uu z) ∣ mix (O := O) D a n ^ (p ^ (s.γ (frob v.1)).valuation * n) := by
      intro y hy
      have := prod_dvd_pow (Finset.univ.erase y) (fun z => uu y - uu z) (mix (O := O) D a n) _ (fun z hz => by
        have hzy := Finset.ne_of_mem_erase hz
        by_cases hzF : a + z.1 < 3 * D.N
        · exact hD3 z y hzF hy
        · exact hD2 y z hy hzF (Ne.symm hzy))
      rwa [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at this
    have hex : ∀ y : Fin (n + 1), ∃ g : R0 O n, MvPowerSeries.constantCoeff g = 0 ∧
        (¬ a + y.1 < 3 * D.N → g * ∏ z ∈ Finset.univ.erase y, (uu y - uu z) = - Apol.eval (uu y)) := by
      intro y
      by_cases hy : a + y.1 < 3 * D.N
      · exact ⟨0, by simp, fun h => absurd hy h⟩
      obtain ⟨κ, hκ⟩ := hDy y hy
      obtain ⟨α, hα⟩ := hAdvd (uu y)
      refine ⟨-(κ * mix (O := O) D a n ^ (M - p ^ (s.γ (frob v.1)).valuation * n) * α), ?_, fun _ => ?_⟩
      · rw [map_neg, map_mul, map_mul, map_pow, cc_mix hmix, zero_pow (by omega), mul_zero, zero_mul, neg_zero]
      · have hsplit : mix (O := O) D a n ^ M = mix (O := O) D a n ^ (p ^ (s.γ (frob v.1)).valuation * n) *
            mix (O := O) D a n ^ (M - p ^ (s.γ (frob v.1)).valuation * n) := by
          rw [← pow_add, Nat.add_sub_cancel' hqn.le]
        rw [hα, hsplit, hκ]; ring
    choose γf hγcc hγf using hex
    have hw : ∀ x : Fin (n + 1), a + x.1 < 3 * D.N → Apol.eval (uu x) =
        PowerSeries.subst (fv (O := O) D a n M x) ((PowerSeries.binomialSeries ℤ_[p] (kindOf s (a + x.1) (tau v.1))).map φ) - 1 := by
      intro x hx
      rw [hAeval]
      have h1 := haE ⟨x.1, by omega⟩
      refine h1.trans ?_
      show PowerSeries.subst (PowerSeries.subst (fv (O := O) D a n M x)
        ((PowerSeries.binomialSeries ℤ_[p] (kindOf s (a + x.1) (frob v.1))).map φ) - 1) G = _
      rw [kindOf_lt s hx, hAd_sub_mem _ (hfv0 x)]; ring
    have hw0 : ∀ y : Fin (n + 1), ¬ a + y.1 < 3 * D.N → PowerSeries.subst (fv (O := O) D a n M y)
        ((PowerSeries.binomialSeries ℤ_[p] (kindOf s (a + y.1) (tau v.1))).map φ) - 1 = 0 := by
      intro y hy; rw [hsec y hy, sub_self]
    obtain ⟨P, hPdeg, hPcoeff, hPeval⟩ := lagrange_fix uu
      (fun z => PowerSeries.subst (fv (O := O) D a n M z) ((PowerSeries.binomialSeries ℤ_[p] (kindOf s (a + z.1) (tau v.1))).map φ) - 1)
      (fun z => a + z.1 < 3 * D.N) Apol hMeanInnerSubDegree hw hw0 γf hγf
    refine ⟨fun i => P.coeff i.1, fun i => ?_, fun h => absurd hv h, fun x => ?_⟩
    · show MvPowerSeries.constantCoeff (P.coeff i.1) = 0
      rw [hPcoeff, map_add, hAcc, zero_add, map_sum]
      exact Finset.sum_eq_zero fun y _ => by rw [map_mul, hγcc, zero_mul]
    · have h1 := hPeval x
      rw [eval_eq_fin_sum P hPdeg] at h1
      simp only [hchr]
      show _ = 1 + ∑ i : Fin (n + 1), P.coeff i.1 * uu x ^ i.1
      rw [h1]; ring

end ArtinAllFieldsProofs.GrowthAtP
end
end

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}

theorem exists_M (s : Seeds D)
    (h : ∀ v : D.K.Prime, v.place ∈ A.set → s.γ (frob v) ≠ 0 ∧ s.γ' (frob v) ≠ 0 ∧ s.γ₁ (frob v) ≠ 0) (a n : ℕ) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ v : TamePrime D.K, ∃ e : Fin (n + 1) → R0 O n, (∀ i, MvPowerSeries.constantCoeff (e i) = 0) ∧
      (v.1 ∉ s.S.primes → e = 0) ∧ ∀ x, chr O (kindOf s (a + x.1) (tau v.1)) (fv D a n M x) =
        1 + ∑ i, e i * (chr O (kindOf s (a + x.1) (frob v.1)) (fv D a n M x) - 1) ^ i.1 :=
  exists_M_main s a n

end ArtinAllFieldsProofs.GrowthAtP
end
end
