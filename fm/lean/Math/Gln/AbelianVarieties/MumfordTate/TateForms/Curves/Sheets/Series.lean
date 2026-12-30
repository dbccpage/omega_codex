import Gln.AbelianVarieties.MumfordTate.TateForms.Curves.Sheets.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.SizeInTower

noncomputable section
namespace MumfordTateTateForms.LU
open MumfordTateTateForms.LG

section gen
variable {S : Type} [CommRing S] {Z : ℕ → S → Prop} {n : ℕ}

def SeriesCoefficientsSized (Z : ℕ → S → Prop) (m : Fin n →₀ ℕ) (s : ℕ) (P : MvPowerSeries (Fin n) S) : Prop :=
  ∀ β ≤ m, Z s (MvPowerSeries.coeff β P)

theorem seriesCoefficientsSized_mono (h : IsSz Z) {m : Fin n →₀ ℕ} {s s' : ℕ} {P : MvPowerSeries (Fin n) S}
    (hP : SeriesCoefficientsSized Z m s P) (hs : s ≤ s') : SeriesCoefficientsSized Z m s' P := fun β hβ => h.mono (hP β hβ) hs

theorem seriesCoefficientsSized_one (h : IsSz Z) (m : Fin n →₀ ℕ) : SeriesCoefficientsSized Z m 0 (1 : MvPowerSeries (Fin n) S) := by
  intro β _
  rw [MvPowerSeries.coeff_one]
  split_ifs
  · exact h.one
  · exact h.zero 0

theorem seriesCoefficientsSized_C (h : IsSz Z) (m : Fin n →₀ ℕ) {s : ℕ} {x : S} (hx : Z s x) :
    SeriesCoefficientsSized Z m s (MvPowerSeries.C x) := by
  intro β _
  rw [MvPowerSeries.coeff_C]
  split_ifs
  · exact hx
  · exact h.zero s

theorem sized_zsmul_of_abs_le_two_pow (h : IsSz Z) {s k : ℕ} {x : S} (hx : Z s x) (c : ℤ) (hc : |c| ≤ 2 ^ k) :
    Z (s + k) (c • x) := by
  have := h.sum ({()} : Finset Unit) (fun _ => c) (fun _ => x) s k (fun _ _ => hx) (by simpa using hc)
  simpa using this

theorem seriesCoefficientsSized_mul (h : IsSz Z) {m : Fin n →₀ ℕ} {k s s' : ℕ}
    (hk : ∀ β ≤ m, (Finset.HasAntidiagonal.antidiagonal β).card ≤ 2 ^ k) {P Q : MvPowerSeries (Fin n) S}
    (hP : SeriesCoefficientsSized Z m s P) (hQ : SeriesCoefficientsSized Z m s' Q) : SeriesCoefficientsSized Z m (s + s' + k) (P * Q) := by
  intro β hβ
  rw [MvPowerSeries.coeff_mul]
  refine h.sum' _ _ _ _ (fun p hp => ?_) (hk β hβ)
  have hp' := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  have h1 : p.1 ≤ β := by rw [← hp']; exact le_self_add
  have h2 : p.2 ≤ β := by rw [← hp']; exact le_add_self
  exact h.mul (hP _ (h1.trans hβ)) (hQ _ (h2.trans hβ))

theorem seriesCoefficientsSized_pow (h : IsSz Z) {m : Fin n →₀ ℕ} {k s : ℕ}
    (hk : ∀ β ≤ m, (Finset.HasAntidiagonal.antidiagonal β).card ≤ 2 ^ k) {P : MvPowerSeries (Fin n) S}
    (hP : SeriesCoefficientsSized Z m s P) (j : ℕ) : SeriesCoefficientsSized Z m (j * (s + k)) (P ^ j) := by
  induction j with
  | zero => simpa using seriesCoefficientsSized_one h m
  | succ j ih =>
    rw [pow_succ]
    exact seriesCoefficientsSized_mono h (seriesCoefficientsSized_mul h hk ih hP) (le_of_eq (by ring))

theorem seriesCoefficientsSized_prod (h : IsSz Z) {m : Fin n →₀ ℕ} {k : ℕ}
    (hk : ∀ β ≤ m, (Finset.HasAntidiagonal.antidiagonal β).card ≤ 2 ^ k) {J : Type} (A : Finset J) (s : J → ℕ)
    (P : J → MvPowerSeries (Fin n) S) (hP : ∀ j ∈ A, SeriesCoefficientsSized Z m (s j) (P j)) :
    SeriesCoefficientsSized Z m (∑ j ∈ A, (s j + k)) (∏ j ∈ A, P j) := by
  induction A using Finset.cons_induction with
  | empty => simpa using seriesCoefficientsSized_one h m
  | cons a B ha ih =>
    rw [Finset.sum_cons, Finset.prod_cons]
    exact seriesCoefficientsSized_mono h (seriesCoefficientsSized_mul h hk (hP a (by simp)) (ih fun j hj => hP j (by simp [hj])))
      (le_of_eq (by ring))

theorem coeff_mul_congr_of_coeff_eq {R : Type} [CommRing R] {m : Fin n →₀ ℕ} {P P' : MvPowerSeries (Fin n) R}
    (H : ∀ β ≤ m, MvPowerSeries.coeff β P = MvPowerSeries.coeff β P') (Q : MvPowerSeries (Fin n) R) :
    MvPowerSeries.coeff m (P * Q) = MvPowerSeries.coeff m (P' * Q) := by
  rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  rw [H p.1 (by rw [← hp']; exact le_self_add)]

theorem mvPowerSeries_coeff_of_fun {R : Type} [CommRing R] (g : (Fin n →₀ ℕ) → R) (β : Fin n →₀ ℕ) :
    MvPowerSeries.coeff β (g : MvPowerSeries (Fin n) R) = g β := rfl

end gen

theorem card_antidiagonal_le_succ_pow {n M : ℕ} {m : Fin n →₀ ℕ} (hm : ∀ i, m i ≤ M) (β : Fin n →₀ ℕ) (hβ : β ≤ m) :
    (Finset.HasAntidiagonal.antidiagonal β).card ≤ (M + 1) ^ n := by
  have hb : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal β, ∀ i, p.1 i < M + 1 := fun p hp i => by
    have hp' := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    have h1 : p.1 ≤ β := by rw [← hp']; exact le_self_add
    have := (Finsupp.le_def.1 h1 i).trans ((Finsupp.le_def.1 hβ i).trans (hm i))
    omega
  calc (Finset.HasAntidiagonal.antidiagonal β).card ≤ (Finset.univ : Finset (Fin n → Fin (M + 1))).card := by
        refine Finset.card_le_card_of_injOn
          (fun p i => if hi : p.1 i < M + 1 then (⟨p.1 i, hi⟩ : Fin (M + 1)) else 0)
          (fun _ _ => Finset.mem_univ _) ?_
        intro p hp q hq hpq
        have hp1 : p ∈ Finset.HasAntidiagonal.antidiagonal β := Finset.mem_coe.1 hp
        have hq1 : q ∈ Finset.HasAntidiagonal.antidiagonal β := Finset.mem_coe.1 hq
        have h1 : p.1 = q.1 := by
          ext i
          have := congrFun hpq i
          simpa [hb p hp1 i, hb q hq1 i] using this
        have hp' := Finset.HasAntidiagonal.mem_antidiagonal.1 hp1
        have hq' := Finset.HasAntidiagonal.mem_antidiagonal.1 hq1
        refine Prod.ext h1 ?_
        rw [h1] at hp'
        exact add_left_cancel (hp'.trans hq'.symm)
    _ = (M + 1) ^ n := by simp

def SheetSeriesIndex (n M : ℕ) : ℕ := if M = 0 then 0 else n * (Nat.log 2 (M + 2) + 1)

theorem succ_le_two_pow_log_add_two_succ (M : ℕ) : M + 1 ≤ 2 ^ (Nat.log 2 (M + 2) + 1) := by
  have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (M + 2)
  simp only [Nat.succ_eq_add_one] at this
  omega

theorem succ_pow_le_two_pow_countExponent (n M : ℕ) : (M + 1) ^ n ≤ 2 ^ SheetSeriesIndex n M := by
  unfold SheetSeriesIndex
  split_ifs with hM
  · subst hM; simp
  · calc (M + 1) ^ n ≤ (2 ^ (Nat.log 2 (M + 2) + 1)) ^ n := Nat.pow_le_pow_left (succ_le_two_pow_log_add_two_succ M) n
      _ = 2 ^ (n * (Nat.log 2 (M + 2) + 1)) := by rw [← pow_mul, mul_comm]

theorem countExponent_le_mul_mul_log_succ (n M : ℕ) : SheetSeriesIndex n M ≤ n * (M * (Nat.log 2 (M + 2) + 1)) := by
  unfold SheetSeriesIndex
  split_ifs with hM
  · exact Nat.zero_le _
  · have : 1 ≤ M := by omega
    have := Nat.mul_le_mul_left (n * (Nat.log 2 (M + 2) + 1)) this
    nlinarith

theorem countExponent_le_mul_log_succ (n M : ℕ) : SheetSeriesIndex n M ≤ n * (Nat.log 2 (M + 2) + 1) := by
  unfold SheetSeriesIndex
  split_ifs <;> omega

theorem factorial_pow_le_two_pow_mul_log (n M : ℕ) : M.factorial ^ n ≤ 2 ^ (n * (M * (Nat.log 2 (M + 2) + 1))) := by
  calc M.factorial ^ n ≤ (M ^ M) ^ n := Nat.pow_le_pow_left (Nat.factorial_le_pow M) n
    _ ≤ ((2 ^ (Nat.log 2 (M + 2) + 1)) ^ M) ^ n :=
        Nat.pow_le_pow_left (Nat.pow_le_pow_left (by have := succ_le_two_pow_log_add_two_succ M; omega) M) n
    _ = 2 ^ (n * (M * (Nat.log 2 (M + 2) + 1))) := by rw [← pow_mul, ← pow_mul]; congr 1; ring

theorem mul_mul_succ_le_two_mul_mul_mul {n M L : ℕ} (hL : 1 ≤ L) : n * (M * (L + 1)) ≤ 2 * (n * (M * L)) := by
  have := Nat.mul_le_mul_left (n * M) hL
  nlinarith

theorem power_size_le_add_six_mul {a t s M L n k : ℕ} (hL : 1 ≤ L) (ha : a ≤ M) (hat : t * a ≤ s)
    (hk : k ≤ n * (M * (L + 1))) (hk2 : k ≤ n * (L + 1)) :
    a * (t + (L + 1) + 1 + k) + k + k ≤ s + 6 * (n + 1) * (M * L) := by
  have h6 := mul_mul_succ_le_two_mul_mul_mul (n := n) (M := M) hL
  have h1 : a * (L + 2) ≤ M * (L + 2) := Nat.mul_le_mul_right _ ha
  have h2 : a * k ≤ M * (n * (L + 1)) := Nat.mul_le_mul ha hk2
  have h5 : M * 1 ≤ M * L := Nat.mul_le_mul_left _ hL
  have h3 : M * (L + 2) ≤ 3 * (M * L) := by nlinarith
  have h4 : M * (n * (L + 1)) ≤ 2 * (n * (M * L)) := by
    have := mul_mul_succ_le_two_mul_mul_mul (n := n) (M := M) hL; nlinarith
  nlinarith

theorem product_size_le_six_mul {c s M L n k kA S : ℕ} (hS : S ≤ c * (s + 6 * (n + 1) * (M * L)))
    (hkA : kA ≤ 2 * (n * (M * L))) (hk : k ≤ 2 * (n * (M * L))) :
    s + kA + S + k ≤ 6 * (c + 1) * (n + 1) * (s + M * L) := by
  have := Nat.zero_le (c * n * s)
  have := Nat.zero_le (c * n * (M * L))
  have := Nat.zero_le (c * (M * L))
  have := Nat.zero_le (n * s)
  have := Nat.zero_le (c * s)
  nlinarith

theorem sum_size_le_six_mul {c s M L n kA S : ℕ} (hS : S ≤ c * s) (hkA : kA ≤ 2 * (n * (M * L))) :
    S + kA ≤ 6 * (c + 1) * (n + 1) * (s + M * L) := by
  have := Nat.zero_le (c * n * s)
  have := Nat.zero_le (c * n * (M * L))
  have := Nat.zero_le (c * (M * L))
  have := Nat.zero_le (n * s)
  have := Nat.zero_le (M * L)
  nlinarith

section tow
variable {K₀ : IntermediateField ℚ ℂ} {n g N : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}

open Classical in
def TowerElementSeries (X : Tow Φ K N) (M : ℕ) (m : Fin n →₀ ℕ) (F : X.S) : MvPowerSeries (Fin n) X.S :=
  fun β => if β ≤ m then (((M.factorial ^ n / ∏ i, (β i).factorial : ℕ) : ℤ) • X.D β F) else 0

def TowerCoefficientSeries (X : Tow Φ K N) (f : (Fin n →₀ ℕ) → X.S) (c : ℕ) (d : X.S) : MvPowerSeries (Fin n) X.S :=
  (id f : MvPowerSeries (Fin n) X.S) + MvPowerSeries.C ((c : ℤ) • d)

theorem coeff_scaledDerivativeSeries (X : Tow Φ K N) (M : ℕ) (m : Fin n →₀ ℕ) (F : X.S) (β : Fin n →₀ ℕ) (hβ : β ≤ m) :
    MvPowerSeries.coeff β (TowerElementSeries X M m F) =
      (((M.factorial ^ n / ∏ i, (β i).factorial : ℕ) : ℤ) • X.D β F) := by
  exact if_pos hβ

theorem coeff_seriesAddConstant (X : Tow Φ K N) (f : (Fin n →₀ ℕ) → X.S) (c : ℕ) (d : X.S) (β : Fin n →₀ ℕ) :
    MvPowerSeries.coeff β (TowerCoefficientSeries X f c d) = f β + if β = 0 then (c : ℤ) • d else 0 := by
  rw [TowerCoefficientSeries, LinearMap.map_add, MvPowerSeries.coeff_C]
  rfl

end tow

theorem oSer : SeriesProductCoefficients := by
  intro K₀ n g l _ Φ K hF hK hfin _ Ax _
  have hS : Std Φ K l := ⟨hF, hK, hfin⟩
  refine ⟨6 * (Fintype.card Ax + 1) * (n + 1), ?_⟩
  intro N X p _ φ M s t a d w ha hd hw
  classical
  have h := X.isSz hS
  choose f hf using hw
  have hdu : ∀ u, d.1 ∈ RegK Φ K ∧ X.HasIntegralSize t d := fun u => (hf u 0).1 d (by simp)
  have hfu : ∀ u β, (f u β).1 ∈ RegK Φ K ∧ X.HasIntegralSize t (f u β) := fun u β => (hf u β).1 (f u β) (by simp)
  have hL1 : 1 ≤ Nat.log 2 (M + 2) := Nat.log_pos (by norm_num) (by omega)
  have hkA := mul_mul_succ_le_two_mul_mul_mul (n := n) (M := M) hL1
  have hfac := factorial_pow_le_two_pow_mul_log n M
  refine ⟨((M.factorial ^ n : ℕ) : ℤ) • ∏ u, d ^ a u, ?_, ?_, ?_, ?_⟩
  · have : ((M.factorial ^ n : ℕ) : ℤ) • ∏ u, d ^ a u ∈ (RegK Φ K).comap X.S.subtype :=
      zsmul_mem (prod_mem fun u _ => pow_mem (Subring.mem_comap.2 (hdu u).1) _) _
    exact Subring.mem_comap.1 this
  · have h1 := h.prod Finset.univ (fun u => t * a u) _ fun u _ => h.pow (hdu u).2 (a u)
    have h2 := sized_zsmul_of_abs_le_two_pow h h1 ((M.factorial ^ n : ℕ) : ℤ) (k := n * (M * (Nat.log 2 (M + 2) + 1)))
      (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hfac)
    refine h.mono h2 (sum_size_le_six_mul ?_ hkA)
    have := Finset.sum_le_card_nsmul Finset.univ (fun u => t * a u) s fun u _ => (ha u).2
    simpa using this
  · rw [map_zsmul, map_prod, zsmul_eq_mul, Int.cast_natCast]
    exact mul_ne_zero (Nat.cast_ne_zero.2 (pow_ne_zero _ (Nat.factorial_ne_zero M)))
      (Finset.prod_ne_zero_iff.2 fun u _ => by rw [map_pow]; exact pow_ne_zero _ hd)
  intro F m c e hm hce hF
  have hk' : ∀ β ≤ m, (Finset.HasAntidiagonal.antidiagonal β).card ≤ 2 ^ SheetSeriesIndex n M :=
    fun β hβ => (card_antidiagonal_le_succ_pow hm β hβ).trans (succ_pow_le_two_pow_countExponent n M)
  have hdvd : ∀ β ≤ m, ∏ i, (β i).factorial ∣ M.factorial ^ n := fun β hβ => by
    have : ∏ i : Fin n, (β i).factorial ∣ ∏ _i : Fin n, M.factorial :=
      Finset.prod_dvd_prod_of_dvd _ _ fun i _ =>
        Nat.factorial_dvd_factorial ((Finsupp.le_def.1 hβ i).trans (hm i))
    simpa using this
  refine ⟨MvPowerSeries.coeff m (TowerElementSeries X M m F *
    ∏ u, (TowerCoefficientSeries X (f u) (c u) d ^ e u * MvPowerSeries.C d ^ (a u - e u))), ?_, ?_⟩
  · have hA : SeriesCoefficientsSized X.HasIntegralSize m (s + n * (M * (Nat.log 2 (M + 2) + 1))) (TowerElementSeries X M m F) := by
      intro β hβ
      rw [coeff_scaledDerivativeSeries X M m F β hβ]
      exact sized_zsmul_of_abs_le_two_pow h (hF β hβ) _ (by
        rw [abs_of_nonneg (by positivity)]; exact_mod_cast (Nat.div_le_self _ _).trans hfac)
    have hW : ∀ u, SeriesCoefficientsSized X.HasIntegralSize m (t + (Nat.log 2 (M + 2) + 1) + 1) (TowerCoefficientSeries X (f u) (c u) d) := by
      intro u β _
      have h1 := h.mono (hfu u β).2 (by omega : t ≤ t + (Nat.log 2 (M + 2) + 1))
      have h2 := sized_zsmul_of_abs_le_two_pow h (hdu u).2 ((c u : ℕ) : ℤ) (k := Nat.log 2 (M + 2) + 1) (by
        rw [abs_of_nonneg (by positivity)]
        have := succ_le_two_pow_log_add_two_succ M; have := (hce u).1; have := (ha u).1
        exact_mod_cast (show c u ≤ 2 ^ (Nat.log 2 (M + 2) + 1) by omega))
      rw [coeff_seriesAddConstant]
      split_ifs
      · exact h.add h1 h2
      · simpa using h.add h1 (h.zero _)
    have hU : ∀ u ∈ Finset.univ, SeriesCoefficientsSized X.HasIntegralSize m
        (a u * (t + (Nat.log 2 (M + 2) + 1) + 1 + SheetSeriesIndex n M) + SheetSeriesIndex n M)
        (TowerCoefficientSeries X (f u) (c u) d ^ e u * MvPowerSeries.C d ^ (a u - e u)) := by
      intro u _
      refine seriesCoefficientsSized_mono h (seriesCoefficientsSized_mul h hk' (seriesCoefficientsSized_pow h hk' (hW u) (e u))
        (seriesCoefficientsSized_pow h hk' (seriesCoefficientsSized_C h m (hdu u).2) (a u - e u))) ?_
      have he := (hce u).2
      calc e u * (t + (Nat.log 2 (M + 2) + 1) + 1 + SheetSeriesIndex n M) + (a u - e u) * (t + SheetSeriesIndex n M)
            + SheetSeriesIndex n M
          ≤ e u * (t + (Nat.log 2 (M + 2) + 1) + 1 + SheetSeriesIndex n M)
            + (a u - e u) * (t + (Nat.log 2 (M + 2) + 1) + 1 + SheetSeriesIndex n M) + SheetSeriesIndex n M := by
            gcongr <;> omega
        _ = _ := by rw [← add_mul, Nat.add_sub_cancel' he]
    have hT := seriesCoefficientsSized_mul h hk' hA (seriesCoefficientsSized_prod h hk' Finset.univ _ _ hU)
    refine h.mono (hT m le_rfl) (product_size_le_six_mul ?_ hkA ((countExponent_le_mul_mul_log_succ n M).trans hkA))
    have := Finset.sum_le_card_nsmul Finset.univ _ _ fun u _ =>
      power_size_le_add_six_mul hL1 (ha u).1 (ha u).2 (countExponent_le_mul_mul_log_succ n M) (countExponent_le_mul_log_succ n M)
    simpa using this
  intro σ
  have hfix : ∀ x : X.S, x.1 ∈ RegK Φ K → σ.1 x = x := fun x hx => (X.fixed x).2 hx σ.1 σ.2
  obtain ⟨ψ, hψ⟩ : ∃ ψ : X.S →+* ℂ_[p], ∀ x, ψ x = φ (σ.1 x) := ⟨φ.comp σ.1.toRingHom, fun x => rfl⟩
  have hA' : ∀ β ≤ m, MvPowerSeries.coeff β (MvPowerSeries.map ψ (TowerElementSeries X M m F)) =
      MvPowerSeries.coeff β (MvPowerSeries.C ((M.factorial ^ n : ℕ) : ℂ_[p]) * towerPadicTaylorSeries X φ (σ.1 F)) := by
    intro β hβ
    rw [MvPowerSeries.coeff_map, coeff_scaledDerivativeSeries X M m F β hβ, MvPowerSeries.coeff_C_mul, hψ, map_zsmul,
      show σ.1 (X.D β F) = X.D β (σ.1 F) from Subtype.ext (X.comm σ β F), map_zsmul,
      show MvPowerSeries.coeff β (towerPadicTaylorSeries X φ (σ.1 F)) =
        φ (X.D β (σ.1 F)) / ((∏ i, (β i).factorial : ℕ) : ℂ_[p]) from rfl,
      zsmul_eq_mul, Int.cast_natCast, Nat.cast_div (hdvd β hβ)
        (Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => Nat.factorial_ne_zero _))]
    ring
  have hU' : ∀ u, MvPowerSeries.map ψ (TowerCoefficientSeries X (f u) (c u) d ^ e u * MvPowerSeries.C d ^ (a u - e u)) =
      MvPowerSeries.C (φ d ^ a u) * (w u + (c u : PadicPowerSeries n p)) ^ e u := by
    intro u
    have hW : MvPowerSeries.map ψ (TowerCoefficientSeries X (f u) (c u) d) =
        MvPowerSeries.C (φ d) * (w u + (c u : PadicPowerSeries n p)) := by
      ext β
      rw [MvPowerSeries.coeff_map, coeff_seriesAddConstant, MvPowerSeries.coeff_C_mul, map_add ψ, LinearMap.map_add,
        ← map_natCast (MvPowerSeries.C (σ := Fin n) (R := ℂ_[p])) (c u), MvPowerSeries.coeff_C,
        hψ (f u β), hfix _ (hfu u β).1, ← (hf u β).2]
      split_ifs
      · rw [hψ, map_zsmul, hfix _ (hdu u).1, map_zsmul, zsmul_eq_mul, Int.cast_natCast]; ring
      · simp
    rw [map_mul (MvPowerSeries.map ψ), map_pow (MvPowerSeries.map ψ), map_pow (MvPowerSeries.map ψ), hW,
      MvPowerSeries.map_C, hψ d, hfix _ (hdu u).1, map_pow (MvPowerSeries.C (σ := Fin n) (R := ℂ_[p])),
      mul_pow, mul_right_comm, ← pow_add, Nat.add_sub_cancel' (hce u).2]
  have hL : φ (σ.1 (MvPowerSeries.coeff m (TowerElementSeries X M m F *
      ∏ u, (TowerCoefficientSeries X (f u) (c u) d ^ e u * MvPowerSeries.C d ^ (a u - e u))))) =
      (∏ u, φ d ^ a u) * (((M.factorial ^ n : ℕ) : ℂ_[p]) *
        MvPowerSeries.coeff m (towerPadicTaylorSeries X φ (σ.1 F) * ∏ u, (w u + (c u : PadicPowerSeries n p)) ^ e u)) := by
    rw [← hψ, ← MvPowerSeries.coeff_map, map_mul (MvPowerSeries.map ψ), map_prod (MvPowerSeries.map ψ)]
    simp_rw [hU']
    rw [Finset.prod_mul_distrib, ← map_prod (MvPowerSeries.C (σ := Fin n) (R := ℂ_[p])),
      mul_left_comm (MvPowerSeries.map ψ (TowerElementSeries X M m F)), MvPowerSeries.coeff_C_mul, coeff_mul_congr_of_coeff_eq hA',
      mul_assoc, MvPowerSeries.coeff_C_mul]
  rw [hL, map_zsmul, map_prod, zsmul_eq_mul, Int.cast_natCast]
  simp only [map_pow]
  ring

end MumfordTateTateForms.LU
