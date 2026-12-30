import Gln.ArtinConjecture.GaloisFields.LFunctions.BiasBounds.Involution
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.BiasLengthSymmetrySize
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies

section series
variable {P : Places} (hb : ∀ p : P.P, bar (bar p) = p)

def sg (μ : P.P →₀ ℕ) : P.P →₀ ℕ := Finsupp.equivMapDomain (Function.Involutive.toPerm bar hb) μ

theorem barReindex_apply (μ : P.P →₀ ℕ) (p : P.P) : sg hb μ p = μ (bar p) := rfl

theorem barReindex_barReindex (μ : P.P →₀ ℕ) : sg hb (sg hb μ) = μ := by
  ext p; simp [barReindex_apply, hb]

theorem barReindex_add (μ ν : P.P →₀ ℕ) : sg hb (μ + ν) = sg hb μ + sg hb ν := by
  ext p; simp [barReindex_apply]

theorem barMap_single (p : P.P) (k : ℕ) : sg hb (Finsupp.single p k) = Finsupp.single (bar p) k :=
  Finsupp.equivMapDomain_single _ _ _

theorem barReindex_eq_iff (μ ν : P.P →₀ ℕ) : sg hb μ = ν ↔ μ = sg hb ν :=
  ⟨fun h => by rw [← h, barReindex_barReindex], fun h => by rw [h, barReindex_barReindex]⟩

theorem barReindex_prod {M : Type} [CommMonoid M] (μ : P.P →₀ ℕ) (h : P.P → ℕ → M) :
    (sg hb μ).prod h = μ.prod fun p k => h (bar p) k := by
  simp only [sg, Finsupp.equivMapDomain_eq_mapDomain]
  exact Finsupp.prod_mapDomain_index_inj (Equiv.injective _)

theorem len_barMap (hn : ∀ p : P.P, nm (bar p) = nm p) (μ : P.P →₀ ℕ) : len (sg hb μ) = len μ := by
  simp only [len, barReindex_prod, hn]

theorem barReindex_sum (μ : P.P →₀ ℕ) : (sg hb μ).sum (fun _ k => k) = μ.sum fun _ k => k := by
  simp only [sg, Finsupp.equivMapDomain_eq_mapDomain]
  exact Finsupp.sum_mapDomain_index_inj (Equiv.injective _)

include hb in
theorem mem_support_sg (μ : P.P →₀ ℕ) (p : P.P) : p ∈ (sg hb μ).support ↔ bar p ∈ μ.support := by
  simp [barReindex_apply]

theorem conj_lin₂ (l : P.P → ℂ) (hl : ∀ p, l (bar p) = conj (l p)) (μ : P.P →₀ ℕ) :
    conj (lin l μ) = lin l (sg hb μ) := by
  unfold lin
  rw [map_sum]
  refine Finset.sum_nbij' bar bar ?_ ?_ (fun p _ => hb p) (fun p _ => hb p) ?_
  · intro p hp; simpa [mem_support_sg hb, hb] using hp
  · intro p hp; simpa [mem_support_sg hb] using hp
  · intro p _
    simp only [barReindex_eq_iff, barMap_single, hb, hl]
    split <;> simp

theorem conj_quad (μ : P.P →₀ ℕ) : conj (quad (R := ℂ) μ) = quad (R := ℂ) (sg hb μ) := by
  unfold quad
  rw [map_sum]
  refine Finset.sum_nbij' bar bar ?_ ?_ (fun p _ => hb p) (fun p _ => hb p) ?_
  · intro p hp; simpa [mem_support_sg hb, hb] using hp
  · intro p hp; simpa [mem_support_sg hb] using hp
  · intro p _
    simp only [barReindex_eq_iff, barReindex_add, barMap_single, hb]
    split <;> simp

theorem conj_coeff_pow (L : MvPowerSeries P.P ℂ)
    (h : ∀ μ, conj (MvPowerSeries.coeff μ L) = MvPowerSeries.coeff (sg hb μ) L) :
    ∀ (k : ℕ) μ, conj (MvPowerSeries.coeff μ (L ^ k)) = MvPowerSeries.coeff (sg hb μ) (L ^ k) := by
  intro k
  induction k with
  | zero =>
    intro μ
    simp only [pow_zero, MvPowerSeries.coeff_one, barReindex_eq_iff]
    have : sg hb (0 : P.P →₀ ℕ) = 0 := by ext p; simp [barReindex_apply]
    rw [this]
    split <;> simp
  | succ k ih =>
    intro μ
    simp only [pow_succ, MvPowerSeries.coeff_mul, map_sum, map_mul, ih, h]
    refine Finset.sum_nbij' (fun x => (sg hb x.1, sg hb x.2)) (fun x => (sg hb x.1, sg hb x.2)) ?_ ?_
      (fun x _ => by simp [barReindex_barReindex]) (fun x _ => by simp [barReindex_barReindex]) (fun _ _ => rfl)
    · intro x hx
      simp at hx ⊢
      rw [← barReindex_add, hx]
    · intro x hx
      simp at hx ⊢
      rw [← barReindex_add, hx, barReindex_barReindex]

theorem conj_coeff_quadraticExpSeries (l : P.P → ℂ) (hl : ∀ p, l (bar p) = conj (l p)) (μ : P.P →₀ ℕ) :
    conj (MvPowerSeries.coeff μ (QuadraticExpSeries l)) = MvPowerSeries.coeff (sg hb μ) (QuadraticExpSeries l) := by
  have hL : ∀ ν, conj (MvPowerSeries.coeff ν (lin l - (1 / 2 : ℂ) • quad)) =
      MvPowerSeries.coeff (sg hb ν) (lin l - (1 / 2 : ℂ) • quad) := by
    intro ν
    show conj (lin l ν - (1 / 2 : ℂ) * quad (R := ℂ) ν) = lin l (sg hb ν) - (1 / 2 : ℂ) * quad (R := ℂ) (sg hb ν)
    simp [map_sub, map_ofNat, conj_lin₂ hb l hl, conj_quad hb]
  show conj (powerSeriesExp (lin l - (1 / 2 : ℂ) • quad) μ) = powerSeriesExp (lin l - (1 / 2 : ℂ) • quad) (sg hb μ)
  unfold powerSeriesExp
  simp only [map_sum, barReindex_sum, smul_eq_mul, map_mul, map_inv₀, map_natCast, conj_coeff_pow hb _ hL]

end series

variable {B : Base} {c : Consts} {W : TowerWithFamilies B}

def cc (W : TowerWithFamilies B) (cf : List (Ptc B)) (Y : ℝ) (μ : B.P →₀ ℕ) : ℂ :=
  (η₀ (Real.log (len μ / Y)) : ℂ) * mono (W.J cf) μ

theorem short_finite (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (ax : W.Ax c) (Y : ℝ) : {μ : B.P →₀ ℕ | (len μ : ℝ) ≤ Y}.Finite :=
  ((hM B.toPlaces ax.pl).2.1 Y).2

def short (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (ax : W.Ax c) (Y : ℝ) : Finset (B.P →₀ ℕ) := (short_finite hM ax (3 * Y)).toFinset

theorem eta_zero {m Y : ℝ} (hY : 0 < Y) (h : 3 * Y < m) : η₀ (Real.log (m / Y)) = 0 := by
  have h3 : 3 < m / Y := by rwa [lt_div_iff₀ hY]
  have : 1 ≤ Real.log (m / Y) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

theorem cutV_eq_sum (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (ax : W.Ax c) (hC : ArtinGalois.MeanValueIntermediateSteps.LengthTruncationCompatibility) (i : W.Fam) (cf : List (Ptc B)) {Y : ℝ} (hY : 0 < Y)
    (z : W.Pt i) :
    ArtinGalois.LabelledConfigurationBounds.lengthTruncationV W i cf Y z = ∑ μ ∈ short hM ax Y, cc W cf Y μ * MvPowerSeries.coeff μ (W.V i) z := by
  rw [hC B c W ax i cf Y hY, cut]
  rw [finsum_eq_sum_of_support_subset (s := short hM ax Y)]
  · simp [cc, Finset.sum_apply]
  · intro μ hμ
    simp only [short, Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
    by_contra hc
    rw [not_le] at hc
    exact hμ (by simp [eta_zero hY hc])

theorem mono_line (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (ax : W.Ax c) (i : W.Fam) (σ : ℝ) (μ : B.P →₀ ℕ) :
    ArtinGalois.MeanValueSeriesProperties.ContinuousOnLine W c i σ fun cf => mono (W.J cf) μ := fun k π hπ =>
  continuous_finsetProd _ fun p _ => (J_line hM ax i σ p k π hπ).pow _

theorem cc_line (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (ax : W.Ax c) (i : W.Fam) (σ : ℝ) (Y : ℝ) (μ : B.P →₀ ℕ) (q : B.P) :
    ArtinGalois.MeanValueSeriesProperties.ContinuousOnLine W c i σ fun cf => W.J cf q * cc W cf Y μ := fun k π hπ =>
  (J_line hM ax i σ q k π hπ).mul (continuous_const.mul (mono_line hM ax i σ μ k π hπ))

theorem mono_S (cf : List (Ptc B)) (μ : B.P →₀ ℕ) {p : B.P} (hp : p ∈ μ.support) (hS : pl p ∈ W.S) :
    mono (W.J cf) μ = 0 :=
  Finset.prod_eq_zero hp (by simp [J_S cf p hS, Finsupp.mem_support_iff.1 hp])

theorem coeff_len (hP : ArtinGalois.MeanValueSeriesProperties.Poly) (ax : W.Ax c) (i : W.Fam) (μ : B.P →₀ ℕ) (h : ∀ p ∈ μ.support, pl p ∉ W.S) :
    MvPowerSeries.coeff μ (W.V i) ∈ W.Len i (len μ) := by
  obtain ⟨-, hi⟩ := hP B c W ax.pl ax.a3
  obtain ⟨-, -, -, hK, -, -, hV⟩ := hi i
  refine hV (fun p z => W.x i p z.2) (fun p hp => ?_) μ h
  refine (hK (nm p) (fun g => W.x i p g) ?_).2.2.2.1
  refine Submodule.subset_span ⟨Finsupp.single p 1, fun q hq => ?_, ?_, ?_⟩
  · obtain rfl : q = p := Finset.mem_singleton.1 (Finsupp.support_single_subset hq)
    exact hp
  · simp [len]
  · funext g; simp [mono]

theorem conj_cutV (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hE : ArtinGalois.MeanValueSeriesProperties.FormalExponentialProperties) (hP : ArtinGalois.MeanValueSeriesProperties.Poly) (ax : W.Ax c) (hC : ArtinGalois.MeanValueIntermediateSteps.LengthTruncationCompatibility) (i : W.Fam)
    (cf : List (Ptc B)) {Y : ℝ} (hY : 0 < Y) (z : W.Pt i) :
    conj (ArtinGalois.LabelledConfigurationBounds.lengthTruncationV W i cf Y z) = ArtinGalois.LabelledConfigurationBounds.lengthTruncationV W i (cf.map cj) Y z := by
  have hm := (hM B.toPlaces ax.pl).1
  have hb : ∀ p : B.P, bar (bar p) = p := fun p => (hm p).1
  have hn : ∀ p : B.P, nm (bar p) = nm p := fun p => (hm p).2.1
  have hx := ((hP B c W ax.pl ax.a3).2 i).2.2.1
  rw [cutV_eq_sum hM ax hC i cf hY, cutV_eq_sum hM ax hC i _ hY, map_sum]
  refine Finset.sum_nbij' (sg hb) (sg hb) ?_ ?_ (fun μ _ => barReindex_barReindex hb μ) (fun μ _ => barReindex_barReindex hb μ) ?_
  · intro μ hμ; simpa [short, len_barMap hb hn] using hμ
  · intro μ hμ; simpa [short, len_barMap hb hn] using hμ
  · intro μ _
    have hv : ∀ ν, MvPowerSeries.coeff ν (W.V i) z = MvPowerSeries.coeff ν (QuadraticExpSeries fun p => W.x i p z.2) :=
      fun ν => (hE B.toPlaces (W.Pt i → ℂ)).2.2.2.2 (W.Pt i) (fun p z => W.x i p z.2) ν z
    rw [map_mul, hv, hv, conj_coeff_quadraticExpSeries hb _ fun p => (hx p z.2).1]
    congr 1
    simp only [cc, map_mul, conj_ofReal, len_barMap hb hn, mono, map_finsuppProd, barReindex_prod, map_pow,
      J_map_conj hM ax, hb]

theorem norm_cutV_le (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hE : ArtinGalois.MeanValueSeriesProperties.FormalExponentialProperties) (hP : ArtinGalois.MeanValueSeriesProperties.Poly) (hT : ArtinGalois.MeanValueSeriesProperties.Triv) (ax : W.Ax c)
    (hC : ArtinGalois.MeanValueIntermediateSteps.LengthTruncationCompatibility) : ∃ K, 0 ≤ K ∧ ∀ (i : W.Fam) (cf : List (Ptc B)) (Y : ℝ) (z : W.Pt i), 1 ≤ Y →
      cf.length ≤ c.R → (∀ ξ ∈ cf, W.Pool c i ξ.1 ∧ |ξ.2.re| ≤ 1) →
      ‖ArtinGalois.LabelledConfigurationBounds.lengthTruncationV W i cf Y z‖ ≤ K * Y ^ (3 : ℝ) := by
  obtain ⟨Kb, hKb, -⟩ := ax.a4.b41
  set M : ℝ := (W.N : ℝ) + 1 + c.R * (2 * max Kb 0) with hMdef
  obtain ⟨K, hK⟩ := hT B.toPlaces ax.pl M 1 1 zero_le_one one_pos
  refine ⟨|K| * 27, by positivity, fun i cf Y z hY hl hcf => ?_⟩
  rw [cutV_eq_sum hM ax hC i cf (by linarith) z]
  have hx := ((hP B c W ax.pl ax.a3).2 i).2.2.1
  have hd : ∀ π, B.rank π ≤ c.R → ∀ p, ‖W.dat π p‖ ≤ max Kb 0 := fun π hπ p => by
    have h1 := hKb π hπ p
    have h2 : (1 : ℝ) ≤ nm p := by exact_mod_cast (show 1 ≤ nm p by linarith [((hM B.toPlaces ax.pl).1 p).2.2.2])
    have h3 : (nm p : ℝ) ^ (-c.ϑ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h2 (by linarith [ArtinGaloisProofs.ConfigMeasureFubini.theta_pos c])
    have h4 : ‖W.dat π p‖ ≤ ‖B.dat π p‖ := by simp only [TowerWithFamilies.dat, off]; split <;> simp
    calc ‖W.dat π p‖ ≤ Kb * (nm p : ℝ) ^ (-c.ϑ) := h4.trans h1
      _ ≤ max Kb 0 * (nm p : ℝ) ^ (-c.ϑ) := by gcongr; exact le_max_left _ _
      _ ≤ max Kb 0 * 1 := by gcongr
      _ = max Kb 0 := mul_one _
  have hJ : ∀ p, ‖W.J cf p‖ ≤ (cf.length : ℝ) * (2 * max Kb 0 * nm p) := by
    intro p
    have h2 : (1 : ℝ) ≤ nm p := by exact_mod_cast (show 1 ≤ nm p by linarith [((hM B.toPlaces ax.pl).1 p).2.2.2])
    clear hl
    induction cf with
    | nil => simp [J_nil]
    | cons ξ l ih =>
      obtain ⟨hπ, hs⟩ := hcf ξ (List.mem_cons_self ..)
      have := ih fun η hη => hcf η (List.mem_cons_of_mem _ hη)
      rw [J_cons]
      refine (norm_add_le _ _).trans ?_
      have hc : ‖W.chg ξ p‖ ≤ 2 * max Kb 0 * nm p := by
        simp only [TowerWithFamilies.chg, TowerWithFamilies.hm, TowerWithFamilies.hp, Pi.sub_apply, sh]
        refine (norm_sub_le _ _).trans ?_
        have hp0 : 0 < nm p := by linarith [((hM B.toPlaces ax.pl).1 p).2.2.2]
        simp only [norm_mul, Complex.norm_natCast_cpow_of_pos hp0]
        have a1 := hd _ ((ax.a4.star ξ.1).2.1.le.trans hπ.1) p
        have a2 := hd _ hπ.1 p
        have b1 : (nm p : ℝ) ^ (- -ξ.2).re ≤ nm p := by
          calc _ ≤ (nm p : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2 (by simpa using (abs_le.1 hs).2)
            _ = _ := Real.rpow_one _
        have b2 : (nm p : ℝ) ^ (-ξ.2).re ≤ nm p := by
          calc _ ≤ (nm p : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h2 (by
                simp only [Complex.neg_re]; linarith [(abs_le.1 hs).1])
            _ = _ := Real.rpow_one _
        calc _ ≤ max Kb 0 * (nm p : ℝ) + max Kb 0 * (nm p : ℝ) :=
              add_le_add (mul_le_mul a1 b1 (by positivity) (by positivity)) (mul_le_mul a2 b2 (by positivity) (by positivity))
          _ = _ := by ring
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith
  have h := (hK (fun p => W.x i p z.2) (W.J cf) (3 * Y) (short hM ax Y) (by linarith) (fun p => ⟨?_, ?_⟩)
    (fun μ hμ => by simpa [short] using hμ)).1
  · refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ μ ∈ short hM ax Y, ‖mono (W.J cf) μ * MvPowerSeries.coeff μ (QuadraticExpSeries fun p => W.x i p z.2)‖ := by
          refine Finset.sum_le_sum fun μ _ => ?_
          rw [show MvPowerSeries.coeff μ (W.V i) z = MvPowerSeries.coeff μ (QuadraticExpSeries fun p => W.x i p z.2) from
            (hE B.toPlaces (W.Pt i → ℂ)).2.2.2.2 (W.Pt i) (fun p z => W.x i p z.2) μ z, cc, mul_assoc]
          rw [norm_mul, Complex.norm_real, η₀, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
          exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
      _ ≤ K * (3 * Y) ^ ((1 : ℝ) + 1 + 1) := h
      _ ≤ |K| * (3 * Y) ^ ((1 : ℝ) + 1 + 1) := by gcongr; exact le_abs_self K
      _ = _ := by
          rw [show (1 : ℝ) + 1 + 1 = 3 by norm_num, Real.mul_rpow (by norm_num) (by linarith)]
          norm_num
          ring
  · have := (hx p z.2).2
    have : 0 ≤ (c.R : ℝ) * (2 * max Kb 0) := by positivity
    linarith
  · have h2 : (0 : ℝ) ≤ nm p := by positivity
    have hl' : (cf.length : ℝ) ≤ c.R := by exact_mod_cast hl
    rw [Real.rpow_one]
    calc ‖W.J cf p‖ ≤ (cf.length : ℝ) * (2 * max Kb 0 * nm p) := hJ p
      _ ≤ (c.R : ℝ) * (2 * max Kb 0 * nm p) := by gcongr
      _ = (c.R : ℝ) * (2 * max Kb 0) * nm p := by ring
      _ ≤ M * nm p := by
          gcongr
          rw [hMdef]
          linarith [Nat.cast_nonneg (α := ℝ) W.N]

end ArtinGaloisProofs.BiasLengthSymmetrySize
