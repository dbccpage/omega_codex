import Gln.ArtinConjecture.GaloisFields.LFunctions.WickPairings.FiniteAlgebra
import Gln.ArtinConjecture.GaloisFields.LFunctions.WickPairings.GroupIntegration
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Legs
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGaloisProofs.IdlePieceBound

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

def WickIntegrandExponent (c : Consts) : ℕ := 4 * c.R * c.R * (2 * c.A + 1) * (2 * c.A + 1) + (2 * c.A + 1) * (2 * c.R)
def L0 (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) : ℝ := (2 * c.A + 1 : ℕ) * (2 * c.R * W.𝓛 i)
def b0 (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) : ℝ := W.T i ^ WickIntegrandExponent c * L0 W c i ^ (2 * c.A)

structure UnshiftedWickData (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (M Y K₁ K₂ Kk : ℝ) (nB : ℕ) (a₀ : B.P → ℂ) (U : Set (B.P → ℂ)) : Prop where
  ax : W.Ax c
  api : ArtinGalois.MeanValueSeriesProperties.MeanValueBasicProperties
  he : Env W c i
  hY : 1 ≤ Y
  hK : ∀ π, B.rank π ≤ c.R → ∀ p, ‖B.dat π p‖ ≤ K₂ * (nm p : ℝ) ^ (-c.ϑ)
  h1 : ∀ a : B.P → ℂ, (∀ p, ‖a p‖ ≤ (|M| + (2 * c.A + 1 : ℕ) * (c.R * (2 * |K₂|))) * (nm p : ℝ) ^ (-c.ϑ / 2)) →
    ‖W.placewiseMean i 1 a‖ ≤ K₁
  hW : ∀ (Θ : B.P → ℂ) (l : List (B.P → ℂ)), l.length ≤ nB →
    (∀ p, ‖Θ p‖ ≤ (|M| + (2 * c.A + 1 : ℕ) * (c.R * (2 * |K₂|))) * (nm p : ℝ) ^ (-c.ϑ / 2)) →
    (∀ a ∈ l, (Function.support a).Finite ∧ (∀ p, ‖a p‖ ≤ (|M| + (2 * c.A + 1 : ℕ) * (c.R * (2 * |K₂|))) * (nm p : ℝ) ^ (-c.ϑ) ∧
      (a p ≠ 0 → Y < nm p ∧ pl p ∉ W.S)) ∧ ‖pr a Θ‖ ≤ L0 W c i ∧ ∀ a' ∈ l, ‖pr a a'‖ ≤ L0 W c i) →
    ‖W.placewiseMean i (fun g => (l.map fun a => ∑' p, a p * W.x i p g).prod) Θ - W.placewiseMean i 1 Θ * ArtinGalois.LabelledConfigurationBounds.wick Θ nB l‖ ≤
      Kk * L0 W c i ^ nB * Y ^ (-c.ϑ / 2)
  src : Sm W c i M a₀ ∧ ∀ p, a₀ p ≠ 0 → (nm p : ℝ) ≤ Y
  leg : ∀ a ∈ U, Sm W c i M a ∧ ∀ p, a p ≠ 0 → Y < nm p

def CrossDirichletFactor (W : TowerWithFamilies B) (a₀ : B.P → ℂ) (la : List (B.P → ℂ)) (u : ℂ) (gs : List (Grp B)) : ℂ :=
  cross W gs * D (sh a₀ u) (TotalGroupData W gs) * ((la.zip gs.tail).map fun x => pr (sh x.1 u) (W.J x.2.2)).prod

def th (W : TowerWithFamilies B) (a₀ : B.P → ℂ) (u : ℂ) (gs : List (Grp B)) : B.P → ℂ := sh a₀ u + TotalGroupData W gs

def ShiftedIntegrand (W : TowerWithFamilies B) (i : W.Fam) (a₀ : B.P → ℂ) (la lo : List (B.P → ℂ)) (u : ℂ) (gs : List (Grp B)) : ℂ :=
  CrossDirichletFactor W a₀ la u gs * W.placewiseMean i 1 (th W a₀ u gs) * (lo.map fun a => pr (sh a u) (TotalGroupData W gs)).prod

def ShiftedPairing₂ (u : ℂ) (a b : B.P → ℂ) : ℂ := pr (sh a u) (sh b u)

def WickPairingMainPart (W : TowerWithFamilies B) (i : W.Fam) (nB : ℕ) (a₀ : B.P → ℂ) (la lo : List (B.P → ℂ)) (u : ℂ) (gs : List (Grp B)) : ℂ :=
  WickPairingSum (ShiftedPairing₂ u) nB lo fun r => ShiftedIntegrand W i a₀ la r u gs

def WickPairingRemainder (W : TowerWithFamilies B) (i : W.Fam) (nB : ℕ) (a₀ : B.P → ℂ) (la lo : List (B.P → ℂ)) (u : ℂ) (gs : List (Grp B)) : ℂ :=
  CrossDirichletFactor W a₀ la u gs * (W.placewiseMean i (fun g => ((lo.map (sh · u)).map fun a => ∑' p, a p * W.x i p g).prod) (th W a₀ u gs)) -
    WickPairingMainPart W i nB a₀ la lo u gs

lemma integrand_eq (hP : ArtinGalois.MeanValueSeriesProperties.Point) (h : W.Ax c) (a₀ : B.P → ℂ) (la lo : List (B.P → ℂ)) (u : ℂ) (gs : List (Grp B)) :
    integrand W i (sh a₀ u) (la.map (sh · u)) (lo.map (sh · u)) gs = ShiftedIntegrand W i a₀ la lo u gs := by
  obtain ⟨o₀, hΓ, hi, -⟩ := hP B c W h i
  simp only [integrand, ShiftedIntegrand, CrossDirichletFactor, th, hi, hΓ, List.zip_map_left, List.map_map, Function.comp_def, List.map_const', List.prod_replicate,
    one_pow, Prod.map_fst, Prod.map_snd, id_eq]
  ring

lemma integrandP_eq (hP : ArtinGalois.MeanValueSeriesProperties.Point) (h : W.Ax c) (nB : ℕ) (a₀ : B.P → ℂ) (la lo : List (B.P → ℂ)) (u : ℂ) (gs : List (Grp B)) :
    integrandP W i (sh a₀ u) (la.map (sh · u)) (lo.map (sh · u)) gs = WickPairingMainPart W i nB a₀ la lo u gs + WickPairingRemainder W i nB a₀ la lo u gs := by
  obtain ⟨o₀, hΓ, hi, -⟩ := hP B c W h i
  simp only [integrandP, WickPairingRemainder, CrossDirichletFactor, th, hi, hΓ, List.zip_map_left, List.map_map, Function.comp_def, List.map_const', List.prod_replicate,
    one_pow, Prod.map_fst, Prod.map_snd, id_eq]
  ring

variable {M Y K₁ K₂ Kk : ℝ} {nB : ℕ} {a₀ : B.P → ℂ} {U : Set (B.P → ℂ)}

lemma UnshiftedWickData.L1 (hv : UnshiftedWickData W c i M Y K₁ K₂ Kk nB a₀ U) : W.𝓛 i ≤ L0 W c i ∧ 1 ≤ L0 W c i := by
  have hL := hv.he.hL
  have hR : (1 : ℝ) ≤ c.R := by exact_mod_cast (by unfold Consts.R; omega : 1 ≤ c.R)
  have hA : (1 : ℝ) ≤ ((2 * c.A + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * c.A + 1)
  have h : W.𝓛 i ≤ L0 W c i := by
    unfold L0
    calc W.𝓛 i = 1 * (1 * W.𝓛 i) := by ring
      _ ≤ _ := mul_le_mul hA (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) (by linarith) (by positivity)
  exact ⟨h, by linarith⟩

lemma pr_sh_th_eq_pr_totalGroupData (hv : UnshiftedWickData W c i M Y K₁ K₂ Kk nB a₀ U) {a : B.P → ℂ} (ha : a ∈ U) (u : ℂ) (gs : List (Grp B)) :
    pr (sh a u) (th W a₀ u gs) = pr (sh a u) (TotalGroupData W gs) := by
  rw [th, pairing_add_right₄ ((hv.leg a ha).1.fin_sh u), add_eq_right]
  refine (tsum_congr fun p => ?_).trans tsum_zero
  by_cases h : a p = 0
  · simp [sh, h]
  by_cases h' : a₀ (bar p) = 0
  · simp [sh, h']
  have := (hv.leg a ha).2 p h
  have := hv.src.2 _ h'
  rw [(bar_bar_and_placeNorm_bar hv.api.1 hv.ax.pl p).2] at this
  linarith

lemma wickPairingSum_map {V V' : Type} (f : V' → V) (P : V → V → ℂ) : ∀ (n : ℕ) (l : List V') (G : List V → ℂ),
    WickPairingSum P n (l.map f) G = WickPairingSum (fun a b => P (f a) (f b)) n l fun r => G (r.map f) := by
  have hp : ∀ l : List V', picks (l.map f) = (picks l).map fun q => (f q.1, q.2.map f) := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih => simp [picks, ih, Function.comp_def]
  intro n
  induction n with
  | zero => intro l G; rcases l with _ | ⟨a, l⟩ <;> simp [WickPairingSum]
  | succ n ih => intro l G; rcases l with _ | ⟨a, l⟩ <;> simp [WickPairingSum, ih, hp, Function.comp_def]

lemma wickPairingSum_congr {V : Type} (P : V → V → ℂ) : ∀ (n : ℕ) (l : List V) (G G' : List V → ℂ), (∀ r, r ⊆ l → G r = G' r) →
    WickPairingSum P n l G = WickPairingSum P n l G' := by
  intro n
  induction n with
  | zero => intro l G G' h; rcases l with _ | ⟨a, l⟩ <;> simp [WickPairingSum, h [] (by simp)]
  | succ n ih =>
    intro l G G' h
    rcases l with _ | ⟨a, l⟩
    · simp [WickPairingSum, h [] (by simp)]
    · simp only [WickPairingSum]
      rw [ih l _ (fun r => G' (a :: r)) fun r hr => h _ (List.cons_subset_cons _ hr)]
      congr 2
      refine List.map_congr_left fun q hq => ?_
      rw [ih q.2 G G' fun r hr => h r (List.Subset.trans (List.Subset.trans hr (picks_mem l q hq).2.1) (List.subset_cons_self _ _))]

lemma wickPairingSum_const_mul {V : Type} (P : V → V → ℂ) : ∀ (n : ℕ) (l : List V) (s : ℂ) (G : List V → ℂ),
    WickPairingSum P n l (fun r => s * G r) = s * WickPairingSum P n l G := by
  intro n
  induction n with
  | zero => intro l s G; rcases l with _ | ⟨a, l⟩ <;> simp [WickPairingSum]
  | succ n ih =>
    intro l s G
    rcases l with _ | ⟨a, l⟩
    · simp [WickPairingSum]
    · simp only [WickPairingSum, ih, mul_add, ← List.sum_map_mul_left]
      congr 2
      exact List.map_congr_left fun q _ => by ring

lemma error_eq_meanK_sub_wick (hv : UnshiftedWickData W c i M Y K₁ K₂ Kk nB a₀ U) {la lo : List (B.P → ℂ)} (hlo : ∀ a ∈ lo, a ∈ U) (u : ℂ) (gs : List (Grp B)) :
    WickPairingRemainder W i nB a₀ la lo u gs = CrossDirichletFactor W a₀ la u gs *
      (W.placewiseMean i (fun g => ((lo.map (sh · u)).map fun a => ∑' p, a p * W.x i p g).prod) (th W a₀ u gs) -
        W.placewiseMean i 1 (th W a₀ u gs) * ArtinGalois.LabelledConfigurationBounds.wick (th W a₀ u gs) nB (lo.map (sh · u))) := by
  rw [wick_eq_wickPairingSum, wickPairingSum_map, mul_sub, WickPairingRemainder, WickPairingMainPart]
  congr 1
  rw [← wickPairingSum_const_mul, ← wickPairingSum_const_mul]
  refine wickPairingSum_congr _ _ _ _ _ fun r hr => ?_
  rw [ShiftedIntegrand, mul_assoc, List.map_map]
  refine congrArg _ (congrArg _ (congrArg List.prod (List.map_congr_left fun a ha => ?_)))
  exact (pr_sh_th_eq_pr_totalGroupData hv (hlo a (hr ha)) u gs).symm

lemma sh0 (hB : B.toPlaces.HasBoundedNormMultiplicity) (a : B.P → ℂ) : sh a 0 = a := by
  funext p; simp [sh]

lemma bounds (hv : UnshiftedWickData W c i M Y K₁ K₂ Kk nB a₀ U) {u : ℂ} (hu : u.re = 3 * W.ι i) {la lo : List (B.P → ℂ)}
    (hla : ∀ a ∈ la, a ∈ U) (hll : la.length ≤ 2 * c.A) (hlo : ∀ a ∈ lo, a ∈ U) (hlol : lo.length ≤ nB)
    {g₀ : Grp B} {gs : List (Grp B)} (hg : ∀ g ∈ g₀ :: gs, IsContourGroup W c i g) (hgs : ∀ g ∈ gs, g.1.re = 4 * W.ι i)
    (hn : gs.length ≤ 2 * c.A) :
    ‖ShiftedIntegrand W i a₀ la lo u (g₀ :: gs)‖ ≤ b0 W c i * K₁ * L0 W c i ^ nB ∧
    ‖WickPairingRemainder W i nB a₀ la lo u (g₀ :: gs)‖ ≤ b0 W c i * (Kk * L0 W c i ^ nB * Y ^ (-c.ϑ / 2)) := by
  obtain ⟨hLL, hL1⟩ := hv.L1
  have hT : 1 ≤ W.T i := by linarith [hv.he.hT]
  have hm := hv.api.1
  have hn1 : (g₀ :: gs).length ≤ 2 * c.A + 1 := by simp; omega
  have hJ : ∀ {a : B.P → ℂ}, Sm W c i M a → ‖pr (sh a u) (TotalGroupData W (g₀ :: gs))‖ ≤ L0 W c i := fun ha =>
    (leg_TotalGroupData hv.ax hm hv.he ha hu hg).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hn1)
      (mul_nonneg (by positivity) (by linarith [hv.he.hL])))
  have hθ : ∀ p, ‖th W a₀ u (g₀ :: gs) p‖ ≤ (|M| + (2 * c.A + 1 : ℕ) * (c.R * (2 * |K₂|))) * (nm p : ℝ) ^ (-c.ϑ / 2) :=
    fun p => (theta_ball hv.ax hv.he hv.hK hv.src.1 (by rw [hu]; linarith [hv.he.hi]) hg p).trans
      (mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hn1) (by positivity)))
        (by positivity))
  have hCD : ‖CrossDirichletFactor W a₀ la u (g₀ :: gs)‖ ≤ b0 W c i := by
    rw [CrossDirichletFactor, norm_mul, norm_mul, b0, WickIntegrandExponent, pow_add]
    refine mul_le_mul (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)) ?_ (norm_nonneg _) (by positivity)
    · refine (cross_bd hv.ax hm hv.he (n := 2 * c.A + 1) _ hn1 hg hgs).trans ?_
      rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
      refine pow_le_pow_right₀ hT ?_
      refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_left (4 * c.R * c.R * (2 * c.A + 1)) hn1)
      ring
    · rw [D, Complex.norm_exp]
      refine (Real.exp_le_exp.2 ((Complex.re_le_norm _).trans (hJ hv.src.1))).trans_eq ?_
      rw [← exp_L (i := i) hv.ax, ← Real.exp_nat_mul, L0]
      push_cast; ring_nf
    · refine lprod_bd _ _ (by simp; omega) hL1 fun x hx => ?_
      obtain ⟨h1, h2⟩ := List.of_mem_zip (a := x.1) (b := x.2) hx
      obtain ⟨hl, hc, -, -⟩ := hg _ (List.mem_cons_of_mem _ h2)
      have := leg_J (α := 0) hv.ax hm hv.he (hv.leg _ (hla _ h1)).1 hu le_rfl hc hl
      rw [sh0 hv.ax.pl] at this
      refine this.trans ?_
      rw [L0]
      exact le_mul_of_one_le_left (mul_nonneg (by positivity) (by linarith [hv.he.hL])) (by exact_mod_cast (by omega : 1 ≤ 2 * c.A + 1))
  have hb : 0 ≤ b0 W c i := le_trans (norm_nonneg _) hCD
  refine ⟨?_, ?_⟩
  · rw [ShiftedIntegrand, norm_mul, norm_mul]
    refine mul_le_mul (mul_le_mul hCD (hv.h1 _ hθ) (norm_nonneg _) hb) (lprod_bd _ _ hlol hL1 fun a ha => hJ (hv.leg a (hlo a ha)).1)
      (norm_nonneg _) (mul_nonneg hb ((norm_nonneg _).trans (hv.h1 _ hθ)))
  · rw [error_eq_meanK_sub_wick hv hlo, norm_mul]
    refine mul_le_mul hCD (hv.hW _ _ (by simpa using hlol) hθ fun a ha => ?_) (norm_nonneg _) hb
    obtain ⟨a, haU, rfl⟩ := List.mem_map.1 ha
    obtain ⟨hs, hsup⟩ := hv.leg a (hlo a haU)
    refine ⟨hs.fin_sh u, fun p => ⟨?_, fun hp => ⟨hsup p (left_ne_zero_of_mul hp), hs.off p (left_ne_zero_of_mul hp)⟩⟩,
      by rw [pr_sh_th_eq_pr_totalGroupData hv (hlo a haU)]; exact hJ hs, fun a' ha' => ?_⟩
    · rw [sh_norm hv.ax.pl]
      refine (mul_le_of_le_one_right (norm_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos (one_le_placeNorm_cast hv.ax.pl p)
        (by rw [hu]; linarith [hv.he.hi]))).trans ((hs.coef p).trans (mul_le_mul_of_nonneg_right ?_ (by positivity)))
      exact (le_abs_self M).trans (le_add_of_nonneg_right (by positivity))
    · obtain ⟨a', haU', rfl⟩ := List.mem_map.1 ha'
      have hs' := (hv.leg a' (hlo a' haU')).1
      exact (pair_le hm hv.ax.pl (hs.summable_norm_sq_shift _) (hs'.summable_norm_sq_shift _) hs.half hs'.half (by rw [hu]; linarith [hv.he.hi])).trans hLL

end ArtinGaloisProofs.A6Legs
