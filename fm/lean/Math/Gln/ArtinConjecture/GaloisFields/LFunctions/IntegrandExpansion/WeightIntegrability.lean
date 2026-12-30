import Gln.ArtinConjecture.GaloisFields.LFunctions.IntegrandExpansion.IteratedDifference
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.LFunctions.ConfigurationMeasure.BoxDensity
import Gln.ArtinConjecture.GaloisFields.LFunctions.LoneGroupShift.ContourContinuity
import Gln.ArtinConjecture.GaloisFields.LFunctions.LoneGroupShift.ContourShift
import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.IntegrandFactors
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.GroupExpansionBounds
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds
variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

theorem op_nu (ax : W.Ax c) (hs : ArtinGaloisProofs.LoneResidue.Sm W c i) {K : ℝ}
    (hm : ∀ (Φ : List (Ptc B) → ℂ) (b : ℝ),
      (∀ cf, (∀ ξ ∈ cf, W.Pool c i ξ.1 ∧ ξ.2.re = W.ι i ∧ |ξ.2.im| ≤ 3 * W.H c i) → ‖Φ cf‖ ≤ b) →
      ‖W.nu c i (W.ι i) Φ‖ ≤ K * b) :
    IsOp W c i (W.nu c i (W.ι i)) K := by
  have hι := hs.ι0
  have hy : W.ι i ≤ 2 * c.y := by linarith [hs.ιy]
  have key : ∀ (k : ℕ), ∀ π ∈ (ArtinGaloisProofs.ConfigMeasureFubini.finite_tup ax i k).toFinset,
      IsContinuousStripList W c i Set.univ (List.ofFn fun a : Fin k => (π a, fun t : Fin k → ℝ => (W.ι i : ℂ) + t a * I)) := by
    intro k π hπ
    rw [Set.Finite.mem_toFinset] at hπ
    refine ⟨fun x hx => ?_, ?_⟩
    · obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hx
      exact ⟨hπ.1 a, by fun_prop, fun t _ => by simp; constructor <;> linarith⟩
    · simpa [List.map_ofFn, List.sum_ofFn, Function.comp_def] using hπ.2
  refine ⟨Σ k : Fin (c.R + 1), {π // π ∈ (ArtinGaloisProofs.ConfigMeasureFubini.finite_tup ax i (k : ℕ)).toFinset}, inferInstance, fun j => (j.1 : ℕ),
    fun j => ArtinGaloisProofs.ConfigMeasureFubini.box W c i j.1,
    fun j t => (((j.1 : ℕ).factorial : ℂ) * (2 * Real.pi) ^ (j.1 : ℕ))⁻¹ * ArtinGaloisProofs.ConfigMeasureFubini.dens W c i (W.ι i) j.2.1 t,
    fun j => List.ofFn fun a : Fin (j.1 : ℕ) => (j.2.1 a, fun t => (W.ι i : ℂ) + t a * I),
    fun j => ⟨?_, key _ _ j.2.2⟩, fun Φ => ?_, fun Φ b hb hΦ => ?_⟩
  · exact (((ArtinGaloisProofs.ConfigMeasureFubini.dens_cont ax i hι hy _ ((Set.Finite.mem_toFinset _).1 j.2.2).1).continuousOn.integrableOn_compact
      (ArtinGaloisProofs.ConfigMeasureFubini.box_compact (W := W) (c := c) i j.1)).const_mul _)
  · rw [ArtinGaloisProofs.ConfigMeasureFubini.nu_eq ax, ← Fin.sum_univ_eq_sum_range, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun π _ => ?_
    simp only [ev, List.map_ofFn, Function.comp_def, mul_assoc]
    exact (integral_const_mul _ _).symm
  · have e : W.nu c i (W.ι i) Φ = W.nu c i (W.ι i) fun cf => if Nar W c i cf then Φ cf else 0 := by
      simp only [ArtinGaloisProofs.ConfigMeasureFubini.nu_eq ax]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun π hπ => integral_congr_ae (Eventually.of_forall fun t => ?_)
      have h := nar_ev_of_isContinuousStripList (key k π hπ) (Set.mem_univ t)
      simp only [ev, List.map_ofFn, Function.comp_def] at h
      simp only [if_pos h]
    rw [e]
    exact hm _ b fun cf _ => by
      split_ifs with h
      · exact hΦ cf h
      · simpa using hb

def memberFunctions {Y : Type} (κ : Kind B) (s : Y → ℂ) : List (B.Form × (Y → ℂ)) :=
  match κ with
  | .inl π => [(π, s)]
  | .inr (π, π', z) => [(π, s), (π', fun y => s y - z)]

theorem ev_memberFunctions {Y : Type} (κ : Kind B) (s : Y → ℂ) (y : Y) : ev y (memberFunctions κ s) = kindPointMembers (κ, s y) := by
  rcases κ with π | ⟨π, π', z⟩ <;> rfl

theorem pt_narrow (ax : W.Ax c) (hs : ArtinGaloisProofs.LoneResidue.Sm W c i) {M : Set B.Form} {κ : Kind B} (hκ : IsAdmissibleKind W c i M κ)
    (t : ℝ) : ∀ a ∈ kindPointMembers (pt W i M κ t), W.Pool c i a.1 ∧ W.ι i ≤ a.2.re ∧ a.2.re < 5 / 4 * W.ι i := by
  have hι := hs.ι0
  have h2 := hs.L2
  have small : ∀ r : ℝ, r ≤ -4 → W.𝓛 i ^ r < W.ι i / 4 := fun r hr => by
    have h1 : W.𝓛 i ^ r ≤ W.𝓛 i ^ (-4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hr
    have h3 : W.𝓛 i ^ (-4 : ℝ) = W.ι i * (W.𝓛 i ^ 3)⁻¹ := by
      rw [Real.rpow_neg (by linarith), show ((4 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, TowerWithFamilies.ι]
      field_simp
    have h4 : (W.𝓛 i ^ 3)⁻¹ ≤ ((2 : ℝ) ^ 3)⁻¹ := inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) h2 3)
    have h5 := mul_le_mul_of_nonneg_left h4 hι.le
    norm_num at h5
    linarith
  have h0 : 0 ≤ W.𝓛 i ^ (-4 : ℝ) := Real.rpow_nonneg (by linarith) _
  have h4 := small (-4) le_rfl
  rcases κ with π | ⟨π, π', z⟩
  · intro a ha
    simp only [pt, kindPointMembers, List.mem_singleton] at ha
    subst ha
    refine ⟨hκ, ?_⟩
    by_cases hM : π ∈ M <;>
      simp only [hM, if_true, if_false, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re,
        mul_zero, add_zero] <;> constructor <;> linarith
  · obtain ⟨hc, -⟩ := hκ
    have hz := (ArtinGaloisProofs.LoneResidue.zre ax hs hc).2
    have hlo := hc.2.2.2.2.1
    have h5 := small (-5) (by norm_num)
    intro a ha
    simp only [pt, kindPointMembers, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact ⟨hc.2.1, by simp, by simp; linarith⟩
    · exact ⟨hc.2.2.1, by simp; linarith, by simp; linarith⟩

variable (W c i) in
def nuP (M : Set B.Form) (Φ : List (Ptc B) → ℂ) : ℂ := nu' W c i M fun l => Φ (l.flatMap kindPointMembers)

theorem op_nu' (ax : W.Ax c) (hnu : MeanValueSeriesProperties.ComplexMeasureProperties) (hs : ArtinGaloisProofs.LoneResidue.Sm W c i) {M : Set B.Form} {Q : ℝ} (hQ : 1 ≤ Q)
    (hfin : {κ | IsAdmissibleKind W c i M κ}.Finite) (hcard : ({κ | IsAdmissibleKind W c i M κ}.ncard : ℝ) ≤ Q) (hH : 6 * W.H c i ≤ Q)
    (hpf : ∀ ξ ξ₁, OnC W c i M ξ → OnC W c i M ξ₁ → ‖pfG W 0 ξ ξ₁‖ ≤ Q) (hwt : ∀ ξ, OnC W c i M ξ → ‖wt W c i ξ‖ ≤ Q) :
    IsOp W c i (nuP W c i M) (((c.R : ℝ) + 1) * Q ^ (c.R * c.R + 3 * c.R)) := by
  have hQ0 : (0 : ℝ) ≤ Q := zero_le_one.trans hQ
  have hf : ∀ m, {κ : Fin m → Kind B | (∀ a, IsAdmissibleKind W c i M (κ a)) ∧ ∑ a, kindRank (κ a) ≤ c.R}.Finite := fun m =>
    (Set.Finite.pi' fun _ : Fin m => hfin).subset fun _ h => h.1
  let P : ∀ m : ℕ, (Fin m → Kind B) → (Fin m → ℝ) → ℂ := fun m κ t => ((m.factorial : ℂ) * (2 * Real.pi) ^ m)⁻¹ *
    ((∏ a, ∏ b, if a < b then pfG W 0 (pt W i M (κ a) (t a)) (pt W i M (κ b) (t b)) else 1) *
      (∏ a, wt W c i (pt W i M (κ a) (t a))))
  let Ls : ∀ m : ℕ, (Fin m → Kind B) → List (B.Form × ((Fin m → ℝ) → ℂ)) := fun m κ =>
    (List.ofFn id).flatMap fun a : Fin m => memberFunctions (κ a) fun t => (pt W i M (κ a) (t a)).2
  have hev : ∀ m (κ : Fin m → Kind B) t, ev t (Ls m κ) = (List.ofFn fun a => pt W i M (κ a) (t a)).flatMap kindPointMembers := by
    intro m κ t
    rw [show (List.ofFn fun a => pt W i M (κ a) (t a)) = (List.ofFn id).map fun a => pt W i M (κ a) (t a) by
      simp [List.map_ofFn, Function.comp_def], List.flatMap_map]
    simp only [Ls, ev, List.map_flatMap]
    refine List.flatMap_congr fun a _ => ?_
    exact ev_memberFunctions (κ a) _ t
  have hgood : ∀ m (κ : Fin m → Kind B), (∀ a, IsAdmissibleKind W c i M (κ a)) ∧ ∑ a, kindRank (κ a) ≤ c.R →
      IsContinuousStripList W c i Set.univ (Ls m κ) := by
    intro m κ hκ
    refine ⟨fun x hx => ?_, ?_⟩
    · obtain ⟨a, -, hxa⟩ := List.mem_flatMap.1 hx
      have h : ∀ t : Fin m → ℝ, (x.1, x.2 t) ∈ kindPointMembers (pt W i M (κ a) (t a)) := fun t => by
        have := List.mem_map_of_mem (f := fun v : B.Form × ((Fin m → ℝ) → ℂ) => (v.1, v.2 t)) hxa
        rw [show (List.map (fun v : B.Form × ((Fin m → ℝ) → ℂ) => (v.1, v.2 t))
          (memberFunctions (κ a) fun t => (pt W i M (κ a) (t a)).2)) = _ from ev_memberFunctions (κ a) _ t] at this
        exact this
      have hc : Continuous fun t : Fin m → ℝ => (pt W i M (κ a) (t a)).2 :=
        ArtinGaloisProofs.LoneResidue.pt_cont M (κ a) (continuous_apply a)
      refine ⟨(pt_narrow ax hs (hκ.1 a) 0 _ (h fun _ => 0)).1, ?_, fun t _ => ?_⟩
      · generalize κ a = k at hxa hc
        rcases k with π | ⟨π, π', z⟩ <;> simp only [memberFunctions, List.mem_cons, List.not_mem_nil, or_false] at hxa
        · subst hxa; exact hc.continuousOn
        · rcases hxa with rfl | rfl
          · exact hc.continuousOn
          · exact (hc.sub continuous_const).continuousOn
      · obtain ⟨-, h1, h2⟩ := pt_narrow ax hs (hκ.1 a) (t a) _ (h t)
        exact ⟨by linarith [hs.ι0], h2⟩
    · have e : ∀ k : Kind B, ((memberFunctions k fun t : Fin m → ℝ => (0 : ℂ)).map fun a => B.rank a.1).sum = kindRank k := by
        rintro (π | ⟨π, π', z⟩) <;> simp [memberFunctions, kindRank]
      have e' : ∀ (k : Kind B) (s : (Fin m → ℝ) → ℂ),
          (memberFunctions k s).map (fun a => B.rank a.1) = (memberFunctions k fun t : Fin m → ℝ => (0 : ℂ)).map fun a => B.rank a.1 := by
        rintro (π | ⟨π, π', z⟩) s <;> simp [memberFunctions]
      simp only [Ls, List.map_flatMap, e']
      rw [List.flatMap_def, List.sum_flatten, List.map_map]
      simpa [Function.comp_def, e, List.map_ofFn, List.sum_ofFn] using hκ.2
  have hb : ∀ m (κ : Fin m → Kind B), m ≤ c.R → (∀ a, IsAdmissibleKind W c i M (κ a)) →
      ∀ t ∈ ArtinGaloisProofs.LoneResidue.box W c i κ, ‖P m κ t‖ ≤ Q ^ (c.R * c.R + c.R) := by
    intro m κ hm hκ t ht
    have on : ∀ a, OnC W c i M (pt W i M (κ a) (t a)) := fun a => ⟨hκ a, t a, ht a trivial, rfl⟩
    simp only [P, norm_mul, norm_prod]
    have h1 : ‖((m.factorial : ℂ) * (2 * Real.pi) ^ m)⁻¹‖ ≤ 1 := by
      rw [norm_inv]
      refine inv_le_one_of_one_le₀ ?_
      have : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      simp [abs_of_pos Real.pi_pos]
      exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.one_le_iff_ne_zero.2 m.factorial_ne_zero)
        (one_le_pow₀ this)
    refine (mul_le_of_le_one_left (by positivity) h1).trans ?_
    rw [pow_add]
    refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
    · refine (Finset.prod_le_prod₀ (fun a _ => by positivity) (g := fun _ : Fin m => Q ^ m) fun a _ => ?_).trans ?_
      · refine (Finset.prod_le_prod₀ (fun b _ => norm_nonneg _) (g := fun _ : Fin m => Q) fun b _ => ?_).trans (by simp)
        split_ifs
        · exact hpf _ _ (on a) (on b)
        · simpa using hQ
      · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
        exact pow_le_pow_right₀ hQ (Nat.mul_le_mul hm hm)
    · refine (Finset.prod_le_prod₀ (fun a _ => norm_nonneg _) (g := fun _ : Fin m => Q) fun a _ => hwt _ (on a)).trans ?_
      simpa using pow_le_pow_right₀ hQ hm
  have hint : ∀ m (κ : Fin m → Kind B), m ≤ c.R → (∀ a, IsAdmissibleKind W c i M (κ a)) →
      IntegrableOn (P m κ) (ArtinGaloisProofs.LoneResidue.box W c i κ) := by
    intro m κ hm hκ
    refine Integrable.of_bound (Measurable.aestronglyMeasurable ?_) (Q ^ (c.R * c.R + c.R))
      ((ae_restrict_mem (ArtinGaloisProofs.LoneResidue.box_meas κ)).mono fun t ht => hb m κ hm hκ t ht)
    refine measurable_const.mul (Measurable.mul (Finset.measurable_prod _ fun a _ => Finset.measurable_prod _ fun b _ => ?_)
      (Finset.measurable_prod _ fun a _ => ArtinGaloisProofs.LoneResidue.wt_meas ax hs hnu (hκ a) (continuous_apply a)))
    split_ifs
    · exact ArtinGaloisProofs.LoneResidue.measurable_generalPairFactor ax hs (hκ a) (hκ b) continuous_const (continuous_apply a) (continuous_apply b)
        fun _ => by simp
    · exact measurable_const
  refine ⟨Σ m : Fin (c.R + 1), {κ // κ ∈ (hf (m : ℕ)).toFinset}, inferInstance, fun j => (j.1 : ℕ),
    fun j => ArtinGaloisProofs.LoneResidue.box W c i j.2.1, fun j => P _ j.2.1, fun j => Ls _ j.2.1,
    fun j => ⟨hint _ _ (Nat.lt_succ_iff.1 j.1.2) ((hf (j.1 : ℕ)).mem_toFinset.1 j.2.2).1,
      hgood _ _ ((hf (j.1 : ℕ)).mem_toFinset.1 j.2.2)⟩, fun Φ => ?_, fun Φ b hb0 hΦ => ?_⟩
  · simp only [nuP, nu']
    rw [← Fin.sum_univ_eq_sum_range, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [finsum_cond_eq_sum_of_cond_iff _ (t := (hf (m : ℕ)).toFinset) (fun _ => by simp),
      Finset.mul_sum, ← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun κ _ => ?_
    simp only [hev, P, mul_assoc]
    exact (integral_const_mul _ _).symm
  · simp only [nuP, nu']
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => Q ^ (c.R * c.R + 3 * c.R) * b)
      fun m hm => ?_).trans (le_of_eq (by simp; ring)))
    have hm' : m ≤ c.R := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
    rw [finsum_cond_eq_sum_of_cond_iff _ (t := (hf m).toFinset) (fun _ => by simp), Finset.mul_sum]
    have hn : ((hf m).toFinset.card : ℝ) ≤ Q ^ m := by
      have hsub : (hf m).toFinset ⊆ Fintype.piFinset fun _ : Fin m => hfin.toFinset := fun κ hκ => by
        simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Fintype.mem_piFinset] at hκ ⊢
        exact hκ.1
      have := Finset.card_le_card hsub
      simp only [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
      rw [Set.ncard_eq_toFinset_card _ hfin] at hcard
      exact (Nat.cast_le.2 this).trans (by push_cast; gcongr)
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (Q ^ (c.R * c.R + c.R) * b * Q ^ m)
      fun κ hκ => ?_).trans ?_)
    · obtain ⟨hκ1, hκ2⟩ := (Set.Finite.mem_toFinset _).1 hκ
      rw [← integral_const_mul]
      refine (norm_setIntegral_le_of_norm_le_const (C := Q ^ (c.R * c.R + c.R) * b) ?_ fun t ht => ?_).trans ?_
      · exact lt_top_iff_ne_top.2 (isFiniteMeasure_restrict.1 (ArtinGaloisProofs.LoneResidue.box_fin (W := W) (c := c) (i := i) κ))
      · rw [← mul_assoc, norm_mul]
        refine mul_le_mul (hb m κ hm' hκ1 t ht) ?_ (norm_nonneg _) (by positivity)
        rw [← hev]
        exact hΦ _ (nar_ev_of_isContinuousStripList (hgood m κ ⟨hκ1, hκ2⟩) (Set.mem_univ t))
      · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hH0 : 0 ≤ W.H c i := zero_le_one.trans (ArtinGaloisProofs.ConfigMeasureFubini.H_one ax i)
        refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono (Set.pi_mono
          (t₂ := fun _ : Fin m => Set.Icc (-3 * W.H c i) (3 * W.H c i)) fun a _ => ?_)).trans ?_)
        · rcases κ a with π | ⟨π, π', z⟩
          · exact subset_rfl
          · intro s hs'; rw [neg_mul]; exact abs_le.1 hs'.1
        · rw [volume_pi_pi]
          simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rw [← ENNReal.ofReal_pow (by linarith)]
          exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by linarith) (by linarith) m)
    · rw [nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right hn (by positivity)).trans ?_
      calc Q ^ m * (Q ^ (c.R * c.R + c.R) * b * Q ^ m) = Q ^ (c.R * c.R + c.R + 2 * m) * b := by ring
        _ ≤ Q ^ (c.R * c.R + 3 * c.R) * b := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hQ (by omega)) hb0

def wA (W : TowerWithFamilies B) (i : W.Fam) (e₂ : ℝ) (θ : ℝ) : ℂ := ((W.T i ^ e₂ : ℝ) : ℂ) ^ al W i θ * kk (al W i θ)

theorem integrable_wA_and_integral_norm_le (hcut : LabelledConfigurationBounds.CutInt) : ∃ K, ∀ (B : Base) (W : TowerWithFamilies B) (i : W.Fam) (e₂ : ℝ), 2 ≤ W.𝓛 i → 1 < W.T i →
    Integrable (wA W i e₂) ∧ ∫ θ, ‖wA W i e₂ θ‖ ≤ K * Real.exp (4 * e₂) * W.T i := by
  obtain ⟨-, G, hG, -, hkk, hGb⟩ := hcut
  obtain ⟨K, hK⟩ := hGb 2 4
  refine ⟨|K| * Real.pi, fun B W i e₂ hL hT => ?_⟩
  have hLlog : W.𝓛 i = Real.log (W.T i) := rfl
  have hι : 0 < W.ι i := by unfold TowerWithFamilies.ι; positivity
  have hι1 : W.ι i ≤ 1 := by unfold TowerWithFamilies.ι; rw [div_le_one (by linarith)]; linarith
  have hTe : 0 < W.T i ^ e₂ := Real.rpow_pos_of_pos (by linarith) _
  have hre : ∀ θ, (al W i θ).re = 4 * W.ι i := fun θ => by simp [al]
  have hne : ∀ θ, al W i θ ≠ 0 := fun θ h => by have := hre θ; rw [h] at this; simp at this; linarith
  have he : wA W i e₂ = fun θ => ((W.T i ^ e₂ : ℝ) : ℂ) ^ al W i θ * (G (al W i θ) / al W i θ) := by
    funext θ; rw [wA, hkk _ (by rw [hre]; linarith)]
  have hal : Continuous fun θ : ℝ => al W i θ := by unfold al; fun_prop
  have hc : Continuous (wA W i e₂) := by
    rw [he]
    exact (hal.const_cpow (Or.inl (ofReal_ne_zero.2 hTe.ne'))).mul ((hG.continuous.comp hal).div hal hne)
  have hb : ∀ θ, ‖wA W i e₂ θ‖ ≤ Real.exp (4 * e₂) * (|K| / (4 * W.ι i)) * (1 + θ ^ 2)⁻¹ := by
    intro θ
    rw [he]
    simp only [norm_mul, norm_div]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hTe, hre, ← Real.rpow_mul (by linarith),
      Real.rpow_def_of_pos (by linarith), mul_assoc]
    refine mul_le_mul (le_of_eq ?_) ?_ (by positivity) (by positivity)
    · congr 1
      have hlog : Real.log (W.T i) ≠ 0 := by rw [← hLlog]; linarith
      unfold TowerWithFamilies.ι
      rw [hLlog]
      field_simp
    · have hn : 4 * W.ι i ≤ ‖al W i θ‖ := (hre θ) ▸ Complex.re_le_norm _
      have hn' : |θ| ≤ ‖al W i θ‖ := by simpa [al] using Complex.abs_im_le_norm (al W i θ)
      have hg := hK (al W i θ) (by rw [hre, abs_of_pos (by linarith)]; linarith)
      have h2 : ‖G (al W i θ)‖ ≤ |K| * (1 + θ ^ 2)⁻¹ := by
        refine hg.trans (mul_le_mul (le_abs_self K) ?_ (by positivity) (abs_nonneg _))
        rw [Real.rpow_neg (by positivity), show ((2 : ℕ) : ℝ) = (2 : ℕ) from rfl, Real.rpow_natCast]
        refine inv_anti₀ (by positivity) ?_
        nlinarith [sq_abs θ, abs_nonneg θ, norm_nonneg (al W i θ)]
      calc ‖G (al W i θ)‖ / ‖al W i θ‖ ≤ |K| * (1 + θ ^ 2)⁻¹ / (4 * W.ι i) := div_le_div₀ (by positivity) h2 (by linarith) hn
        _ = |K| / (4 * W.ι i) * (1 + θ ^ 2)⁻¹ := by ring
  have hi := integrable_inv_one_add_sq.const_mul (Real.exp (4 * e₂) * (|K| / (4 * W.ι i)))
  have hw : Integrable (wA W i e₂) := hi.mono' hc.aestronglyMeasurable (Eventually.of_forall hb)
  refine ⟨hw, (integral_mono hw.norm hi hb).trans ?_⟩
  rw [integral_const_mul, integral_univ_inv_one_add_sq]
  have h1 : 1 / (4 * W.ι i) ≤ W.T i := by
    have := Real.log_le_sub_one_of_pos (show 0 < W.T i by linarith)
    unfold TowerWithFamilies.ι
    rw [hLlog]
    have hl : 0 < Real.log (W.T i) := by rw [← hLlog]; linarith
    field_simp
    linarith
  calc Real.exp (4 * e₂) * (|K| / (4 * W.ι i)) * Real.pi
      = |K| * Real.pi * Real.exp (4 * e₂) * (1 / (4 * W.ι i)) := by ring
    _ ≤ |K| * Real.pi * Real.exp (4 * e₂) * W.T i := mul_le_mul_of_nonneg_left h1 (by positivity)

end ArtinGaloisProofs.GroupExpansionBounds
