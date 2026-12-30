import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.MeanProductFormula
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.LFunctions.ExponentialSeries.BoundedMeasurableNorms
import Gln.ArtinConjecture.GaloisFields.LFunctions.ExponentialSeries.Monomials
set_option autoImplicit false
open MeasureTheory Complex Filter Topology ProbabilityTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a12_l6
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.AutomorphicHeckeAnalysis.L6

section gen
variable {B : Base} (W : TowerWithFamilies B)

lemma residueCard_le_norm (p : B.P) : B.q (pl p) ≤ nm p := by
  unfold nm; exact Nat.le_self_pow (PNat.ne_zero _) _

lemma norm_le_length₂ (hq : ∀ p : B.P, 1 ≤ nm p) (μ : B.P →₀ ℕ) (p : B.P) (hp : p ∈ μ.support) : nm p ≤ len μ := by
  have hpos : 0 < len μ := by
    unfold len Finsupp.prod
    exact Finset.prod_pos fun j _ => pow_pos (hq j) _
  have hd : nm p ∣ len μ := by
    unfold len Finsupp.prod
    exact (dvd_pow_self _ (Finsupp.mem_support_iff.mp hp)).trans (Finset.dvd_prod_of_mem _ hp)
  exact Nat.le_of_dvd hpos hd

lemma x_dep (i : W.Fam) (p : B.P) (g g' : W.K) (h : g (pl p) = g' (pl p)) : W.x i p g = W.x i p g' := by
  unfold TowerWithFamilies.x TowerWithFamilies.tracePowerAtPrime; rw [h]

lemma eq_of_mem_lengthFiltration (hq : ∀ p : B.P, 1 ≤ nm p) (i : W.Fam) (l : ℝ) (f : W.K → ℂ) (hf : f ∈ W.LenK i l) :
    ∀ g g' : W.K, (∀ v, (B.q v : ℝ) ≤ l → g v = g' v) → f g = f g' := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨μ, -, hlen, rfl⟩ := hf
    intro g g' hgg
    unfold mono
    refine Finsupp.prod_congr fun p hp => ?_
    show W.x i p g ^ μ p = W.x i p g' ^ μ p
    rw [x_dep W i p g g' (hgg _ ?_)]
    have h1 := residueCard_le_norm p
    have h2 := norm_le_length₂ hq μ p hp
    have h3 : (B.q (pl p) : ℝ) ≤ len μ := by exact_mod_cast h1.trans h2
    linarith
  | zero => intro g g' _; rfl
  | add f f' _ _ h h' => intro g g' hgg; simp only [Pi.add_apply, h g g' hgg, h' g g' hgg]
  | smul s f _ h => intro g g' hgg; simp only [Pi.smul_apply, h g g' hgg]

lemma measurable_of_mem_lengthFiltration (i : W.Fam) (l : ℝ) (f : W.K → ℂ) (hf : f ∈ W.LenK i l) : Measurable f := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨μ, -, -, rfl⟩ := hf
    unfold mono Finsupp.prod
    exact Finset.measurable_prod _ fun p _ => (ArtinGaloisProofs.A6Poly.meas_x W i p).pow_const _
  | zero => exact measurable_const
  | add f f' _ _ h h' => exact h.add h'
  | smul s f _ h => exact h.const_smul s
end gen

section gen2
variable {B : Base} (W : TowerWithFamilies B)

def rs (s : Set B.V) (b : B.P → ℂ) : B.P → ℂ := fun p => if pl p ∈ s then b p else 0

lemma place_conj₂ (p : B.P) : pl (bar p) = pl p := by
  by_cases h : B.split (pl p)
  · exact (ArtinGaloisProofs.A6Poly.bar_split p h).1
  · rw [ArtinGaloisProofs.A6Poly.bar_inert p h]

lemma Vf_eq_mul_rs_compl (i : W.Fam) (s : Set B.V) (b : B.P → ℂ) (F : Finset B.P) (hF : ∀ p ∉ F, b p = 0) (g : W.K) :
    W.NormalizedExponentialFunction i b g = W.NormalizedExponentialFunction i (rs s b) g * W.NormalizedExponentialFunction i (rs sᶜ b) g := by
  unfold TowerWithFamilies.NormalizedExponentialFunction
  rw [← Complex.exp_add]; congr 1
  have e1 : ∀ p, b p * W.x i p g = rs s b p * W.x i p g + rs sᶜ b p * W.x i p g := by
    intro p; unfold rs; by_cases h : pl p ∈ s <;> simp [h]
  have e2 : ∀ p, b p * b (bar p) = rs s b p * rs s b (bar p) + rs sᶜ b p * rs sᶜ b (bar p) := by
    intro p; unfold rs; rw [place_conj₂]; by_cases h : pl p ∈ s <;> simp [h]
  have s1 : Summable fun p => rs s b p * W.x i p g :=
    summable_of_ne_finset_zero (s := F) fun p hp => by simp [rs, hF p hp]
  have s2 : Summable fun p => rs sᶜ b p * W.x i p g :=
    summable_of_ne_finset_zero (s := F) fun p hp => by simp [rs, hF p hp]
  have s3 : Summable fun p => rs s b p * rs s b (bar p) :=
    summable_of_ne_finset_zero (s := F) fun p hp => by simp [rs, hF p hp]
  have s4 : Summable fun p => rs sᶜ b p * rs sᶜ b (bar p) :=
    summable_of_ne_finset_zero (s := F) fun p hp => by simp [rs, hF p hp]
  unfold pr
  rw [tsum_congr e1, s1.tsum_add s2, tsum_congr e2, s3.tsum_add s4]; ring

lemma Vl_eq_Vf_rs_singleton (i : W.Fam) (v : B.V) (a : B.P → ℂ) (g : W.K) : LocalExponentialFactor₂ W i v a g = W.NormalizedExponentialFunction i (rs {v} a) g := by
  unfold LocalExponentialFactor₂ TowerWithFamilies.NormalizedExponentialFunction pr
  have h1 : (∑' p : {p : B.P // pl p = v}, a p * W.x i p g) = ∑' p, rs {v} a p * W.x i p g := by
    have := tsum_subtype {p : B.P | pl p = v} (fun p => a p * W.x i p g)
    rw [show (∑' p, rs {v} a p * W.x i p g) = ∑' p, {p : B.P | pl p = v}.indicator (fun p => a p * W.x i p g) p from
      tsum_congr fun p => by simp [rs, Set.indicator_apply]]
    exact this
  have h2 : (∑' p : {p : B.P // pl p = v}, a p * a (bar p)) = ∑' p, rs {v} a p * rs {v} a (bar p) := by
    have := tsum_subtype {p : B.P | pl p = v} (fun p => a p * a (bar p))
    rw [show (∑' p, rs {v} a p * rs {v} a (bar p)) = ∑' p, {p : B.P | pl p = v}.indicator (fun p => a p * a (bar p)) p from
      tsum_congr fun p => by simp only [rs, place_conj₂, Set.indicator_apply]; split_ifs <;> simp_all]
    exact this
  rw [h1, h2]

lemma eulerProduct_zero (i : W.Fam) (g : W.K) : W.NormalizedExponentialFunction i 0 g = 1 := by
  simp [TowerWithFamilies.NormalizedExponentialFunction, pr]

lemma eulerProduct_restrict_eq_prod (i : W.Fam) (s : Finset B.V) (b : B.P → ℂ) (F : Finset B.P) (hF : ∀ p ∉ F, b p = 0) (g : W.K) :
    W.NormalizedExponentialFunction i (rs (↑s) b) g = ∏ v ∈ s, W.NormalizedExponentialFunction i (rs {v} b) g := by
  induction s using Finset.induction_on with
  | empty =>
    have : rs (↑(∅ : Finset B.V)) b = 0 := by funext p; simp [rs]
    rw [this, eulerProduct_zero]; simp
  | insert w s hw ih =>
    have hF' : ∀ p ∉ F, rs (↑(insert w s)) b p = 0 := fun p hp => by simp [rs, hF p hp]
    rw [Vf_eq_mul_rs_compl W i {w} _ F hF' g, Finset.prod_insert hw, ← ih]
    congr 2
    · funext p; simp only [rs, Set.mem_singleton_iff, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe]
      split_ifs <;> simp_all
    · funext p; simp only [rs, Set.mem_compl_iff, Set.mem_singleton_iff, Finset.coe_insert, Set.mem_insert_iff,
        Finset.mem_coe]
      split_ifs <;> simp_all

lemma Vf_rs_congr (i : W.Fam) (s : Set B.V) (b : B.P → ℂ) (g g' : W.K) (h : ∀ v ∈ s, g v = g' v) :
    W.NormalizedExponentialFunction i (rs s b) g = W.NormalizedExponentialFunction i (rs s b) g' := by
  unfold TowerWithFamilies.NormalizedExponentialFunction
  congr 2
  exact tsum_congr fun p => by
    unfold rs; split_ifs with hp
    · rw [x_dep W i p g g' (h _ hp)]
    · simp

lemma measurable_eulerProduct (i : W.Fam) (b : B.P → ℂ) (F : Finset B.P) (hF : ∀ p ∉ F, b p = 0) : Measurable (W.NormalizedExponentialFunction i b) := by
  have : W.NormalizedExponentialFunction i b = fun g => exp (∑ p ∈ F, b p * W.x i p g - pr b b / 2) := by
    funext g; unfold TowerWithFamilies.NormalizedExponentialFunction; rw [tsum_eq_sum (s := F) (fun p hp => by simp [hF p hp])]
  rw [this]
  exact Complex.measurable_exp.comp ((Finset.measurable_sum _ fun p _ => (ArtinGaloisProofs.A6Poly.meas_x W i p).const_mul _).sub_const _)

lemma indep2 [∀ v, IsProbabilityMeasure (W.hμ v)] (S T : Finset B.V) (hST : Disjoint S T) (F G : W.K → ℂ)
    (hF : Measurable F) (hG : Measurable G) (hFd : ∀ g g', (∀ v ∈ S, g v = g' v) → F g = F g')
    (hGd : ∀ g g', (∀ v ∈ T, g v = g' v) → G g = G g') :
    ∫ g, F g * G g ∂W.μK = (∫ g, F g ∂W.μK) * ∫ g, G g ∂W.μK := by
  have hind : iIndepFun (fun v (g : W.K) => g v) W.μK := by
    have := iIndepFun_infinitePi (P := W.hμ)
      (X := fun v => (id : grp W.n (B.split v) → grp W.n (B.split v))) (fun v => measurable_id)
    simpa [TowerWithFamilies.μK] using this
  have h2 := hind.indepFun_finset S T hST (fun v => measurable_pi_apply v)
  let eS : ((v : S) → grp W.n (B.split v)) → W.K := fun y v => if h : v ∈ S then y ⟨v, h⟩ else 1
  let eT : ((v : T) → grp W.n (B.split v)) → W.K := fun y v => if h : v ∈ T then y ⟨v, h⟩ else 1
  have meS : Measurable eS := by
    refine CompatibilityTheory.measurable_pi_lambda _ fun v => ?_
    by_cases h : v ∈ S
    · simp only [eS, h, dif_pos]; exact measurable_pi_apply _
    · simp only [eS, h, dif_neg, not_false_eq_true]; exact measurable_const
  have meT : Measurable eT := by
    refine CompatibilityTheory.measurable_pi_lambda _ fun v => ?_
    by_cases h : v ∈ T
    · simp only [eT, h, dif_pos]; exact measurable_pi_apply _
    · simp only [eT, h, dif_neg, not_false_eq_true]; exact measurable_const
  have h3 := h2.comp (hF.comp meS) (hG.comp meT)
  have eF : (F ∘ eS) ∘ (fun g (v : S) => g v) = F := by
    funext g; exact hFd _ _ (fun v hv => by simp [eS, hv])
  have eG : (G ∘ eT) ∘ (fun g (v : T) => g v) = G := by
    funext g; exact hGd _ _ (fun v hv => by simp [eT, hv])
  rw [eF, eG] at h3
  exact h3.integral_fun_mul_eq_mul_integral hF.aestronglyMeasurable hG.aestronglyMeasurable
end gen2

section anal
variable {B : Base} (W : TowerWithFamilies B)

lemma part_restrict_comm (t : ℝ) (s : Set B.V) (a : B.P → ℂ) : part 0 t (rs s a) = rs s (part 0 t a) := by
  funext p
  by_cases h1 : (0 : ℝ) < nm p ∧ (nm p : ℝ) ≤ t <;> by_cases h2 : pl p ∈ s <;> simp [part, rs, h1, h2]

lemma norm_part_le (t : ℝ) (a : B.P → ℂ) (p : B.P) : ‖part 0 t a p‖ ≤ ‖a p‖ := by
  unfold part; split_ifs <;> simp

lemma norm_restrict_le (s : Set B.V) (a : B.P → ℂ) (p : B.P) : ‖rs s a p‖ ≤ ‖a p‖ := by
  unfold rs; split_ifs <;> simp

lemma summable_nm_rpow_above_place (hq2 : ∀ v, 2 ≤ B.q v) (κ : ℝ) (hκ : 0 < κ) (v : B.V) :
    Summable (fun p : B.P => if pl p = v then ((nm p : ℝ) ^ (-κ)) else 0) := by
  set r : ℝ := (2 : ℝ) ^ (-κ) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set sr := Real.sqrt r
  have hsr0 : 0 < sr := Real.sqrt_pos.mpr hr0
  have hsr1 : sr < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using hr1
  let e : {p : B.P // pl p = v} → ℕ := fun p => 2 * deg p.1 + (if p.1.1.2.1 then 1 else 0)
  have he : Function.Injective e := by
    intro p p' h
    have hd : deg p.1 = deg p'.1 ∧ p.1.1.2.1 = p'.1.1.2.1 := by
      simp only [e] at h
      cases hb : p.1.1.2.1 <;> cases hb' : p'.1.1.2.1 <;> simp [hb, hb'] at h ⊢ <;> omega
    apply Subtype.ext; apply Subtype.ext
    have h1 : p.1.1.1 = p'.1.1.1 := by have := p.2; have := p'.2; simp only [pl] at *; simp_all
    have h3 : p.1.1.2.2 = p'.1.1.2.2 := PNat.coe_inj.mp hd.1
    exact Prod.ext h1 (Prod.ext hd.2 h3)
  have hg : Summable (fun k : ℕ => sr ^ k / sr) := (summable_geometric_of_lt_one hsr0.le hsr1).div_const _
  have hsub : Summable (fun p : {p : B.P // pl p = v} => ((nm p.1 : ℝ) ^ (-κ))) := by
    refine (hg.comp_injective he).of_nonneg_of_le (fun p => by positivity) fun p => ?_
    have hq : (2 : ℝ) ≤ B.q v := by exact_mod_cast hq2 v
    have hnm : (nm p.1 : ℝ) = (B.q v : ℝ) ^ (deg p.1) := by
      unfold nm; rw [p.2]; push_cast; rfl
    have h1 : (nm p.1 : ℝ) ^ (-κ) ≤ r ^ (deg p.1) := by
      rw [hnm]
      have hA : ((2 : ℝ) ^ (deg p.1)) ≤ (B.q v : ℝ) ^ (deg p.1) := pow_le_pow_left₀ (by norm_num) hq _
      have hB := Real.rpow_le_rpow_of_nonpos (by positivity) hA (by linarith : -κ ≤ 0)
      refine hB.trans (le_of_eq ?_)
      rw [hr, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul (by norm_num), mul_comm]
    have h2 : r ^ (deg p.1) ≤ sr ^ (e p) / sr := by
      rw [le_div_iff₀ hsr0]
      have hrr : r = sr ^ 2 := (Real.sq_sqrt hr0.le).symm
      rw [hrr, ← pow_mul, ← pow_succ]
      apply pow_le_pow_of_le_one hsr0.le hsr1.le
      simp only [e]; split_ifs <;> omega
    exact h1.trans h2
  refine (summable_subtype_iff_indicator (s := {p : B.P | pl p = v})
    (f := fun p : B.P => (nm p : ℝ) ^ (-κ))).mp hsub |>.congr fun p => ?_
  simp [Set.indicator_apply]
end anal
end ArtinGaloisProofs.a12_l6
