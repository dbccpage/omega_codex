import Gln.ArtinConjecture.GaloisFields.LFunctions.MeanValueStatements.HolomorphyStrip
import Gln.ArtinConjecture.GaloisFields.LFunctions.PoleClearing.IndependenceSymmetry
set_option autoImplicit false
open MeasureTheory Complex Filter Polynomial
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Joint
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.A9 ArtinGalois.HankelTransformContinuation ArtinGalois.BadPairingLineShift ArtinGalois.BlockClearingSplit

section dec
variable {Q : Places}
def Dec (x : Q.P → ℂ) (r : ℝ) : Prop := ∀ t < r, Summable fun p => ‖x p‖ ^ 2 * ((nm p : ℕ) : ℝ) ^ (2 * t)

def BarInvolutionNormFacts (Q : Places) : Prop := ∀ p : Q.P, bar (bar p) = p ∧ nm (bar p) = nm p ∧ pl (bar p) = pl p ∧ 2 ≤ nm p

lemma wt_nn (p : Q.P) (t : ℝ) : 0 ≤ ((nm p : ℕ) : ℝ) ^ t := Real.rpow_nonneg (Nat.cast_nonneg _) _

lemma dec_mono {x : Q.P → ℂ} {r r' : ℝ} (h : Dec x r) (hr : r' ≤ r) : Dec x r' :=
  fun t ht => h t (lt_of_lt_of_le ht hr)

lemma dec_add {x y : Q.P → ℂ} {r : ℝ} (hx : Dec x r) (hy : Dec y r) : Dec (x + y) r := by
  intro t ht
  refine Summable.of_nonneg_of_le (fun p => mul_nonneg (sq_nonneg _) (wt_nn p _)) (fun p => ?_)
    (((hx t ht).mul_left 2).add ((hy t ht).mul_left 2))
  have h1 : ‖x p + y p‖ ^ 2 ≤ 2 * ‖x p‖ ^ 2 + 2 * ‖y p‖ ^ 2 := by
    have := norm_add_le (x p) (y p)
    nlinarith [norm_nonneg (x p), norm_nonneg (y p), norm_nonneg (x p + y p), sq_nonneg (‖x p‖ - ‖y p‖)]
  calc ‖(x + y) p‖ ^ 2 * ((nm p : ℕ) : ℝ) ^ (2 * t) ≤ (2 * ‖x p‖ ^ 2 + 2 * ‖y p‖ ^ 2) * ((nm p : ℕ) : ℝ) ^ (2 * t) :=
        mul_le_mul_of_nonneg_right h1 (wt_nn p _)
    _ = _ := by ring

lemma dec_neg {x : Q.P → ℂ} {r : ℝ} (hx : Dec x r) : Dec (-x) r := fun t ht =>
  (hx t ht).congr fun p => by simp

lemma dec_sub {x y : Q.P → ℂ} {r : ℝ} (hx : Dec x r) (hy : Dec y r) : Dec (x - y) r := by
  rw [sub_eq_add_neg]; exact dec_add hx (dec_neg hy)

lemma dec_zero (r : ℝ) : Dec (0 : Q.P → ℂ) r := fun t _ => by simp only [Pi.zero_apply, norm_zero]; simpa using (summable_zero : Summable fun _ : Q.P => (0 : ℝ))

lemma dec_finset {ι : Type} (s : Finset ι) (x : ι → Q.P → ℂ) (r : ℝ) (h : ∀ a ∈ s, Dec (x a) r) :
    Dec (∑ a ∈ s, x a) r := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact dec_zero r
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact dec_add (h a (Finset.mem_insert_self a s)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

lemma dec_list (l : List (Q.P → ℂ)) (r : ℝ) (h : ∀ x ∈ l, Dec x r) : Dec l.sum r := by
  induction l with
  | nil => simpa using dec_zero r
  | cons x l ih =>
    rw [List.sum_cons]
    exact dec_add (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem x hy))

lemma cast_nm_pos_of_barInvolution (hQ : BarInvolutionNormFacts Q) (p : Q.P) : (0 : ℝ) < ((nm p : ℕ) : ℝ) := by
  have := (hQ p).2.2.2; exact_mod_cast (by omega : 0 < nm p)

lemma norm_sh (hQ : BarInvolutionNormFacts Q) (x : Q.P → ℂ) (w : ℂ) (p : Q.P) :
    ‖sh x w p‖ = ‖x p‖ * ((nm p : ℕ) : ℝ) ^ (-w.re) := by
  simp only [sh, norm_mul]
  congr 1
  have : (0 : ℕ) < nm p := by have := (hQ p).2.2.2; omega
  rw [Complex.norm_natCast_cpow_of_pos this]
  simp

lemma wt (n : ℝ) (hn : 0 < n) (a t : ℝ) : (n ^ (-a)) ^ 2 * n ^ (2 * t) = n ^ (2 * (t - a)) := by
  rw [← Real.rpow_mul_natCast hn.le, ← Real.rpow_add hn]; congr 1; push_cast; ring

lemma dec_sh (hQ : BarInvolutionNormFacts Q) {x : Q.P → ℂ} {r : ℝ} (hx : Dec x r) (w : ℂ) : Dec (sh x w) (r + w.re) := by
  intro t ht
  refine (hx (t - w.re) (by linarith)).congr fun p => ?_
  rw [norm_sh hQ, mul_pow, mul_assoc, wt _ (cast_nm_pos_of_barInvolution hQ p)]

lemma dec_st (hQ : BarInvolutionNormFacts Q) {x : Q.P → ℂ} {r : ℝ} (hx : Dec x r) : Dec (st x) r := by
  intro t ht
  let e : Q.P ≃ Q.P := Function.Involutive.toPerm bar fun p => (hQ p).1
  have hs : Summable ((fun p => ‖x p‖ ^ 2 * ((nm p : ℕ) : ℝ) ^ (2 * t)) ∘ e) := e.summable_iff.mpr (hx t ht)
  refine hs.congr fun p => ?_
  show ‖x (bar p)‖ ^ 2 * ((nm (bar p) : ℕ) : ℝ) ^ (2 * t) = ‖st x p‖ ^ 2 * ((nm p : ℕ) : ℝ) ^ (2 * t)
  rw [(hQ p).2.1]
  simp only [st, Complex.norm_conj]

lemma dec_off {x : Q.P → ℂ} {r : ℝ} (S : Finset Q.V) (hx : Dec x r) : Dec (off S x) r := by
  intro t ht
  refine Summable.of_nonneg_of_le (fun p => mul_nonneg (sq_nonneg _) (wt_nn p _)) (fun p => ?_) (hx t ht)
  unfold off
  split_ifs
  · simpa using mul_nonneg (sq_nonneg ‖x p‖) (wt_nn p (2 * t))
  · exact le_rfl

lemma dec_of_sh (hQ : BarInvolutionNormFacts Q) {x : Q.P → ℂ} (hx : ∀ s > (0 : ℝ), Summable fun p => ‖sh x (s : ℂ) p‖ ^ 2) :
    Dec x 0 := by
  intro t ht
  refine (hx (-t) (by linarith)).congr fun p => ?_
  rw [norm_sh hQ, mul_pow]
  congr 1
  simp only [Complex.ofReal_re, neg_neg]
  rw [← Real.rpow_mul_natCast (cast_nm_pos_of_barInvolution hQ p).le]
  congr 1; push_cast; ring

lemma dec_pair (hQ : BarInvolutionNormFacts Q) {x y : Q.P → ℂ} {r s : ℝ} (hx : Dec x r) (hy : Dec y s) (hrs : 0 < r + s) :
    Summable fun p => x p * y (bar p) := by
  have h1 := hx ((r - s) / 2) (by linarith)
  let e : Q.P ≃ Q.P := Function.Involutive.toPerm bar fun p => (hQ p).1
  have h2 : Summable fun p => ‖y (bar p)‖ ^ 2 * ((nm p : ℕ) : ℝ) ^ (2 * ((s - r) / 2)) := by
    have := e.summable_iff.mpr (hy ((s - r) / 2) (by linarith))
    refine this.congr fun p => ?_
    show ‖y (bar p)‖ ^ 2 * ((nm (bar p) : ℕ) : ℝ) ^ (2 * ((s - r) / 2)) = _
    rw [(hQ p).2.1]
  refine Summable.of_norm (Summable.of_nonneg_of_le (fun p => norm_nonneg _) (fun p => ?_) (h1.add h2))
  set n := ((nm p : ℕ) : ℝ) with hn
  have hn0 : 0 < n := cast_nm_pos_of_barInvolution hQ p
  set a := ‖x p‖ * n ^ ((r - s) / 2)
  set b := ‖y (bar p)‖ * n ^ ((s - r) / 2)
  have hab : ‖x p * y (bar p)‖ = a * b := by
    simp only [a, b, norm_mul]
    have : n ^ ((r - s) / 2) * n ^ ((s - r) / 2) = 1 := by
      rw [← Real.rpow_add hn0]; simp [show (r - s) / 2 + (s - r) / 2 = 0 by ring]
    calc ‖x p‖ * ‖y (bar p)‖ = ‖x p‖ * ‖y (bar p)‖ * (n ^ ((r - s) / 2) * n ^ ((s - r) / 2)) := by rw [this, mul_one]
      _ = _ := by ring
  have ha : a ^ 2 = ‖x p‖ ^ 2 * n ^ (2 * ((r - s) / 2)) := by
    simp only [a, mul_pow]; rw [← Real.rpow_mul_natCast hn0.le]; congr 2; push_cast; ring
  have hb : b ^ 2 = ‖y (bar p)‖ ^ 2 * n ^ (2 * ((s - r) / 2)) := by
    simp only [b, mul_pow]; rw [← Real.rpow_mul_natCast hn0.le]; congr 2; push_cast; ring
  rw [hab, ← ha, ← hb]
  nlinarith [sq_nonneg (a - b)]
end dec

section split
variable {B : Base} (W : TowerWithFamilies B) (c : Consts)

lemma dec_base (hQ : BarInvolutionNormFacts B.toPlaces) (R : ℕ) (hbo : BaseHypotheses B R) {ψ₀ : Option B.Form}
    (hψ : ψ₀ ∈ BoundedRankForms B R ∪ Yφ B) : Dec (off W.S (dt B ψ₀)) 0 :=
  dec_off W.S (dec_of_sh hQ (hbo.2.2.2 ψ₀ hψ))

lemma dec_theta (hQ : BarInvolutionNormFacts B.toPlaces) (hbo : BaseHypotheses B c.R) {Y : Set (Option B.Form)} (hY : IsFormClass₂ B c.R Y) {h : ℕ}
    (ψ : Fin h → Option B.Form) (hψ : ∀ a, ψ a ∈ Y) (i : W.Fam) (y' : ℝ) (hy' : 0 ≤ y') (hι : 0 ≤ W.ι i)
    (u : ℂ) (t : LineParameters h) : Dec (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ y' u t) (y' + W.ι i) := by
  have hYs : ∀ a, ψ a ∈ BoundedRankForms B c.R ∪ Yφ B := fun a => by
    rcases hY with hY | hY
    · exact Or.inl (hY ▸ hψ a)
    · exact Or.inr (hY ▸ hψ a)
  have hw : (u + ArtinGalois.CoefficientwiseIntegralClaims.lυ W i y' u t).re = y' + W.ι i := by simp [ArtinGalois.CoefficientwiseIntegralClaims.lυ]
  have hα : (ArtinGalois.CoefficientwiseIntegralClaims.lα W i y' t).re = 3 * y' + W.ι i := by simp [ArtinGalois.CoefficientwiseIntegralClaims.lα]
  have hz : ∀ a, (ArtinGalois.CoefficientwiseIntegralClaims.lz W i y' t a).re = 2 * y' + 2 * W.ι i := fun a => by simp [ArtinGalois.CoefficientwiseIntegralClaims.lz]
  have hφ : Dec W.φ 0 := dec_base W hQ c.R hbo (ψ₀ := none) (Or.inr rfl)
  have d1 := dec_sh hQ hφ (u + ArtinGalois.CoefficientwiseIntegralClaims.lυ W i y' u t)
  have d2 := dec_sh hQ d1 (ArtinGalois.CoefficientwiseIntegralClaims.lα W i y' t)
  have daz : Dec (az W ψ (ArtinGalois.CoefficientwiseIntegralClaims.lz W i y' t)) (2 * y' + 2 * W.ι i) := by
    unfold az
    exact dec_finset _ _ _ fun a _ =>
      dec_mono (dec_sh hQ (dec_st hQ (dec_base W hQ c.R hbo (hYs a))) _) (by rw [hz a]; linarith)
  have e1 := dec_sh hQ daz (-(u + ArtinGalois.CoefficientwiseIntegralClaims.lυ W i y' u t))
  have e2 := dec_sh hQ e1 (ArtinGalois.CoefficientwiseIntegralClaims.lα W i y' t)
  rw [Complex.neg_re, hw] at e1 e2
  rw [hw] at d1 d2
  rw [hα] at d2 e2
  unfold ArtinGalois.CoefficientwiseIntegralClaims.Θ ArtinGalois.CoefficientwiseIntegralClaims.Θφ ArtinGalois.CoefficientwiseIntegralClaims.Θψ
  exact dec_add (dec_sub (dec_mono d1 (by linarith)) (dec_mono d2 (by linarith)))
    (dec_sub (dec_mono e1 (by linarith)) (dec_mono e2 (by linarith)))

lemma dec_J (hQ : BarInvolutionNormFacts B.toPlaces) (hbo : BaseHypotheses B c.R) (hA4 : W.A4 c) (i : W.Fam) (cf : List (Ptc B)) (y' : ℝ)
    (hy' : 0 ≤ y') (hcf : ∀ ξ ∈ cf, W.Pool c i ξ.1 ∧ ξ.2.re = y') : Dec (W.J cf) (-y') := by
  unfold TowerWithFamilies.J
  refine dec_list _ _ fun x hx => ?_
  obtain ⟨ξ, hξ, rfl⟩ := List.mem_map.1 hx
  have hr : B.rank ξ.1 ≤ c.R := (hcf ξ hξ).1.1
  have hr' : B.rank (B.star ξ.1) ≤ c.R := by rw [(hA4.star ξ.1).2.1]; exact hr
  have b1 : Dec (W.dat (B.star ξ.1)) 0 :=
    dec_base W hQ c.R hbo (ψ₀ := some (B.star ξ.1)) (Or.inl ⟨_, rfl, hr'⟩)
  have b2 : Dec (W.dat ξ.1) 0 := dec_base W hQ c.R hbo (ψ₀ := some ξ.1) (Or.inl ⟨_, rfl, hr⟩)
  have d1 := dec_sh hQ b1 (-ξ.2)
  have d2 := dec_sh hQ b2 ξ.2
  rw [Complex.neg_re, (hcf ξ hξ).2] at d1
  rw [(hcf ξ hξ).2] at d2
  unfold TowerWithFamilies.chg TowerWithFamilies.hm TowerWithFamilies.hp
  exact dec_sub (dec_mono d1 (by linarith)) (dec_mono d2 (by linarith))
end split

end ArtinGaloisProofs.A6Joint
