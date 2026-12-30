import Gln.GaussianModel.AllRanks.Weight.Sections.Convolution
import Gln.GaussianModel.AllRanks.Weight.Sections.ColengthZeros
import Gln.GaussianModel.MaassForms.Curve.Ideals
import Gln.GaussianModel.MaassForms.Descent.CompleteSystems.Orders
import Gln.GaussianModel.MaassForms.Reduction.Valuation.LangtonLatticeIndex

noncomputable section

namespace Grand.Sections

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Sheaf Filter Topology MeasureTheory Maass.Reduction.Valuation
open Places hiding words

variable {Ω : Lin} [World Ω] [Sheaves Ω] {I : Ω.Sheaf Unit} {X : Ω.Sub Unit} {V : Ω.Div} {R : Set Site} {g : ℕ → Equiv.Perm Site} {n : ℕ}

def power (g : ℕ → Equiv.Perm Site) (I : Ω.Sheaf Unit) (n : ℕ) : Ω.Sheaf Unit := ∏ a ∈ .range n, move (g a) I

@[simp] theorem power_zero : power g I 0 = ⊤ := rfl

theorem power_succ : power g I (n + 1) = power g I n * move (g n) I := Finset.prod_range_succ ..

theorem lies_power (o : Lies R I) (g n) : Lies (upTo g R n) (power g I n) :=
  Lies.prod fun _ m => Lies.mono (Lies.image o _) (subset_upTo (Finset.mem_range.1 m))

theorem apart_power (d : Spaced R g) (o : Lies R I) (n) : Sheaf.Apart (power g I n) (move (g n) I) := Lies.apart (lies_power o g n) (Lies.image o _) (d.upTo n)

theorem sat_power (d : Spaced R g) (o : Lies R I) (s : sat I = ⊤) (n) : sat (power g I n) = ⊤ := by
  induction n <;> simp [power_succ, sat_mul (apart_power d o _), *]

theorem height_power (d : Spaced R g) (o : Lies R I) (s : sat I = ⊤) (n) : height (power g I n) = n * height I := by
  induction n <;> simp [power_succ, height_mul (apart_power d o _), sat_power d o s, add_mul, *]

variable [Places Ω]

open Maass.Descent.Systems in
theorem len_power_le {U : Ω.Div} {β : ℝ} (d : Spaced R g) (o : Lies R I) (s : sat I = ⊤) (p : 0 ≤ V) (p' : 0 ≤ U) (β0 : 0 < β) (β1 : β ≤ 1)
    (h : ∀ᵐ q : Ω.Place, order V q ≤ locLen I q) (n : ℕ) : len (Sections.power g I n) (ideal (n • V)) ≤ n * (β * ddeg V + len (ideal U) I) + ddeg U / β := by
  have top (F : Ω.Sheaf Unit) q {a} (z : 0 ≤ a) : lenTo F q a ≤ a := by simpa [lenTo_top q z] using lenTo_mono (le_top (a := F)) q (le_refl a)
  have mean (F : Ω.Sheaf Unit) q {a} (z : 0 ≤ a) : ∫ t, Descent.Systems.cut a t ∂law F q = a - lenTo F q a := by
    unfold Descent.Systems.cut
    rw [integral_toReal (by fun_prop) (by simp), lintegral_min_law _ _ z]
    simpa using top F q z
  have i₁ := integrable_order V
  have i₂ := integrable_order U
  have i₃ := integrable_locLen I
  have i₄ := integrable_lenTo I i₂
  rw [← pow_unit (ideal (n • V)), ← lenMod_order (nsmul_nonneg p n), ← Nat.cast_smul_eq_nsmul ℝ, lenMod_congr (order_smul p n.cast_nonneg)]
  refine (integral_mono_ae (g := fun q => n * (β * order V q + (lenTo I q (order U q) + locLen I q - order U q)) + order U q / β)
    (integrable_lenTo _ (i₁.const_mul _)) (by fun_prop) ?_).trans ?_
  · filter_upwards [h, ae_rk_mul_le I] with q h k
    have z := order_nonneg V q
    replace k : 0 ≤ lenTo I q (order U q) + locLen I q - order U q := by simpa [s] using k (order U q)
    obtain e | τ0 := (order_nonneg U q).eq_or_lt'
    · grw [top _ _ (by positivity), ← h]
      simp [e, mul_add]; positivity
    generalize order U q = τ at k τ0
    have laplace n : ∫ t, decay (β / τ) t ∂law (Sections.power g I n) q = (∫ t, decay (β / τ) t ∂law I q) ^ n := by
      induction n with
      | zero => rw [power_zero, ← sheaf_top, law_sheaf (Class.top _)]; simp [decay]
      | succ n ih => rw [power_succ, law_mul (apart_power d o n), integral_decay_conv (by positivity), ih, law_move, pow_succ]
    have u := lower_tail (e := 1) (a := n * order V q) (x := n * (β * order V q + (lenTo I q τ + locLen I q - τ))) τ0 β0 β1 (by positivity) (by positivity)
      (by simp) (by simp) (laplace n) ((mean I q τ0.le).trans (one_mul _).symm) (by rw [← mul_sub, mul_assoc]; gcongr; nlinarith)
    rw [mean _ _ (by positivity), one_pow] at u
    linarith
  · have e : ∫ q, lenTo I q (order U q) = len I (ideal U) := by simpa [lenMod] using lenMod_order p' I
    simp (disch := fun_prop) only [integral_add, integral_sub, integral_const_mul, integral_div]
    rw [integral_order p, integral_order p', e, integral_locLen, len_swap, height_ideal p']
    gcongr; linarith [hiddenDegree_nonneg I]

theorem locLen_sup_ideal (b : Bdl X) (p : 0 ≤ V) : ∀ᵐ q : Ω.Place, locLen (sheaf X ⊔ ideal V) q = (1 - rk X) * order V q := by
  filter_upwards [law_ideal p, ae_law_finite (ideal V)] with q h f
  have e : order V q = locLen (ideal V) q := by simpa [h, restrict_dirac, order_nonneg] using f.2
  rw [e, locLen, locLen, cork_eq_zero_of_sat_eq_top (by simp [sat_ideal]), cork_eq_zero_of_sat_eq_top (sat_ideal V), ← integral_const_mul]
  simp [tail_sup .ideal_right, tail_sheaf, sheafCorank_sheaf b]

variable [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Maass.Curve Ω G P} {v : C.Var} (W : v.IsFunctionFieldOf) {T : Frame Ω G P}
  {A B E : Divisor G P} {ψ β : Profile G} {x : P}

variable (v) in
def resultant (T : Frame Ω G P) (E : Divisor G P) (β : Profile G) : Ω.Sheaf Unit := sheaf (T.K E) ⊔ sheaf (T.K (β.about v.pt))

theorem order_div_add (A B : Divisor G P) : ∀ᵐ q : Ω.Place, order (W.div (A + B)) q = order (W.div A) q + order (W.div B) q := by
  simpa only [map_add] using order_add (W.div_nonneg A) (W.div_nonneg B)

theorem order_div_smul {c : ℝ} (p : 0 ≤ c) (A : Divisor G P) : ∀ᵐ q : Ω.Place, order (W.div (c • A)) q = c * order (W.div A) q := by
  simpa only [W.div_smul _ p] using order_smul (W.div_nonneg A) p

theorem order_div_mono (l : A ≤ B) : ∀ᵐ q : Ω.Place, order (W.div A) q ≤ order (W.div B) q := by
  obtain ⟨E, rfl⟩ := exists_add_of_le l
  exact (order_div_add W A E).mono fun q h => by simp [h, order_nonneg, -map_add]

include W

theorem sat_resultant (m : T ∈ v.frames) (d : v.Div E) (w : E.mass + β.mass ≤ T.width) : sat (resultant v T E β) = T.K 0 := by
  rw [resultant, Hom.map_sup, sat_sheaf (Ideals.bdl_kernel_of_div W m d), sat_sheaf (W.bdl_iff.2 (v.subbundle_kernel m β)),
    ← T.K_inf ((Divisor.mass_mono (sup_le le_self_add le_add_self)).trans (by simpa)), (v.disjoint_about d β).symm.eq_bot]; rfl

theorem resultant_add (m : T ∈ v.frames) (d : v.Div E) :
    sheaf (T.K E) ⊓ resultant v T (E + A) β = resultant v (T.sub E) A β ∧ sheaf (T.K E) ⊔ resultant v T (E + A) β = resultant v T E β := by
  have b := Ideals.bdl_kernel_of_div W m d
  have l := sheaf_mono b (T.K_anti (le_self_add (b := A)))
  constructor
  · rw [resultant, inf_comm, sup_inf_assoc_of_le _ l, inf_comm, ← sheaf_inf b (W.bdl_iff.2 (v.subbundle_kernel m β)), ← T.K_add (v.disjoint_about d β).symm]; rfl
  · rw [resultant, ← sup_assoc, sup_eq_left.2 l]; rfl

theorem locLen_add (m : T ∈ v.frames) (d : v.Div E) (a : v.Div A) (w : (E + A).mass + β.mass ≤ T.width) :
    ∀ᵐ q : Ω.Place, locLen (resultant v T E β) q + locLen (resultant v (T.sub E) A β) q = locLen (resultant v T (E + A) β) q := by
  simpa [resultant_add W m d] using locLen_sup_add_inf (((sat_sheaf_le _).trans (T.K_le E)).trans (sat_resultant W m (d.add a) w).ge)

theorem le_locLen_box (m : T ∈ v.frames) (a : v.Div A) (b : v.Div B) (h : IsBox β A B) (w : A.mass + β.mass ≤ T.width) :
    ∀ᵐ q : Ω.Place, T.unit * order (W.div (A.mass • B)) q ≤ locLen (resultant v T A β) q := by
  have n := Ideals.bdl_kernel_of_div W m v.div_zero
  have k := sheaf_mono n (T.K_le A)
  have l : resultant v T A β ≤ sheaf (T.K 0) ⊓ (sheaf (T.K A) ⊔ ideal (W.div B)) := by
    have := W.vanishes_of_isBox m a b h
    unfold resultant; clear * - this k; order
  filter_upwards [locLen_anti l (by simp [sat_resultant W m a w, sat_ideal, sat_sheaf n]), order_div_smul W A.mass_nonneg B,
    locLen_sup_add_inf (F := sheaf (T.K 0)) (G := sheaf (T.K A) ⊔ ideal (W.div B)) (by simp [sat_ideal]),
    locLen_sup_ideal n (W.div_nonneg B), locLen_sup_ideal (Ideals.bdl_kernel_of_div W m a) (W.div_nonneg B)] with q h₁ h₂ h₃ h₄ h₅
  have := β.mass_nonneg
  rw [← sup_assoc, sup_eq_left.2 k, h₄, h₅, T.rk_K_of_le (by simp; linarith [A.mass_nonneg]), T.rk_K_of_le (by linarith), Divisor.mass_zero, locLen_sheaf] at h₃
  rw [h₂]; linarith

theorem le_locLen_sum {ι : Type} {A B : ι → Divisor G P} (a : ∀ i, v.Div (A i)) (b : ∀ i, v.Div (B i)) (h : ∀ i, IsBox β (A i) (B i)) (s : Finset ι)
    (m : T ∈ v.frames) (w : (∑ i ∈ s, A i).mass + β.mass ≤ T.width) :
    ∀ᵐ q : Ω.Place, T.unit * order (W.div (∑ i ∈ s, (A i).mass • B i)) q ≤ locLen (resultant v T (∑ i ∈ s, A i) β) q := by
  induction s using Finset.cons_induction generalizing T with
  | empty => exact (order_div_add W 0 0).mono fun q h => by simp_all
  | cons i s _ ih =>
    simp only [Finset.sum_cons] at w ⊢
    have u := Divisor.mass_add (A i) (∑ i ∈ s, A i)
    filter_upwards [locLen_add W m (a i) (Finset.sum_induction _ _ (fun _ _ => .add) v.div_zero fun i _ => a i) w,
      ih (v.sub_mem m (a i)) (by rw [Frame.sub_width]; linarith), le_locLen_box W m (a i) (b i) (h i) (by linarith [(∑ i ∈ s, A i).mass_nonneg]),
      order_div_add W ((A i).mass • B i) (∑ i ∈ s, (A i).mass • B i)] with q h₁ h₂ h₃ h₄
    rw [Frame.sub_unit] at h₂
    rw [h₄]; linarith

theorem len_resultant_le {ι : Type} {A B : ι → Divisor G P} (a : ∀ i, v.Div (A i)) (b : ∀ i, v.Div (B i)) (h : ∀ i, IsBox β (A i) (B i)) (s : Finset ι)
    (m : T ∈ v.frames) (w : (∑ i ∈ s, A i).mass + β.mass ≤ T.width) : len (ideal (W.div (∑ i ∈ s, B i)) * sheaf (T.K 0)) (resultant v T (∑ i ∈ s, A i) β) ≤
      height (resultant v T (∑ i ∈ s, A i) β) - T.unit * ∑ i ∈ s, (A i).mass * (B i).mass := by
  induction s using Finset.cons_induction generalizing T with
  | empty => simp [ideal_zero, resultant, len_of_le]
  | cons i s _ ih =>
    simp only [Finset.sum_cons] at w ⊢
    have d : v.Div (∑ i ∈ s, A i) := Finset.sum_induction _ _ (fun _ _ => .add) v.div_zero fun i _ => a i
    generalize ∑ i ∈ s, A i = E at *
    generalize ∑ i ∈ s, B i = U at *
    have u := Divisor.mass_add (A i) E
    have w₁ : (A i).mass + β.mass ≤ T.width := by linarith [E.mass_nonneg]
    obtain ⟨e, f⟩ := resultant_add (A := E) (β := β) W m (a i)
    have s₁ := sat_resultant W m (a i) w₁
    have s₂ := sat_resultant W m ((a i).add d) w
    have n := Ideals.bdl_kernel_of_div W m v.div_zero
    have k := Ideals.bdl_kernel_of_div W m (a i)
    have l := sheaf_mono n (T.K_le (A i))
    have h₁ := ih (v.sub_mem m (a i)) (by rw [Frame.sub_width]; linarith)
    rw [Frame.sub_K, add_zero, Frame.sub_unit, ← e, len_eq, ← inf_assoc, inf_eq_left.2 ((mul_le_inf ..).trans inf_le_right), ← len_eq] at h₁
    have h₂ := height_sup_add_inf (sheaf (T.K (A i))) (resultant v T (A i + E) β)
    have h₃ := len_triangle (F := ideal (W.div U) * (ideal (W.div (B i)) * sheaf (T.K 0))) (G := ideal (W.div U) * resultant v T (A i) β)
      (H := resultant v T (A i + E) β) (by simp [sat_mul, sat_ideal, s₁, sat_sheaf n]) (by simp [sat_mul, sat_ideal, s₁, s₂])
    rw [len_mul_right .ideal_left .ideal_left (by simp [sat_mul, sat_ideal, s₁, sat_sheaf n]), sat_ideal, show rk (⊤ : Ω.Sub Unit) = 1 by simp, ← mul_assoc,
      ← ideal_add (W.div_nonneg _) (W.div_nonneg _), ← map_add, add_comm U] at h₃
    nth_rw 2 [← f] at h₃
    rw [Apart.mul_sup .ideal_left .ideal_left, len_sup_eq, sup_eq_right.2 ((mul_le_inf ..).trans inf_le_right), len_of_le ((mul_le_inf ..).trans inf_le_right)] at h₃
    have h₄ := height_sup_add_inf (sheaf (T.K 0) ⊓ ideal (W.div (B i))) (sheaf (T.K (A i)))
    have z := W.vanishes_of_isBox m (a i) (b i) (h i)
    rw [inf_right_comm, inf_eq_right.2 l, height_sheaf_inf_ideal (W.div_nonneg _) n, height_sheaf_inf_ideal (W.div_nonneg _) k, height_sheaf k,
      (W.neutral_iff.2 (v.const_K_zero m)).2, W.divisorDegree_div (b i), T.rk_K_of_le (by linarith [β.mass_nonneg]),
      T.rk_K_of_le (by simp; linarith [β.mass_nonneg, (A i).mass_nonneg]), Divisor.mass_zero] at h₄
    have h₅ : len (ideal (W.div (B i)) * sheaf (T.K 0)) (resultant v T (A i) β) =
        height (resultant v T (A i) β) - height (sheaf (T.K 0) ⊓ ideal (W.div (B i)) ⊔ sheaf (T.K (A i))) := by
      rw [len, mul_sheaf .ideal_left]; congr 2; unfold resultant; clear * - z; order
    rw [f, height_neutral (W.neutral_iff.2 (v.const_K m (a i)))] at h₂
    linarith

theorem exists_len_resultant (r : v.Rational x) (ψ β : Profile G) {ε : ℝ} (p : 0 < ε) : ∃ U : Ω.Div, 0 ≤ U ∧ ∀ T ∈ v.frames, ψ.mass + β.mass ≤ T.width →
    len (ideal U * sheaf (T.K 0)) (resultant v T (ψ.about x) β) ≤ height (resultant v T (ψ.about x) β) - T.unit * (ψ.mass * β.mass - ε) := by
  obtain ⟨δ, (d : 0 < δ), h⟩ := (eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)) |>.and <| nhdsWithin_le_nhds <|
    ((cross ψ β).tendsto_mass_lower.comp ((by fun_prop : Continuous fun δ => 2 * δ * ψ.mass).tendsto' 0 0 (by simp))).eventually_const_le (sub_lt_self _ p)).exists
  obtain ⟨n, α, y, box, e, l⟩ := exists_cross_le ψ β (Divisor.thin_isBox (P := P) β.star d) d
  have f : ∑ i, (α i).about (y i • x) = ψ.about x := by simp only [← e, Divisor.about_sum, Divisor.about_about]
  refine ⟨_, W.div_nonneg (∑ i, (β.star.lower δ).about (y i • x)), fun T m w => ?_⟩
  have u := len_resultant_le W (fun i => (r.smul (y i)).div (α i)) (fun i => (r.smul (y i)).div _) (fun i => Divisor.isBox_star.1 (box i _)) .univ m
    (by rw [f]; simpa)
  rw [f] at u
  exact u.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left (by simpa using le_trans h (Divisor.mass_mono l)) T.unit_pos.le) _)

theorem le_locLen (m : T ∈ v.frames) (r : v.Rational x) (w : ψ.mass + β.mass ≤ T.width) :
    ∀ᵐ q : Ω.Place, order (W.div ((T.unit • cross ψ β).about x)) q ≤ locLen (resultant v T (ψ.about x) β) q := by
  let f (φ : Profile G) (q : Ω.Place) := T.unit * order (W.div (φ.about x)) q
  have i φ : Integrable (f φ) := (integrable_order _).const_mul _
  have mass φ : ∫ q, f φ q = T.unit * φ.mass := by simp [f, integral_const_mul, integral_order (W.div_nonneg _), W.divisorDegree_div (r.div φ)]
  have mono {φ χ : Profile G} (l : φ ≤ χ) : f φ ≤ᵐ[volume] f χ :=
    (order_div_mono W (Divisor.about_mono l x)).mono fun _ h => mul_le_mul_of_nonneg_left h T.unit_pos.le
  have low {δ} (p : 0 < δ) : f ((cross ψ β).lower (2 * δ * ψ.mass)) ≤ᵐ[volume] locLen (resultant v T (ψ.about x) β) := by
    obtain ⟨n, α, y, box, e, l⟩ := exists_cross_le ψ β (Divisor.thin_isBox (P := P) β.star p) p
    refine (mono l).trans ?_
    subst e
    simpa only [f, Divisor.about_sum, Divisor.about_smul, Divisor.about_about, Divisor.mass_about, EventuallyLE] using
      le_locLen_sum W (fun i => (r.smul (y i)).div (α i)) (fun i => (r.smul (y i)).div _) (fun i => Divisor.isBox_star.1 (box i _)) .univ m (by simpa using w)
  have j := ((i (cross ψ β)).sub' (integrable_locLen (resultant v T (ψ.about x) β))).pos_part
  have t := (((cross ψ β).tendsto_mass_lower.comp ((by fun_prop : Continuous fun δ => 2 * δ * ψ.mass).tendsto' 0 0 (by simp))).const_mul T.unit).const_sub
    (T.unit * (cross ψ β).mass)
  rw [sub_self] at t
  have z : ∫ q, max (f (cross ψ β) q - locLen (resultant v T (ψ.about x) β) q) 0 ≤ 0 :=
    ge_of_tendsto (t.mono_left (nhdsWithin_le_nhds (s := .Ioi 0))) <| eventually_nhdsWithin_of_forall fun δ p => by
      rw [Function.comp_apply, ← mass, ← mass, ← integral_sub (i _) (i _)]
      refine integral_mono_ae j ((i _).sub (i _)) ?_
      filter_upwards [low p, mono (φ := (cross ψ β).lower (2 * δ * ψ.mass)) (χ := cross ψ β) (Divisor.le_def.2 (by simp))] with q a b
      exact max_le (by linarith) (by linarith)
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => le_max_right ..) j).1 (z.antisymm (integral_nonneg fun _ => le_max_right ..)),
    order_div_smul W T.unit_pos.le ((cross ψ β).about x)] with q h e
  simpa [Divisor.about_smul, e] using h

end Grand.Sections
