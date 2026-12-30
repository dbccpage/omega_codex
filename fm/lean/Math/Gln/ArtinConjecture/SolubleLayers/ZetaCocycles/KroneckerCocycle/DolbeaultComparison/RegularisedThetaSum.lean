import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.DolbeaultComparison.LocalClass
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.DolbeaultComparison.RegularisedSum
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ThetaFunctions.BergmanKernel

noncomputable section
open Filter Topology Set Metric

namespace ArtinSoluble.Z.K.DolbeaultComparison

open Bornology Matrix MeasureTheory
open scoped ComplexOrder

variable {J T : Type} [Fintype J] [DecidableEq J] {z v : J → ℂ} {f : SmoothFunctionRing (J → ℂ)}

section
variable (H : Matrix J J ℂ)

def hb (v : J → ℂ) : SmoothFunctionRing (J → ℂ) := ∑ j, (v ᵥ* H) j • cb 0 j
def hs : SmoothFunctionRing (J → ℂ) := ∑ j, co 0 j * hb H (Pi.single j 1)

@[simp] theorem hb_apply_eq_herm : hb H v z = herm H v z := by rw [herm, dotProduct_mulVec]; simp [hb, dotProduct]
@[simp] theorem hs_apply : hs H z = herm H z z := by simp [hs, herm]; rfl
@[simp] theorem dz_hb_eq_zero {w} : dz w (hb H v) = 0 := by simp [hb]
@[simp] theorem dz_hs_eq_hb : dz v (hs H) = hb H v := by ext; simp [hs, wd_mul, herm]; rfl

theorem hermitian_mem_degree_one (v) : (fun _ : T => hb H v) ∈ sym 1 := by
  rw [hb, ← Finset.sum_fn]
  exact sum_mem fun j _ => (sym 1).smul_mem ((v ᵥ* H) j) (sym_linear (f := cb 0 j) (by simp [norm_le_pi_norm]) fun _ => ⟨_, dirDeriv_conjCoord⟩)

theorem hs_sym : (fun _ : T => hs H) ∈ sym 2 := by
  rw [hs, ← Finset.sum_fn]
  refine sum_mem fun j _ => ?_
  have := SetLike.mul_mem_graded (A := sym) (sym_linear (f := co 0 j) (by simp [norm_le_pi_norm]) fun _ => ⟨_, dirDeriv_coord⟩) (hermitian_mem_degree_one (T := T) H (Pi.single j 1))
  rwa [one_add_one_eq_two] at this

def ex (f : SmoothFunctionRing (J → ℂ)) : SmoothFunctionRing (J → ℂ) := .mk _ f.smooth.cexp
@[simp] theorem ex_apply : ex f z = Complex.exp (f z) := rfl
theorem partialDeriv_exp₂ : pd v (ex f) = ex f * pd v f := SmoothFunctionRing.ext fun z => congr($((f.diff z).hasFDerivAt.cexp.fderiv) v)
theorem dz_ex_eq_ex_mul_dz : dz v (ex f) = ex f * dz v f := by simp [wd_eq, partialDeriv_exp₂, mul_add]
@[simp] theorem partialDeriv_one : pd v 1 = 0 := SmoothFunctionRing.ext fun z => partialDeriv_eq_of_hasFDerivAt₂ (f := 1) (hasFDerivAt_const (1 : ℂ) z)

theorem pd_inv {g : SmoothFunctionRing (J → ℂ)} (h : ∀ᶠ y in 𝓝 z, g y * f y = 1) (m : ℕ) (v) : pd v (g ^ m) z = -m * (pd v f z * g z ^ (m + 1)) := by
  have a := partialDeriv_congr_of_eventuallyEq (v := v) (f := g * f) (g := 1) h
  simp [partialDeriv_mul₄] at a
  induction m with
  | zero => simp
  | succ m ih => simp [pow_succ, partialDeriv_mul₄, ih]; linear_combination g z ^ m * (g z * a - pd v g z * h.self_of_nhds)

variable {H} (pos : H.PosDef)
include pos

theorem inv_symb {g : SmoothFunctionRing (J → ℂ)} (h : ∀ᶠ z in cobounded _, g z * hs H z = 1) : (fun _ => g) ∈ symb _ Unit := by
  obtain ⟨c, p, l⟩ := Th.herm_ge pos
  rw [← pow_one g]
  refine ⟨_, sym_chain (hs_sym H) p (.of_forall fun z => (l z).trans (by simp [Complex.re_le_norm])) (fun m _ => g ^ m) (fun m => ⟨1, -m, ?_⟩) 1⟩
  filter_upwards [h, far h 1] with z a b _
  exact ⟨by rw [SmoothFunctionRing.pow_apply, ← mul_pow, a]; simp, pd_inv (eventually_of_mem (closedBall_mem_nhds z one_pos) b) m⟩

theorem ex_sym (t : T → ℝ) (ht : ∀ i, 0 < t i) (m : ℕ) : (fun i => (t i : ℂ) ^ m • ex (J := J) (-(t i : ℂ) • (hs H - 1))) ∈ sym (V := J → ℂ) (T := T) (-(2 * m : ℕ)) := by
  obtain ⟨c, p, l⟩ := Th.herm_ge pos
  have : ∀ᶠ z in cobounded _, ∃ r : ℝ, (hs H - 1) z = r ∧ c / 2 * ‖z‖ ^ 2 ≤ r :=
    ((((tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cobounded_atTop).const_mul_atTop p).eventually_ge_atTop 2).mono fun z (h : 2 ≤ c * ‖z‖ ^ 2) =>
      ⟨(herm H z z).re - 1, by simpa [herm] using Complex.eq_re_of_ofReal_le (r := 0) (pos.posSemidef.dotProduct_mulVec_nonneg (star z)), by linarith [l z]⟩
  refine sym_chain (N := hs H - 1) ((sym 2).sub_mem (hs_sym H) (sym_mono (SetLike.one_mem_graded sym) zero_le_two)) (half_pos p)
    (this.mono fun z ⟨r, e, h⟩ => by rw [e]; simpa using h.trans (le_abs_self r)) (fun m i => (t i : ℂ) ^ m • ex (-(t i : ℂ) • (hs H - 1)))
    (fun m => ⟨m.factorial, -1, this.mono fun z ⟨r, e, h⟩ i => ?_⟩) m
  generalize hs H - 1 = N at e ⊢
  have r0 : 0 ≤ r := le_trans (by positivity) h
  have := Real.pow_div_factorial_le_exp _ (mul_nonneg (ht i).le r0) m
  rw [div_le_comm₀ (by positivity) (by positivity)] at this
  exact ⟨le_trans (le_of_eq (by simp [e, Complex.norm_exp, abs_of_nonneg r0, abs_of_pos (ht i), Real.exp_neg, -Complex.coe_smul]; ring)) this, fun v => by simp [partialDeriv_exp₂, -Complex.coe_smul]; ring⟩
end

variable (J) in
def orth : Set (J → ℝ) := {t | ∀ i, 0 < t i}

theorem orth_eq : orth J = univ.pi fun _ => Ioi 0 := by ext; simp [orth]
theorem orth_meas : MeasurableSet (orth J) := orth_eq (J := J) ▸ .univ_pi fun _ => measurableSet_Ioi

theorem int_orth {𝕜 : Type} [RCLike 𝕜] (f : J → ℝ → 𝕜) : ∫ t in orth J, ∏ i, f i (t i) = ∏ i, ∫ t in Ioi 0, f i t := by
  rw [orth_eq, volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod]

def integralPairs (O : Set (J → ℂ)) : Submodule ℂ (((J → ℝ) → SmoothFunctionRing (J → ℂ)) × SmoothFunctionRing (J → ℂ)) where
  carrier := {x | ∀ z ∈ O, Integrable (x.1 · z) (volume.restrict (orth J)) ∧ ∫ t in orth J, x.1 t z = x.2 z}
  zero_mem' := by simp
  add_mem' a b z h := ⟨(a z h).1.add (b z h).1, by simp [integral_add, a z h, b z h]⟩
  smul_mem' c _ a z h := ⟨(a z h).1.const_mul c, by simp [integral_const_mul, a z h]⟩

variable {H : J → Matrix J J ℂ} {g : J → SmoothFunctionRing (J → ℂ)} {O : Set (J → ℂ)} {Q : (J → ℂ) → ℂ}

variable (H) in
def gaussianFactor (t : J → ℝ) : SmoothFunctionRing (J → ℂ) := ex (-∑ i, (t i : ℂ) • hs (H i))

theorem op_mul_heat_apply (hQ : Poly Q) (hf : ∀ v, dz v f = 0) (t z) :
    op Q (f * gaussianFactor H t) z = Q (-((∑ i, (t i : ℂ) • H i) *ᵥ star z)) * (f * gaussianFactor H t) z := by
  have d : ∀ v, dz v (f * gaussianFactor H t) = -hb (∑ i, (t i : ℂ) • H i) v * (f * gaussianFactor H t) := fun v => by
    ext; simp [wd_mul, hf, gaussianFactor, dz_ex_eq_ex_mul_dz, herm, sum_mulVec, dotProduct_sum, smul_mulVec, -Complex.coe_smul]; ring
  generalize ∑ i, (t i : ℂ) • H i = A at d; generalize f * gaussianFactor H t = G at d
  suffices ∃ q, (∀ v, dz v q = 0) ∧ q z = Q (-(A *ᵥ star z)) ∧ op Q G = q * G by obtain ⟨q, h⟩ := this; simp [h]
  induction hQ with
  | one => exact ⟨1, by simp⟩
  | add _ _ a b => obtain ⟨⟨q, a⟩, r, b⟩ := And.intro a b; exact ⟨q + r, by simp [a, b, add_mul]⟩
  | smul c _ a => obtain ⟨q, a⟩ := a; exact ⟨c • q, by simp [a]⟩
  | mul v h a => obtain ⟨q, a⟩ := a; exact ⟨-hb A v * q, by simp [a, h.op_mul, wd_mul, d, herm, dotProduct_comm v]; ring⟩

variable (pos : ∀ i, (H i).PosDef) (hO : IsOpen O) (hg : ∀ i, ∀ z ∈ O, g i z * hs (H i) z = 1)
include pos hO hg

theorem op_mul_heat_mem_ints (hQ : Poly Q) (f) : (fun t => op Q (f * gaussianFactor H t), op Q (f * ∏ i, g i)) ∈ integralPairs O := by
  let G := fun m : J → ℕ => ∏ i, ((m i).factorial : ℂ) • g i ^ (m i + 1)
  let S : Submodule ℂ (((J → ℝ) → SmoothFunctionRing (J → ℂ)) × SmoothFunctionRing (J → ℂ)) :=
    .span ℂ {x | ∃ f m, (∀ t, x.1 t = mon m (t ·) • (f * gaussianFactor H t)) ∧ ∀ z ∈ O, x.2 z = f z * G m z}
  have gen : ∀ f m, (fun t : J → ℝ => mon m (t ·) • (f * gaussianFactor H t), f * G m) ∈ S := fun f m => Submodule.subset_span ⟨f, m, fun _ => rfl, fun _ _ => rfl⟩
  have d : ∀ v, S ≤ S.comap (((dz v).compLeft _).prodMap (dz v)) := fun v => Submodule.span_le.2 fun x ⟨f, m, a, b⟩ => by
    refine (S.add_mem_iff_left (sum_mem fun i (_ : i ∈ Finset.univ) => gen (f * hb (H i) v) (m + Pi.single i 1))).1
      (Submodule.subset_span ⟨dz v f, m, fun t => SmoothFunctionRing.ext fun z => ?_, fun z hz => ?_⟩)
    · have : dz v (gaussianFactor H t) = -(gaussianFactor H t * ∑ i, (t i : ℂ) • hb (H i) v) := by simp [gaussianFactor, dz_ex_eq_ex_mul_dz]
      simp [Prod.fst_sum, a, wd_mul, mon_succ, this, -Complex.coe_smul]
      rw [Finset.sum_congr (f := fun i => _ * _ * _) rfl (g := fun i => mon m (t ·) * f z * gaussianFactor H t z * (t i * herm (H i) v z)) fun _ _ => by ring,
        ← Finset.mul_sum]; ring
    have s : ∀ j, G (m + Pi.single j 1) z = (m j + 1) * g j z * G m z := fun j => by
      rw [← Fintype.prod_ite_eq' j fun j => (m j + 1) * g j z]
      simp only [G, SmoothFunctionRing.prod_apply, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by by_cases h : i = j <;> simp [h, Nat.factorial_succ]; ring
    have : dz v (G m) z = -(∑ i, dz v (hs (H i)) z * ((m i + 1) * g i z)) * G m z := by
      simp only [G]
      induction (Finset.univ : Finset J) using Finset.cons_induction with
      | empty => simp
      | cons i s _ ih =>
        simp only [Finset.prod_cons, Finset.sum_cons, wd_mul, SmoothFunctionRing.add_apply, SmoothFunctionRing.mul_apply, ih, _root_.map_smul, SmoothFunctionRing.smul_apply, SmoothFunctionRing.pow_apply]
        simp only [wd_apply, pd_inv (eventually_of_mem (hO.mem_nhds hz) (hg i))]; push_cast; ring
    simp [Prod.snd_sum, wd_congr (g := f * G m) (eventually_of_mem (hO.mem_nhds hz) b), wd_mul, this, s, Finset.sum_mul, Finset.mul_sum, mul_assoc]; ring
  refine (show S ≤ integralPairs O from Submodule.span_le.2 fun x ⟨f, m, a, b⟩ z hz => ?_) ?_
  · have : ∫ t in orth J, ∏ i, (t i : ℂ) ^ m i * Complex.exp (-(hs (H i) z * t i)) = G m z := by
      rw [int_orth fun i t => (t : ℂ) ^ m i * Complex.exp (-(hs (H i) z * t)), SmoothFunctionRing.prod_apply]
      refine Finset.prod_congr rfl fun i _ => ?_
      have p : 0 < hs (H i) z := lt_of_le_of_ne (by simpa [herm] using (pos i).posSemidef.dotProduct_mulVec_nonneg (star z))
        (right_ne_zero_of_mul_eq_one (hg i z hz)).symm
      have := Complex.integral_cpow_mul_exp_neg_mul_Ioi (a := (m i + 1 : ℕ)) (by simp; positivity) p.1
      rw [← Complex.eq_re_of_ofReal_le (r := 0) p.le, Complex.cpow_natCast, ← eq_one_div_of_mul_eq_one_left (hg i z hz), mul_comm] at this
      simpa [Complex.Gamma_nat_eq_factorial] using this
    have e : ∀ t, x.1 t z = f z * ∏ i, (t i : ℂ) ^ m i * Complex.exp (-(hs (H i) z * t i)) := fun t => by
      simp [a, gaussianFactor, mon, Finset.prod_mul_distrib, ← Complex.exp_sum, mul_comm (herm _ _ _), -Complex.coe_smul]; ring
    simp only [e, integral_const_mul, this, b z hz, and_true]
    exact (Integrable.of_integral_ne_zero (by rw [this]; simp [G, Finset.prod_eq_zero_iff, Nat.factorial_ne_zero,
      fun i => left_ne_zero_of_mul_eq_one (hg i z hz)])).const_mul _
  induction hQ with
  | one => simpa [G] using gen f 0
  | add _ _ a b => rw [map_add]; exact S.add_mem a b
  | smul c _ a => rw [_root_.map_smul]; exact S.smul_mem c a
  | mul v h a => 
    have := d v a
    rw [h.op_mul]; generalize dz v = T at this ⊢; exact this

theorem Reg.gauss {P : Per (J → ℂ)} {Λ : Submodule ℤ (J → ℂ)} [DiscreteTopology Λ] {α F} (h : Reg P α f F)
    (hf : ∀ z, f z = (of fun i => H i *ᵥ star z).det * ∏ i, g i z) (one : ∃ ν ∈ P.kill, (ν.sum fun _ c => c) = 1)
    (hα : α ∈ tame Λ) (gα : α ∈ DolbeaultComparison.good P sh) (sp : ∀ l, α l = 0 ∨ l ∈ Λ ∧ -l ∈ O) (per : ∀ a ∈ P.L, ∀ z ∈ O, z - a ∈ O) :
    F 0 = (-1) ^ Fintype.card J * gauss H α := by
  obtain ⟨Δ, eΔ, dΔ, sΔ⟩ : ∃ Δ : SmoothFunctionRing (J → ℂ), (∀ z, Δ z = (of fun i => H i *ᵥ star z).det) ∧ (∀ v, dz v Δ = 0) ∧ ∀ T, (fun _ => Δ) ∈ symb _ T := by
    let R : Subalgebra ℂ (SmoothFunctionRing (J → ℂ)) := {
      carrier := {f | (∀ v, dz v f = 0) ∧ ∀ T, (fun _ => f) ∈ symb _ T}
      mul_mem' := fun a b => ⟨by simp [wd_mul, a.1, b.1], fun T => mul_mem (a.2 T) (b.2 T)⟩
      add_mem' := fun a b => ⟨by simp [a.1, b.1], fun T => add_mem (a.2 T) (b.2 T)⟩
      algebraMap_mem' := fun c => ⟨by simp, fun T => (symb _ T).algebraMap_mem c⟩ }
    refine ⟨(of fun i j => hb (H i) (Pi.single j 1)).det, fun z => ((ev z).map_det _).trans (by congr 1; ext; simp [herm]), show _ ∈ R from ?_⟩
    rw [det_apply']
    exact sum_mem fun _ _ => mul_mem (intCast_mem _ _) (prod_mem fun _ _ => ⟨fun _ => dz_hb_eq_zero _, fun _ => ⟨1, hermitian_mem_degree_one _ _⟩⟩)
  obtain rfl : f = Δ * ∏ i, g i := by ext; simp [hf, eΔ]
  let G := fun t : J → ℝ => Δ * ∏ i, ex (-(t i : ℂ) • (hs (H i) - 1))
  have eG : ∀ t, Δ * gaussianFactor H t = ((∏ i, Real.exp (-t i) : ℝ) : ℂ) • G t := fun t => by
    ext z; simp [G, gaussianFactor, ← Complex.exp_sum, mul_left_comm _ (Δ z), ← Complex.exp_add, mul_sub, -Complex.coe_smul]
    left; congr 1; ring
  have sG : (fun t : orth J => G t) ∈ symb _ _ := by
    convert mul_mem (sΔ _) (prod_mem fun i (_ : i ∈ Finset.univ) => ⟨_, ex_sym (pos i) (fun t : orth J => t.1 i) (·.2 i) 0⟩)
    simp [G]
  obtain ⟨ν, a, b⟩ := one
  obtain ⟨k, hk⟩ := (tame_bound (T := orth J) hα).exists
  obtain ⟨n, hF, s, fix⟩ := ((h ν a b).and ((sym_mu sG b k).and (mu_fix (gα.2 ν a)))).exists
  obtain ⟨u, su, hu⟩ := hk _ s 0
  have sub : ∀ {f F}, Sums α f F → ∑' l : Λ, op (α l) f (0 - l.1) = F 0 := fun h =>
    ((hasSum_subtype_iff_of_support_subset (s := Λ) fun l n => ((sp l).resolve_left fun e => n (by simp [e])).1).2 (h 0)).tsum_eq
  have int : ∀ l, Integrable (fun t => op (α l) (mu tr ν n (Δ * gaussianFactor H t)) (0 - l)) (volume.restrict (orth J)) ∧
      ∫ t in orth J, op (α l) (mu tr ν n (Δ * gaussianFactor H t)) (0 - l) = op (α l) (mu tr ν n (Δ * ∏ i, g i)) (0 - l) := fun l => by
    obtain e | ⟨-, m⟩ := sp l
    · simp [e]
    have p : ∀ (x : (J → ℝ) → _) t, mu tr ν n (x t) = mu (fun a => (tr a).compLeft _) ν n x t := fun x t =>
      (isRel_map (LinearMap.proj (φ := fun _ => SmoothFunctionRing (J → ℂ)) t)).mu (fun a _ _ e => congrArg (tr a) e) ν n rfl
    simpa only [← p, ops_mu (tame_poly hα l).ops, zero_sub] using mu_mem (t := fun a => (tr a).compLeft _) (t' := tr) (integralPairs O)
      (fun x hx _ _ h z hz => h _ (per x (P.mem ν a x hx) z hz)) n (op_mul_heat_mem_ints pos hO hg (tame_poly hα l) Δ) _ m
  have : Countable Λ := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  have w : ∫ t in orth J, ∏ i, Real.exp (-t i) = 1 := by rw [int_orth fun _ t => Real.exp (-t), integral_exp_neg_Ioi_zero]; simp
  simp only [← sub hF, ← (int _).2]
  rw [integral_tsum_of_summable_integral_norm (fun l : Λ => (int l).1) ((su.comp_injective Subtype.val_injective).of_norm_bounded_eventually
    ((Subtype.val_injective.tendsto_cofinite.eventually hu).mono fun l h => ?_)), K.gauss, ← integral_const_mul]
  swap
  · refine (norm_integral_le_of_norm_le ((integrable_of_integral_eq_one w).mul_const (u l))
      (ae_restrict_of_forall_mem orth_meas fun t ht => ?_)).trans (by rw [integral_mul_const, w, one_mul]; rfl)
    grw [norm_norm, eG, _root_.map_smul, _root_.map_smul, SmoothFunctionRing.smul_apply, norm_mul, Complex.norm_of_nonneg (by positivity), ← h ⟨t, ht⟩ 0 (by simp)]
  refine setIntegral_congr_fun orth_meas fun t ht => ?_
  obtain ⟨k, hk⟩ := tame_sums hα
  obtain ⟨j, hj⟩ := sΔ Unit
  obtain ⟨F, hF, -⟩ := hk (Δ * gaussianFactor H t) (by
    obtain e | e := isEmpty_or_nonempty J
    · exact sym_van ((eventually_cobounded_le_norm 1).mono fun z h => by norm_num [Subsingleton.elim z 0] at h)
    have := Fintype.card_pos (α := J)
    convert Submodule.smul_mem _ ((∏ i, Real.exp (-t i) : ℝ) : ℂ) (sym_mono (k' := k) (SetLike.mul_mem_graded hj
      (SetLike.prod_mem_graded sym _ _ (F := .univ) fun i _ => Submodule.smul_mem _ ((t i : ℂ) ^ (j - k).natAbs)⁻¹
        (ex_sym (pos i) (fun _ => t i) (fun _ => ht i) (j - k).natAbs))) (by simp; nlinarith [le_abs_self (j - k), abs_nonneg (j - k)]))
    simp [eG, G, fun i => (ht i).ne'])
  rw [sub (hF.absorb hα fix), ← (hF 0).tsum_eq, gaussAt, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  rw [op_mul_heat_apply (tame_poly hα l) dΔ, SmoothFunctionRing.mul_apply, eΔ, show (of fun i => H i *ᵥ star (0 - l)) = -of fun i => H i *ᵥ star l by ext; simp [mulVec_neg], det_neg]
  simp [gaussianFactor, herm, sum_mulVec, dotProduct_sum, smul_mulVec, mulVec_neg, -Complex.coe_smul]; ring

end ArtinSoluble.Z.K.DolbeaultComparison
