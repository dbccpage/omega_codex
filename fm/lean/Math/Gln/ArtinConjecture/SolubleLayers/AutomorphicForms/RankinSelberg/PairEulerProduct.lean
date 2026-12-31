import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.InverseRoots
import Gln.ArtinConjecture.GaloisFields.LFunctions.PairSeries.EulerIdentity
noncomputable def ArtinGaloisProofs.a12_l1d.PairCounting.standardInverseRoots {k : Type} [Field k] [NumberField k] (f : RamanujanSelberg.Form k) (w : RamanujanSelberg.Pl k) : Multiset ℂ :=
  Classical.epsilon fun M => ∃ a ε r V Φ, LocalCorrespondence.IsLocalLanglandsData a ε r ∧ ArtinGalois.Aut.HasFiniteLocalParameter r w f.φ V ∧ LocalCorrespondence.LF.deg Φ = -1 ∧ M = ArtinGaloisProofs.a12_l1d.rt V Φ
section
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_l1d.PairCounting
open ArtinGalois ArtinGalois.Aut ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.Par
open LocalCorrespondence (lf WD)

def pol (M : Multiset ℂ) (u : ℂ) : ℂ := (M.map fun c => 1 - u * c).prod

def negLogTerm (M : Multiset ℂ) (u : ℂ) (m : ℕ) : ℂ := (M.map fun c => (c * u) ^ (m + 1)).sum / ((m + 1 : ℕ) : ℂ)

theorem small_mul {u c : ℂ} {ρ : ℝ} (h : ‖c‖ ≤ ρ) (hu : ρ * ‖u‖ < 1) : ‖c * u‖ < 1 := by
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans_lt hu

theorem negLogTerm_sum {M : Multiset ℂ} {u : ℂ} (h : ∀ c ∈ M, ‖c * u‖ < 1) :
    ∃ l, HasSum (negLogTerm M u) l ∧ exp l = (pol M u)⁻¹ ∧ pol M u ≠ 0 := by
  induction M using Multiset.induction_on with
  | empty => exact ⟨0, (funext fun m => by simp [negLogTerm] : (fun _ : ℕ => (0 : ℂ)) = negLogTerm 0 u) ▸ hasSum_zero, by simp [pol], by simp [pol]⟩
  | cons a M ih =>
    obtain ⟨l, h1, h2, h3⟩ := ih fun c hc => h c (Multiset.mem_cons_of_mem hc)
    have ha := h a (Multiset.mem_cons_self _ _)
    have hne : 1 - a * u ≠ 0 := fun e => by
      rw [sub_eq_zero] at e
      rw [← e, norm_one] at ha
      exact lt_irrefl _ ha
    have h4 := (hasSum_nat_add_iff' 1).2 (hasSum_taylorSeries_neg_log ha)
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, div_zero, sub_zero] at h4
    refine ⟨-log (1 - a * u) + l, ?_, ?_, ?_⟩
    · exact (h4.add h1).congr_fun fun m => by simp [negLogTerm, add_div]
    · rw [exp_add, exp_neg, exp_log hne, h2]
      simp [pol, mul_comm]
    · simpa [pol, mul_comm u a] using mul_ne_zero hne h3

theorem sum_pairProducts_pow (A B : Multiset ℂ) (u : ℂ) (j : ℕ) :
    ((projectionDatum A B).map fun c => (c * u) ^ j).sum = (A.map (· ^ j)).sum * starRingEnd ℂ (B.map (· ^ j)).sum * u ^ j := by
  induction A using Multiset.induction_on with
  | empty => simp [projectionDatum]
  | cons a A ih =>
    simp only [projectionDatum, Multiset.cons_bind, Multiset.map_add, Multiset.sum_add, Multiset.map_cons, Multiset.sum_cons] at ih ⊢
    have key : ((B.map fun y => a * starRingEnd ℂ y).map fun c => (c * u) ^ j).sum =
        a ^ j * starRingEnd ℂ (B.map (· ^ j)).sum * u ^ j := by
      rw [Multiset.map_map, map_multiset_sum, Multiset.map_map]
      clear ih
      induction B using Multiset.induction_on with
      | empty => simp
      | cons b B hB =>
        simp only [Multiset.map_cons, Multiset.sum_cons, hB, Function.comp_apply, map_pow]
        ring_nf
        rw [Multiset.sum_map_mul_left]
    rw [ih, key]
    ring

variable {k : Type} [Field k] [NumberField k] [IsCMField k] {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}

def uq (w : RamanujanSelberg.Pl k) (s : ℂ) : ℂ := ((lf w).q : ℂ) ^ (-s)

theorem norm_residueCard_cpow_neg (w : RamanujanSelberg.Pl k) (s : ℂ) : ‖uq w s‖ = ((lf w).q : ℝ) ^ (-s.re) := by
  rw [uq, show ((lf w).q : ℂ) = (((lf w).q : ℝ) : ℂ) by simp,
    norm_cpow_eq_rpow_re_of_pos (by linarith [ArtinGaloisProofs.SmallParameterLocalFactorBounds.qR_one_lt (lf w)])]
  simp

def term (f g : RamanujanSelberg.Form k) (s : ℂ) (p : RamanujanSelberg.Pl k × ℕ) : ℂ :=
  negLogTerm (projectionDatum (standardInverseRoots f p.1) (standardInverseRoots g p.1)) (uq p.1 s) p.2

theorem term_norm (f g : RamanujanSelberg.Form k) (s : ℂ) (p : RamanujanSelberg.Pl k × ℕ) :
    ‖term f g s p‖ = ‖((standardInverseRoots f p.1).map (· ^ (p.2 + 1))).sum‖ * ‖((standardInverseRoots g p.1).map (· ^ (p.2 + 1))).sum‖
      * (((lf p.1).q : ℝ) ^ (-s.re)) ^ (p.2 + 1) / ((p.2 + 1 : ℕ) : ℝ) := by
  rw [term, negLogTerm, sum_pairProducts_pow, norm_div, norm_mul, norm_mul, RCLike.norm_conj, norm_pow, norm_residueCard_cpow_neg, Complex.norm_natCast]

structure Loc (f g : RamanujanSelberg.Form k) (η : Fam k) (E : ℂ → ℂ) (Φ : ∀ v : RamanujanSelberg.Pl k, (lf v).W) (θ : ℝ) (B : Finset (RamanujanSelberg.Pl k))
    (G : RamanujanSelberg.Pl k → Multiset ℂ) : Prop where
  fin : IsFin η (fun s => (s - 1) ^ δ f g) E
  frob : IsGeometricFrobeniusFamily Φ
  lt : θ < 1
  eq : ∀ w, rt (η.fin w) (Φ w) = projectionDatum (standardInverseRoots f w) (standardInverseRoots g w) + G w
  bd : ∀ w, ∀ c ∈ rt (η.fin w) (Φ w), ‖c‖ ≤ ((lf w).q : ℝ) ^ θ
  good : ∀ w, w ∉ B → G w = 0
  bad : ∀ w ∈ B, ¬ (Aut.Unr w f.φ ∧ Aut.Unr w g.φ)

variable {f g : RamanujanSelberg.Form k} {η : Fam k} {E : ℂ → ℂ} {Φ : ∀ v : RamanujanSelberg.Pl k, (lf v).W} {θ : ℝ} {B : Finset (RamanujanSelberg.Pl k)}
  {G : RamanujanSelberg.Pl k → Multiset ℂ}

theorem Loc.small (h : Loc f g η E Φ θ B G) {s : ℂ} (hs : 1 ≤ s.re) (w : RamanujanSelberg.Pl k) {c : ℂ}
    (hc : c ∈ rt (η.fin w) (Φ w)) : ‖c * uq w s‖ < 1 := by
  refine small_mul (h.bd w c hc) ?_
  have hq := ArtinGaloisProofs.SmallParameterLocalFactorBounds.qR_one_lt (lf w)
  rw [norm_residueCard_cpow_neg, ← Real.rpow_add (by linarith)]
  exact Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith [h.lt])

theorem Loc.linv (h : Loc f g η E Φ θ B G) (s : ℂ) (w : RamanujanSelberg.Pl k) :
    (η.fin w).WeilDeligneLFactorInv (Φ w) s = pol (projectionDatum (standardInverseRoots f w) (standardInverseRoots g w)) (uq w s) * pol (G w) (uq w s) := by
  rw [Linv_eq_prod_rt, h.eq, Multiset.map_add, Multiset.prod_add]
  rfl

theorem Loc.lsum (h : Loc f g η E Φ θ B G) {s : ℂ} (hs : 1 ≤ s.re) (w : RamanujanSelberg.Pl k) :
    ∃ l, HasSum (fun m => term f g s (w, m)) l ∧ exp l = (pol (projectionDatum (standardInverseRoots f w) (standardInverseRoots g w)) (uq w s))⁻¹ ∧
      pol (projectionDatum (standardInverseRoots f w) (standardInverseRoots g w)) (uq w s) ≠ 0 ∧ pol (G w) (uq w s) ≠ 0 := by
  have hm : ∀ c, (c ∈ projectionDatum (standardInverseRoots f w) (standardInverseRoots g w) ∨ c ∈ G w) → ‖c * uq w s‖ < 1 := fun c hc =>
    h.small hs w (by rw [h.eq]; exact Multiset.mem_add.2 hc)
  obtain ⟨l, h1, h2, h3⟩ := negLogTerm_sum fun c hc => hm c (Or.inl hc)
  obtain ⟨-, -, -, h4⟩ := negLogTerm_sum fun c hc => hm c (Or.inr hc)
  exact ⟨l, h1, h2, h3, h4⟩

theorem term_sq (f : RamanujanSelberg.Form k) (σ : ℝ) (p : RamanujanSelberg.Pl k × ℕ) : term f f σ p = (‖term f f σ p‖ : ℂ) := by
  rw [term_norm, term, negLogTerm, sum_pairProducts_pow, Complex.mul_conj']
  simp only [uq, Complex.ofReal_re]
  rw [show (((lf p.1).q : ℂ) ^ (-(σ : ℂ))) = ((((lf p.1).q : ℝ) ^ (-σ) : ℝ) : ℂ) by
    rw [Complex.ofReal_cpow (Nat.cast_nonneg _)]; simp]
  push_cast
  ring

theorem Loc.summable_self (h : Loc f f η E Φ θ B G) {σ : ℝ} (hσ : 1 < σ) :
    Summable fun p : RamanujanSelberg.Pl k × ℕ => ‖term f f σ p‖ := by
  have hs : 1 < (σ : ℂ).re := by simpa using hσ
  choose l hl he hP hG using h.lsum hs.le
  have hin : ∀ w, HasSum (fun m => ‖term f f σ (w, m)‖) (l w).re := fun w => by
    convert Complex.hasSum_re (hl w) using 1
    funext m
    conv_rhs => rw [term_sq, Complex.ofReal_re]
  rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
  refine ⟨fun w => (hin w).summable, ?_⟩
  simp only [fun w => (hin w).tsum_eq]
  have h0 : ∀ w, 0 ≤ (l w).re := fun w => (hin w).nonneg fun _ => norm_nonneg _
  obtain ⟨x, hx, -⟩ := h.fin.2 Φ h.frob σ hs
  obtain ⟨u₀, hu₀⟩ := eventually_atTop.1
    ((tendsto_norm.comp (hx : Tendsto _ atTop (𝓝 x))).eventually (eventually_le_nhds (lt_add_one ‖x‖)))
  refine summable_of_sum_le (c := Real.log ((‖x‖ + 1) * ∏ w ∈ B, ‖pol (G w) (uq w σ)‖)) h0 fun u => ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg (t := u ∪ (u₀ ∪ B)) Finset.subset_union_left fun w _ _ => h0 w).trans ?_
  have hb := hu₀ (u ∪ (u₀ ∪ B)) (Finset.subset_union_left.trans Finset.subset_union_right)
  simp only [Function.comp_apply, norm_prod] at hb
  have e : Real.exp (∑ w ∈ u ∪ (u₀ ∪ B), (l w).re) = (∏ w ∈ u ∪ (u₀ ∪ B), ‖((η.fin w).WeilDeligneLFactorInv (Φ w) σ)⁻¹‖) *
      ∏ w ∈ B, ‖pol (G w) (uq w σ)‖ := by
    rw [Real.exp_sum, Finset.prod_subset (s₁ := B) (Finset.subset_union_right.trans Finset.subset_union_right)
      (fun w _ hw => by simp [h.good w hw, pol]), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [← Complex.norm_exp, he, h.linv, mul_inv, norm_mul, norm_inv (pol (G w) _),
      inv_mul_cancel_right₀ (norm_ne_zero_iff.2 (hG w))]
  rw [Real.le_log_iff_exp_le (mul_pos (by positivity) (Finset.prod_pos fun w _ => norm_pos_iff.2 (hG w))), e]
  exact mul_le_mul_of_nonneg_right hb (Finset.prod_nonneg fun _ _ => norm_nonneg _)

theorem summable_pair {ηf ηg : Fam k} {Ef Eg : ℂ → ℂ} {Φf Φg : ∀ v : RamanujanSelberg.Pl k, (lf v).W} {θf θg : ℝ}
    {Bf Bg : Finset (RamanujanSelberg.Pl k)} {Gf Gg : RamanujanSelberg.Pl k → Multiset ℂ} (hf : Loc f f ηf Ef Φf θf Bf Gf)
    (hg : Loc g g ηg Eg Φg θg Bg Gg) {s : ℂ} (hs : 1 < s.re) : Summable (term f g s) := by
  refine Summable.of_norm_bounded ((hf.summable_self hs).add (hg.summable_self hs)) fun p => ?_
  simp only [term_norm, Complex.ofReal_re]
  rw [← add_div, ← add_mul]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
  nlinarith [sq_nonneg (‖((standardInverseRoots f p.1).map (· ^ (p.2 + 1))).sum‖ - ‖((standardInverseRoots g p.1).map (· ^ (p.2 + 1))).sum‖),
    norm_nonneg ((standardInverseRoots f p.1).map (· ^ (p.2 + 1))).sum, norm_nonneg ((standardInverseRoots g p.1).map (· ^ (p.2 + 1))).sum]

theorem Loc.euler (h : Loc f g η E Φ θ B G) {s : ℂ} (hs : 1 < s.re) (hT : Summable (term f g s))
    (S : Finset (RamanujanSelberg.Pl k)) :
    E s * (∏ w ∈ S, pol (projectionDatum (standardInverseRoots f w) (standardInverseRoots g w)) (uq w s)) * (∏ w ∈ B, pol (G w) (uq w s)) =
      (s - 1) ^ δ f g * exp (∑' p : {w : RamanujanSelberg.Pl k // w ∉ S} × ℕ, term f g s (p.1.1, p.2)) := by
  choose l hl he hP hG using h.lsum hs.le
  have hinj : Function.Injective fun p : {w : RamanujanSelberg.Pl k // w ∉ S} × ℕ => ((p.1.1 : RamanujanSelberg.Pl k), p.2) :=
    fun a b e => Prod.ext (Subtype.ext (Prod.ext_iff.1 e).1) (Prod.ext_iff.1 e).2
  have h1 := (hT.comp_injective hinj).hasSum.prod_fiberwise (fun w => hl w.1)
  have h2 := h1.cexp
  set T := ∑' p : {w : RamanujanSelberg.Pl k // w ∉ S} × ℕ, term f g s (p.1.1, p.2) with hTdef
  let F : RamanujanSelberg.Pl k → ℂ := fun w => if w ∈ S then 1 else (pol (projectionDatum (standardInverseRoots f w) (standardInverseRoots g w)) (uq w s))⁻¹
  have hF : HasProd F (exp T) := by
    rw [← (Subtype.val_injective (p := fun w : RamanujanSelberg.Pl k => w ∉ S)).hasProd_iff (f := F) (fun w hw => ?_)]
    · exact h2.congr_fun fun w => by simp [F, w.2, he]
    · by_cases hS : w ∈ S
      · simp [F, hS]
      · exact absurd ⟨⟨w, hS⟩, rfl⟩ hw
  let C : RamanujanSelberg.Pl k → ℂ := fun w => if w ∈ S then (pol (projectionDatum (standardInverseRoots f w) (standardInverseRoots g w)) (uq w s))⁻¹ else 1
  have hC : HasProd C (∏ w ∈ S, C w) := hasProd_prod_of_ne_finset_one fun w hw => if_neg hw
  let D : RamanujanSelberg.Pl k → ℂ := fun w => (pol (G w) (uq w s))⁻¹
  have hD : HasProd D (∏ w ∈ B, D w) := hasProd_prod_of_ne_finset_one fun w hw => by simp [D, h.good w hw, pol]
  have hall := (hF.mul hC).mul hD
  obtain ⟨x, hx, hE⟩ := h.fin.2 Φ h.frob s hs
  have ex : x = exp T * (∏ w ∈ S, C w) * ∏ w ∈ B, D w := by
    refine hx.unique ?_
    convert hall using 1
    funext w
    rw [h.linv, mul_inv]
    by_cases hS : w ∈ S <;> simp [F, C, D, hS]
  rw [hE, ex, Finset.prod_congr rfl (fun w hw => if_pos hw : ∀ w ∈ S, C w = _), Finset.prod_inv_distrib]
  simp only [D, Finset.prod_inv_distrib]
  have n1 : (∏ w ∈ S, pol (projectionDatum (standardInverseRoots f w) (standardInverseRoots g w)) (uq w s)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun w _ => hP w
  have n2 : (∏ w ∈ B, pol (G w) (uq w s)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun w _ => hG w
  field_simp

end ArtinGaloisProofs.a12_l1d.PairCounting
end

end
