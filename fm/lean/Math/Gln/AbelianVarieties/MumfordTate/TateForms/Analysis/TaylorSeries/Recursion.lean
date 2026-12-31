import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.TaylorSeries.Defs

open Complex MvPowerSeries

namespace MumfordTateTateForms
variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] {F G : (σ → ℂ) → ℂ}

theorem coeff_taylorSeries_apply (F : (σ → ℂ) → ℂ) (d : σ →₀ ℕ) :
    coeff d (tc F) = (d.toMultiset.toList.foldr partialDerivAt F) 0 / ∏ k, ((d k).factorial : ℂ) := by
  rw [coeff_apply]; rfl

theorem partialDeriv_eq_fderiv_single (k : σ) (A : (σ → ℂ) → ℂ) (z : σ → ℂ) : partialDerivAt k A z = fderiv ℂ A z (Pi.single k 1) := rfl

theorem partialDeriv_analyticAt {z} (hF : AnalyticAt ℂ F z) (k : σ) : AnalyticAt ℂ (partialDerivAt k F) z :=
  ((ContinuousLinearMap.apply ℂ ℂ (Pi.single k (1 : ℂ) : σ → ℂ)).analyticAt _).comp hF.fderiv

theorem analyticAt_foldr_partialDeriv {z} (hF : AnalyticAt ℂ F z) (l : List σ) : AnalyticAt ℂ (l.foldr partialDerivAt F) z := by
  induction l with
  | nil => exact hF
  | cons k l ih => exact partialDeriv_analyticAt ih k

theorem partialDeriv_eqOn_of_isOpen {U : Set (σ → ℂ)} (hU : IsOpen U) {A B : (σ → ℂ) → ℂ} (h : Set.EqOn A B U)
    (k : σ) : Set.EqOn (partialDerivAt k A) (partialDerivAt k B) U := fun z hz => by
  unfold partialDerivAt; rw [(h.eventuallyEq_of_mem (hU.mem_nhds hz)).fderiv_eq]

theorem partialDeriv_eventuallyEq {z} {A B : (σ → ℂ) → ℂ} (h : A =ᶠ[nhds z] B) (k : σ) :
    partialDerivAt k A =ᶠ[nhds z] partialDerivAt k B :=
  h.eventuallyEq_nhds.mono fun y hy => by unfold partialDerivAt; rw [hy.fderiv_eq]

theorem foldr_partialDeriv_eventuallyEq {z} {A B : (σ → ℂ) → ℂ} (h : A =ᶠ[nhds z] B) (l : List σ) :
    l.foldr partialDerivAt A =ᶠ[nhds z] l.foldr partialDerivAt B := by
  induction l with
  | nil => exact h
  | cons k l ih => exact partialDeriv_eventuallyEq ih k

theorem taylor_recursion_symm {z} {A : (σ → ℂ) → ℂ} (hA : AnalyticAt ℂ A z) (k l : σ) :
    partialDerivAt k (partialDerivAt l A) z = partialDerivAt l (partialDerivAt k A) z := by
  have key : ∀ k l : σ, partialDerivAt k (partialDerivAt l A) z
      = fderiv ℂ (fderiv ℂ A) z (Pi.single k 1) (Pi.single l 1) := by
    intro k l
    have := ((ContinuousLinearMap.apply ℂ ℂ (Pi.single l (1 : ℂ) : σ → ℂ)).hasFDerivAt.comp z
      hA.fderiv.differentiableAt.hasFDerivAt).fderiv
    have e : partialDerivAt l A = (ContinuousLinearMap.apply ℂ ℂ (Pi.single l (1 : ℂ) : σ → ℂ))
      ∘ fderiv ℂ A := rfl
    rw [e]; unfold partialDerivAt; rw [this]; rfl
  rw [key, key]
  exact (hA.contDiffAt (n := ⊤)).isSymmSndFDerivAt_of_omega _ _

theorem foldr_partialDeriv_eqOn_of_perm {l₁ l₂ : List σ} (p : l₁.Perm l₂) (F : (σ → ℂ) → ℂ) :
    Set.EqOn (l₁.foldr partialDerivAt F) (l₂.foldr partialDerivAt F) {z | AnalyticAt ℂ F z} := by
  induction p with
  | nil => exact Set.eqOn_refl _ _
  | cons x _ ih => exact partialDeriv_eqOn_of_isOpen (isOpen_analyticAt ℂ F) ih x
  | swap x y l => intro z hz; exact taylor_recursion_symm (analyticAt_foldr_partialDeriv hz l) y x
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem foldr_partialDeriv_toList_eq {l : List σ} {d : σ →₀ ℕ} (hl : (l : Multiset σ) = d.toMultiset)
    (hF : AnalyticAt ℂ F 0) : (d.toMultiset.toList.foldr partialDerivAt F) 0 = (l.foldr partialDerivAt F) 0 := by
  have p : d.toMultiset.toList.Perm l := by
    rw [← Multiset.coe_eq_coe, Multiset.coe_toList, hl]
  exact foldr_partialDeriv_eqOn_of_perm p F hF

theorem prod_factorial_add_single (d : σ →₀ ℕ) (k : σ) :
    ∏ j, (((d + Finsupp.single k 1 : σ →₀ ℕ) j).factorial : ℂ)
      = ((d k : ℂ) + 1) * ∏ j, ((d j).factorial : ℂ) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase _ (fun j => ((d j).factorial : ℂ)) (Finset.mem_univ k)]
  have : ∀ j ∈ Finset.univ.erase k,
      (((d + Finsupp.single k 1 : σ →₀ ℕ) j).factorial : ℂ) = ((d j).factorial : ℂ) := by
    intro j hj
    have h1 := Finset.ne_of_mem_erase hj
    simp [Finsupp.single_apply, h1, h1.symm]
  rw [Finset.prod_congr rfl this, Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ]
  push_cast; ring

theorem prod_factorial_cast_ne_zero (d : σ →₀ ℕ) : ∏ j, ((d j).factorial : ℂ) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ => by exact_mod_cast Nat.factorial_ne_zero _

theorem taylorSeries_congr₂ (h : F =ᶠ[nhds 0] G) : tc F = tc G := by
  ext d; rw [coeff_taylorSeries_apply, coeff_taylorSeries_apply, (foldr_partialDeriv_eventuallyEq h _).eq_of_nhds]

theorem taylorCoeff_zero₄ (F : (σ → ℂ) → ℂ) : coeff 0 (tc F) = F 0 := by
  rw [coeff_taylorSeries_apply]; simp

theorem analyticAt_partialDeriv₂ {z} (hF : AnalyticAt ℂ F z) (k) : AnalyticAt ℂ (partialDerivAt k F) z :=
  partialDeriv_analyticAt hF k

theorem coeff_taylorSeries_partialDeriv (hF : AnalyticAt ℂ F 0) (k) (d : σ →₀ ℕ) :
    coeff d (tc (partialDerivAt k F)) = ((d k : ℂ) + 1) * coeff (d + Finsupp.single k 1) (tc F) := by
  have hv := foldr_partialDeriv_toList_eq (F := F) (d := d + Finsupp.single k 1) (l := d.toMultiset.toList ++ [k])
    (by rw [← Multiset.coe_add, Multiset.coe_toList, Finsupp.toMultiset_add,
      Finsupp.toMultiset_single, one_nsmul, Multiset.coe_singleton]) hF
  rw [coeff_taylorSeries_apply, coeff_taylorSeries_apply, prod_factorial_add_single, hv, List.foldr_append]
  have h0 : ((d k : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero (d k)
  have h1 := prod_factorial_cast_ne_zero d
  simp only [List.foldr_cons, List.foldr_nil]
  field_simp

theorem partialDeriv_const_mul (c : ℂ) (A : (σ → ℂ) → ℂ) (k : σ) :
    partialDerivAt k (fun z => c * A z) = fun z => c * partialDerivAt k A z := by
  funext z; unfold partialDerivAt
  by_cases hc : c = 0
  · subst hc; simp
  · haveI := invertibleOfNonzero hc
    have := fderiv_const_smul_of_invertible (𝕜 := ℂ) (f := A) (x := z) c
    rw [show (fun z => c * A z) = c • A from rfl, this]; rfl

theorem foldr_partialDeriv_const_mul (c : ℂ) (A : (σ → ℂ) → ℂ) (l : List σ) :
    l.foldr partialDerivAt (fun z => c * A z) = fun z => c * l.foldr partialDerivAt A z := by
  induction l with
  | nil => rfl
  | cons k l ih => simp only [List.foldr_cons]; rw [ih, partialDeriv_const_mul]

theorem foldr_partialDeriv_sum {J : Type} (s : Finset J) (c : J → ℂ) (H : J → (σ → ℂ) → ℂ) (l : List σ) :
    Set.EqOn (l.foldr partialDerivAt fun z => ∑ j ∈ s, c j * H j z)
      (fun z => ∑ j ∈ s, c j * l.foldr partialDerivAt (H j) z) {z | ∀ j ∈ s, AnalyticAt ℂ (H j) z} := by
  have hU : IsOpen {z | ∀ j ∈ s, AnalyticAt ℂ (H j) z} := by
    have : {z | ∀ j ∈ s, AnalyticAt ℂ (H j) z} = ⋂ j ∈ s, {z | AnalyticAt ℂ (H j) z} := by
      ext; simp
    rw [this]; exact isOpen_biInter_finset fun j _ => isOpen_analyticAt ℂ (H j)
  induction l with
  | nil => intro z _; rfl
  | cons k l ih =>
    intro z hz
    simp only [List.foldr_cons]
    rw [partialDeriv_eqOn_of_isOpen hU ih k hz, partialDeriv_eq_fderiv_single]
    rw [fderiv_fun_sum (A := fun j y => c j * l.foldr partialDerivAt (H j) y)
      (fun j hj => ((analyticAt_foldr_partialDeriv (hz j hj) l).differentiableAt).const_mul (c j))]
    rw [ContinuousLinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact congrFun (partialDeriv_const_mul (c j) (l.foldr partialDerivAt (H j)) k) z

theorem foldr_partialDeriv_sub (A B : (σ → ℂ) → ℂ) (l : List σ) :
    Set.EqOn (l.foldr partialDerivAt fun z => A z - B z) (fun z => l.foldr partialDerivAt A z - l.foldr partialDerivAt B z)
      ({z | AnalyticAt ℂ A z} ∩ {z | AnalyticAt ℂ B z}) := by
  have hU := (isOpen_analyticAt ℂ A).inter (isOpen_analyticAt ℂ B)
  induction l with
  | nil => intro z _; rfl
  | cons k l ih =>
    intro z hz
    simp only [List.foldr_cons]
    rw [partialDeriv_eqOn_of_isOpen hU ih k hz, partialDeriv_eq_fderiv_single]
    rw [fderiv_fun_sub (analyticAt_foldr_partialDeriv hz.1 l).differentiableAt (analyticAt_foldr_partialDeriv hz.2 l).differentiableAt,
      ContinuousLinearMap.sub_apply]
    rfl

theorem foldr_partialDeriv_add (A B : (σ → ℂ) → ℂ) (l : List σ) :
    Set.EqOn (l.foldr partialDerivAt fun z => A z + B z) (fun z => l.foldr partialDerivAt A z + l.foldr partialDerivAt B z)
      ({z | AnalyticAt ℂ A z} ∩ {z | AnalyticAt ℂ B z}) := by
  have hU := (isOpen_analyticAt ℂ A).inter (isOpen_analyticAt ℂ B)
  induction l with
  | nil => intro z _; rfl
  | cons k l ih =>
    intro z hz
    simp only [List.foldr_cons]
    rw [partialDeriv_eqOn_of_isOpen hU ih k hz, partialDeriv_eq_fderiv_single]
    rw [fderiv_fun_add (analyticAt_foldr_partialDeriv hz.1 l).differentiableAt (analyticAt_foldr_partialDeriv hz.2 l).differentiableAt,
      ContinuousLinearMap.add_apply]
    rfl

theorem taylorCoeff_sum {J : Type} (s : Finset J) (c : J → ℂ) (H : J → (σ → ℂ) → ℂ) (h : ∀ j ∈ s, AnalyticAt ℂ (H j) 0) (d) :
    coeff d (tc fun z => ∑ j ∈ s, c j * H j z) = ∑ j ∈ s, c j * coeff d (tc (H j)) := by
  have e := foldr_partialDeriv_sum s c H d.toMultiset.toList
    (show (0 : σ → ℂ) ∈ {z | ∀ j ∈ s, AnalyticAt ℂ (H j) z} from h)
  rw [coeff_taylorSeries_apply, e]
  simp only [coeff_taylorSeries_apply, Finset.sum_div, mul_div_assoc]

theorem taylorSeries_sub (hF : AnalyticAt ℂ F 0) (hG : AnalyticAt ℂ G 0) : tc (fun z => F z - G z) = tc F - tc G := by
  ext d
  have e := foldr_partialDeriv_sub F G d.toMultiset.toList
    (show (0 : σ → ℂ) ∈ {z | AnalyticAt ℂ F z} ∩ {z | AnalyticAt ℂ G z} from ⟨hF, hG⟩)
  rw [map_sub, coeff_taylorSeries_apply, coeff_taylorSeries_apply, coeff_taylorSeries_apply, e]
  simp only [sub_div]

theorem coeff_taylorSeries_add {A B : (σ → ℂ) → ℂ} (hA : AnalyticAt ℂ A 0) (hB : AnalyticAt ℂ B 0) (d : σ →₀ ℕ) :
    coeff d (tc fun z => A z + B z) = coeff d (tc A) + coeff d (tc B) := by
  have e := foldr_partialDeriv_add A B d.toMultiset.toList
    (show (0 : σ → ℂ) ∈ {z | AnalyticAt ℂ A z} ∩ {z | AnalyticAt ℂ B z} from ⟨hA, hB⟩)
  rw [coeff_taylorSeries_apply, coeff_taylorSeries_apply, coeff_taylorSeries_apply, e]
  simp only [add_div]

theorem coeff_taylorSeries_const_mul (c : ℂ) (F : (σ → ℂ) → ℂ) (d) : coeff d (tc fun z => c * F z) = c * coeff d (tc F) := by
  rw [coeff_taylorSeries_apply, coeff_taylorSeries_apply, foldr_partialDeriv_const_mul]
  simp only [mul_div_assoc]

theorem taylorSeries_partialDeriv_eq_pderiv (hF : AnalyticAt ℂ F 0) (k : σ) : tc (partialDerivAt k F) = pderiv (R := ℂ) k (tc F) := by
  ext d; rw [coeff_taylorSeries_partialDeriv hF, coeff_pderiv]; ring

theorem partialDeriv_mul_eventuallyEq (hF : AnalyticAt ℂ F 0) (hG : AnalyticAt ℂ G 0) (k : σ) :
    partialDerivAt k (fun z => F z * G z) =ᶠ[nhds 0] fun z => partialDerivAt k F z * G z + F z * partialDerivAt k G z :=
  (hF.eventually_analyticAt.and hG.eventually_analyticAt).mono fun z hz => by
    unfold partialDerivAt; rw [fderiv_fun_mul hz.1.differentiableAt hz.2.differentiableAt]; simp; ring

theorem coeff_taylorSeries_mul_of_degree_eq (n : ℕ) : ∀ (F G : (σ → ℂ) → ℂ), AnalyticAt ℂ F 0 → AnalyticAt ℂ G 0 →
    ∀ d : σ →₀ ℕ, d.degree = n → coeff d (tc fun z => F z * G z) = coeff d (tc F * tc G) := by
  induction n with
  | zero =>
    intro F G _ _ d hd
    have : d = 0 := (Finsupp.degree_eq_zero_iff d).1 hd
    subst this
    rw [coeff_mul, Finsupp.antidiagonal_zero, Finset.sum_singleton, taylorCoeff_zero₄, taylorCoeff_zero₄, taylorCoeff_zero₄]
  | succ n ih =>
    intro F G hF hG d hd
    obtain ⟨k, hk⟩ : ∃ k, d k ≠ 0 := by
      by_contra h; push_neg at h
      have : d = 0 := by ext i; exact h i
      subst this; simp at hd
    have hdd : d = (d - Finsupp.single k 1) + Finsupp.single k 1 := by
      ext i; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs with h
      · subst h; omega
      · omega
    set d' := d - Finsupp.single k 1
    have hdeg : d'.degree = n := by
      have := congrArg Finsupp.degree hdd
      rw [map_add, Finsupp.degree_single] at this; omega
    rw [hdd]
    have h0 : ((d' k : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero (d' k)
    apply mul_left_cancel₀ h0
    have hFk := analyticAt_partialDeriv₂ hF k
    have hGk := analyticAt_partialDeriv₂ hG k
    calc ((d' k : ℂ) + 1) * coeff (d' + Finsupp.single k 1) (tc fun z => F z * G z)
        = coeff d' (tc (partialDerivAt k fun z => F z * G z)) := (coeff_taylorSeries_partialDeriv (hF.mul hG) k d').symm
      _ = coeff d' (tc fun z => partialDerivAt k F z * G z + F z * partialDerivAt k G z) := by
          rw [taylorSeries_congr₂ (partialDeriv_mul_eventuallyEq hF hG k)]
      _ = coeff d' (tc fun z => partialDerivAt k F z * G z) + coeff d' (tc fun z => F z * partialDerivAt k G z) :=
          coeff_taylorSeries_add (hFk.mul hG) (hF.mul hGk) d'
      _ = coeff d' (tc (partialDerivAt k F) * tc G) + coeff d' (tc F * tc (partialDerivAt k G)) := by
          rw [ih _ _ hFk hG d' hdeg, ih _ _ hF hGk d' hdeg]
      _ = coeff d' (pderiv (R := ℂ) k (tc F * tc G)) := by
          rw [taylorSeries_partialDeriv_eq_pderiv hF, taylorSeries_partialDeriv_eq_pderiv hG, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul,
            mul_comm (tc G), add_comm]
      _ = ((d' k : ℂ) + 1) * coeff (d' + Finsupp.single k 1) (tc F * tc G) := by
          rw [coeff_pderiv]; ring

theorem taylorSeries_mul₄ (hF : AnalyticAt ℂ F 0) (hG : AnalyticAt ℂ G 0) : tc (fun z => F z * G z) = tc F * tc G := by
  ext d; exact coeff_taylorSeries_mul_of_degree_eq _ F G hF hG d rfl

theorem partialDeriv_exp_linear_sum (l : σ → ℂ) (k : σ) :
    partialDerivAt k (fun z => exp (∑ j, l j * z j)) = fun z => l k * exp (∑ j, l j * z j) := by
  funext z
  unfold partialDerivAt
  have hL : HasFDerivAt (fun z : σ → ℂ => ∑ j, l j * z j)
      (∑ j, l j • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : σ => ℂ) j) z :=
    HasFDerivAt.fun_sum fun j _ => (hasFDerivAt_apply j z).const_mul (l j)
  rw [hL.cexp.fderiv]
  simp [Pi.single_apply]
  ring

theorem foldr_partialDeriv_exp_linear_sum (l : σ → ℂ) (L : List σ) :
    L.foldr partialDerivAt (fun z => exp (∑ j, l j * z j)) = fun z => (L.map l).prod * exp (∑ j, l j * z j) := by
  induction L with
  | nil => funext z; simp
  | cons k L ih =>
    simp only [List.foldr_cons]
    rw [ih, partialDeriv_const_mul, partialDeriv_exp_linear_sum]
    funext z; simp only [List.map_cons, List.prod_cons]; ring

theorem coeff_taylorSeries_exp (l : σ → ℂ) (d : σ →₀ ℕ) :
    coeff d (tc fun z => exp (∑ k, l k * z k)) = ∏ k, l k ^ d k / ((d k).factorial : ℂ) := by
  rw [coeff_taylorSeries_apply, foldr_partialDeriv_exp_linear_sum, Finset.prod_div_distrib]
  congr 1
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, exp_zero, mul_one]
  rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList, Finset.prod_multiset_map_count,
    Finsupp.toFinset_toMultiset]
  rw [Finset.prod_subset (Finset.subset_univ d.support)]
  · exact Finset.prod_congr rfl fun x _ => by rw [Finsupp.count_toMultiset]
  · intro x _ hx
    rw [Finsupp.count_toMultiset, Finsupp.notMem_support_iff.mp hx, pow_zero]

theorem seriesRecursion_taylorSeries {κ : Type} [Fintype κ] (c : σ → κ → κ → κ → ℂ) (w : κ → (σ → ℂ) → ℂ) (an : ∀ a, AnalyticAt ℂ (w a) 0)
    (h : ∀ k a, ∀ᶠ z in nhds (0 : σ → ℂ), partialDerivAt k (w a) z = ∑ p, ∑ q, c k a p q * (w p z * w q z)) :
    SerRec c fun a => tc (w a) := by
  intro k a d
  show ((d k : ℂ) + 1) * coeff (d + Finsupp.single k 1) (tc (w a))
    = ∑ p, ∑ q, c k a p q * coeff d (tc (w p) * tc (w q))
  rw [← coeff_taylorSeries_partialDeriv (an a) k d,
    taylorSeries_congr₂ (G := fun z => ∑ p, ∑ q, c k a p q * (w p z * w q z)) (h k a)]
  have hs := taylorCoeff_sum (Finset.univ : Finset (κ × κ)) (fun x => c k a x.1 x.2)
    (fun x z => w x.1 z * w x.2 z) (fun x _ => (an x.1).mul (an x.2)) d
  simp only [Fintype.sum_prod_type] at hs
  rw [hs]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [taylorSeries_mul₄ (an p) (an q)]

end MumfordTateTateForms
