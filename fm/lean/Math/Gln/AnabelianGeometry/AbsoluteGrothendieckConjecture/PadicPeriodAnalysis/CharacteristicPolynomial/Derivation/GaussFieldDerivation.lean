import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.Derivation.DenseExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.Reduction.Statement

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm MvPowerSeries Filter Topology

noncomputable section

section Lift

variable {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}

theorem coeff_rename_emb (b : MvPowerSeries (Fin g) C') (x : Fin g →₀ ℕ) :
    coeff (Finsupp.embDomain (Fin.succEmb g) x) (rename (Fin.succEmb g) b) = coeff x b :=
  coeff_embDomain_rename _ b x

theorem coeff_rename_ne (b : MvPowerSeries (Fin g) C') {y : Fin (g + 1) →₀ ℕ}
    (hy : y ∉ Set.range (Finsupp.embDomain (Fin.succEmb g))) :
    coeff y (rename (Fin.succEmb g) b) = 0 := by
  apply coeff_rename_eq_zero
  intro hc
  exact hy (by
    obtain ⟨x, hx⟩ := hc
    exact ⟨x, by rw [← hx, Finsupp.embDomain_eq_mapDomain]⟩)

theorem prod_pow_embDomain_succEmb (ρ : Fin (g + 1) → ℝ) (x : Fin g →₀ ℕ) :
    (Finsupp.embDomain (Fin.succEmb g) x).prod (ρ · ^ ·) = x.prod ((fun i => ρ i.succ) · ^ ·) := by
  rw [Finsupp.prod_embDomain]
  rfl

end Lift

section Lift2

variable {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}

theorem rename_tate (ρ : Fin (g + 1) → ℝ) {b : MvPowerSeries (Fin g) C'}
    (hb : IsRestricted (fun i => ρ i.succ) b) :
    IsRestricted ρ (rename (Fin.succEmb g) b) ∧
      polyradiusGaussNorm ρ (rename (Fin.succEmb g) b) = polyradiusGaussNorm (fun i => ρ i.succ) b := by
  have hR : IsRestricted ρ (rename (Fin.succEmb g) b) := by
    show Tendsto _ _ _
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hbx : {x | ¬ dist (‖coeff x b‖ * x.prod ((fun i => ρ i.succ) · ^ ·)) 0 < ε}.Finite :=
      Filter.eventually_cofinite.mp ((Metric.tendsto_nhds.mp hb) ε hε)
    refine Filter.eventually_cofinite.mpr
      ((hbx.image (Finsupp.embDomain (Fin.succEmb g))).subset fun y hy => ?_)
    by_cases hr : y ∈ Set.range (Finsupp.embDomain (Fin.succEmb g))
    · obtain ⟨x, rfl⟩ := hr
      refine ⟨x, ?_, rfl⟩
      have hy' : ¬ dist (‖coeff (Finsupp.embDomain (Fin.succEmb g) x) (rename (Fin.succEmb g) b)‖ *
          (Finsupp.embDomain (Fin.succEmb g) x).prod (ρ · ^ ·)) 0 < ε := hy
      rwa [coeff_rename_emb, prod_pow_embDomain_succEmb] at hy'
    · exfalso
      apply hy
      show dist (‖coeff y (rename (Fin.succEmb g) b)‖ * y.prod (ρ · ^ ·)) 0 < ε
      rw [coeff_rename_ne b hr, norm_zero, zero_mul, dist_self]
      exact hε
  refine ⟨hR, le_antisymm (polyradiusGaussNorm_le_of_forall_le (polyradiusGaussNorm_nonneg _ _) fun y => ?_)
    (polyradiusGaussNorm_le_of_forall_le (polyradiusGaussNorm_nonneg _ _) fun x => ?_)⟩
  · by_cases hr : y ∈ Set.range (Finsupp.embDomain (Fin.succEmb g))
    · obtain ⟨x, rfl⟩ := hr
      rw [coeff_rename_emb, prod_pow_embDomain_succEmb]
      exact norm_coeff_mul_le_polyradiusGaussNorm hb x
    · rw [coeff_rename_ne b hr, norm_zero, zero_mul]
      exact polyradiusGaussNorm_nonneg _ _
  · have := norm_coeff_mul_le_polyradiusGaussNorm hR (Finsupp.embDomain (Fin.succEmb g) x)
    rwa [coeff_rename_emb, prod_pow_embDomain_succEmb] at this

def tateAddFirstVarHom (ρ : Fin (g + 1) → ℝ) :
    polyradiusTateAlgebra C' g (fun i => ρ i.succ) →+* polyradiusTateAlgebra C' (g + 1) ρ :=
  ((rename (Fin.succEmb g) : MvPowerSeries (Fin g) C' →ₐ[C'] MvPowerSeries (Fin (g + 1)) C').toRingHom.comp
    (polyradiusTateAlgebra C' g (fun i => ρ i.succ)).subtype).codRestrict _ fun b => (rename_tate ρ b.2).1

theorem tateAddFirstVarHom_coe (ρ : Fin (g + 1) → ℝ) (b : polyradiusTateAlgebra C' g (fun i => ρ i.succ)) :
    ((tateAddFirstVarHom ρ b : polyradiusTateAlgebra C' (g + 1) ρ) : MvPowerSeries (Fin (g + 1)) C') =
      rename (Fin.succEmb g) (b : MvPowerSeries (Fin g) C') := rfl

theorem tateAddFirstVarHom_gauss (ρ : Fin (g + 1) → ℝ) (b : polyradiusTateAlgebra C' g (fun i => ρ i.succ)) :
    polyradiusGaussNorm ρ ((tateAddFirstVarHom ρ b : polyradiusTateAlgebra C' (g + 1) ρ) : MvPowerSeries (Fin (g + 1)) C') =
      polyradiusGaussNorm (fun i => ρ i.succ) (b : MvPowerSeries (Fin g) C') :=
  (rename_tate ρ b.2).2

theorem tateAddFirstVarHom_inj (ρ : Fin (g + 1) → ℝ) :
    Function.Injective (tateAddFirstVarHom (C' := C') ρ) := fun a b h => by
  have h' := congrArg (fun x : polyradiusTateAlgebra C' (g + 1) ρ => (x : MvPowerSeries (Fin (g + 1)) C')) h
  simp only [tateAddFirstVarHom_coe] at h'
  exact Subtype.ext (rename_injective (Fin.succEmb g) h')

variable (ρ : Fin (g + 1) → ℝ) [Fact (∀ i, 0 < ρ i)] [Fact (∀ i : Fin g, 0 < ρ i.succ)]

def gaussFieldAddFirstVarHom : tateGaussField C' g (fun i => ρ i.succ) →+* tateGaussField C' (g + 1) ρ :=
  IsFractionRing.lift (A := polyradiusTateAlgebra C' g (fun i => ρ i.succ))
    (g := (algebraMap (polyradiusTateAlgebra C' (g + 1) ρ) (tateGaussField C' (g + 1) ρ)).comp (tateAddFirstVarHom ρ))
    ((IsFractionRing.injective (polyradiusTateAlgebra C' (g + 1) ρ) (tateGaussField C' (g + 1) ρ)).comp (tateAddFirstVarHom_inj ρ))

theorem gaussFieldAddFirstVarHom_alg (b : polyradiusTateAlgebra C' g (fun i => ρ i.succ)) :
    gaussFieldAddFirstVarHom ρ (algebraMap _ (tateGaussField C' g (fun i => ρ i.succ)) b) =
      algebraMap _ (tateGaussField C' (g + 1) ρ) (tateAddFirstVarHom ρ b) :=
  IsFractionRing.lift_algebraMap _ _

theorem gaussFieldAddFirstVarHom_norm (x : tateGaussField C' g (fun i => ρ i.succ)) : ‖gaussFieldAddFirstVarHom ρ x‖ = ‖x‖ := by
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := polyradiusTateAlgebra C' g (fun i => ρ i.succ)) x
  rw [map_div₀, gaussFieldAddFirstVarHom_alg, gaussFieldAddFirstVarHom_alg, norm_div, norm_div, norm_algebraMap_tateGaussField_eq_gaussNorm, norm_algebraMap_tateGaussField_eq_gaussNorm,
    norm_algebraMap_tateGaussField_eq_gaussNorm, norm_algebraMap_tateGaussField_eq_gaussNorm, tateAddFirstVarHom_gauss, tateAddFirstVarHom_gauss]

end Lift2

section Slice

variable {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}

theorem finsupp_cons_zero_eq_embDomain_succEmb (I : Fin g →₀ ℕ) :
    Finsupp.cons 0 I = Finsupp.embDomain (Fin.succEmb g) I := by
  ext i
  cases i using Fin.cases with
  | zero =>
    rw [Finsupp.cons_zero, Finsupp.embDomain_notin_range]
    rintro ⟨j, hj⟩
    exact Fin.succ_ne_zero j (by simpa using hj)
  | succ j =>
    rw [Finsupp.cons_succ]
    exact (Finsupp.embDomain_apply_self (Fin.succEmb g) I j).symm

theorem seriesSliceFirstVar_rename_succEmb (b : MvPowerSeries (Fin g) C') (k : ℕ) :
    seriesSliceFirstVar (rename (Fin.succEmb g) b) k = if k = 0 then b else 0 := by
  funext I
  unfold seriesSliceFirstVar
  split_ifs with hk
  · subst hk
    rw [finsupp_cons_zero_eq_embDomain_succEmb, coeff_rename_emb]
    rfl
  · rw [coeff_rename_ne]
    · rfl
    rintro ⟨x, hx⟩
    have h0 := DFunLike.congr_fun hx 0
    rw [Finsupp.cons_zero, Finsupp.embDomain_notin_range] at h0
    · exact hk h0.symm
    rintro ⟨j, hj⟩
    exact Fin.succ_ne_zero j (by simpa using hj)

theorem sliceEmbedding_rename_succEmb {F₁ : Type*} [NontriviallyNormedField F₁] [IsUltrametricDist F₁]
    (ρ : Fin (g + 1) → ℝ) [Fact (∀ i, 0 < ρ i)] [Fact (∀ i : Fin g, 0 < ρ i.succ)] (c : C')
    (j₁ : tateGaussField C' g (fun i => ρ i.succ) →+* F₁) (J : polyradiusTateAlgebra C' (g + 1) ρ →+* tateAlgebraEqualRadius F₁ 1 1)
    (hJc : ∀ (f : polyradiusTateAlgebra C' (g + 1) ρ) (k : ℕ) (hk : seriesSliceFirstVar (f : MvPowerSeries (Fin (g + 1)) C') k ∈
          polyradiusTateAlgebra C' g (fun i => ρ i.succ)),
        coeff (Finsupp.single 0 k) (J f : MvPowerSeries (Fin 1) F₁) =
          j₁ (algebraMap (polyradiusTateAlgebra C' g (fun i => ρ i.succ)) (tateGaussField C' g (fun i => ρ i.succ)) ⟨_, hk⟩) *
            (j₁ (algebraMap (polyradiusTateAlgebra C' g (fun i => ρ i.succ)) (tateGaussField C' g (fun i => ρ i.succ))
              (tateConst (fun i => ρ i.succ) c))) ^ k)
    (b : polyradiusTateAlgebra C' g (fun i => ρ i.succ)) :
    ((J (tateAddFirstVarHom ρ b) : tateAlgebraEqualRadius F₁ 1 1) : MvPowerSeries (Fin 1) F₁) =
      C (j₁ (algebraMap _ (tateGaussField C' g (fun i => ρ i.succ)) b)) := by
  classical
  ext n
  have hn : n = Finsupp.single 0 (n 0) := Finsupp.ext fun i => by
    fin_cases i
    simp
  rw [hn]
  have hk : seriesSliceFirstVar ((tateAddFirstVarHom ρ b : polyradiusTateAlgebra C' (g + 1) ρ) : MvPowerSeries (Fin (g + 1)) C') (n 0) ∈
      polyradiusTateAlgebra C' g (fun i => ρ i.succ) := by
    rw [tateAddFirstVarHom_coe, seriesSliceFirstVar_rename_succEmb]
    split_ifs
    · exact b.2
    · exact zero_mem _
  rw [hJc _ _ hk, coeff_C]
  by_cases h0 : n 0 = 0
  · have hb : (⟨_, hk⟩ : polyradiusTateAlgebra C' g (fun i => ρ i.succ)) = b :=
      Subtype.ext (by
        change seriesSliceFirstVar ((tateAddFirstVarHom ρ b : polyradiusTateAlgebra C' (g + 1) ρ) : MvPowerSeries (Fin (g + 1)) C') (n 0) =
          (b : MvPowerSeries (Fin g) C')
        rw [tateAddFirstVarHom_coe, seriesSliceFirstVar_rename_succEmb, if_pos h0])
    rw [hb, h0, pow_zero, mul_one, Finsupp.single_zero, if_pos rfl]
  · have hb : (⟨_, hk⟩ : polyradiusTateAlgebra C' g (fun i => ρ i.succ)) = 0 :=
      Subtype.ext (by
        change seriesSliceFirstVar ((tateAddFirstVarHom ρ b : polyradiusTateAlgebra C' (g + 1) ρ) : MvPowerSeries (Fin (g + 1)) C') (n 0) =
          ((0 : polyradiusTateAlgebra C' g (fun i => ρ i.succ)) : MvPowerSeries (Fin g) C')
        rw [tateAddFirstVarHom_coe, seriesSliceFirstVar_rename_succEmb, if_neg h0]
        rfl)
    rw [hb, map_zero, map_zero, zero_mul, if_neg]
    intro hs
    exact h0 (by simpa using DFunLike.congr_fun hs 0)

end Slice

section D0

variable {C' : Type} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}
  (ρ : Fin (g + 1) → ℝ) [Fact (∀ i, 0 < ρ i)] [Fact (∀ i : Fin g, 0 < ρ i.succ)]
  {F₁ : Type} [NontriviallyNormedField F₁] [IsUltrametricDist F₁]

def constEmbeddingTateHom (j₁ : tateGaussField C' g (fun i => ρ i.succ) →+* F₁) :
    tateGaussField C' g (fun i => ρ i.succ) →+* tateAlgebraEqualRadius F₁ 1 1 :=
  ((C : F₁ →+* MvPowerSeries (Fin 1) F₁).comp j₁).codRestrict _ fun x => isRestricted_C _ _

theorem constEmbeddingTateHom_coe (j₁ : tateGaussField C' g (fun i => ρ i.succ) →+* F₁) (x : tateGaussField C' g (fun i => ρ i.succ)) :
    ((constEmbeddingTateHom ρ j₁ x : tateAlgebraEqualRadius F₁ 1 1) : MvPowerSeries (Fin 1) F₁) = C (j₁ x) := rfl

def subfieldDerivationInTate : Prop :=
  ∀ (c : C') (j₁ : tateGaussField C' g (fun i => ρ i.succ) →+* F₁)
    (J : polyradiusTateAlgebra C' (g + 1) ρ →+* tateAlgebraEqualRadius F₁ 1 1)
    (F' : Type) [NormedField F'] (ι : tateAlgebraEqualRadius F₁ 1 1 →+* F') (κ : tateGaussField C' (g + 1) ρ →+* F'),
    (∀ (f : polyradiusTateAlgebra C' (g + 1) ρ) (k : ℕ) (hk : seriesSliceFirstVar (f : MvPowerSeries (Fin (g + 1)) C') k ∈
          polyradiusTateAlgebra C' g (fun i => ρ i.succ)),
        coeff (Finsupp.single 0 k) (J f : MvPowerSeries (Fin 1) F₁) =
          j₁ (algebraMap (polyradiusTateAlgebra C' g (fun i => ρ i.succ)) (tateGaussField C' g (fun i => ρ i.succ)) ⟨_, hk⟩) *
            (j₁ (algebraMap (polyradiusTateAlgebra C' g (fun i => ρ i.succ)) (tateGaussField C' g (fun i => ρ i.succ))
              (tateConst (fun i => ρ i.succ) c))) ^ k) →
    (∀ f : tateAlgebraEqualRadius F₁ 1 1, ‖ι f‖ = polyradiusGaussNorm (fun _ => (1 : ℝ)) (f : MvPowerSeries (Fin 1) F₁)) →
    (∀ x, ‖κ x‖ = ‖x‖) → (∀ f, κ (algebraMap _ _ f) = ι (J f)) →
    ∀ (D : polyradiusTateAlgebra C' (g + 1) ρ →+ polyradiusTateAlgebra C' (g + 1) ρ)
      (hD : ∀ a b, D (a * b) = D a * b + a * D b) (ε0 : ℝ), 0 ≤ ε0 →
      (∀ f, polyradiusGaussNorm ρ (D f : MvPowerSeries (Fin (g + 1)) C') ≤ ε0 * polyradiusGaussNorm ρ (f : MvPowerSeries (Fin (g + 1)) C')) →
    ∃ d₀ : tateGaussField C' g (fun i => ρ i.succ) →+ tateAlgebraEqualRadius F₁ 1 1,
      (∀ x, polyradiusGaussNorm (fun _ => (1 : ℝ)) (d₀ x : MvPowerSeries (Fin 1) F₁) ≤ ε0 * ‖x‖) ∧
      (∀ x y, d₀ (x * y) = d₀ x * constEmbeddingTateHom ρ j₁ y + constEmbeddingTateHom ρ j₁ x * d₀ y) ∧
      (∀ x, ι (d₀ x) = κ (gaussFieldDerivation D hD (gaussFieldAddFirstVarHom ρ x))) ∧
      (∀ b, d₀ (algebraMap _ _ b) = J (D (tateAddFirstVarHom ρ b))) ∧
      (∀ x, ι (constEmbeddingTateHom ρ j₁ x) = κ (gaussFieldAddFirstVarHom ρ x))

theorem subfieldDerivationInTate_thm : subfieldDerivationInTate (C' := C') (F₁ := F₁) ρ := by
  intro c j₁ J F' _ ι κ hJc hι hκ hκι D hD ε0 hε0 hDle
  have hιinj : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have h0 : polyradiusGaussNorm (fun _ => (1 : ℝ)) (f : MvPowerSeries (Fin 1) F₁) = 0 := by
      rw [← hι, hf, norm_zero]
    exact Subtype.ext ((polyradiusGaussNorm_eq_zero_iff (fun _ => one_pos) f.2).mp h0)
  have hCj : ∀ x, ι (constEmbeddingTateHom ρ j₁ x) = κ (gaussFieldAddFirstVarHom ρ x) := by
    have : ι.comp (constEmbeddingTateHom ρ j₁) = κ.comp (gaussFieldAddFirstVarHom ρ) := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors (polyradiusTateAlgebra C' g (fun i => ρ i.succ)))
      ext b
      simp only [RingHom.comp_apply]
      rw [gaussFieldAddFirstVarHom_alg, hκι]
      congr 1
      exact Subtype.ext (sliceEmbedding_rename_succEmb ρ c j₁ J hJc b).symm
    intro x
    exact congrArg (fun φ : tateGaussField C' g (fun i => ρ i.succ) →+* F' => φ x) this
  have hex : ∀ x, ∃ f : tateAlgebraEqualRadius F₁ 1 1, ι f = κ (gaussFieldDerivation D hD (gaussFieldAddFirstVarHom ρ x)) := by
    intro x
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := polyradiusTateAlgebra C' g (fun i => ρ i.succ)) x
    set A := algebraMap (polyradiusTateAlgebra C' g (fun i => ρ i.succ)) (tateGaussField C' g (fun i => ρ i.succ)) a
    set Bb := algebraMap (polyradiusTateAlgebra C' g (fun i => ρ i.succ)) (tateGaussField C' g (fun i => ρ i.succ)) b
    have hB : Bb ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
    have hB' : gaussFieldAddFirstVarHom ρ Bb ≠ 0 := (map_ne_zero _).mpr hB
    refine ⟨(J (D (tateAddFirstVarHom ρ a)) - constEmbeddingTateHom ρ j₁ (A / Bb) * J (D (tateAddFirstVarHom ρ b))) *
      constEmbeddingTateHom ρ j₁ Bb⁻¹, ?_⟩
    have key : gaussFieldDerivation D hD (gaussFieldAddFirstVarHom ρ (A / Bb)) =
        (algebraMap _ _ (D (tateAddFirstVarHom ρ a)) - gaussFieldAddFirstVarHom ρ (A / Bb) * algebraMap _ _ (D (tateAddFirstVarHom ρ b))) *
          (gaussFieldAddFirstVarHom ρ Bb)⁻¹ := by
      have h := gaussFieldDerivation_mul D hD (gaussFieldAddFirstVarHom ρ (A / Bb)) (gaussFieldAddFirstVarHom ρ Bb)
      rw [← map_mul, div_mul_cancel₀ A hB, gaussFieldAddFirstVarHom_alg, gaussFieldAddFirstVarHom_alg, gaussFieldDerivation_alg,
        gaussFieldDerivation_alg] at h
      rw [gaussFieldAddFirstVarHom_alg] at hB' ⊢
      rw [eq_mul_inv_iff_mul_eq₀ hB', h]
      ring
    rw [key, map_mul, map_sub, map_mul, map_mul, map_sub, map_mul, ← hκι, ← hκι, hCj, hCj, map_inv₀,
      map_inv₀, gaussFieldAddFirstVarHom_alg]
  choose d0 hd0 using hex
  have hadd : ∀ x y, d0 (x + y) = d0 x + d0 y := fun x y => hιinj (by
    simp only [hd0, map_add])
  let d₀ : tateGaussField C' g (fun i => ρ i.succ) →+ tateAlgebraEqualRadius F₁ 1 1 :=
    { toFun := d0
      map_zero' := hιinj (by simp only [hd0, map_zero])
      map_add' := hadd }
  refine ⟨d₀, fun x => ?_, fun x y => hιinj ?_, hd0, fun b => hιinj ?_, hCj⟩
  · change polyradiusGaussNorm (fun _ => (1 : ℝ)) (d0 x : MvPowerSeries (Fin 1) F₁) ≤ ε0 * ‖x‖
    rw [← hι, hd0, hκ, ← gaussFieldAddFirstVarHom_norm ρ x]
    exact gaussFieldDerivation_le D hD ε0 hε0 hDle _
  · change ι (d0 (x * y)) = ι (d0 x * constEmbeddingTateHom ρ j₁ y + constEmbeddingTateHom ρ j₁ x * d0 y)
    rw [hd0, map_mul, gaussFieldDerivation_mul, map_add, map_mul, map_mul, map_add, map_mul, map_mul, hd0, hd0,
      hCj, hCj]
  · change ι (d0 (algebraMap _ _ b)) = ι (J (D (tateAddFirstVarHom ρ b)))
    rw [hd0, gaussFieldAddFirstVarHom_alg, gaussFieldDerivation_alg, hκι]

end D0

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial
