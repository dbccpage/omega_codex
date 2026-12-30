import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.MeromorphicFunctions.Basic

set_option autoImplicit false

namespace AbsoluteGrothendieck.HolonomyTower.Rg
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm MvPowerSeries Filter Topology
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {h : ℕ}

theorem eq_single_one_of_apply_zero_eq_zero (I : Fin 2 →₀ ℕ) (hI : I 0 = 0) : I = Finsupp.single 1 (I 1) := by
  ext i; fin_cases i <;> simp [hI]

def secondVariableSeries (f : PS 1 CC) : PowerSeries CC := PowerSeries.mk fun n => coeff (Finsupp.single 1 n) f

theorem secondVariableSeries_mul (f g : PS 1 CC) : secondVariableSeries (f * g) = secondVariableSeries f * secondVariableSeries g := by
  classical
  ext n
  simp only [secondVariableSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mul, coeff_mul, Finsupp.antidiagonal_single,
    Finset.sum_map]
  rfl

theorem eq_of_secondVariableSeries_eq {f g : PS 1 CC} (hf : res f = f) (hg : res g = g) (e : secondVariableSeries f = secondVariableSeries g) : f = g := by
  ext I
  rw [← hf, ← hg, coeff_res_apply_ite, coeff_res_apply_ite]
  split_ifs with h0
  · have h1 := congrArg (PowerSeries.coeff (I 1)) e
    simp only [secondVariableSeries, PowerSeries.coeff_mk] at h1
    rw [eq_single_one_of_apply_zero_eq_zero I h0]; exact h1
  · rfl

def powerSeriesEmbedding (F : PowerSeries CC) : PS 1 CC := fun I => if I 0 = 0 then PowerSeries.coeff (I 1) F else 0

theorem coeff_powerSeriesEmbedding (F : PowerSeries CC) (I : Fin 2 →₀ ℕ) :
    coeff I (powerSeriesEmbedding F) = if I 0 = 0 then PowerSeries.coeff (I 1) F else 0 := rfl

theorem res_powerSeriesEmbedding (F : PowerSeries CC) : res (powerSeriesEmbedding F) = powerSeriesEmbedding F := by
  ext I; rw [coeff_res_apply_ite, coeff_powerSeriesEmbedding]; split_ifs <;> rfl

theorem retraction_powerSeriesEmbedding (F : PowerSeries CC) : secondVariableSeries (powerSeriesEmbedding F) = F := by
  ext n; simp [secondVariableSeries, coeff_powerSeriesEmbedding]

theorem powerSeriesEmbedding_retraction {f : PS 1 CC} (hf : res f = f) : powerSeriesEmbedding (secondVariableSeries f) = f :=
  eq_of_secondVariableSeries_eq (res_powerSeriesEmbedding _) hf (retraction_powerSeriesEmbedding _)

theorem powerSeriesEmbedding_C (c : CC) : powerSeriesEmbedding (PowerSeries.C c) = (C c : PS 1 CC) := by
  refine eq_of_secondVariableSeries_eq (res_powerSeriesEmbedding _) (res_C₂ c) ?_
  rw [retraction_powerSeriesEmbedding]; ext n
  simp [secondVariableSeries, PowerSeries.coeff_C, coeff_C]

theorem powerSeriesEmbedding_X : powerSeriesEmbedding (PowerSeries.X : PowerSeries CC) = (X 1 : PS 1 CC) := by
  refine eq_of_secondVariableSeries_eq (res_powerSeriesEmbedding _) res_X1 ?_
  rw [retraction_powerSeriesEmbedding]; ext n
  simp [secondVariableSeries, PowerSeries.coeff_X, coeff_X, (Finsupp.single_injective _).eq_iff]

def powerSeriesEmbeddingHom : PowerSeries CC →+* PS 1 CC where
  toFun := powerSeriesEmbedding
  map_one' := by simpa using powerSeriesEmbedding_C (1 : CC)
  map_zero' := by simpa using powerSeriesEmbedding_C (0 : CC)
  map_mul' F G := eq_of_secondVariableSeries_eq (res_powerSeriesEmbedding _) (by rw [res_mul₂, res_powerSeriesEmbedding, res_powerSeriesEmbedding])
    (by rw [secondVariableSeries_mul, retraction_powerSeriesEmbedding, retraction_powerSeriesEmbedding, retraction_powerSeriesEmbedding])
  map_add' F G := by
    ext I; rw [map_add, coeff_powerSeriesEmbedding, coeff_powerSeriesEmbedding, coeff_powerSeriesEmbedding]; split_ifs <;> simp

theorem ik_comp_powerSeriesEmbedding_injective : Function.Injective ((ik : PS 1 CC →+* LeafSeriesFractionField 1 CC).comp powerSeriesEmbeddingHom) :=
  toFraction_injective₂.comp (Function.LeftInverse.injective (f := powerSeriesEmbedding) retraction_powerSeriesEmbedding)

def laurentEmbedding : LaurentSeries CC →+* LeafSeriesFractionField 1 CC := IsFractionRing.lift (A := PowerSeries CC) ik_comp_powerSeriesEmbedding_injective

theorem laurentEmbedding_algebraMap (F : PowerSeries CC) : laurentEmbedding (algebraMap _ (LaurentSeries CC) F) = (ik (powerSeriesEmbedding F) : LeafSeriesFractionField 1 CC) :=
  IsFractionRing.lift_algebraMap ik_comp_powerSeriesEmbedding_injective F

theorem exists_laurentEmbedding_eq_of_quotient {x : LeafSeriesFractionField 1 CC} {f g : PS 1 CC} (hf : res f = f) (hg : res g = g) (g0 : g ≠ 0)
    (e : x * ik g = ik f) : ∃ z, laurentEmbedding z = x := by
  refine ⟨algebraMap _ _ (secondVariableSeries f) / algebraMap _ _ (secondVariableSeries g), ?_⟩
  rw [map_div₀, laurentEmbedding_algebraMap, laurentEmbedding_algebraMap, powerSeriesEmbedding_retraction hf, powerSeriesEmbedding_retraction hg, div_eq_iff (toFraction_ne_zero g0), e]

theorem exists_laurentEmbedding_mul_X_pow_eq (z : LaurentSeries CC) : ∃ (N : ℕ) (W : PS 1 CC), res W = W ∧ laurentEmbedding z * ik (X 1 ^ N) = ik W := by
  obtain ⟨⟨F, ⟨_, N, rfl⟩⟩, e⟩ :=
    IsLocalization.surj (Submonoid.powers (PowerSeries.X : PowerSeries CC)) z
  refine ⟨N, powerSeriesEmbedding F, res_powerSeriesEmbedding F, ?_⟩
  have e2 := congrArg laurentEmbedding e
  rw [map_mul, laurentEmbedding_algebraMap, laurentEmbedding_algebraMap] at e2
  rw [← e2, ← powerSeriesEmbedding_X]
  exact congrArg (fun t => laurentEmbedding z * ik t) (map_pow powerSeriesEmbeddingHom _ N).symm

theorem laurentEmbedding_C (c : CC) : laurentEmbedding (HahnSeries.C c) = (ik (C c) : LeafSeriesFractionField 1 CC) := by
  rw [← powerSeriesEmbedding_C, ← laurentEmbedding_algebraMap, LaurentSeries.coe_algebraMap, HahnSeries.ofPowerSeries_C]

def laurentCoeffMap (γ : CC →+* CC) : LaurentSeries CC →+* LaurentSeries CC where
  toFun z := z.map γ
  map_one' := HahnSeries.map_one γ.toMonoidWithZeroHom
  map_zero' := by ext; simp
  map_mul' _ _ := HahnSeries.map_mul γ.toNonUnitalRingHom
  map_add' _ _ := by ext; simp

theorem laurentEmbedding_map (γ : CC →+* CC) (T : LeafSeriesFractionField 1 CC →+* LeafSeriesFractionField 1 CC) (hT : ∀ f, T (ik f) = ik (tw γ ![1, 1] f))
    (z : LaurentSeries CC) : laurentEmbedding (laurentCoeffMap γ z) = T (laurentEmbedding z) := by
  have : laurentEmbedding.comp (laurentCoeffMap γ) = T.comp laurentEmbedding := by
    refine IsFractionRing.ringHom_ext (A := PowerSeries CC) fun F => ?_
    have e : laurentCoeffMap γ (algebraMap _ (LaurentSeries CC) F) = algebraMap _ _ (PowerSeries.map γ F) := by
      ext i
      show γ (HahnSeries.coeff ((F : PowerSeries CC) : LaurentSeries CC) i) =
        HahnSeries.coeff ((PowerSeries.map γ F : PowerSeries CC) : LaurentSeries CC) i
      rw [PowerSeries.coeff_coe, PowerSeries.coeff_coe]; split_ifs <;> simp
    rw [RingHom.comp_apply, RingHom.comp_apply, e, laurentEmbedding_algebraMap, laurentEmbedding_algebraMap, hT]
    congr 1; ext I
    rw [coeff_seriesTwist, coeff_powerSeriesEmbedding, coeff_powerSeriesEmbedding, Fin.prod_univ_two]; split_ifs <;> simp
  exact DFunLike.congr_fun this z

theorem exists_eq_monomial_of_eigenvector [CharZero CC] {b : ℕ} (hb : 1 ≤ b) {W : PS 1 CC} (hW : res W = W) (W0 : W ≠ 0) (t : ℤ)
    (e : WeightedEulerOperator ![1, -(b : ℤ)] W = C (t : CC) * W) :
    ∃ (α : CC) (n : ℕ), α ≠ 0 ∧ -(b : ℤ) * n = t ∧ W = C α * X 1 ^ n := by
  classical
  have key : ∀ I : Fin 2 →₀ ℕ, coeff I W ≠ 0 → I 0 = 0 ∧ -(b : ℤ) * I 1 = t := fun I hI => by
    have h0 : I 0 = 0 := by
      by_contra h0; apply hI; rw [← hW, coeff_res_apply_ite, if_neg h0]
    have h1 := congrArg (coeff I) e
    rw [coeff_seriesEuler, coeff_C_mul, Fin.sum_univ_two] at h1
    have h2 := Int.cast_injective (mul_right_cancel₀ hI h1)
    exact ⟨h0, by simpa [h0] using h2⟩
  obtain ⟨J, hJ⟩ : ∃ J, coeff J W ≠ 0 := by
    by_contra hc; push Not at hc; exact W0 (MvPowerSeries.ext fun J => by simpa using hc J)
  refine ⟨coeff J W, J 1, hJ, (key J hJ).2, ?_⟩
  ext I
  rw [coeff_C_mul, coeff_X_pow, ← eq_single_one_of_apply_zero_eq_zero J (key J hJ).1]
  split_ifs with hI
  · simp [hI]
  · rw [mul_zero]; by_contra hc; apply hI
    have h3 : (I 1 : ℤ) = J 1 :=
      mul_left_cancel₀ (by omega : -(b : ℤ) ≠ 0) ((key I hc).2.trans (key J hJ).2.symm)
    rw [eq_single_one_of_apply_zero_eq_zero I (key I hc).1, eq_single_one_of_apply_zero_eq_zero J (key J hJ).1, Int.natCast_inj.1 h3]

end
end AbsoluteGrothendieck.HolonomyTower.Rg
