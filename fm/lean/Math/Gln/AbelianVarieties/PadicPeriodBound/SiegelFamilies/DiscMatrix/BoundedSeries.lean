import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.DiscMatrix.SlowGrowthSeries

open MvPowerSeries Filter Topology
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.S
variable {F : Type} [NormedField F] [IsUltrametricDist F] {n : ℕ}

theorem coeff_mul_le {f g : MvPowerSeries (Fin n) F} {r s : ℝ} (hf : ∀ d, ‖coeff d f‖ ≤ r) (hg : ∀ d, ‖coeff d g‖ ≤ s) (d) :
    ‖coeff d (f * g)‖ ≤ r * s := by
  classical
  have hr := (norm_nonneg _).trans (hf 0)
  rw [coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hr ((norm_nonneg _).trans (hg 0))) fun p _ => ?_
  rw [norm_mul]
  exact mul_le_mul (hf _) (hg _) (norm_nonneg _) hr
omit [IsUltrametricDist F] in
theorem coeff_C_le (c : F) (d : Fin n →₀ ℕ) : ‖coeff d (C c)‖ ≤ ‖c‖ := by
  classical
  rw [coeff_C]; split_ifs <;> simp

def BoundedPowerSeries (F : Type) [NormedField F] [IsUltrametricDist F] (n : ℕ) : Subalgebra F (MvPowerSeries (Fin n) F) where
  carrier := {f | ∃ r, ∀ d, ‖coeff d f‖ ≤ r}
  mul_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, coeff_mul_le a b⟩
  add_mem' := fun ⟨r, a⟩ ⟨s, b⟩ => ⟨r + s, fun d => by rw [map_add]; exact norm_add_le_of_le (a d) (b d)⟩
  algebraMap_mem' c := ⟨‖c‖, coeff_C_le c⟩

def nm (f : BoundedPowerSeries F n) : ℝ := ⨆ d, ‖coeff d f.1‖
theorem norm_coeff_le_gaussNorm₂ (f : BoundedPowerSeries F n) (d) : ‖coeff d f.1‖ ≤ nm f := by
  obtain ⟨r, h⟩ := f.2
  exact le_ciSup (f := fun d => ‖coeff d f.1‖) ⟨r, by rintro _ ⟨d, rfl⟩; exact h d⟩ d
theorem gaussNorm_le_of_norm_coeff_le₂ {f : BoundedPowerSeries F n} {r} (h : ∀ d, ‖coeff d f.1‖ ≤ r) : nm f ≤ r := ciSup_le h

def rn : RingNorm (BoundedPowerSeries F n) where
  toFun := nm
  map_zero' := by simp [nm]
  add_le' f g := gaussNorm_le_of_norm_coeff_le₂ fun d => by
    rw [Subalgebra.coe_add, map_add]; exact norm_add_le_of_le (norm_coeff_le_gaussNorm₂ f d) (norm_coeff_le_gaussNorm₂ g d)
  neg' f := by simp [nm]
  mul_le' f g := gaussNorm_le_of_norm_coeff_le₂ (coeff_mul_le (norm_coeff_le_gaussNorm₂ f) (norm_coeff_le_gaussNorm₂ g))
  eq_zero_of_map_eq_zero' f h := Subtype.ext (MvPowerSeries.ext fun d => by
    simpa using norm_le_zero_iff.1 ((norm_coeff_le_gaussNorm₂ f d).trans h.le))

instance : NormedCommRing (BoundedPowerSeries F n) := { (rn (F := F) (n := n)).toNormedRing, (inferInstance : CommRing (BoundedPowerSeries F n)) with }
theorem le_norm (f : BoundedPowerSeries F n) (d) : ‖coeff d f.1‖ ≤ ‖f‖ := norm_coeff_le_gaussNorm₂ f d
theorem norm_le {f : BoundedPowerSeries F n} {r} (h : ∀ d, ‖coeff d f.1‖ ≤ r) : ‖f‖ ≤ r := gaussNorm_le_of_norm_coeff_le₂ h
instance : NormedAlgebra F (BoundedPowerSeries F n) where
  norm_smul_le c f := norm_le fun d => by
    rw [Subalgebra.coe_smul, map_smul, norm_smul]; exact mul_le_mul_of_nonneg_left (le_norm f d) (norm_nonneg _)
instance : NormOneClass (BoundedPowerSeries F n) := ⟨le_antisymm (norm_le fun d => by simpa using coeff_C_le (1 : F) d) (by simpa using le_norm (1 : BoundedPowerSeries F n) 0)⟩
instance : IsUltrametricDist (BoundedPowerSeries F n) := IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun f g => norm_le fun d => by
  rw [Subalgebra.coe_add, map_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (le_norm f d) (le_norm g d))
theorem dist_coeff (f g : BoundedPowerSeries F n) (d) : dist (coeff d f.1) (coeff d g.1) ≤ dist f g := by
  simpa [dist_eq_norm] using le_norm (f - g) d
instance [CompleteSpace F] : CompleteSpace (BoundedPowerSeries F n) := Metric.complete_of_cauchySeq_tendsto fun u hu => by
  obtain ⟨b, b0, hb, bt⟩ := cauchySeq_iff_le_tendsto_0.1 hu
  have : ∀ d, ∃ c, Tendsto (fun k => coeff d (u k).1) atTop (𝓝 c) := fun d => cauchySeq_tendsto_of_complete
    (cauchySeq_iff_le_tendsto_0.2 ⟨b, b0, fun k m N h h' => (dist_coeff _ _ d).trans (hb k m N h h'), bt⟩)
  choose c hc using this
  have k : ∀ N d, ‖coeff d (u N).1 - c d‖ ≤ b N := fun N d => by
    refine le_of_tendsto ((hc d).const_sub (coeff d (u N).1)).norm ((eventually_ge_atTop N).mono fun m hm => ?_)
    rw [← dist_eq_norm]; exact (dist_coeff _ _ d).trans (hb N m N le_rfl hm)
  refine ⟨⟨c, ‖u 0‖ + b 0, fun d => ?_⟩, tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun N => norm_le fun d => k N d) bt)⟩
  have := norm_sub_le_of_le (le_norm (u 0) d) (k 0 d)
  rw [sub_sub_cancel] at this
  exact this

theorem boundedSeries_hasPolynomialGrowthCoeff (f : BoundedPowerSeries F n) : HasPolynomialGrowthCoeff f.1 := ⟨‖f‖, 0, fun d => by simpa using le_norm f d⟩
theorem norm_coeff_pderiv_boundedSeries_le (k : Fin n) (f : BoundedPowerSeries F n) (d) : ‖coeff d (pderiv (R := F) k f.1)‖ ≤ ‖f‖ := by
  have e : coeff d (pderiv (R := F) k f.1) = coeff (d + Finsupp.single k 1) f.1 * ((d k + 1 : ℕ) : F) := by
    rw [coeff_pderiv]; push_cast; ring
  rw [e, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one F _)).trans (le_norm f _)
def boundedSeriesPartialDeriv (k : Fin n) : Derivation F (BoundedPowerSeries F n) (BoundedPowerSeries F n) where
  toFun f := ⟨pderiv (R := F) k f.1, _, norm_coeff_pderiv_boundedSeries_le k f⟩
  map_add' f g := Subtype.ext (map_add (pderiv (R := F) k) f.1 g.1)
  map_smul' c f := Subtype.ext ((pderiv (R := F) k).map_smul c f.1)
  map_one_eq_zero' := Subtype.ext (pderiv (R := F) k).map_one_eq_zero
  leibniz' f g := Subtype.ext ((pderiv (R := F) k).leibniz f.1 g.1)
theorem coe_boundedSeriesPartialDeriv (k : Fin n) (f : BoundedPowerSeries F n) : (boundedSeriesPartialDeriv k f).1 = pderiv (R := F) k f.1 := rfl
theorem continuous_boundedSeriesPartialDeriv (k : Fin n) : Continuous (boundedSeriesPartialDeriv (F := F) k) :=
  AddMonoidHomClass.continuous_of_bound _ 1 fun f => by rw [one_mul]; exact norm_le (norm_coeff_pderiv_boundedSeries_le k f)
def BoundedSeriesVariable (i : Fin n) : BoundedPowerSeries F n := ⟨X i, 1, fun d => by classical rw [coeff_X]; split_ifs <;> simp⟩
theorem norm_boundedSeriesVariable_le_one (i : Fin n) : ‖(BoundedSeriesVariable i : BoundedPowerSeries F n)‖ ≤ 1 := norm_le fun d => by
  classical
  show ‖coeff d (X i)‖ ≤ 1
  rw [coeff_X]; split_ifs <;> simp

variable {B : Type} [NormedCommRing B] [NormedAlgebra F B] [NormOneClass B] [IsUltrametricDist B] [CompleteSpace B] {b : Fin n → B}
def evB (hb : ‖b‖ < 1) : BoundedPowerSeries F n →ₐ[F] B where
  toFun f := ev b f.1
  map_one' := by simpa using ev_C (F := F) b 1
  map_mul' f g := ev_mul hb (boundedSeries_hasPolynomialGrowthCoeff f) (boundedSeries_hasPolynomialGrowthCoeff g)
  map_zero' := by simpa using ev_C (F := F) b 0
  map_add' f g := ev_add hb (boundedSeries_hasPolynomialGrowthCoeff f) (boundedSeries_hasPolynomialGrowthCoeff g)
  commutes' c := ev_C b c
theorem evB_apply (hb : ‖b‖ < 1) (f : BoundedPowerSeries F n) : evB hb f = ev b f.1 := rfl
theorem norm_boundedSeriesEval_le (hb : ‖b‖ < 1) (f : BoundedPowerSeries F n) : ‖evB hb f‖ ≤ ‖f‖ := ev_le hb (le_norm f)
theorem continuous_boundedSeriesEval (hb : ‖b‖ < 1) : Continuous (evB (F := F) hb) :=
  AddMonoidHomClass.continuous_of_bound _ 1 fun f => by rw [one_mul]; exact norm_boundedSeriesEval_le hb f
theorem evB_X (hb : ‖b‖ < 1) (i) : evB hb (BoundedSeriesVariable i : BoundedPowerSeries F n) = b i := ev_X b i

theorem ode {R m : Type} [Field R] [CharZero R] [Fintype m] (U : m → MvPowerSeries (Fin n) R) (c : Fin n → m → m → MvPowerSeries (Fin n) R)
    (h : ∀ ν i, pderiv (R := R) ν (U i) = ∑ s, c ν i s * U s) (h0 : ∀ i, coeff 0 (U i) = 0) (i) : U i = 0 := by
  classical
  have : ∀ k (d : Fin n →₀ ℕ), d.degree = k → ∀ i, coeff d (U i) = 0 := fun k => by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro d hd i
      by_cases z : d = 0
      · rw [z, h0]
      obtain ⟨ν, hν⟩ : ∃ k, d k ≠ 0 := by by_contra! h; exact z (Finsupp.ext h)
      obtain ⟨e, rfl⟩ : ∃ e, e + Finsupp.single ν 1 = d := ⟨_, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (by omega))⟩
      have e1 : coeff e (pderiv (R := R) ν (U i)) = coeff (e + Finsupp.single ν 1) (U i) * ((e ν + 1 : ℕ) : R) := by
        rw [coeff_pderiv]; push_cast; ring
      rw [h, map_sum, Finset.sum_eq_zero] at e1
      · exact (mul_eq_zero.1 e1.symm).resolve_right (Nat.cast_ne_zero.2 (by omega))
      intro s _
      rw [coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      rw [ih p.2.degree _ _ rfl, mul_zero]
      rw [← hd, ← hp, map_add, map_add, Finsupp.degree_single]; omega
  exact MvPowerSeries.ext fun d => by simpa using this _ d rfl i

end MumfordTateTateForms.LG.LevelRing.S
