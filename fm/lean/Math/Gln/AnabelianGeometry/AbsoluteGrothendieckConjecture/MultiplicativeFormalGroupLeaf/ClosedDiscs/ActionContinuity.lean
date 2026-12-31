import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.ClosedDiscs.ActionIsometry

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Two

open MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.GaloisActionOnSeries Filter Topology Finsupp

noncomputable section

section General

variable {Cp : Type} [NontriviallyNormedField Cp] [IsUltrametricDist Cp]

theorem discGaussNorm_add_le_max (r : ℝ) (hr0 : 0 ≤ r) (f g : MvPowerSeries (Fin 1) Cp)
    (hf : f ∈ tateAlgebraEqualRadius Cp 1 r) (hg : g ∈ tateAlgebraEqualRadius Cp 1 r) :
    polyradiusGaussNorm (fun _ : Fin 1 => r) (f + g) ≤
      max (polyradiusGaussNorm (fun _ : Fin 1 => r) f) (polyradiusGaussNorm (fun _ : Fin 1 => r) g) :=
  gaussNorm_add_le_max _ _ f g (fun _ => hr0) (fun a => norm_nonneg a)
    IsUltrametricDist.isNonarchimedean_norm (hasGaussNorm_of_mem_tateAlgebraEqualRadius r f hf) (hasGaussNorm_of_mem_tateAlgebraEqualRadius r g hg)

theorem discGaussNorm_sub_le_max (r : ℝ) (hr0 : 0 ≤ r) (f g : MvPowerSeries (Fin 1) Cp)
    (hf : f ∈ tateAlgebraEqualRadius Cp 1 r) (hg : g ∈ tateAlgebraEqualRadius Cp 1 r) :
    polyradiusGaussNorm (fun _ : Fin 1 => r) (f - g) ≤
      max (polyradiusGaussNorm (fun _ : Fin 1 => r) f) (polyradiusGaussNorm (fun _ : Fin 1 => r) g) := by
  rw [sub_eq_add_neg]
  refine (discGaussNorm_add_le_max r hr0 f (-g) hf (Subring.neg_mem _ hg)).trans (le_of_eq ?_)
  congr 1
  exact gaussNorm_neg _ _ (fun x => norm_neg x) g

theorem gauss_C_le (r : ℝ) (a : Cp) : polyradiusGaussNorm (fun _ : Fin 1 => r) (C a) ≤ ‖a‖ := by
  refine discGaussNorm_le_of_forall_coeff r _ (norm_nonneg a) _ fun n => ?_
  rcases n with _ | n
  · rw [oneVarMvSeriesCoeff, single_zero, coeff_zero_C, pow_zero, mul_one]
  · rw [oneVarMvSeriesCoeff, coeff_C, if_neg (by simp)]
    simp

theorem single_fin_one_inj (m n : ℕ) : (single (0 : Fin 1) m = single 0 n) ↔ m = n :=
  natEquivOneVarExponent.injective.eq_iff

def oneVarTruncation (f : MvPowerSeries (Fin 1) Cp) (N : ℕ) : MvPowerSeries (Fin 1) Cp :=
  ∑ n ∈ Finset.range N, C (oneVarMvSeriesCoeff f n) * X 0 ^ n

theorem oneVarTruncation_c (f : MvPowerSeries (Fin 1) Cp) (N m : ℕ) :
    oneVarMvSeriesCoeff (oneVarTruncation f N) m = if m < N then oneVarMvSeriesCoeff f m else 0 := by
  rw [oneVarTruncation, oneVarMvSeriesCoeff, map_sum]
  simp_rw [coeff_C_mul, coeff_X_pow, single_fin_one_inj]
  simp [Finset.mem_range]

theorem oneVarTruncation_close (r : ℝ) (f : MvPowerSeries (Fin 1) Cp) (hf : f ∈ tateAlgebraEqualRadius Cp 1 r)
    (δ : ℝ) (hδ : 0 < δ) : ∃ N, polyradiusGaussNorm (fun _ : Fin 1 => r) (f - oneVarTruncation f N) ≤ δ := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (((mem_tateAlgebraEqualRadius_iff_tendsto r f).1 hf).eventually (Iic_mem_nhds hδ))
  refine ⟨N, discGaussNorm_le_of_forall_coeff r δ hδ.le _ fun m => ?_⟩
  have e : oneVarMvSeriesCoeff (f - oneVarTruncation f N) m = oneVarMvSeriesCoeff f m - oneVarMvSeriesCoeff (oneVarTruncation f N) m := map_sub _ _ _
  rw [e, oneVarTruncation_c]
  split_ifs with hm
  · simp [hδ.le]
  · rw [sub_zero]; exact hN m (not_lt.1 hm)

theorem X_mem_tateAlgebraEqualRadius₄ (r : ℝ) : (X 0 : MvPowerSeries (Fin 1) Cp) ∈ tateAlgebraEqualRadius Cp 1 r :=
  isRestricted_monomial _ (single 0 1) 1

theorem C_mem_tateAlgebraEqualRadius₈ (r : ℝ) (a : Cp) : (C a : MvPowerSeries (Fin 1) Cp) ∈ tateAlgebraEqualRadius Cp 1 r :=
  isRestricted_C _ a

theorem oneVarTruncation_mem (r : ℝ) (f : MvPowerSeries (Fin 1) Cp) (N : ℕ) :
    oneVarTruncation f N ∈ tateAlgebraEqualRadius Cp 1 r :=
  Subring.sum_mem _ fun n _ => Subring.mul_mem _ (C_mem_tateAlgebraEqualRadius₈ r _)
    (Subring.pow_mem _ (X_mem_tateAlgebraEqualRadius₄ r) n)

end General

section Action

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

def actionContinuousOnDisc (P : discreteValuedGaloisData p Cp G) (r : ℝ) (f : MvPowerSeries (Fin 1) Cp) : Prop :=
  ∀ ε > 0, ∀ᶠ σ in 𝓝 (1 : G), polyradiusGaussNorm (fun _ : Fin 1 => r) (formalActionOnSeries P σ f - f) ≤ ε

theorem formalActionOnSeries_sub_mem_tateAlgebra (P : discreteValuedGaloisData p Cp G) (σ : G) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : MvPowerSeries (Fin 1) Cp) (hf : f ∈ tateAlgebraEqualRadius Cp 1 r) :
    formalActionOnSeries P σ f - f ∈ tateAlgebraEqualRadius Cp 1 r :=
  Subring.sub_mem _ (gaussNorm_formalActionOnSeries_le P σ r hr0 hr1 f hf).1 hf

theorem actionContinuousOnDisc_zero (P : discreteValuedGaloisData p Cp G) (r : ℝ) : actionContinuousOnDisc P r 0 := by
  intro ε hε
  refine Eventually.of_forall fun σ => discGaussNorm_le_of_forall_coeff r ε hε.le _ fun n => ?_
  simp [hε.le]

theorem actionContinuousOnDisc_add (P : discreteValuedGaloisData p Cp G) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f g : MvPowerSeries (Fin 1) Cp) (hf : f ∈ tateAlgebraEqualRadius Cp 1 r) (hg : g ∈ tateAlgebraEqualRadius Cp 1 r)
    (cf : actionContinuousOnDisc P r f) (cg : actionContinuousOnDisc P r g) : actionContinuousOnDisc P r (f + g) := by
  intro ε hε
  filter_upwards [cf ε hε, cg ε hε] with σ h1 h2
  have e : formalActionOnSeries P σ (f + g) - (f + g) =
      (formalActionOnSeries P σ f - f) + (formalActionOnSeries P σ g - g) := by rw [map_add]; ring
  rw [e]
  exact (discGaussNorm_add_le_max r hr0 _ _ (formalActionOnSeries_sub_mem_tateAlgebra P σ r hr0 hr1 f hf)
    (formalActionOnSeries_sub_mem_tateAlgebra P σ r hr0 hr1 g hg)).trans (max_le h1 h2)

theorem actionContinuousOnDisc_mul (P : discreteValuedGaloisData p Cp G) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f g : MvPowerSeries (Fin 1) Cp) (hf : f ∈ tateAlgebraEqualRadius Cp 1 r) (hg : g ∈ tateAlgebraEqualRadius Cp 1 r)
    (cf : actionContinuousOnDisc P r f) (cg : actionContinuousOnDisc P r g) : actionContinuousOnDisc P r (f * g) := by
  intro ε hε
  have hKf := discGaussNorm_nonneg r f
  have hKg := discGaussNorm_nonneg r g
  have hD : 0 < polyradiusGaussNorm (fun _ : Fin 1 => r) f + polyradiusGaussNorm (fun _ : Fin 1 => r) g + 1 := by
    linarith
  have hd := div_pos hε hD
  filter_upwards [cf _ hd, cg _ hd] with σ h1 h2
  have e : formalActionOnSeries P σ (f * g) - f * g =
      formalActionOnSeries P σ f * (formalActionOnSeries P σ g - g) + (formalActionOnSeries P σ f - f) * g := by
    rw [map_mul]; ring
  rw [e]
  have hAf := act_isom P σ r hr0 hr1 f hf
  have hgm := formalActionOnSeries_sub_mem_tateAlgebra P σ r hr0 hr1 g hg
  have hfm := formalActionOnSeries_sub_mem_tateAlgebra P σ r hr0 hr1 f hf
  have key : ∀ a b : ℝ, 0 ≤ a → a ≤ polyradiusGaussNorm (fun _ : Fin 1 => r) f +
      polyradiusGaussNorm (fun _ : Fin 1 => r) g + 1 → 0 ≤ b →
      b ≤ ε / (polyradiusGaussNorm (fun _ : Fin 1 => r) f + polyradiusGaussNorm (fun _ : Fin 1 => r) g + 1) →
      a * b ≤ ε := by
    intro a b ha haD hb hbe
    calc a * b ≤ (polyradiusGaussNorm (fun _ : Fin 1 => r) f + polyradiusGaussNorm (fun _ : Fin 1 => r) g + 1) *
          (ε / (polyradiusGaussNorm (fun _ : Fin 1 => r) f + polyradiusGaussNorm (fun _ : Fin 1 => r) g + 1)) :=
          mul_le_mul haD hbe hb hD.le
      _ = ε := by field_simp
  refine (discGaussNorm_add_le_max r hr0 _ _ (Subring.mul_mem _ hAf.1 hgm)
    (Subring.mul_mem _ hfm hg)).trans (max_le ?_ ?_)
  · refine (discGaussNorm_mul_le r hr0 _ _ hAf.1 hgm).trans ?_
    rw [hAf.2]
    exact key _ _ hKf (by linarith) (discGaussNorm_nonneg r _) h2
  · refine (discGaussNorm_mul_le r hr0 _ _ hfm hg).trans ?_
    rw [mul_comm]
    exact key _ _ hKg (by linarith) (discGaussNorm_nonneg r _) h1

theorem actionContinuousOnDisc_C (P : discreteValuedGaloisData p Cp G) (r : ℝ) (a : Cp) : actionContinuousOnDisc P r (C a) := by
  intro ε hε
  have ht : Tendsto (fun σ : G => σ • a) (𝓝 1) (𝓝 a) := by
    simpa using (P.orbit_cont a).tendsto 1
  have ht2 := tendsto_iff_norm_sub_tendsto_zero.1 ht
  filter_upwards [ht2.eventually (Iic_mem_nhds hε)] with σ hσ
  rw [formalActionOnSeries_C, ← map_sub]
  exact (gauss_C_le r _).trans hσ

theorem formalActionOnSeries_X₂ (P : discreteValuedGaloisData p Cp G) (σ : G) :
    formalActionOnSeries P σ (X 0) = padicBinomialSeries₂ (rankOneBase P).ι ((P.chi σ : ℤ_[p]ˣ) : ℤ_[p]) - 1 := by
  rw [formalActionOnSeries_apply, map_X, subst_X (hasSubst_of_constantCoeff_zero fun _ => constantCoeff_binomialSeries_sub_one P _)]

theorem actionContinuousOnDisc_X (P : discreteValuedGaloisData p Cp G) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    actionContinuousOnDisc P r (X 0) := by
  intro ε hε
  have hchi : Tendsto (fun σ : G => ((P.chi σ : ℤ_[p]ˣ) : ℤ_[p]) - 1) (𝓝 1) (𝓝 0) := by
    have := (P.chi_cont.tendsto 1).sub_const 1
    simpa using this
  filter_upwards [hchi.eventually (bin_small _ (rankOneBase_norm_iota_le_one P) (rankOneBase P).ι_cont r hr0
    hr1 ε hε)] with σ hσ
  rw [formalActionOnSeries_X₂]
  set c : ℤ_[p] := ((P.chi σ : ℤ_[p]ˣ) : ℤ_[p])
  have e : padicBinomialSeries₂ (rankOneBase P).ι c - 1 - X 0 =
      padicBinomialSeries₂ (rankOneBase P).ι 1 * (padicBinomialSeries₂ (rankOneBase P).ι (c - 1) - 1) := by
    rw [mul_sub, mul_one, ← padicBinomialSeries_add, show (1 : ℤ_[p]) + (c - 1) = c by ring, binomialSeries_one_eq_one_add_X]
    ring
  rw [e]
  refine (discGaussNorm_mul_le r hr0 _ _ (binomialSeries_mem_tateAlgebra _ (rankOneBase_norm_iota_le_one P) 1 r hr0 hr1)
    (binomialSeries_sub_one_mem_tateAlgebra _ (rankOneBase_norm_iota_le_one P) _ r hr0 hr1)).trans ?_
  rw [gauss_bin _ (rankOneBase_norm_iota_le_one P) 1 r hr0 hr1, one_mul]
  exact hσ

theorem actionContinuousOnDisc_oneVarTruncation (P : discreteValuedGaloisData p Cp G) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : MvPowerSeries (Fin 1) Cp) (N : ℕ) : actionContinuousOnDisc P r (oneVarTruncation f N) := by
  have hpow : ∀ n : ℕ, actionContinuousOnDisc P r (X 0 ^ n) := by
    intro n
    induction n with
    | zero => rw [pow_zero, ← map_one (C (σ := Fin 1) (R := Cp))]; exact actionContinuousOnDisc_C P r 1
    | succ n ih =>
      rw [pow_succ]
      exact actionContinuousOnDisc_mul P r hr0 hr1 _ _ (Subring.pow_mem _ (X_mem_tateAlgebraEqualRadius₄ r) n) (X_mem_tateAlgebraEqualRadius₄ r)
        ih (actionContinuousOnDisc_X P r hr0 hr1)
  unfold oneVarTruncation
  refine (Finset.sum_induction _ (fun h => h ∈ tateAlgebraEqualRadius Cp 1 r ∧ actionContinuousOnDisc P r h)
    (fun a b ha hb => ⟨Subring.add_mem _ ha.1 hb.1,
      actionContinuousOnDisc_add P r hr0 hr1 a b ha.1 hb.1 ha.2 hb.2⟩)
    ⟨Subring.zero_mem _, actionContinuousOnDisc_zero P r⟩ fun n _ => ⟨Subring.mul_mem _ (C_mem_tateAlgebraEqualRadius₈ r _)
      (Subring.pow_mem _ (X_mem_tateAlgebraEqualRadius₄ r) n), actionContinuousOnDisc_mul P r hr0 hr1 _ _ (C_mem_tateAlgebraEqualRadius₈ r _)
      (Subring.pow_mem _ (X_mem_tateAlgebraEqualRadius₄ r) n) (actionContinuousOnDisc_C P r _) (hpow n)⟩).2

theorem actionContinuousOnDisc_of_mem_tateAlgebra (P : discreteValuedGaloisData p Cp G) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (f : MvPowerSeries (Fin 1) Cp) (hf : f ∈ tateAlgebraEqualRadius Cp 1 r) : actionContinuousOnDisc P r f := by
  intro ε hε
  obtain ⟨N, hN⟩ := oneVarTruncation_close r f hf ε hε
  filter_upwards [actionContinuousOnDisc_oneVarTruncation P r hr0 hr1 f N ε hε] with σ hσ
  have hQ := oneVarTruncation_mem r f N
  have hd : f - oneVarTruncation f N ∈ tateAlgebraEqualRadius Cp 1 r := Subring.sub_mem _ hf hQ
  have e : formalActionOnSeries P σ f - f = (formalActionOnSeries P σ (f - oneVarTruncation f N) - (f - oneVarTruncation f N)) +
      (formalActionOnSeries P σ (oneVarTruncation f N) - oneVarTruncation f N) := by rw [map_sub]; ring
  rw [e]
  have hA := act_isom P σ r hr0 hr1 _ hd
  refine (discGaussNorm_add_le_max r hr0 _ _ (Subring.sub_mem _ hA.1 hd)
    (formalActionOnSeries_sub_mem_tateAlgebra P σ r hr0 hr1 _ hQ)).trans (max_le ?_ hσ)
  exact (discGaussNorm_sub_le_max r hr0 _ _ hA.1 hd).trans (max_le (hA.2.le.trans hN) hN)

theorem gaussNorm_binomial_mul_formalAction_sub_le (P : discreteValuedGaloisData p Cp G) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (β : G → ℤ_[p]) (hβ : Tendsto β (𝓝 1) (𝓝 0)) (f : MvPowerSeries (Fin 1) Cp)
    (hf : f ∈ tateAlgebraEqualRadius Cp 1 r) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ σ in 𝓝 (1 : G), polyradiusGaussNorm (fun _ : Fin 1 => r)
      (padicBinomialSeries₂ (rankOneBase P).ι (β σ) * formalActionOnSeries P σ f - f) ≤ ε := by
  have hK := discGaussNorm_nonneg r f
  have hD : 0 < polyradiusGaussNorm (fun _ : Fin 1 => r) f + 1 := by linarith
  have hd := div_pos hε hD
  filter_upwards [hβ.eventually (bin_small _ (rankOneBase_norm_iota_le_one P) (rankOneBase P).ι_cont r hr0 hr1
    _ hd), actionContinuousOnDisc_of_mem_tateAlgebra P r hr0 hr1 f hf ε hε] with σ h1 h2
  have e : padicBinomialSeries₂ (rankOneBase P).ι (β σ) * formalActionOnSeries P σ f - f =
      (padicBinomialSeries₂ (rankOneBase P).ι (β σ) - 1) * formalActionOnSeries P σ f + (formalActionOnSeries P σ f - f) := by ring
  rw [e]
  have hA := act_isom P σ r hr0 hr1 f hf
  have hb := binomialSeries_sub_one_mem_tateAlgebra _ (rankOneBase_norm_iota_le_one P) (β σ) r hr0 hr1
  refine (discGaussNorm_add_le_max r hr0 _ _ (Subring.mul_mem _ hb hA.1)
    (formalActionOnSeries_sub_mem_tateAlgebra P σ r hr0 hr1 f hf)).trans (max_le ?_ h2)
  refine (discGaussNorm_mul_le r hr0 _ _ hb hA.1).trans ?_
  rw [hA.2]
  calc polyradiusGaussNorm (fun _ : Fin 1 => r) (padicBinomialSeries₂ (rankOneBase P).ι (β σ) - 1) *
        polyradiusGaussNorm (fun _ : Fin 1 => r) f
        ≤ ε / (polyradiusGaussNorm (fun _ : Fin 1 => r) f + 1) * (polyradiusGaussNorm (fun _ : Fin 1 => r) f + 1) :=
          mul_le_mul h1 (by linarith) hK hd.le
    _ = ε := by field_simp

theorem act_cont_sub (P : discreteValuedGaloisData p Cp G) (H : Subgroup G) (r : ℝ) (hr0 : 0 ≤ r)
    (hr1 : r < 1) (β : H → ℤ_[p]) (hβ : Tendsto β (𝓝 1) (𝓝 0)) (f : MvPowerSeries (Fin 1) Cp)
    (hf : f ∈ tateAlgebraEqualRadius Cp 1 r) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ σ in 𝓝 (1 : H), polyradiusGaussNorm (fun _ : Fin 1 => r)
      (padicBinomialSeries₂ (rankOneBase P).ι (β σ) * formalActionOnSeries P (σ : G) f - f) ≤ ε := by
  have hH : Tendsto (fun σ : H => (σ : G)) (𝓝 1) (𝓝 1) := by
    simpa using (continuous_subtype_val (p := fun x : G => x ∈ H)).tendsto (1 : H)
  have hK := discGaussNorm_nonneg r f
  have hD : 0 < polyradiusGaussNorm (fun _ : Fin 1 => r) f + 1 := by linarith
  have hd := div_pos hε hD
  filter_upwards [hβ.eventually (bin_small _ (rankOneBase_norm_iota_le_one P) (rankOneBase P).ι_cont r hr0 hr1
    _ hd), hH.eventually (actionContinuousOnDisc_of_mem_tateAlgebra P r hr0 hr1 f hf ε hε)] with σ h1 h2
  have e : padicBinomialSeries₂ (rankOneBase P).ι (β σ) * formalActionOnSeries P (σ : G) f - f =
      (padicBinomialSeries₂ (rankOneBase P).ι (β σ) - 1) * formalActionOnSeries P (σ : G) f +
        (formalActionOnSeries P (σ : G) f - f) := by ring
  rw [e]
  have hA := act_isom P (σ : G) r hr0 hr1 f hf
  have hb := binomialSeries_sub_one_mem_tateAlgebra _ (rankOneBase_norm_iota_le_one P) (β σ) r hr0 hr1
  refine (discGaussNorm_add_le_max r hr0 _ _ (Subring.mul_mem _ hb hA.1)
    (formalActionOnSeries_sub_mem_tateAlgebra P (σ : G) r hr0 hr1 f hf)).trans (max_le ?_ h2)
  refine (discGaussNorm_mul_le r hr0 _ _ hb hA.1).trans ?_
  rw [hA.2]
  calc polyradiusGaussNorm (fun _ : Fin 1 => r) (padicBinomialSeries₂ (rankOneBase P).ι (β σ) - 1) *
        polyradiusGaussNorm (fun _ : Fin 1 => r) f
        ≤ ε / (polyradiusGaussNorm (fun _ : Fin 1 => r) f + 1) * (polyradiusGaussNorm (fun _ : Fin 1 => r) f + 1) :=
          mul_le_mul h1 (by linarith) hK hd.le
    _ = ε := by field_simp

end Action

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Two
