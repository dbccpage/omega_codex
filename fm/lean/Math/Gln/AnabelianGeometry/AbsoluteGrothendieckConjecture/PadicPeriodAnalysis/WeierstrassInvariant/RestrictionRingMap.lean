import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.WeierstrassInvariant.RestrictionBounds
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.WeierstrassInvariant.RestrictionExponential
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.WeierstrassInvariant.FactorialNorm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.WeierstrassInvariant.Lemmas

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.R

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G)

theorem consIndex_add (e i j : ℕ) (J K : Fin e →₀ ℕ) :
    Finsupp.cons i J + Finsupp.cons j K = Finsupp.cons (i + j) (J + K) := by
  ext a
  refine Fin.cases ?_ (fun l => ?_) a <;> simp

theorem finsupp_tail_add (e : ℕ) (P Q : Fin (e + 1) →₀ ℕ) :
    Finsupp.tail (P + Q) = Finsupp.tail P + Finsupp.tail Q := by
  ext l; simp [Finsupp.tail_apply]

theorem prod_pow_add (u0 : Fin S.e → Cp) (J K : Fin S.e →₀ ℕ) :
    ∏ l, u0 l ^ (J + K) l = (∏ l, u0 l ^ J l) * ∏ l, u0 l ^ K l := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [Finsupp.add_apply, pow_add]

theorem specializationTerm_mul (u0 : Fin S.e → Cp) (h₁ h₂ : S.PS) (n : ℕ) (L : Fin S.e →₀ ℕ) :
    specializationTerm S u0 (h₁ * h₂) n L =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, ∑ JK ∈ Finset.HasAntidiagonal.antidiagonal L,
        specializationTerm S u0 h₁ ij.1 JK.1 * specializationTerm S u0 h₂ ij.2 JK.2 := by
  unfold specializationTerm
  simp only [consIndex_eq_finsupp_cons]
  rw [coeff_mul, Finset.sum_mul, ← Finset.sum_product']
  refine Finset.sum_nbij' (fun x => ((x.1 0, x.2 0), (Finsupp.tail x.1, Finsupp.tail x.2)))
    (fun y => (Finsupp.cons y.1.1 y.2.1, Finsupp.cons y.1.2 y.2.2)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal,
      Finset.HasAntidiagonal.mem_antidiagonal]
    refine ⟨?_, ?_⟩
    · have := congrArg (fun P : Fin (S.e + 1) →₀ ℕ => P 0) hx
      simpa using this
    · have := congrArg Finsupp.tail hx
      rwa [finsupp_tail_add, Finsupp.tail_cons] at this
  · intro y hy
    rw [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal,
      Finset.HasAntidiagonal.mem_antidiagonal] at hy
    rw [Finset.HasAntidiagonal.mem_antidiagonal, consIndex_add, hy.1, hy.2]
  · intro x _
    simp only [Finsupp.cons_tail]
  · intro y _
    simp only [Finsupp.cons_zero, Finsupp.tail_cons]
  · intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have hL : L = Finsupp.tail x.1 + Finsupp.tail x.2 := by
      have := congrArg Finsupp.tail hx
      rwa [finsupp_tail_add, Finsupp.tail_cons, eq_comm] at this
    simp only [Finsupp.cons_tail]
    rw [hL, prod_pow_add]
    ring

theorem specializationTerm_sub (u0 : Fin S.e → Cp) (h₁ h₂ : S.PS) (n : ℕ) (J : Fin S.e →₀ ℕ) :
    specializationTerm S u0 (h₁ - h₂) n J = specializationTerm S u0 h₁ n J - specializationTerm S u0 h₂ n J := by
  unfold specializationTerm; rw [map_sub, sub_mul]

theorem specializeSeries_sub {u0 : Fin S.e → Cp} (hu : ∀ l, ‖u0 l‖ ≤ ‖S.vr' l‖) {h₁ h₂ : S.PS}
    (hr₁ : IsRestricted S.rad h₁) (hr₂ : IsRestricted S.rad h₂) :
    specializeSeries S u0 (h₁ - h₂) = specializeSeries S u0 h₁ - specializeSeries S u0 h₂ := by
  refine MvPowerSeries.ext fun t => ?_
  rw [map_sub, coeff_specializeSeries, coeff_specializeSeries, coeff_specializeSeries]
  simp only [specializationTerm_sub]
  rw [(specializationTerm_summable S hu hr₁ (t 0)).tsum_sub (specializationTerm_summable S hu hr₂ (t 0)), mul_sub]

theorem specializeSeries_mul {u0 : Fin S.e → Cp} (hu : ∀ l, ‖u0 l‖ ≤ ‖S.vr' l‖) {h₁ h₂ : S.PS}
    (hr₁ : IsRestricted S.rad h₁) (hr₂ : IsRestricted S.rad h₂) :
    specializeSeries S u0 (h₁ * h₂) = specializeSeries S u0 h₁ * specializeSeries S u0 h₂ := by
  refine MvPowerSeries.ext fun t => ?_
  obtain ⟨n, rfl⟩ : ∃ n, t = Finsupp.single 0 n := ⟨t 0, finsupp_fin_one_eq_single₃ t⟩
  have hprod : ∀ i j, Summable fun x : (Fin S.e →₀ ℕ) × (Fin S.e →₀ ℕ) =>
      specializationTerm S u0 h₁ i x.1 * specializationTerm S u0 h₂ j x.2 := fun i j =>
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
      (tendsto_mul_cofinite_nhds_zero (specializationTerm_tendsto S hu hr₁ i) (specializationTerm_tendsto S hu hr₂ j))
  have hcauchy : ∀ i j, (∑' J, specializationTerm S u0 h₁ i J) * (∑' K, specializationTerm S u0 h₂ j K) =
      ∑' L, ∑ JK ∈ Finset.HasAntidiagonal.antidiagonal L,
        specializationTerm S u0 h₁ i JK.1 * specializationTerm S u0 h₂ j JK.2 := fun i j =>
    (specializationTerm_summable S hu hr₁ i).tsum_mul_tsum_eq_tsum_sum_antidiagonal
      (specializationTerm_summable S hu hr₂ j) (hprod i j)
  have hsum : ∀ ij ∈ Finset.HasAntidiagonal.antidiagonal n, Summable fun L =>
      ∑ JK ∈ Finset.HasAntidiagonal.antidiagonal L,
        specializationTerm S u0 h₁ ij.1 JK.1 * specializationTerm S u0 h₂ ij.2 JK.2 := fun ij _ =>
    summable_sum_mul_antidiagonal_of_summable_mul (hprod ij.1 ij.2)
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map, coeff_specializeSeries]
  simp only [Finsupp.single_eq_same, specializationTerm_mul]
  rw [Summable.tsum_finsetSum hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ij hij => ?_
  simp only [Function.Embedding.coe_prodMap, Prod.map_fst, Prod.map_snd,
    Function.Embedding.coeFn_mk, coeff_specializeSeries, Finsupp.single_eq_same]
  have hn : ij.1 + ij.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rw [← hcauchy, ← hn, pow_add]
  ring

theorem specializeSeries_act (σ : G) {u0 : Fin S.e → Cp} (hu : ∀ l, ‖u0 l‖ ≤ ‖S.vr' l‖)
    (huK : ∀ l, u0 l ∈ S.K') {h : S.PS} (hr : IsRestricted S.rad h) :
    specializeSeries S u0 (S.semilinearActPowerSeries σ h) =
      twistedOneVarAction (S.ι (S.chi σ : ℤ_[p])) (fun x => σ • x) (specializeSeries S u0 h) := by
  refine MvPowerSeries.ext fun t => ?_
  have hterm : ∀ J, specializationTerm S u0 (S.semilinearActPowerSeries σ h) (t 0) J =
      S.ι (S.chi σ : ℤ_[p]) ^ (t 0) * σ • specializationTerm S u0 h (t 0) J := by
    intro J
    unfold specializationTerm
    have h0 : (consIndex S.e (t 0) J) 0 = t 0 := by rw [consIndex_eq_finsupp_cons, Finsupp.cons_zero]
    have hu0 : σ • ∏ l, u0 l ^ J l = ∏ l, u0 l ^ J l := by
      rw [Finset.smul_prod']
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [smul_pow', S.K'_fix σ _ (huK l)]
    show S.ι (S.chi σ : ℤ_[p]) ^ ((consIndex S.e (t 0) J) 0) * σ • coeff (consIndex S.e (t 0) J) h *
      _ = _
    rw [h0, smul_mul', hu0, mul_assoc]
  show coeff t (specializeSeries S u0 (S.semilinearActPowerSeries σ h)) =
    S.ι (S.chi σ : ℤ_[p]) ^ (t 0) * σ • coeff t (specializeSeries S u0 h)
  rw [coeff_specializeSeries, coeff_specializeSeries]
  simp only [hterm]
  have hmap : σ • ∑' J, specializationTerm S u0 h (t 0) J = ∑' J, σ • specializationTerm S u0 h (t 0) J :=
    (specializationTerm_summable S hu hr (t 0)).map_tsum (MulSemiringAction.toRingHom G Cp σ)
      (continuous_smul_group_element S σ)
  rw [tsum_mul_left, smul_mul', smul_pow', S.K'_fix σ _ S.varrho_mem, hmap]
  ring

theorem specializationProps_thm : specializationProps S := by
  refine ⟨fun b hb n hn => norm_pow_div_factorial_lt_one S hb hn, fun t ht => expLin_lin_mem_OP S ht, ?_⟩
  intro F hF hFF u0 hadm
  have hu := hadm.2
  have huK := hadm.1
  refine ⟨fun h hh => ⟨ev_restr S hu (OP_restr S hh),
      ev_coeff_mem S hF hFF huK (OP_coeff S hh)⟩,
    fun h₁ hh₁ h₂ hh₂ => ⟨specializeSeries_mul S hu (OP_restr S hh₁) (OP_restr S hh₂),
      specializeSeries_sub S hu (OP_restr S hh₁) (OP_restr S hh₂)⟩,
    fun h hh => unitGaussNormOneVar_specializeSeries_le S hu (OP_restr S hh),
    fun σ h hh => specializeSeries_act S σ hu huK (OP_restr S hh),
    fun t ht => specializeSeries_expLin_eq_C_mul_expOneVarSeries S ht hu⟩

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.R
