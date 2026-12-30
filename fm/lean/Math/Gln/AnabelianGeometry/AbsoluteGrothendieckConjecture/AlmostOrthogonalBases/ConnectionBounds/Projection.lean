import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.ConnectionBounds.AlmostOrthogonal
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.ConnectionBound.RestrictedConnection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.KummerSpectralNormMultiplicative

namespace AbsoluteGrothendieck.UniformSenBounds.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel MvPowerSeries

section Help

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem vectorSpectralNorm_smul_of_mem_top (S : W4Base p Cp G) (hW : W4Norm S) {n : ℕ}
    (hTn : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h))) {q : ℕ} {d : S.Ainf} (hd : d ∈ S.A n ⊤)
    {u : Fin q → S.Ainf} (hu : ∀ i, u i ∈ S.A n ⊤) :
    vectorSpectralNorm S (d • u) = S.snorm d * vectorSpectralNorm S u := by
  have hK := (AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm.supNormMultiplicative_holds S hW ⊤ isClosed_univ le_top n hTn).1
  unfold vectorSpectralNorm
  rw [Real.mul_iSup_of_nonneg (snorm_nonneg S d)]
  congr 1; funext i
  rw [Pi.smul_apply, smul_eq_mul, hK d hd (u i) (hu i)]

theorem vectorSpectralNorm_sum_le_of_mem_top (S : W4Base p Cp G) {n : ℕ} {ι : Type*} (s : Finset ι) {q : ℕ}
    (w : ι → Fin q → S.Ainf) (hw : ∀ j ∈ s, ∀ i, w j i ∈ S.A n ⊤) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ j ∈ s, vectorSpectralNorm S (w j) ≤ B) : vectorSpectralNorm S (∑ j ∈ s, w j) ≤ B := by
  refine Real.iSup_le (fun i => ?_) hB
  rw [Finset.sum_apply]
  refine (hasRestrictedRepresentative_sum_and_snorm_le S _ _ (fun j hj => hasRep_of_mem S (hw j hj i)) hB
    fun j hj => ?_).2
  exact (le_ciSup (f := fun i => S.snorm (w j i)) (Finite.bddAbove_range _) i).trans (h j hj)

end Help

theorem projectors_uniformly_bounded : projectorsUniformlyBounded := by
  intro p _ Cp _ _ _ _ _ G _ _ _ _ S hW L Y D Cm Cm' N eqv hRe XX E mx hLC C0 hC0
  classical
  obtain ⟨K, n1, hK⟩ := exists_almost_orthogonal_eigenfamily p Cp G S hW L Y D Cm Cm' N eqv hRe XX E mx hLC C0 hC0
  have hLC' := hLC
  obtain ⟨-, -, -, hE, -, -, -, -, hL26⟩ := hLC'
  obtain ⟨n2, hn2, hL⟩ := hL26
  obtain ⟨n0, hn0⟩ := hW.T_sub
  refine ⟨max K 0, max (max n1 n2) (max n0 L.n0), ?_⟩
  intro n hn x hx v hv
  have hn1 : n1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2' : n2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn0' : n0 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnL : L.n0 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hTn : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)) := fun a ha => S.lat_mono hn0' (hn0 ha)
  obtain ⟨naA, hc1, hc2, hc3, -, -⟩ := hL n hn2'
  obtain ⟨k, b, cls, hb, hgen, hao⟩ := hK n hn1 naA ⟨hc1, hc2, hc3⟩
  obtain ⟨d, hdA, hd0, g, hg, hdv⟩ := hgen v hv
  have hr := Y.rho_mem n
  have hmat : ∀ M M' : Matrix (Fin N.B.n) (Fin N.B.n) (MvPowerSeries (Fin S.g) Cp),
      (∀ i j, M i j ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n)) → (∀ i j, M' i j ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n)) →
      M.map (Y.jt n) * M'.map (Y.jt n) = (M * M').map (Y.jt n) := by
    intro M M' hM hM'
    ext i j
    simp only [Matrix.mul_apply, Matrix.map_apply]
    rw [AbsoluteGrothendieck.SenModuleBundle.Bd.jt_map_sum₂ Y hnL _ _ (fun l _ => mul_mem (hM i l) (hM' l j))]
    exact Finset.sum_congr rfl fun l _ => (Y.jt_mul n hnL _ (hM i l) _ (hM' l j)).symm
  have hjt0 : Y.jt n 0 = 0 := AbsoluteGrothendieck.SenModuleBundle.Bd.jt_map_zero₂ Y hnL
  have hEx := hE (Y.rho n) hr x hx
  have hEb : ∀ j, ((E x (Y.rho n)).map (Y.jt n)).mulVec (b j) =
      if cls j = x then b j else 0 := by
    intro j
    obtain ⟨hcj, hbj⟩ := hb j
    have hfix : ((E (cls j) (Y.rho n)).map (Y.jt n)).mulVec (b j) = b j := hbj.2
    have hEc := hE (Y.rho n) hr (cls j) hcj
    conv_lhs => rw [← hfix]
    rw [Matrix.mulVec_mulVec, hmat _ _ hEx.1 hEc.1]
    split_ifs with hc
    · rw [hc, hEx.2.1]; rw [← hc]; exact hfix
    · rw [hEx.2.2.2.2.1 (cls j) hcj hc, Matrix.map_zero _ hjt0, Matrix.zero_mulVec]
  have hEv : d • ((E x (Y.rho n)).map (Y.jt n)).mulVec v =
      ∑ j ∈ Finset.univ.filter (fun j => cls j = x), g j • b j := by
    rw [← Matrix.mulVec_smul, hdv, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul, hEb]
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  have hvA : ∀ i, v i ∈ S.A n ⊤ := hv.1
  have hbA : ∀ j i, b j i ∈ S.A n ⊤ := fun j i => (hb j).2.1 i
  have hEvA : ∀ i, (((E x (Y.rho n)).map (Y.jt n)).mulVec v) i ∈ S.A n ⊤ := by
    intro i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    exact sum_mem fun l _ => mul_mem (Y.levelRestriction_mem₂ n hnL _ (hEx.1 i l)) (hvA l)
  have hgbA : ∀ j ∈ (Finset.univ.filter (fun j => cls j = x)), ∀ i, (g j • b j) i ∈ S.A n ⊤ :=
    fun j _ i => mul_mem (hg j) (hbA j i)
  have hv0 := vectorSpectralNorm_smul_of_mem_top S hW hTn hdA hvA
  have hB0 : 0 ≤ K * vectorSpectralNorm S (∑ i, g i • b i) := by
    have := hao g hg
    by_cases hk : k = 0
    · subst hk
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      have : vectorSpectralNorm S (0 : Fin N.B.n → S.Ainf) = 0 := by
        unfold vectorSpectralNorm; simp [snorm_zero S]
      rw [this, mul_zero]
    · have j0 : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
      exact le_trans (mul_nonneg (snorm_nonneg S _)
        (Real.iSup_nonneg fun _ => snorm_nonneg S _)) (this j0)
  have hsumle := vectorSpectralNorm_sum_le_of_mem_top S (n := n) _ (fun j => g j • b j) hgbA _ hB0 (fun j _ => by
    refine le_trans ?_ (hao g hg j)
    rw [vectorSpectralNorm_smul_of_mem_top S hW hTn (hg j) (hbA j)])
  rw [← hEv, vectorSpectralNorm_smul_of_mem_top S hW hTn hdA hEvA, ← hdv, hv0] at hsumle
  have hdpos : 0 < S.snorm d := by
    rcases lt_or_eq_of_le (snorm_nonneg S d) with h | h
    · exact h
    · exact absurd ((AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm.supNormMultiplicative_holds S hW ⊤ isClosed_univ le_top n hTn).2.2 d
        hdA h.symm) hd0
  have hvn := Real.iSup_nonneg fun i => snorm_nonneg S (v i)
  have h5 : S.snorm d * vectorSpectralNorm S (((E x (Y.rho n)).map (Y.jt n)).mulVec v) ≤
      S.snorm d * (max K 0 * vectorSpectralNorm S v) := by
    refine hsumle.trans ?_
    calc K * (S.snorm d * vectorSpectralNorm S v) ≤ max K 0 * (S.snorm d * vectorSpectralNorm S v) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hdpos.le hvn)
      _ = S.snorm d * (max K 0 * vectorSpectralNorm S v) := by ring
  exact le_of_mul_le_mul_left h5 hdpos

end AbsoluteGrothendieck.UniformSenBounds.Core
