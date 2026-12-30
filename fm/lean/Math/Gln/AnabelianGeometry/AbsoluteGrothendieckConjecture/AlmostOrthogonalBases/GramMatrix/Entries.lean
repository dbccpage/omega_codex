import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlmostOrthogonalBases.GramMatrix.Bound

namespace AbsoluteGrothendieck.UniformSenBounds.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base MvPowerSeries Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G)

def unitVector {m : ℕ} (i : Fin m) : Fin m → S.Ainf := fun i' => if i' = i then 1 else 0

theorem unitVector_mem (n : ℕ) {m : ℕ} (i i' : Fin m) : unitVector S i i' ∈ S.A n S.F' := by
  unfold unitVector
  split_ifs
  · exact one_mem _
  · exact zero_mem _

theorem unitVector_sum {m Q : ℕ} (w : Fin m → Fin Q → S.Ainf) (i : Fin m) :
    ∑ i', unitVector S i i' • w i' = w i := by
  unfold unitVector
  simp [ite_smul]

theorem unitVector_sup_le {m : ℕ} (i : Fin m) : (⨆ i', S.snorm (unitVector S i i')) ≤ 1 := by
  refine Real.iSup_le (fun i' => ?_) zero_le_one
  unfold unitVector
  split_ifs
  · exact snorm_one_le_one S
  · rw [AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.snorm_zero]
    exact zero_le_one

theorem snorm_entry_le_one_of_almostOrthonormal (n : ℕ) {m Q : ℕ} {C : ℝ} (w : Fin m → Fin Q → S.Ainf)
    (hwo : ∀ la : Fin m → S.Ainf, (∀ i, la i ∈ S.A n S.F') →
      (⨆ i, S.snorm (la i)) ≤ C * vectorSpectralNorm S (∑ i, la i • w i) ∧
      vectorSpectralNorm S (∑ i, la i • w i) ≤ ⨆ i, S.snorm (la i)) (i : Fin m) (j : Fin Q) :
    S.snorm (w i j) ≤ 1 := by
  have h1 := (hwo (unitVector S i) (unitVector_mem S n i)).2
  rw [unitVector_sum] at h1
  exact (snorm_apply_le_vectorSpectralNorm S (w i) j).trans (h1.trans (unitVector_sup_le S i))

theorem almostOrthonormal_const_pos (hW : W4Norm S) (n : ℕ) {m Q : ℕ} {C : ℝ} (w : Fin m → Fin Q → S.Ainf)
    (hwo : ∀ la : Fin m → S.Ainf, (∀ i, la i ∈ S.A n S.F') →
      (⨆ i, S.snorm (la i)) ≤ C * vectorSpectralNorm S (∑ i, la i • w i) ∧
      vectorSpectralNorm S (∑ i, la i • w i) ≤ ⨆ i, S.snorm (la i)) (i : Fin m) : 0 < C := by
  have h1 := (hwo (unitVector S i) (unitVector_mem S n i)).1
  have hg : 0 < S.snorm (unitVector S i i) := by
    unfold unitVector
    rw [if_pos rfl, ← AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm.mono_zero_one S,
      AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.snorm_mono S hW 0 (one_mem _)]
    exact AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.gauss_pos_of_ne_zero (one_mem _) one_ne_zero
  have h2 : S.snorm (unitVector S i i) ≤ ⨆ i', S.snorm (unitVector S i i') :=
    le_ciSup (Set.finite_range fun j => S.snorm (unitVector S i j)).bddAbove i
  have h3 := zero_le_vectorSpectralNorm S (∑ i', unitVector S i i' • w i')
  by_contra hC
  push Not at hC
  have : C * vectorSpectralNorm S (∑ i', unitVector S i i' • w i') ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hC h3
  linarith

theorem gram_entry_norm_le (hW : W4Norm S) (n : ℕ) {m Q Q' : ℕ} {C R : ℝ}
    (w : Fin m → Fin Q → S.Ainf) (w' : Fin m → Fin Q' → S.Ainf)
    (Bn : Matrix (Fin Q) (Fin Q') S.Ainf) (Gr : Matrix (Fin m) (Fin m) S.PS)
    (hw : ∀ i j, w i j ∈ S.A n S.F') (hw' : ∀ i j, w' i j ∈ S.A n S.F')
    (hwo : ∀ la : Fin m → S.Ainf, (∀ i, la i ∈ S.A n S.F') →
      (⨆ i, S.snorm (la i)) ≤ C * vectorSpectralNorm S (∑ i, la i • w i) ∧
      vectorSpectralNorm S (∑ i, la i • w i) ≤ ⨆ i, S.snorm (la i))
    (hwo' : ∀ la : Fin m → S.Ainf, (∀ i, la i ∈ S.A n S.F') →
      (⨆ i, S.snorm (la i)) ≤ C * vectorSpectralNorm S (∑ i, la i • w' i) ∧
      vectorSpectralNorm S (∑ i, la i • w' i) ≤ ⨆ i, S.snorm (la i))
    (hBn : ∀ j l, Bn j l ∈ S.A n ⊤ ∧ S.snorm (Bn j l) ≤ (p : ℝ) ^ n * R)
    (hGr : ∀ i k, Gr i k ∈ S.PolydiscTateAlgebra S.F')
    (hGrw : ∀ i k, S.mono 0 (Gr i k) = ∑ j, ∑ l, w i j * Bn j l * w' k l) (i k : Fin m) :
    S.gauss (Gr i k) ≤ (p : ℝ) ^ n * max R 0 := by
  have hpn : (0 : ℝ) ≤ (p : ℝ) ^ n := pow_nonneg (Nat.cast_nonneg p) n
  have hB0 : 0 ≤ (p : ℝ) ^ n * max R 0 := mul_nonneg hpn (le_max_right _ _)
  rw [← AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.snorm_mono S hW 0 (OP_top S (hGr i k)), hGrw]
  have hmem : ∀ j l, w i j * Bn j l * w' k l ∈ S.A n ⊤ := fun j l =>
    mul_mem (mul_mem (mem_A_top_of_mem_A S n (hw i j)) (hBn j l).1) (mem_A_top_of_mem_A S n (hw' k l))
  refine snorm_finset_sum_le_of_mem_level S (n := n) _ _ (fun j _ => sum_mem fun l _ => hmem j l) hB0
    (fun j _ => snorm_finset_sum_le_of_mem_level S (n := n) _ _ (fun l _ => hmem j l) hB0 (fun l _ => ?_))
  have hx := mem_A_top_of_mem_A S n (hw i j)
  have hy := (hBn j l).1
  have hz := mem_A_top_of_mem_A S n (hw' k l)
  have h1 := snorm_mul_le_of_mem_level S (mul_mem hx hy) hz
  have h2 := snorm_mul_le_of_mem_level S hx hy
  have e1 := snorm_entry_le_one_of_almostOrthonormal S n w hwo i j
  have e2 := snorm_entry_le_one_of_almostOrthonormal S n w' hwo' k l
  have n2 := AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.snorm_nonneg₂ S (Bn j l)
  have n3 := AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.snorm_nonneg₂ S (w' k l)
  have n12 := AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.snorm_nonneg₂ S (w i j * Bn j l)
  have hb : S.snorm (Bn j l) ≤ (p : ℝ) ^ n * max R 0 :=
    (hBn j l).2.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hpn)
  have h3 : S.snorm (w i j * Bn j l) ≤ (p : ℝ) ^ n * max R 0 :=
    h2.trans ((mul_le_mul e1 hb n2 zero_le_one).trans (le_of_eq (one_mul _)))
  calc S.snorm (w i j * Bn j l * w' k l) ≤ S.snorm (w i j * Bn j l) * S.snorm (w' k l) := h1
    _ ≤ ((p : ℝ) ^ n * max R 0) * 1 := mul_le_mul h3 e2 n3 hB0
    _ = (p : ℝ) ^ n * max R 0 := mul_one _

theorem norm_coeff_le_gram_row_norm (hW : W4Norm S) (n : ℕ) {m Q Q' : ℕ} {C c : ℝ} (hc : 0 < c)
    (w : Fin m → Fin Q → S.Ainf) (w' : Fin m → Fin Q' → S.Ainf)
    (Bn : Matrix (Fin Q) (Fin Q') S.Ainf) (Gr : Matrix (Fin m) (Fin m) S.PS)
    (hwo : ∀ la : Fin m → S.Ainf, (∀ i, la i ∈ S.A n S.F') →
      (⨆ i, S.snorm (la i)) ≤ C * vectorSpectralNorm S (∑ i, la i • w i) ∧
      vectorSpectralNorm S (∑ i, la i • w i) ≤ ⨆ i, S.snorm (la i))
    (hwo' : ∀ la : Fin m → S.Ainf, (∀ i, la i ∈ S.A n S.F') →
      (⨆ i, S.snorm (la i)) ≤ C * vectorSpectralNorm S (∑ i, la i • w' i) ∧
      vectorSpectralNorm S (∑ i, la i • w' i) ≤ ⨆ i, S.snorm (la i))
    (hGr : ∀ i k, Gr i k ∈ S.PolydiscTateAlgebra S.F')
    (hGrw : ∀ i k, S.mono 0 (Gr i k) = ∑ j, ∑ l, w i j * Bn j l * w' k l)
    (hlow : ∀ la : Fin m → S.Ainf, (∀ i, la i ∈ S.A n S.F') →
        ∃ mu : Fin m → S.Ainf, (∀ k, mu k ∈ S.A n S.F') ∧ ∃ de ∈ S.PolydiscTateAlgebra S.F', de ≠ 0 ∧
          vectorSpectralNorm S (∑ k, mu k • w' k) ≤ C * S.gauss de ∧
          c * (p : ℝ) ^ n * vectorSpectralNorm S (∑ i, la i • w i) * S.gauss de ≤
            S.snorm (∑ j, ∑ l, (∑ i, la i • w i) j * Bn j l * (∑ k, mu k • w' k) l))
    (lam : Fin m → S.PS) (hlam : ∀ i, lam i ∈ S.PolydiscTateAlgebra S.F') (i : Fin m) :
    S.gauss (lam i) ≤ C ^ 3 / c * ((p : ℝ) ^ n)⁻¹ * ⨆ k, S.gauss (∑ j, lam j * Gr j k) := by
  have hC := almostOrthonormal_const_pos S hW n w hwo i
  have hL : ∀ i, (fun i => S.mono 0 (lam i)) i ∈ S.A n S.F' :=
    fun i => mono_zero_mem_level_of_mem S n (hlam i)
  obtain ⟨mu, hmu, de, hde, hde0, hh, hv⟩ := hlow (fun i => S.mono 0 (lam i)) hL
  have hg : ∀ k, (∑ j, lam j * Gr j k) ∈ S.PolydiscTateAlgebra S.F' := fun k =>
    sum_mem fun j _ => mul_mem (hlam j) (hGr j k)
  have hGm0 : 0 ≤ ⨆ k, S.gauss (∑ j, lam j * Gr j k) :=
    Real.iSup_nonneg fun k => AbsoluteGrothendieck.LeafBundles.LeafBundleExample.gauss_nn' S _
  have hgk : ∀ k, S.gauss (∑ j, lam j * Gr j k) ≤ ⨆ k, S.gauss (∑ j, lam j * Gr j k) :=
    fun k => le_ciSup (Set.finite_range fun k => S.gauss (∑ j, lam j * Gr j k)).bddAbove k
  have hdg := AbsoluteGrothendieck.LeafBundles.LeafBundleExample.gauss_nn' S de
  have hv' : c * (p : ℝ) ^ n * vectorSpectralNorm S (∑ i, S.mono 0 (lam i) • w i) * S.gauss de ≤
      S.snorm (∑ k, mu k * S.mono 0 (∑ i, lam i * Gr i k)) := by
    rw [← bilinear_expansion_eq_sum_gram S w w' Bn Gr hGrw lam mu]
    exact hv
  have hup : S.snorm (∑ k, mu k * S.mono 0 (∑ i, lam i * Gr i k)) ≤
      C * (C * S.gauss de) * ⨆ k, S.gauss (∑ j, lam j * Gr j k) := by
    have hA := (hwo' mu hmu).1
    have hB0 : 0 ≤ C * (C * S.gauss de) * ⨆ k, S.gauss (∑ j, lam j * Gr j k) :=
      mul_nonneg (mul_nonneg hC.le (mul_nonneg hC.le hdg)) hGm0
    refine snorm_finset_sum_le_of_mem_level S (n := n) _ _ (fun k _ => mul_mem (mem_A_top_of_mem_A S n (hmu k))
      (mem_A_top_of_mem_A S n (mono_zero_mem_level_of_mem S n (hg k)))) hB0 (fun k _ => ?_)
    have e1 := snorm_mul_le_of_mem_level S (mem_A_top_of_mem_A S n (hmu k))
      (mem_A_top_of_mem_A S n (mono_zero_mem_level_of_mem S n (hg k)))
    rw [AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.snorm_mono S hW 0 (OP_top S (hg k))] at e1
    have e2 : S.snorm (mu k) ≤ C * (C * S.gauss de) :=
      (le_ciSup (Set.finite_range fun j => S.snorm (mu j)).bddAbove k).trans
        (hA.trans (mul_le_mul_of_nonneg_left hh hC.le))
    exact e1.trans (mul_le_mul e2 (hgk k) (AbsoluteGrothendieck.LeafBundles.LeafBundleExample.gauss_nn' S _)
      (mul_nonneg hC.le (mul_nonneg hC.le hdg)))
  have hde_pos : 0 < S.gauss de := AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.gauss_pos_of_ne_zero (OP_top S hde) hde0
  have hvb : c * (p : ℝ) ^ n * vectorSpectralNorm S (∑ i, S.mono 0 (lam i) • w i) ≤
      C ^ 2 * ⨆ k, S.gauss (∑ j, lam j * Gr j k) := by
    have h' : (c * (p : ℝ) ^ n * vectorSpectralNorm S (∑ i, S.mono 0 (lam i) • w i)) * S.gauss de ≤
        (C ^ 2 * ⨆ k, S.gauss (∑ j, lam j * Gr j k)) * S.gauss de :=
      calc _ ≤ _ := hv'.trans hup
        _ = _ := by ring
    exact le_of_mul_le_mul_right h' hde_pos
  have hli : S.gauss (lam i) ≤ C * vectorSpectralNorm S (∑ i, S.mono 0 (lam i) • w i) := by
    rw [← AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.FixedLevel.snorm_mono S hW 0 (OP_top S (hlam i))]
    exact (le_ciSup (Set.finite_range fun j => S.snorm (S.mono 0 (lam j))).bddAbove i).trans
      (hwo _ hL).1
  have hpn : 0 < (p : ℝ) ^ n := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) n
  have hcp := mul_pos hc hpn
  have heq : C ^ 3 / c * ((p : ℝ) ^ n)⁻¹ * ⨆ k, S.gauss (∑ j, lam j * Gr j k) =
      C * ((C ^ 2 * ⨆ k, S.gauss (∑ j, lam j * Gr j k)) / (c * (p : ℝ) ^ n)) := by
    field_simp
  rw [heq]
  refine hli.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  rw [le_div_iff₀ hcp]
  calc vectorSpectralNorm S (∑ i, S.mono 0 (lam i) • w i) * (c * (p : ℝ) ^ n) =
      c * (p : ℝ) ^ n * vectorSpectralNorm S (∑ i, S.mono 0 (lam i) • w i) := by ring
    _ ≤ _ := hvb

end

end AbsoluteGrothendieck.UniformSenBounds.Core
