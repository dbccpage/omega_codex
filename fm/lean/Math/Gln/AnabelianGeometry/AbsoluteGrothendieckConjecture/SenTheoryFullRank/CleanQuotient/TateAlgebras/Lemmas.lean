import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.CleanQuotient.TateAlgebras.Evaluation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.IdempotentImage.ConnectionSections
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.IdempotentImage.ImageIdentities
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.LeafWitness.Radii
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.Example.PadicComplexField
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.GaussNorm

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.U

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries

noncomputable section

open Classical

variable {p : ℕ} [Fact p.Prime]

theorem a4_radius_above {r : ℝ} (hr1 : r < 1) : ∃ r' ∈ admissibleNormRadii ℂ_[p] p, r ≤ r' := by
  have hev := (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness.tendsto_levelRadius_one p).eventually (lt_mem_nhds hr1)
  obtain ⟨n, hn⟩ := hev.exists
  exact ⟨_, AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness.levelRadius_mem_admissibleNormRadii p (AbsoluteGrothendieck.LeafBundles.LeafBundleExample.complexPadic_norm_prime p) n, hn.le⟩

theorem convergesOnOpenPolydisc_of_radii {h : ℕ} (g : padicComplexPowerSeries p h) (hg : ∀ r ∈ admissibleNormRadii ℂ_[p] p, g ∈ tateAlgebraEqualRadius ℂ_[p] h r) :
    convergesOnOpenPolydisc g := by
  intro r hr0 hr1
  obtain ⟨r', hr', hle⟩ := a4_radius_above (p := p) hr1
  exact (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.tateRestrictionBound_thm (C' := ℂ_[p]) (g := h) (fun _ => r') (fun _ => r)
    (fun _ => hr0) (fun _ => hle)).1 (hg r' hr')

theorem eta_exists (η0 B μ cA : ℝ) (h0 : 0 < η0) (hB : 0 ≤ B) (hμ : 0 < μ) (hcA : 0 ≤ cA) :
    ∃ η : ℝ, 0 < η ∧ η ≤ η0 ∧ η / η0 * B < 1 ∧ η / η0 * B * B ≤ μ ∧ cA * η ≤ μ := by
  have hB1 : 0 < B + 1 := by linarith
  have hBB : 0 < B * B + 1 := by nlinarith
  have hc1 : 0 < cA * η0 + 1 := by nlinarith
  set t : ℝ := min (min 1 (1 / (B + 1))) (min (μ / (B * B + 1)) (μ / (cA * η0 + 1))) with ht
  have htpos : 0 < t := lt_min (lt_min one_pos (by positivity))
    (lt_min (div_pos hμ hBB) (div_pos hμ hc1))
  have ht1 : t ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have ht2 : t * (B + 1) ≤ 1 :=
    (le_div_iff₀ hB1).1 ((min_le_left _ _).trans (min_le_right _ _))
  have ht3 : t * (B * B + 1) ≤ μ :=
    (le_div_iff₀ hBB).1 ((min_le_right _ _).trans (min_le_left _ _))
  have ht4 : t * (cA * η0 + 1) ≤ μ :=
    (le_div_iff₀ hc1).1 ((min_le_right _ _).trans (min_le_right _ _))
  have hq : η0 * t / η0 = t := by field_simp
  refine ⟨η0 * t, mul_pos h0 htpos, ?_, ?_, ?_, ?_⟩
  · nlinarith
  · rw [hq]; nlinarith
  · rw [hq]; nlinarith
  · nlinarith

theorem N0_exists (η μ cA : ℝ) (hη : 0 < η) (hμ : 0 < μ) (hcA : 0 ≤ cA) :
    ∃ N0 : ℕ, ∀ N, N0 ≤ N → (p : ℝ) ^ (-(N : ℤ)) ≤ η ∧ cA * (p : ℝ) ^ (-(N : ℤ)) ≤ μ := by
  have hp : p.Prime := Fact.out
  have hP : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hP0 : (0 : ℝ) < p := by linarith
  have hc1 : 0 < cA + 1 := by linarith
  have hε : 0 < min η (μ / (cA + 1)) := lt_min hη (div_pos hμ hc1)
  have hi0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.2 hP0.le
  have hi1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hP
  obtain ⟨N0, hN0⟩ := exists_pow_lt_of_lt_one hε hi1
  refine ⟨N0, fun N hN => ?_⟩
  have he : (p : ℝ) ^ (-(N : ℤ)) = ((p : ℝ)⁻¹) ^ N := by
    rw [zpow_neg, zpow_natCast, inv_pow]
  have hle : ((p : ℝ)⁻¹) ^ N ≤ ((p : ℝ)⁻¹) ^ N0 := pow_le_pow_of_le_one hi0 hi1.le hN
  have hlt : (p : ℝ) ^ (-(N : ℤ)) < min η (μ / (cA + 1)) := by rw [he]; exact hle.trans_lt hN0
  have hpos : 0 < (p : ℝ) ^ (-(N : ℤ)) := zpow_pos hP0 _
  refine ⟨(hlt.trans_le (min_le_left _ _)).le, ?_⟩
  have h2 : (p : ℝ) ^ (-(N : ℤ)) * (cA + 1) ≤ μ :=
    (le_div_iff₀ hc1).1 (hlt.trans_le (min_le_right _ _)).le
  nlinarith

theorem a4_map_smul {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') {R : ℕ} (s : A)
    (C : Matrix (Fin R) (Fin R) A) : (s • C).map φ = φ s • C.map φ := by
  ext i j
  simp [Matrix.smul_apply]

theorem a4_map_one_sub {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') {R : ℕ}
    (T : Matrix (Fin R) (Fin R) A) : (1 - T).map φ = 1 - T.map φ := by
  have := map_sub φ.mapMatrix 1 T
  rw [map_one] at this
  exact this

theorem hypI_map {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') {R : ℕ} (s : A)
    (T C : Matrix (Fin R) (Fin R) A) (h : senQuadraticRelation s T C) : senQuadraticRelation (φ s) (T.map φ) (C.map φ) := by
  unfold senQuadraticRelation at *
  rw [← a4_map_smul, ← h, Matrix.map_mul, a4_map_one_sub]

theorem hypII_map {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') {R : ℕ} (s : A)
    (d : A → A) (d' : A' → A') (hd : ∀ x, φ (d x) = d' (φ x)) (T C C' : Matrix (Fin R) (Fin R) A)
    (h : senDerivativeRelation s d T C C') : senDerivativeRelation (φ s) d' (T.map φ) (C.map φ) (C'.map φ) := by
  unfold senDerivativeRelation at *
  have hTd : (T.map d).map φ = (T.map φ).map d' := by
    ext i j
    simp [hd]
  have hs : (T.map d - C).map φ = (T.map φ).map d' - C.map φ := by
    rw [← hTd]
    exact map_sub φ.mapMatrix _ _
  rw [← a4_map_smul, ← h, Matrix.map_mul, a4_map_one_sub, hs]

theorem hypI_uniq {Cp : Type} [NontriviallyNormedField Cp] [IsUltrametricDist Cp] [CompleteSpace Cp]
    [IsAlgClosed Cp] [CharZero Cp] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] {S : W4Base p Cp G} {L : LeafData S} (Y : leafFunctionData S L) {R : ℕ}
    (T C1 C2 : Matrix (Fin R) (Fin R) S.PS) (h1 : senQuadraticRelation Y.sF T C1) (h2 : senQuadraticRelation Y.sF T C2) :
    C1 = C2 := by
  have := AbsoluteGrothendieck.SenModuleBundle.IdempotentImage.isDomain_mvPowerSeries_fin (Cp := Cp) S.g
  exact AbsoluteGrothendieck.SenModuleBundle.IdempotentImage.matrix_smul_left_cancel₂ (AbsoluteGrothendieck.SenModuleBundle.IdempotentImage.leafFunctionData_sF_ne_zero Y) (h1.symm.trans h2)

theorem hypII_uniq {Cp : Type} [NontriviallyNormedField Cp] [IsUltrametricDist Cp] [CompleteSpace Cp]
    [IsAlgClosed Cp] [CharZero Cp] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] {S : W4Base p Cp G} {L : LeafData S} (Y : leafFunctionData S L) {R : ℕ}
    (T C C1 C2 : Matrix (Fin R) (Fin R) S.PS) (h1 : senDerivativeRelation Y.sF (⇑Y.ds) T C C1)
    (h2 : senDerivativeRelation Y.sF (⇑Y.ds) T C C2) : C1 = C2 := by
  have := AbsoluteGrothendieck.SenModuleBundle.IdempotentImage.isDomain_mvPowerSeries_fin (Cp := Cp) S.g
  exact AbsoluteGrothendieck.SenModuleBundle.IdempotentImage.matrix_smul_left_cancel₂ (AbsoluteGrothendieck.SenModuleBundle.IdempotentImage.leafFunctionData_sF_ne_zero Y) (h1.symm.trans h2)

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.U
