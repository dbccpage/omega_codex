import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.Statement
open NumberField IsDedekindDomain Matrix
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open RamanujanSelberg (Pl)
open RankinSelbergTheory (G)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct jG tG aT LogIdeleNorm ideleToAdele φK eA)
namespace SplitTorusIdeleDecomposition
section mat
variable {A : Type} [CommRing A] {n : ℕ}
def diagOnesScalarEntry (j : ℕ) (t : Aˣ) (a : Fin n) : Aˣ := if a.val < j then 1 else t
theorem twoBlockDiagonal_eq (j : ℕ) (t : Aˣ) : (diagOnesScalar j t : GL (Fin n) A) = LocalHarmonicAnalysis.Red.dU (diagOnesScalarEntry j t) := by
  refine Units.ext ?_
  show (diagonal fun a : Fin n => if a.val < n then (t : A) else 1) *
    (diagonal fun a : Fin n => if a.val < j then ((t⁻¹ : Aˣ) : A) else 1) = diagonal fun a => (diagOnesScalarEntry j t a).val
  rw [diagonal_mul_diagonal]
  congr 1; funext a
  have := a.isLt
  by_cases h : a.val < j <;> simp [diagOnesScalarEntry, h, this]
theorem twoBlockDiagonal_mul (j : ℕ) (s t : Aˣ) : (diagOnesScalar j (s * t) : GL (Fin n) A) = diagOnesScalar j s * diagOnesScalar j t := by
  rw [twoBlockDiagonal_eq, twoBlockDiagonal_eq, twoBlockDiagonal_eq, ← LocalHarmonicAnalysis.Red.dU_map_mul]
  congr 1; funext a
  by_cases h : a.val < j <;> simp [diagOnesScalarEntry, h]
variable (A n) in
def diagOnesScalarHom (j : ℕ) : Aˣ →* GL (Fin n) A := MonoidHom.mk' (diagOnesScalar j) (twoBlockDiagonal_mul j)
theorem map_twoBlockDiagonal {B : Type} [CommRing B] (f : A →+* B) (j : ℕ) (t : Aˣ) :
    GeneralLinearGroup.map f (diagOnesScalar j t : GL (Fin n) A) = diagOnesScalar j (Units.map f.toMonoidHom t) := by
  rw [twoBlockDiagonal_eq, twoBlockDiagonal_eq]
  refine Units.ext ?_
  show (diagonal fun a => (diagOnesScalarEntry j t a).val).map f = diagonal fun a => (diagOnesScalarEntry j (Units.map f.toMonoidHom t) a).val
  rw [diagonal_map (map_zero f)]
  congr 1; funext a
  by_cases h : a.val < j <;> simp [diagOnesScalarEntry, h]
theorem continuous_twoBlockDiagonal [TopologicalSpace A] [IsTopologicalRing A] (j : ℕ) :
    Continuous fun t : Aˣ => (diagOnesScalar j t : GL (Fin n) A) := by
  simp only [twoBlockDiagonal_eq]
  refine LocalHarmonicAnalysis.Red.continuous_dU.comp (continuous_pi fun a => ?_)
  by_cases h : a.val < j
  · simpa [diagOnesScalarEntry, h] using continuous_const
  · simp only [diagOnesScalarEntry, h, if_false]
    exact continuous_id
end mat
section adelic
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def ideleAt (v : Pl K) (w : (Fv K v)ˣ) : (AdeleRingProduct K)ˣ := ideleToAdele.toHomUnits (localIdeleEmbedding₂ v w)
theorem update_place_one_one (v : Pl K) : upd v (1 : FiniteAdeles₄ K) (1 : Fv K v) = 1 := ext_ev fun u => by
  by_cases h : u = v
  · subst h; simp [ev_update_self]
  · simp [ev_update_ne h]
theorem update_place_zero_eq_zero (v : Pl K) : upd v (0 : FiniteAdeles₄ K) (0 : Fv K v) = 0 := ext_ev fun u => by
  by_cases h : u = v
  · subst h; simp [ev_update_self]
  · simp [ev_update_ne h]
theorem jG_localInclusion_diagOnesScalar (v : Pl K) (j : ℕ) (w : (Fv K v)ˣ) :
    jG (finitePlaceEmbeddingGL v (diagOnesScalar j w) : G K n) = diagOnesScalar j (ideleAt v w) := by
  rw [twoBlockDiagonal_eq, twoBlockDiagonal_eq]
  refine Units.ext (Matrix.ext fun a b => ?_)
  show (((fun _ => ((1 : GL (Fin n) ℝ)).val a b, fun _ => ((1 : GL (Fin n) ℂ)).val a b),
    jM v (diagonal fun a => (diagOnesScalarEntry j w a).val) a b) : AdeleRingProduct K) = diagonal (fun a => (diagOnesScalarEntry j (ideleAt v w) a).val) a b
  by_cases hab : a = b
  · subst hab
    by_cases h : a.val < j
    · have e : (diagOnesScalarEntry j (ideleAt v w) a).val = 1 := by simp [diagOnesScalarEntry, h]
      rw [diagonal_apply_eq, e]
      refine Prod.ext (Prod.ext (funext fun _ => by simp) (funext fun _ => by simp)) ?_
      show upd v ((1 : Matrix (Fin n) (Fin n) (FiniteAdeles₄ K)) a a) ((diagonal fun a => (diagOnesScalarEntry j w a).val) a a) = 1
      rw [one_apply_eq, diagonal_apply_eq]
      simp only [diagOnesScalarEntry, h, if_true, Units.val_one]
      exact update_place_one_one v
    · have e : (diagOnesScalarEntry j (ideleAt v w) a).val = ideleToAdele (localIdeleEmbedding₂ v w) := by simp [diagOnesScalarEntry, h, ideleAt]
      rw [diagonal_apply_eq, e]
      refine Prod.ext (Prod.ext (funext fun _ => by simp [localIdeleEmbedding₂, ideleToAdele]) (funext fun _ => by simp [localIdeleEmbedding₂, ideleToAdele])) ?_
      show upd v ((1 : Matrix (Fin n) (Fin n) (FiniteAdeles₄ K)) a a) ((diagonal fun a => (diagOnesScalarEntry j w a).val) a a) = upd v 1 w.val
      rw [one_apply_eq, diagonal_apply_eq]
      simp only [diagOnesScalarEntry, h, if_false]
  · rw [diagonal_apply_ne _ hab]
    refine Prod.ext (Prod.ext (funext fun _ => by simp [one_apply_ne hab]) (funext fun _ => by simp [one_apply_ne hab])) ?_
    show upd v ((1 : Matrix (Fin n) (Fin n) (FiniteAdeles₄ K)) a b) ((diagonal fun a => (diagOnesScalarEntry j w a).val) a b) = 0
    rw [one_apply_ne hab, diagonal_apply_ne _ hab]
    exact update_place_zero_eq_zero v
theorem log_ideleAt (v : Pl K) (l : ℕ) : LogIdeleNorm (ideleAt v (SymplecticTransfer.unif v ^ l)⁻¹).val = l * Real.log (SymplecticTransfer.qv v) := by
  show LogIdeleNorm (ideleToAdele (localIdeleEmbedding₂ v (SymplecticTransfer.unif v ^ l)⁻¹)) = _
  rw [LocalHarmonicAnalysis.FlathNumberField.LK_vI_eq_log_abI, ideleNorm_localIdeleInclusion, Units.val_inv_eq_inv_val, norm_inv, Units.val_pow_eq_pow_val, norm_pow, SymplecticTransfer.norm_unif,
    inv_pow, inv_inv, Real.log_pow]
theorem zed_pow_inv_eq_diagOnesScalar (v : Pl K) (j l : ℕ) : (diagonalUniformizerElement j v ^ l : G K n)⁻¹ = tG (diagOnesScalar j (ideleAt v (SymplecticTransfer.unif v ^ l)⁻¹)) := by
  have : (diagonalUniformizerElement j v ^ l : G K n)⁻¹ = finitePlaceEmbeddingGL v (diagOnesScalar j (SymplecticTransfer.unif v ^ l)⁻¹) := by
    have e : ∀ t : (Fv K v)ˣ, (diagOnesScalar j t : GL (Fin n) (Fv K v)) = diagOnesScalarHom _ n j t := fun _ => rfl
    rw [diagonalUniformizerElement, e, e, map_inv, map_pow, map_inv, map_pow]
  rw [this, ← jG_localInclusion_diagOnesScalar, LocalHarmonicAnalysis.FlathNumberField.tG_jG_eq_self]
theorem jG_rational_diagOnesScalar (j : ℕ) (q : Kˣ) : jG (rationalToAdelicGL₄ K _ (diagOnesScalar j q) : G K n) = diagOnesScalar j (Units.map (φK K).toMonoidHom q) := by
  rw [LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map, map_twoBlockDiagonal]
theorem jG_aSh_eq_twoBlockDiagonal (j : ℕ) (σ : ℝ) : jG (aSh j σ : G K n) = diagOnesScalar j (LocalHarmonicAnalysis.FlathNumberField.eU σ) := by
  rw [aSh, splitTorusElement, LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self, twoBlockDiagonal_eq, aT]
  congr 1; funext a
  by_cases h : a.val < j
  · simp only [diagOnesScalarEntry, h, if_true]
    exact Units.ext LocalHarmonicAnalysis.FlathNumberField.e_zero
  · simp [diagOnesScalarEntry, h]
theorem logNorm_eA_eq_degree_mul (τ : ℝ) : LogIdeleNorm (eA τ : AdeleRingProduct K) = dK K * τ := by
  rw [← LocalHarmonicAnalysis.FlathNumberField.vI_aI_eq_eA, LocalHarmonicAnalysis.FlathNumberField.LK_vI_eq_log_abI, ideleNorm_archimedeanScalar, Real.log_exp]
theorem log_inv (c : (AdeleRingProduct K)ˣ) : LogIdeleNorm (c⁻¹).val = -LogIdeleNorm c.val := by
  have := LocalHarmonicAnalysis.FlathNumberField.lgK.1 _ _ (c⁻¹).isUnit c.isUnit
  rw [Units.inv_mul, LocalHarmonicAnalysis.FlathNumberField.lgK.one] at this; linarith
theorem zed_pow_inv_eq_rational_mul (v : Pl K) (j l : ℕ) (q : K) (q0 : q ≠ 0) (τ : ℝ) (c : (AdeleRingProduct K)ˣ)
    (e : (ideleAt v (SymplecticTransfer.unif v ^ l)⁻¹).val = φK K q * eA τ * c.val) :
    (diagonalUniformizerElement j v ^ l : G K n)⁻¹ = rationalToAdelicGL₄ K _ (diagOnesScalar j (Units.mk0 q q0)) * tG (diagOnesScalar j c) * aSh j τ := by
  have eU : ideleAt v (SymplecticTransfer.unif v ^ l)⁻¹ = Units.map (φK K).toMonoidHom (Units.mk0 q q0) * c * LocalHarmonicAnalysis.FlathNumberField.eU τ := by
    refine Units.ext ?_
    rw [e]
    show _ = φK K q * c.val * eA τ
    ring
  rw [zed_pow_inv_eq_diagOnesScalar, eU, twoBlockDiagonal_mul, twoBlockDiagonal_mul]
  refine LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.injective ?_
  rw [LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self, map_mul, map_mul, LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self, jG_rational_diagOnesScalar, jG_aSh_eq_twoBlockDiagonal]
theorem abs_sub_mul_log_div_le (v : Pl K) (l : ℕ) (q : K) (q0 : q ≠ 0) (τ B₁ : ℝ) (c : (AdeleRingProduct K)ˣ)
    (e : (ideleAt v (SymplecticTransfer.unif v ^ l)⁻¹).val = φK K q * eA τ * c.val) (b1 : LogIdeleNorm c.val ≤ B₁) (b2 : LogIdeleNorm (c⁻¹).val ≤ B₁) :
    |τ - l * (Real.log (SymplecticTransfer.qv v) / dK K)| ≤ B₁ / dK K := by
  have hd : (0 : ℝ) < dK K := by exact_mod_cast dK_pos
  have u1 : IsUnit (φK K q) := (Units.map (φK K).toMonoidHom (Units.mk0 q q0)).isUnit
  have u2 : IsUnit (eA τ : AdeleRingProduct K) := LocalHarmonicAnalysis.FlathNumberField.e_unit τ
  have hl := log_ideleAt (K := K) v l
  rw [e, LocalHarmonicAnalysis.FlathNumberField.lgK.1 _ _ (u1.mul u2) c.isUnit, LocalHarmonicAnalysis.FlathNumberField.lgK.1 _ _ u1 u2, LocalHarmonicAnalysis.FlathNumberField.lgK.2.1 q q0, logNorm_eA_eq_degree_mul, zero_add] at hl
  rw [log_inv] at b2
  have e2 : τ - l * (Real.log (SymplecticTransfer.qv v) / dK K) = -LogIdeleNorm c.val / dK K := by
    field_simp; linarith
  rw [e2, abs_div, abs_of_pos hd]
  exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) hd.le
variable (n) in
def diagOnesScalarUnitSet (j : ℕ) (C : Set (AdeleRingProduct K)) : Set (G K n) :=
  jG ⁻¹' ((fun c => (diagOnesScalar j c : GL (Fin n) (AdeleRingProduct K))) '' {c : (AdeleRingProduct K)ˣ | c.val ∈ C ∧ (c⁻¹).val ∈ C})
theorem isCompact_diagOnesScalarUnitSet (j : ℕ) {C : Set (AdeleRingProduct K)} (hC : IsCompact C) : IsCompact (diagOnesScalarUnitSet n j C) :=
  LocalHarmonicAnalysis.FlathNumberField.isClosedEmbedding_jG.isCompact_preimage ((LocalHarmonicAnalysis.Red.cpt_units hC).image (continuous_twoBlockDiagonal j))
theorem mem_diagOnesScalarUnitSet (j : ℕ) {C : Set (AdeleRingProduct K)} {c : (AdeleRingProduct K)ˣ} (c1 : c.val ∈ C) (c2 : (c⁻¹).val ∈ C) :
    tG (diagOnesScalar j c) ∈ diagOnesScalarUnitSet n j C := by
  rw [diagOnesScalarUnitSet, Set.mem_preimage, LocalHarmonicAnalysis.FlathNumberField.jG_tG_eq_self]
  exact Set.mem_image_of_mem (fun c => (diagOnesScalar j c : GL (Fin n) (AdeleRingProduct K))) (show c ∈ {c : (AdeleRingProduct K)ˣ | c.val ∈ C ∧ (c⁻¹).val ∈ C} from ⟨c1, c2⟩)
theorem exists_zed_pow_inv_eq_split_torus (v : Pl K) (j l : ℕ) {C : Set (AdeleRingProduct K)} {B₁ : ℝ} (hB : ∀ x ∈ C, IsUnit x → LogIdeleNorm x ≤ B₁)
    (h : ∃ (q : K) (τ : ℝ) (c : (AdeleRingProduct K)ˣ), q ≠ 0 ∧ c.val ∈ C ∧ (c⁻¹).val ∈ C ∧
      (ideleAt v (SymplecticTransfer.unif v ^ l)⁻¹).val = φK K q * eA τ * c.val) :
    ∃ (q : Kˣ) (σ : ℝ), ∃ y ∈ diagOnesScalarUnitSet n j C, (diagonalUniformizerElement j v ^ l : G K n)⁻¹ = rationalToAdelicGL₄ K _ (diagOnesScalar j q) * y * aSh j σ ∧
      |σ - l * (Real.log (SymplecticTransfer.qv v) / dK K)| ≤ B₁ / dK K := by
  obtain ⟨q, τ, c, q0, c1, c2, e⟩ := h
  refine ⟨Units.mk0 q q0, τ, tG (diagOnesScalar j c), mem_diagOnesScalarUnitSet j c1 c2, zed_pow_inv_eq_rational_mul v j l q q0 τ c e, ?_⟩
  exact abs_sub_mul_log_div_le v l q q0 τ B₁ c e (hB _ c1 c.isUnit) (hB _ c2 (c⁻¹).isUnit)
theorem exists_compact_zed_pow_inv_decomposition (v : Pl K) (j : ℕ) : ∃ (Q : Set (G K n)) (κ B : ℝ), IsCompact Q ∧ 0 < κ ∧ ∀ l : ℕ,
    ∃ (q : Kˣ) (σ : ℝ), ∃ y ∈ Q, (diagonalUniformizerElement j v ^ l)⁻¹ = rationalToAdelicGL₄ K _ (diagOnesScalar j q) * y * aSh j σ ∧ |σ - l * κ| ≤ B := by
  obtain ⟨C, hC, h⟩ := LocalHarmonicAnalysis.FlathNumberField.ideleK (K := K)
  obtain ⟨B₁, hB⟩ := LocalHarmonicAnalysis.FlathNumberField.lgK.2.2 C hC
  have hd : (0 : ℝ) < dK K := by exact_mod_cast dK_pos
  exact ⟨diagOnesScalarUnitSet n j C, Real.log (SymplecticTransfer.qv v) / dK K, B₁ / dK K, isCompact_diagOnesScalarUnitSet j hC, div_pos (Real.log_pos (SymplecticTransfer.one_lt_residueCard₇ v)) hd,
    fun l => exists_zed_pow_inv_eq_split_torus v j l hB (h _)⟩
end adelic
end SplitTorusIdeleDecomposition
theorem split_torus_powers_holds : SplitTorusIdeleDecomposition := fun _ K _ _ n v j => SplitTorusIdeleDecomposition.exists_compact_zed_pow_inv_decomposition v j
end IsobaricSumTheory
end
