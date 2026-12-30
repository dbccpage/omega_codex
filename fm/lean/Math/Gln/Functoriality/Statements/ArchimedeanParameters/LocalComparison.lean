import Gln.Functoriality.Statements.ArchimedeanParameters.CharacterDefs
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.RealStandardModules
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.AdelicTopology
open Matrix
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWeilGroup.PrincipalSeriesLocalDictionary
open AutomorphicRepresentationsGL (SmoothG IsRightTranslationFinite UnitaryMaximalCompact IsRot realStandardModule realInducingCharacter)
open AutomorphicRepresentationsGL.Loc (smoothG_comp smoothG_add₂ smoothG_smul smoothG_const smoothG_continuous_comp mem_unitaryMaximalCompact Four)
open SymplecticTransfer (rt)
section general
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem smooth_left {f : GL (Fin n) 𝕜 → ℂ} (h : SmoothG f) (g : GL (Fin n) 𝕜) : SmoothG fun x => f (g * x) :=
  smoothG_comp h (θ := (g * ·)) fun a b => ⟨fun x => ∑ c, g.val a c * x c b, by fun_prop, fun _ => rfl⟩
theorem smooth_iff {f : GL (Fin n) 𝕜 → ℂ} : RamanujanSelberg.SmoothAt (.id _) f ↔ SmoothG f := by
  refine ⟨fun h => ?_, fun s g => ?_⟩
  · obtain ⟨Φ, h1, h2⟩ := h 1
    exact ⟨Φ, h1, fun g => by simpa using h2 g⟩
  · obtain ⟨F, h1, h2⟩ := smooth_left s g
    exact ⟨F, h1, fun h => h2 h⟩
theorem fin_iff {f : GL (Fin n) 𝕜 → ℂ} :
    FiniteDimensional ℂ (Submodule.span ℂ {f' | ∃ k : GL (Fin n) 𝕜, k.val ∈ unitaryGroup _ 𝕜 ∧ f' = fun g => f (g * k)}) ↔
      IsRightTranslationFinite (UnitaryMaximalCompact 𝕜 (Fin n) : Set (GL (Fin n) 𝕜)) f := by
  have e : {f' | ∃ k : GL (Fin n) 𝕜, k.val ∈ unitaryGroup _ 𝕜 ∧ f' = fun g => f (g * k)} =
      (fun k => rt k f) '' (UnitaryMaximalCompact 𝕜 (Fin n) : Set (GL (Fin n) 𝕜)) := by
    ext f'
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨k, mem_unitaryMaximalCompact.2 (mem_unitaryGroup_iff'.1 hk), rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨k, mem_unitaryGroup_iff'.2 (mem_unitaryMaximalCompact.1 hk), rfl⟩
  rw [e]; rfl
theorem principalSeries_models_eq (χ : Fin n → 𝕜 → ℂ) : ArchimedeanLanglandsParameter.principalSeries χ = AutomorphicRepresentationsGL.principalSeriesKFinite χ := by
  ext f
  exact and_congr smooth_iff (and_congr fin_iff Iff.rfl)
section fin
variable {H : Type} [Group H] {S : Set H} {f g : H → ℂ}
theorem fin_add (ha : IsRightTranslationFinite S f) (hb : IsRightTranslationFinite S g) : IsRightTranslationFinite S (f + g) := by
  unfold IsRightTranslationFinite at *
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ ((fun k => rt k f) '' S) ⊔
    Submodule.span ℂ ((fun k => rt k g) '' S)) (Submodule.span_le.2 ?_)
  rintro _ ⟨k, hk, rfl⟩
  exact Submodule.add_mem_sup (Submodule.subset_span ⟨k, hk, rfl⟩) (Submodule.subset_span ⟨k, hk, rfl⟩)
theorem fin_smul (c : ℂ) (ha : IsRightTranslationFinite S f) : IsRightTranslationFinite S (c • f) := by
  unfold IsRightTranslationFinite at *
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ ((fun k => rt k f) '' S)) (Submodule.span_le.2 ?_)
  rintro _ ⟨k, hk, rfl⟩
  exact Submodule.smul_mem _ c (Submodule.subset_span ⟨k, hk, rfl⟩)
theorem fin_zero : IsRightTranslationFinite S (0 : H → ℂ) := by
  unfold IsRightTranslationFinite
  refine Submodule.finiteDimensional_of_le (S₂ := ⊥) (Submodule.span_le.2 ?_)
  rintro _ ⟨k, hk, rfl⟩
  exact (Submodule.mem_bot ℂ).2 rfl
end fin
def principalSeriesSubmodule (χ : Fin n → 𝕜 → ℂ) : Submodule ℂ (GL (Fin n) 𝕜 → ℂ) where
  carrier := AutomorphicRepresentationsGL.principalSeriesKFinite χ
  add_mem' {f g} hf hg := ⟨smoothG_add₂ hf.1 hg.1, fin_add hf.2.1 hg.2.1, fun b x hb => by
    simp only [Pi.add_apply, hf.2.2 b x hb, hg.2.2 b x hb, mul_add]⟩
  zero_mem' := ⟨smoothG_const 0, fin_zero, fun b x hb => by simp⟩
  smul_mem' c f hf := ⟨smoothG_smul c hf.1, fin_smul c hf.2.1, fun b x hb => by
    simp only [Pi.smul_apply, hf.2.2 b x hb, smul_eq_mul]; ring⟩
theorem span_principalSeries (χ : Fin n → 𝕜 → ℂ) : (Submodule.span ℂ (AutomorphicRepresentationsGL.principalSeriesKFinite χ) : Set _) = AutomorphicRepresentationsGL.principalSeriesKFinite χ := by
  have e : Submodule.span ℂ (AutomorphicRepresentationsGL.principalSeriesKFinite χ) = principalSeriesSubmodule χ := Submodule.span_eq (principalSeriesSubmodule χ)
  rw [e]; rfl
end general
section real
variable {n : ℕ} {a b : Fin n} {k : ℕ} {f g : GL (Fin n) ℝ → ℂ}
theorem integrable_of (s : SmoothG f) {r : ℝ → GL (Fin n) ℝ} (hr : ∀ θ, IsRot a b θ (r θ)) (m : ℤ) (x : GL (Fin n) ℝ) :
    IntervalIntegrable (fun θ : ℝ => f (r θ * x) * Complex.exp (-(m * θ * Complex.I))) MeasureTheory.volume 0 (2 * Real.pi) := by
  have rc : Continuous fun θ => (r θ).val := continuous_matrix fun i j => by
    simp only [hr _ i j]; split_ifs <;> fun_prop
  exact ((smoothG_continuous_comp s fun i j => (rc.matrix_mul continuous_const).matrix_elem i j).mul (by fun_prop)).intervalIntegrable _ _
theorem four_add (sf : SmoothG f) (sg : SmoothG g) (hf : Four a b k f) (hg : Four a b k g) : Four a b k (f + g) :=
  fun r hr m x hm => by
    simp only [Pi.add_apply, add_mul]
    rw [intervalIntegral.integral_add (integrable_of sf hr m x) (integrable_of sg hr m x), hf r hr m x hm, hg r hr m x hm,
      add_zero]
theorem four_smul (c : ℂ) (hf : Four a b k f) : Four a b k (c • f) := fun r hr m x hm => by
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc c]
  rw [intervalIntegral.integral_const_mul, hf r hr m x hm, mul_zero]
theorem four_zero : Four a b k (0 : GL (Fin n) ℝ → ℂ) := fun r hr m x hm => by simp
def genSub (β : SymplecticTransfer.Blocks n) (φ : Fin β.r → SymmetricPowerDeduction.RI × ℝ) (ε : Fin β.r → ℕ) : Submodule ℂ (GL (Fin n) ℝ → ℂ) where
  carrier := realStandardModuleGenerators β φ ε
  add_mem' {f g} hf hg := ⟨(principalSeriesSubmodule _).add_mem hf.1 hg.1, fun a b c x h1 h2 h3 =>
    four_add hf.1.1 hg.1.1 (hf.2 a b c x h1 h2 h3) (hg.2 a b c x h1 h2 h3)⟩
  zero_mem' := ⟨(principalSeriesSubmodule _).zero_mem, fun a b c x h1 h2 h3 => four_zero⟩
  smul_mem' c f hf := ⟨(principalSeriesSubmodule _).smul_mem c hf.1, fun a b d x h1 h2 h3 => four_smul c (hf.2 a b d x h1 h2 h3)⟩
theorem std_eq (β : SymplecticTransfer.Blocks n) (φ : Fin β.r → SymmetricPowerDeduction.RI × ℝ) (ε : Fin β.r → ℕ) : (realStandardModule β φ ε : Set _) = realStandardModuleGenerators β φ ε := by
  have e : realStandardModule β φ ε = genSub β φ ε := Submodule.span_eq (genSub β φ ε)
  rw [e]; rfl
theorem rot_iff (h : a ≠ b) (θ : ℝ) (r : GL (Fin n) ℝ) : IsRot a b θ r ↔
    r.val = 1 + (Real.cos θ - 1) • (single a a 1 + single b b 1) + Real.sin θ • (single a b 1 - single b a 1) := by
  rw [← Matrix.ext_iff]
  refine forall₂_congr fun i j => Eq.congr_right ?_
  by_cases h1 : i = a <;> by_cases h2 : j = b <;> by_cases h3 : i = b <;> by_cases h4 : j = a <;> by_cases h5 : i = j <;>
    simp_all [single, one_apply, eq_comm]
end real
end ArchimedeanWeilGroup.PrincipalSeriesLocalDictionary
namespace ArchimedeanWeilGroup
theorem local_dictionary : ArchimedeanWeilGroup.L1 :=
  ⟨fun 𝕜 _ n χ => ⟨PrincipalSeriesLocalDictionary.principalSeries_models_eq χ, PrincipalSeriesLocalDictionary.span_principalSeries χ, fun χ' e => Set.Subset.antisymm
      (fun _ h => AutomorphicRepresentationsGL.Loc.mem_prin_congr e h) (fun _ h => AutomorphicRepresentationsGL.Loc.mem_prin_congr (fun a x hx => (e a x hx).symm) h)⟩,
    fun n β a ε => PrincipalSeriesLocalDictionary.std_eq β a ε,
    fun n a b k f h => forall_congr' fun r =>
      imp_congr (forall_congr' fun θ => (PrincipalSeriesLocalDictionary.rot_iff h θ (r θ)).symm) Iff.rfl⟩
end ArchimedeanWeilGroup
end
