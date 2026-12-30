import Gln.ArtinConjecture.GaloisFields.Statements.TestFunctions.StandardLocalDatum
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a12_l7n_exp7
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.L8

section
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}
  {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k} {n : ℕ} {O : ℝ} {κ : ℕ} {Tw : Tower2 k}

theorem datum_testFunction_eq (S : Sys T Tw n gc g κ O) (hW : ArtinGalois.AutomorphicHeckeAnalysis.L9.SysW S) (i : ArtinGalois.PW.Fam Tw) (μ : (places k).P →₀ ℕ)
    (hμ : IsSupportedOffS T Tw n gc μ) (s : RamanujanSelberg.G k (2 * n + 1)) (hs : g.InAdelicSymmetricSpace s) : (ArtinGalois.AutomorphicHeckeAnalysis.L9.DsW S i μ).Φ s = S.Φf i μ s := by
  obtain ⟨-, E, hE⟩ := hW
  have hx : ∃ x, ArtinGalois.AutomorphicHeckeAnalysis.L9.EOk S x := ⟨E, hE⟩
  have h1 : ArtinGalois.AutomorphicHeckeAnalysis.L9.E0 S = hx.choose.1 := by unfold ArtinGalois.AutomorphicHeckeAnalysis.L9.E0; rw [dif_pos hx]
  have h2 : ArtinGalois.AutomorphicHeckeAnalysis.L9.T0 S = hx.choose.2 := by unfold ArtinGalois.AutomorphicHeckeAnalysis.L9.T0; rw [dif_pos hx]
  have hex : ∃ D, ArtinGalois.AutomorphicHeckeAnalysis.L9.IsStandardLocalDatum S (ArtinGalois.AutomorphicHeckeAnalysis.L9.E0 S) (ArtinGalois.AutomorphicHeckeAnalysis.L9.T0 S) i μ D := by
    rw [h1, h2]; exact hx.choose_spec.2.2.2.2.2.2 i μ hμ
  unfold ArtinGalois.AutomorphicHeckeAnalysis.L9.DsW
  rw [dif_pos hex]
  obtain ⟨f, -, -, hP, -⟩ := hex.choose_spec
  exact (hP.1 s hs).symm
end

section conj
variable {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k) {N : ℕ}

theorem bar_bar (hC : ConjStd) (x : RamanujanSelberg.G k N) : g.bar (g.bar x) = x := by
  have h := (hC k g.c g.hc).1
  ext i j
  simp [GlobalChoices.bar, h]

theorem act_mem_symmetricSpace (hC : ConjStd) {s : RamanujanSelberg.G k N} (hs : g.InAdelicSymmetricSpace s) (x : RamanujanSelberg.G k N) : g.InAdelicSymmetricSpace (g.act s x) := by
  unfold GlobalChoices.InAdelicSymmetricSpace at *
  unfold GlobalChoices.act
  have hb : g.bar (x⁻¹ * s * g.bar x) = (g.bar x)⁻¹ * g.bar s * x := by
    simp only [GlobalChoices.bar, map_mul, map_inv]
    rw [show GeneralLinearGroup.map g.c.toRingHom (GeneralLinearGroup.map g.c.toRingHom x) = x from bar_bar g hC x]
  rw [hb]
  calc x⁻¹ * s * g.bar x * ((g.bar x)⁻¹ * g.bar s * x) = x⁻¹ * (s * g.bar s) * x := by group
    _ = 1 := by rw [hs]; group
end conj
end ArtinGaloisProofs.a12_l7n_exp7

namespace ArtinGaloisProofs.a12_l7n_exp7
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.L8

def sig (n r a : ℕ) : ℕ := if a < r then a + (n - r) else if n - r ≤ a then a - (n - r) else a

theorem sig_lt {n r a : ℕ} (h : 2 * r ≤ n) (ha : a < n) : sig n r a < n := by
  unfold sig; split_ifs <;> omega

theorem sig_sig {n r a : ℕ} (h : 2 * r ≤ n) (ha : a < n) : sig n r (sig n r a) = a := by
  unfold sig; split_ifs <;> omega

theorem blockSwapMatrix_apply₂ {K : Type} [Field K] {n r : ℕ} (h : 2 * r ≤ n) (i j : Fin n) :
    (blockSwapMatrix n r : Matrix (Fin n) (Fin n) K) i j = if j.val = sig n r i.val then 1 else 0 := by
  have hi := i.isLt; have hj := j.isLt
  unfold blockSwapMatrix sig
  simp only [Matrix.of_apply, Fin.ext_iff]
  split_ifs <;> first | rfl | (exfalso; omega)

theorem blockSwapMatrix_mul_self {K : Type} [Field K] {n r : ℕ} (h : 2 * r ≤ n) :
    (blockSwapMatrix n r : Matrix (Fin n) (Fin n) K) * blockSwapMatrix n r = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hi := i.isLt
  let l0 : Fin n := ⟨sig n r i.val, sig_lt h hi⟩
  rw [Finset.sum_eq_single l0]
  · rw [blockSwapMatrix_apply₂ h, blockSwapMatrix_apply₂ h]
    simp only [l0, if_true, one_mul]
    rw [sig_sig h hi]
    simp only [Fin.ext_iff]
    split_ifs <;> first | rfl | (exfalso; omega)
  · intro b _ hb
    rw [blockSwapMatrix_apply₂ h i b, if_neg, zero_mul]
    intro e; exact hb (Fin.ext e)
  · intro hn; exact absurd (Finset.mem_univ _) hn
end ArtinGaloisProofs.a12_l7n_exp7

namespace ArtinGaloisProofs.a12_l7n_exp7
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.L8
section H
variable {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k)

theorem basePoint_mem_symmetricSpace (N r : ℕ) (h : 2 * r ≤ N) : g.InAdelicSymmetricSpace (GlobalChoices.un ((blockSwapMatrix N r : Matrix (Fin N) (Fin N) k).map (algebraMap k (RamanujanSelberg.Ad k)))) := by
  set M := (blockSwapMatrix N r : Matrix (Fin N) (Fin N) k).map (algebraMap k (RamanujanSelberg.Ad k)) with hM
  have hMM : M * M = 1 := by
    rw [hM, ← Matrix.map_mul, blockSwapMatrix_mul_self h]; simp
  have hc : M.map g.c = M := by
    ext i j; rw [hM]; simp only [Matrix.map_apply, blockSwapMatrix_apply₂ h]
    split_ifs <;> simp
  unfold GlobalChoices.InAdelicSymmetricSpace GlobalChoices.un
  split_ifs with hu
  · ext i j
    simp only [GlobalChoices.bar, Units.val_mul, Units.val_one]
    have : (GeneralLinearGroup.map g.c.toRingHom hu.unit).val = M := by
      change (hu.unit.val).map g.c = M
      rw [IsUnit.unit_spec]; exact hc
    rw [this, IsUnit.unit_spec, hMM]
  · simp [GlobalChoices.bar]

variable {N r : ℕ}
theorem H_congr (hC : ConjStd) (hr : 2 * r ≤ N) {Φ Φ' : RamanujanSelberg.G k N → ℂ} (h : ∀ s, g.InAdelicSymmetricSpace s → Φ s = Φ' s) :
    g.H N r Φ = g.H N r Φ' := by
  funext ab a
  unfold GlobalChoices.H
  congr 1
  congr 1
  funext b
  dsimp only
  rw [h _ (act_mem_symmetricSpace g hC (basePoint_mem_symmetricSpace g N r hr) _)]

theorem slice_congr (hC : ConjStd) (hr : 2 * r ≤ N) {Φ Φ' : RamanujanSelberg.G k N → ℂ} (h : ∀ s, g.InAdelicSymmetricSpace s → Φ s = Φ' s) (M : ℝ) (t : ValuationSlice k) :
    slice g N r Φ M t = slice g N r Φ' M t := by
  unfold slice; rw [H_congr g hC hr h]
end H
end ArtinGaloisProofs.a12_l7n_exp7

namespace ArtinGaloisProofs.a12_l7n_exp7
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.L8
section zero
variable {k : Fld} [NumberField k] {r : ℕ} (Z : Fix k r)

theorem P_zero : Z.P (0 : RamanujanSelberg.G k r → ℂ) = 0 := by
  funext x; simp [Fix.P]

theorem der_zero [IsCMField k] (l : List (LieAlgebraBasisIndex k r)) : der l (0 : RamanujanSelberg.G k r → ℂ) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X (der l 0) = 0
    rw [ih]; funext x; simp [RamanujanSelberg.lie]

theorem sobolev_zero [IsCMField k] (j : ℕ) : Z.Sob j 0 (0 : RamanujanSelberg.G k r → ℂ) := by
  intro l _
  rw [der_zero]
  refine ⟨continuous_const, by simp, fun _ a x => ?_⟩
  exact differentiableAt_const _

theorem lev_zero (L : ℕ) : Lev L (0 : RamanujanSelberg.G k r → ℂ) := fun _ _ _ _ => rfl
end zero

theorem size_mono {k : Fld} [NumberField k] [IsCMField k] {g : GlobalChoices k} {N : ℕ} {Φ : RamanujanSelberg.G k N → ℂ} {B B' : ℝ} {L : ℕ} {y : ℕ → ℝ}
    (h : Size g Φ B L y) (hB : B ≤ B') : Size g Φ B' L y :=
  ⟨h.pos, fun s hs => (h.sup s hs).trans hB, h.lev, h.supp, h.minor⟩
end ArtinGaloisProofs.a12_l7n_exp7

namespace ArtinGaloisProofs.a12_l7n_exp7
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicHeckeAnalysis.L8
section zero2
variable {k : Fld} [NumberField k] {r : ℕ} (Z : Fix k r)

theorem inH_zero (Sg : Finset (RamanujanSelberg.Pl k)) : Z.InPoincareClosure Sg (0 : RamanujanSelberg.G k r → ℂ) := by
  refine ⟨continuous_const, fun _ _ => rfl, fun _ _ _ _ _ => rfl, MemLp.zero, fun e he => ⟨0, continuous_const,
    HasCompactSupport.zero, fun _ _ _ _ _ => ⟨rfl, rfl⟩, ?_⟩⟩
  rw [P_zero, sub_zero, eLpNorm_zero]; exact bot_le

theorem foldr_hecke_zero (l : List (Σ v : RamanujanSelberg.Pl k, GL (Fin r) (v.adicCompletion k))) :
    l.foldr (fun p f => RamanujanSelberg.hecke p.1 p.2 f) (0 : RamanujanSelberg.G k r → ℂ) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldr_cons]; rw [ih]; funext x; simp [RamanujanSelberg.hecke]

theorem isWhittakerSpectralMeasure_zero (Sg : Finset (RamanujanSelberg.Pl k)) : Z.IsWhittakerSpectralMeasure Sg (0 : RamanujanSelberg.G k r → ℂ) 0 0 := by
  refine ⟨inferInstance, measurable_const, fun _ => by simp, by simp, fun l hl => ⟨integrable_zero_measure, ?_⟩⟩
  rw [integral_zero_measure, foldr_hecke_zero]; simp [Fix.WhittakerCoefficientAt]
end zero2
end ArtinGaloisProofs.a12_l7n_exp7

namespace ArtinGaloisProofs.a12_l7n_exp7
theorem sobolev_max_zero {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {r : ℕ} (Z : ArtinGalois.AdelicMeasuresSpectralDensities.Fix k r) {j : ℕ} {B : ℝ} {w : RamanujanSelberg.G k r → ℂ}
    (h : Z.Sob j B w) : Z.Sob j (max B 0) w := by
  intro l hl
  obtain ⟨h1, h2, h3⟩ := h l hl
  refine ⟨h1, ?_, h3⟩
  rcases le_total B 0 with hB | hB
  · rw [max_eq_right hB]; rwa [ENNReal.ofReal_of_nonpos hB, ← ENNReal.ofReal_zero] at h2
  · rwa [max_eq_left hB]
end ArtinGaloisProofs.a12_l7n_exp7
