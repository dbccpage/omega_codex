import Gln.Functoriality.Statements.CentreFiniteness.AnalyticDefs
open NumberField Matrix MvPolynomial
open NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open scoped ContDiff Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepComparison.Z.P
open AutomorphicRepresentation
section curve
open scoped Matrix.Norms.Operator
variable {𝕜 B : Type} [RCLike 𝕜] [NormedCommRing B] [NormedSpace ℝ B] {n : ℕ}
theorem exp_entry (X : Matrix (Fin n) (Fin n) 𝕜) (a b : Fin n) :
    HasDerivAt (fun t : ℝ => (NormedSpace.exp ((t : 𝕜) • X) : Matrix (Fin n) (Fin n) 𝕜) a b) (X a b) 0 := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at h
  let l : Matrix (Fin n) (Fin n) 𝕜 →L[ℝ] 𝕜 := ⟨Matrix.entryLinearMap ℝ 𝕜 a b, continuous_id.matrix_elem a b⟩
  have k := l.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
  have e : (fun t : ℝ => (NormedSpace.exp ((t : 𝕜) • X) : Matrix (Fin n) (Fin n) 𝕜) a b) =
      l ∘ fun t : ℝ => NormedSpace.exp (t • X) := by
    funext t
    simp only [Function.comp_apply, RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    rfl
  rw [e]
  exact k
theorem curve_deriv (ι : 𝕜 →ₙ+* B) (hι : ∀ (r : ℝ) x, ι (r • x) = r • ι x) (hc : Continuous ι)
    (X : Matrix (Fin n) (Fin n) 𝕜) :
    HasDerivAt (fun t : ℝ => ((1 + (NormedSpace.exp ((t : 𝕜) • X) - 1).map ι : Matrix (Fin n) (Fin n) B) :
      Fin n → Fin n → B)) (fun a b => ι (X a b)) 0 := by
  let l : 𝕜 →L[ℝ] B := ⟨⟨⟨ι, map_add ι⟩, hι⟩, hc⟩
  refine hasDerivAt_pi.2 fun a => hasDerivAt_pi.2 fun b => ?_
  have k := l.hasFDerivAt.comp_hasDerivAt (0 : ℝ) ((exp_entry X a b).sub_const ((1 : Matrix (Fin n) (Fin n) 𝕜) a b))
  have k2 := k.const_add ((1 : Matrix (Fin n) (Fin n) B) a b)
  exact k2
end curve
variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C] {n : ℕ}
theorem emb_emb (κ : B →ₙ+* C) (ι : A →ₙ+* B) (J : A →ₙ+* C) (h : ∀ y, κ (ι y) = J y) (x : GL (Fin n) A) :
    RamanujanSelberg.emb κ (RamanujanSelberg.emb ι x) = RamanujanSelberg.emb J x := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  show (1 + ((1 + (x.val - 1).map ι) - 1).map κ) a b = (1 + (x.val - 1).map J) a b
  simp [Matrix.add_apply, Matrix.map_apply, h]
variable (F : Type) [Field F] [NumberField F]
abbrev kap : InfiniteAdeleSpace F →ₙ+* RamanujanSelberg.Ad F :=
  ((InfiniteAdeleRing.ringEquiv_mixedSpace F).symm.toNonUnitalRingHom).prod (0 : _ →ₙ+* FiniteAdeleRingOf F)
variable {F}
abbrev MixedSpaceRingEquiv := InfiniteAdeleRing.ringEquiv_mixedSpace F
abbrev RealPlace₂ (F : Type) [Field F] := {w : InfinitePlace F // w.IsReal}
abbrev ComplexPlace₄ (F : Type) [Field F] := {w : InfinitePlace F // w.IsComplex}
def iR (w : RealPlace₂ F) : ℝ →ₙ+* InfiniteAdeleSpace F where
  toFun s := (Pi.single w s, 0)
  map_zero' := by simp
  map_add' x y := by simp [Pi.single_add]
  map_mul' x y := by simp [Pi.single_mul]
def iC (w : ComplexPlace₄ F) : ℂ →ₙ+* InfiniteAdeleSpace F where
  toFun s := (0, Pi.single w s)
  map_zero' := by simp
  map_add' x y := by simp [Pi.single_add]
  map_mul' x y := by simp [Pi.single_mul]
def iJ (w : ComplexPlace₄ F) : ℂ →ₙ+* InfiniteAdeleSpace F where
  toFun s := (0, Pi.single w (starRingEnd ℂ s))
  map_zero' := by simp
  map_add' x y := by simp [Pi.single_add]
  map_mul' x y := by simp [Pi.single_mul]
theorem realPlaceInclusion_apply₂ (w : RealPlace₂ F) (s : ℝ) : iR w s = (Pi.single w s, 0) := rfl
theorem iC_eq_zero_single (w : ComplexPlace₄ F) (s : ℂ) : iC w s = (0, Pi.single w s) := rfl
theorem iJ_eq_zero_single_conj (w : ComplexPlace₄ F) (s : ℂ) : iJ w s = (0, Pi.single w (starRingEnd ℂ s)) := rfl
theorem iR_map_smul (w : RealPlace₂ F) (r s : ℝ) : iR w (r • s) = r • iR w s := by
  simp only [realPlaceInclusion_apply₂, Prod.smul_mk, smul_zero, Pi.single_smul]
theorem iC_map_smul (w : ComplexPlace₄ F) (r : ℝ) (s : ℂ) : iC w (r • s) = r • iC w s := by
  simp only [iC_eq_zero_single, Prod.smul_mk, smul_zero, Pi.single_smul]
theorem iJ_map_smul (w : ComplexPlace₄ F) (r : ℝ) (s : ℂ) : iJ w (r • s) = r • iJ w s := by
  simp only [iJ_eq_zero_single_conj, Prod.smul_mk, smul_zero, ← Pi.single_smul]
  simp
theorem single_cont {I R : Type} [DecidableEq I] [TopologicalSpace R] [Zero R] (w : I) :
    Continuous fun s : R => (Pi.single w s : I → R) := by
  refine continuous_pi fun v => ?_
  by_cases c : v = w
  · subst c
    simp only [Pi.single_eq_same]
    exact continuous_id
  · simpa [c] using continuous_const
theorem continuous_realPlaceInclusion₂ (w : RealPlace₂ F) : Continuous (iR w) :=
  (single_cont w).prodMk continuous_const
theorem continuous_complexPlaceInclusion₂ (w : ComplexPlace₄ F) : Continuous (iC w) :=
  continuous_const.prodMk (single_cont w)
theorem continuous_iJ (w : ComplexPlace₄ F) : Continuous (iJ w) :=
  continuous_const.prodMk ((single_cont w).comp Complex.continuous_conj)
theorem toMixedSpace_fst (x : InfiniteAdeleRing F) (v : RealPlace₂ F) : (MixedSpaceRingEquiv x).1 v = ringEquivRealOfIsReal v.2 (x v.1) := rfl
theorem toMixedSpace_snd (x : InfiniteAdeleRing F) (v : ComplexPlace₄ F) : (MixedSpaceRingEquiv x).2 v = ringEquivComplexOfIsComplex v.2 (x v.1) := rfl
end AutomorphicRepComparison.Z.P
