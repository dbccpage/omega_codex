import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.PluckerVector
import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.ArchimedeanPlaces
import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.BoundedEntries
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.FiniteAdeles
section
open NumberField Matrix Module
open AdelicSymplecticBasics (Pl Fv toV)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
variable {K : Type} [Field K] [NumberField K] {N : ℕ}
def columnMatrix₄ {k : ℕ} (b : Fin k → Fin N → K) : Matrix (Fin N) (Fin k) K := Matrix.of fun a j => b j a
def mxE {R : Type} [NormedRing R] {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n R) : ℝ :=
  ⨆ p : m × n, ‖A p.1 p.2‖
def nuF (v : Pl K) (g : GL (Fin N) (Fv K v)) {k : ℕ} (b : Matrix (Fin N) (Fin k) K) : ℝ :=
  ⨆ s : Fin k → Fin N, ‖(((g⁻¹).val * b.map (toV v)).submatrix s id).det‖
def nuR (w : AutomorphicRepresentationsGL.RP K) (g : GL (Fin N) ℝ) {k : ℕ} (b : Matrix (Fin N) (Fin k) K) : ℝ :=
  ((((g⁻¹).val * b.map (AutomorphicRepresentationsGL.reE w))ᵀ * ((g⁻¹).val * b.map (AutomorphicRepresentationsGL.reE w))).det)
def nuC (w : AutomorphicRepresentationsGL.CP K) (g : GL (Fin N) ℂ) {k : ℕ} (b : Matrix (Fin N) (Fin k) K) : ℝ :=
  ((((g⁻¹).val * b.map (AutomorphicRepresentationsGL.coE w))ᴴ * ((g⁻¹).val * b.map (AutomorphicRepresentationsGL.coE w))).det).re
def degB (x : AutomorphicRepresentationsGL.GA K (Fin N)) {k : ℕ} (b : Matrix (Fin N) (Fin k) K) : ℝ :=
  -(∑ w : AutomorphicRepresentationsGL.RP K, Real.log (nuR w (x.1.1 w) b) / 2) - (∑ w : AutomorphicRepresentationsGL.CP K, Real.log (nuC w (x.1.2 w) b)) -
    ∑ᶠ v : Pl K, Real.log (nuF v (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) x.2) b)
def deg (x : AutomorphicRepresentationsGL.GA K (Fin N)) (W : Submodule K (Fin N → K)) : ℝ :=
  degB x (columnMatrix₄ fun j => ((Module.finBasis K W j : W) : Fin N → K))
def lip (z : AutomorphicRepresentationsGL.GA K (Fin N)) : ℝ :=
  (∑ w : AutomorphicRepresentationsGL.RP K, max 0 (Real.log (N * mxE ((z.1.1 w)⁻¹).val))) +
  (∑ w : AutomorphicRepresentationsGL.CP K, 2 * max 0 (Real.log (N * mxE ((z.1.2 w)⁻¹).val))) +
  ∑ᶠ v : Pl K, max 0 (Real.log (mxE ((GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) z.2)⁻¹).val))
def DegreeInvariance : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (x : AutomorphicRepresentationsGL.GA K (Fin N)),
  (∀ (W : Submodule K (Fin N → K)) (k : ℕ) (b : Fin k → Fin N → K), LinearIndependent K b →
    Submodule.span K (Set.range b) = W → degB x (columnMatrix₄ b) = deg x W) ∧
  (∀ (γ : GL (Fin N) K) W, deg (AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ γ * x) (W.map (Matrix.toLin' γ.val)) = deg x W) ∧
  (∀ k ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K N, ∀ W, deg (x * k) W = deg x W) ∧
  (∀ z W, deg x W - finrank K W * lip z ≤ deg (x * z) W) ∧ 0 ≤ lip x ∧
  deg x ⊤ = Real.log (AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet x))
def DegreeSupermodularNorthcott : Prop := ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (x : AutomorphicRepresentationsGL.GA K (Fin N)),
  deg x ⊥ = 0 ∧ (∀ W W', deg x W + deg x W' ≤ deg x (W ⊓ W') + deg x (W ⊔ W')) ∧
  ∀ (k : ℕ) (c : ℝ), {W : Submodule K (Fin N → K) | finrank K W = k ∧ c ≤ deg x W}.Finite
def adelicDegreeFunction (h : DegreeSupermodularNorthcott) (x : AutomorphicRepresentationsGL.GA K (Fin N)) : DegF K (Fin N → K) :=
  ⟨deg x, (h K N x).1, (h K N x).2.1, (h K N x).2.2⟩
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module
open AdelicSymplecticBasics (Pl Fv toV)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.C.PluckerMaximum
variable {K : Type} [Field K] [NumberField K] {N k : ℕ}

def mx (f : K → ℝ) (A : Matrix (Fin N) (Fin k) K) : ℝ := ⨆ s, f (pl A s)

theorem le_maxPluckerCoord (f : K → ℝ) (A : Matrix (Fin N) (Fin k) K) (s : Fin k → Fin N) : f (pl A s) ≤ mx f A :=
  le_ciSup (f := fun s => f (pl A s)) (Set.finite_range _).bddAbove s

theorem exists_pl_eq_mx (f : K → ℝ) (A : Matrix (Fin N) (Fin k) K) (h : ∃ s, pl A s ≠ 0) :
    ∃ s, f (pl A s) = mx f A := by
  have : Nonempty (Fin k → Fin N) := ⟨h.choose⟩
  exact exists_eq_ciSup_of_finite

theorem maxPluckerCoord_pos (f : K → ℝ) (hf : ∀ z, z ≠ 0 → 0 < f z) (A : Matrix (Fin N) (Fin k) K)
    (h : ∃ s, pl A s ≠ 0) : 0 < mx f A :=
  lt_of_lt_of_le (hf _ h.choose_spec) (le_maxPluckerCoord f A _)

theorem maxPluckerCoord_sq_div_factorial_le_nuR (w : AutomorphicRepresentationsGL.RP K) (A : Matrix (Fin N) (Fin k) K) (h : ∃ s, pl A s ≠ 0) :
    mx (fun z => w.1 z) A ^ 2 / k.factorial ≤ nuR w 1 A := by
  obtain ⟨s, hs⟩ := exists_pl_eq_mx (fun z => w.1 z) A h
  have e : nuR w 1 A = auxiliaryConstruction₅ (A.map (AutomorphicRepresentationsGL.reE w)) := by
    have := gram_eq (A.map (AutomorphicRepresentationsGL.reE w))
    rw [conjTranspose_eq_transpose_of_trivial] at this
    simp only [nuR, inv_one, Units.val_one, Matrix.one_mul]
    rw [this]; rfl
  have hm : ((A.map (AutomorphicRepresentationsGL.reE w)).submatrix s id).det = AutomorphicRepresentationsGL.reE w (pl A s) := by
    rw [pl, RingHom.map_det]; rfl
  have hg := norm_minor_sq_div_factorial_le_gramDet (A.map (AutomorphicRepresentationsGL.reE w)) s
  rw [hm, show ‖AutomorphicRepresentationsGL.reE w (pl A s)‖ = w.1 (pl A s) from
    InfinitePlace.norm_embedding_of_isReal w.2 _] at hg
  rw [e, ← hs]; exact hg

theorem maxPluckerCoord_sq_div_factorial_le_nuC (w : AutomorphicRepresentationsGL.CP K) (A : Matrix (Fin N) (Fin k) K) (h : ∃ s, pl A s ≠ 0) :
    mx (fun z => w.1 z) A ^ 2 / k.factorial ≤ nuC w 1 A := by
  obtain ⟨s, hs⟩ := exists_pl_eq_mx (fun z => w.1 z) A h
  have e : nuC w 1 A = auxiliaryConstruction₅ (A.map (AutomorphicRepresentationsGL.coE w)) := by
    have := gram_eq (A.map (AutomorphicRepresentationsGL.coE w))
    simp only [nuC, inv_one, Units.val_one, Matrix.one_mul]
    rw [this]; rfl
  have hm : ((A.map (AutomorphicRepresentationsGL.coE w)).submatrix s id).det = AutomorphicRepresentationsGL.coE w (pl A s) := by
    rw [pl, RingHom.map_det]; rfl
  have hg := norm_minor_sq_div_factorial_le_gramDet (A.map (AutomorphicRepresentationsGL.coE w)) s
  rw [hm, show ‖AutomorphicRepresentationsGL.coE w (pl A s)‖ = w.1 (pl A s) from
    InfinitePlace.norm_embedding_eq w.1 _] at hg
  rw [e, ← hs]; exact hg

theorem nuF_one_eq_maxPluckerCoord (v : Pl K) (A : Matrix (Fin N) (Fin k) K) :
    nuF v 1 A = mx (fun z => FinitePlace.equivHeightOneSpectrum.symm v z) A := by
  simp only [nuF, inv_one, Units.val_one, Matrix.one_mul, mx]
  refine iSup_congr fun s => ?_
  rw [FinitePlace.equivHeightOneSpectrum_symm_apply, pl, RingHom.map_det]; rfl
end PluckerMaximum
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module
open AdelicSymplecticBasics (Pl Fv toV)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.C.PluckerMaximum
variable {K : Type} [Field K] [NumberField K] {N k : ℕ}

theorem sum_split (f : InfinitePlace K → ℝ) :
    ∑ w, f w = ∑ w : AutomorphicRepresentationsGL.RP K, f w.1 + ∑ w : AutomorphicRepresentationsGL.CP K, f w.1 := by
  classical
  rw [← Fintype.sum_subtype_add_sum_subtype (fun w : InfinitePlace K => w.IsReal) f]
  congr 1
  · convert rfl
  · exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun w => InfinitePlace.not_isReal_iff_isComplex)
      _ _ fun _ => rfl

theorem inf_part (A : Matrix (Fin N) (Fin k) K) (h : ∃ s, pl A s ≠ 0) :
    ∑ w : InfinitePlace K, (w.mult * Real.log (mx (fun z => w z) A) - Real.log k.factorial) ≤
      (∑ w : AutomorphicRepresentationsGL.RP K, Real.log (nuR w 1 A) / 2) + ∑ w : AutomorphicRepresentationsGL.CP K, Real.log (nuC w 1 A) := by
  have hk : 0 ≤ Real.log k.factorial := Real.log_nonneg (by exact_mod_cast k.factorial_pos)
  have hk' : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  rw [sum_split]
  gcongr with w _ w _
  · have hm := maxPluckerCoord_pos (fun z => w.1 z) (fun z hz => InfinitePlace.pos_iff.mpr hz) A h
    have := Real.log_le_log (by positivity) (maxPluckerCoord_sq_div_factorial_le_nuR w A h)
    rw [Real.log_div (by positivity) hk'.ne', Real.log_pow] at this
    push_cast at this
    rw [InfinitePlace.mult_isReal w]
    push_cast
    linarith
  · have hm := maxPluckerCoord_pos (fun z => w.1 z) (fun z hz => InfinitePlace.pos_iff.mpr hz) A h
    have := Real.log_le_log (by positivity) (maxPluckerCoord_sq_div_factorial_le_nuC w A h)
    rw [Real.log_div (by positivity) hk'.ne', Real.log_pow] at this
    push_cast at this
    rw [InfinitePlace.mult_isComplex w]
    push_cast
    linarith

theorem log_mulHeight_plucker_le_neg_basisDegree (A : Matrix (Fin N) (Fin k) K) (h : ∃ s, pl A s ≠ 0) :
    Real.log (Height.mulHeight (pl A)) ≤
      -degB (1 : AutomorphicRepresentationsGL.GA K (Fin N)) A + Fintype.card (InfinitePlace K) * Real.log k.factorial := by
  have hp : pl A ≠ 0 := fun e => h.choose_spec (congrFun e _)
  have hI : ∀ w : InfinitePlace K, 0 < mx (fun z => w z) A := fun w =>
    maxPluckerCoord_pos _ (fun z hz => InfinitePlace.pos_iff.mpr hz) A h
  have hF : ∀ v : FinitePlace K, 0 < mx (fun z => v z) A := fun v =>
    maxPluckerCoord_pos _ (fun z hz => FinitePlace.pos_iff.mpr hz) A h
  rw [NumberField.mulHeight_eq hp]
  change Real.log ((∏ w : InfinitePlace K, mx (fun z => w z) A ^ w.mult) *
    ∏ᶠ v : FinitePlace K, mx (fun z => v z) A) ≤ _
  rw [Real.log_mul (Finset.prod_ne_zero_iff.mpr fun w _ => (pow_pos (hI w) _).ne')
      (finprod_ne_zero fun v => (hF v).ne'),
    Real.log_prod (fun w _ => (pow_pos (hI w) _).ne'), Real.log_finprod hF]
  simp only [Real.log_pow]
  have hfin : ∑ᶠ v : FinitePlace K, Real.log (mx (fun z => v z) A) =
      ∑ᶠ v : Pl K, Real.log (nuF v (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) (1 : AutomorphicRepresentationsGL.GA K (Fin N)).2) A) := by
    rw [← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
    refine finsum_congr fun v => ?_
    rw [Prod.snd_one, map_one, nuF_one_eq_maxPluckerCoord]
  have hinf := inf_part A h
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hinf
  rw [hfin, degB]
  simp only [Prod.fst_one, Prod.snd_one, Pi.one_apply] at hinf ⊢
  linarith
end PluckerMaximum
end C
end TwistedTraceFormula
end
end
section
open NumberField Matrix Module Height
open TwistedTraceFormula.C.PluckerMaximum
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C

theorem PluckerMaximum.basis_of_rank (K : Type) [Field K] {N k : ℕ} (W : Submodule K (Fin N → K))
    (hk : finrank K W = k) :
    ∃ b : Fin k → Fin N → K, LinearIndependent K b ∧ Submodule.span K (Set.range b) = W := by
  let b : Fin k → Fin N → K := fun j => ((Module.finBasis K W (Fin.cast hk.symm j) : W) : Fin N → K)
  refine ⟨b, ?_, ?_⟩
  · have h := (Module.finBasis K W).linearIndependent.map' W.subtype (Submodule.ker_subtype W)
    exact h.comp _ (Fin.cast_injective _)
  · have hr : Set.range b = W.subtype '' Set.range (Module.finBasis K W) := by
      ext y
      constructor
      · rintro ⟨j, rfl⟩; exact ⟨_, ⟨_, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        exact ⟨Fin.cast hk i, by simp [b]⟩
    rw [hr, Submodule.span_image, Basis.span_eq, Submodule.map_subtype_top]

theorem finite_setOf_finrank_eq_and_le_deg (h1 : DegreeInvariance) : ∀ (K : Type) [Field K] [NumberField K] (N : ℕ) (x : AutomorphicRepresentationsGL.GA K (Fin N))
    (k : ℕ) (c : ℝ), {W : Submodule K (Fin N → K) | finrank K W = k ∧ c ≤ deg x W}.Finite := by
  intro K _ _ N x k c
  classical
  set c' := c - k * lip x⁻¹
  have hsub : {W : Submodule K (Fin N → K) | finrank K W = k ∧ c ≤ deg x W} ⊆
      {W | finrank K W = k ∧ c' ≤ deg 1 W} := by
    rintro W ⟨hk, hc⟩
    refine ⟨hk, ?_⟩
    have := (h1 K N x).2.2.2.1 x⁻¹ W
    rw [mul_inv_cancel, hk] at this
    simp only [c']; linarith
  refine Set.Finite.subset ?_ hsub
  have hb : ∀ W : Submodule K (Fin N → K), finrank K W = k → ∃ A : Matrix (Fin N) (Fin k) K,
      LinearIndependent K (cols A) ∧ Submodule.span K (Set.range (cols A)) = W ∧
        degB 1 A = deg 1 W := by
    intro W hk
    obtain ⟨b, hli, hsp⟩ := PluckerMaximum.basis_of_rank K W hk
    exact ⟨columnMatrix₄ b, hli, hsp, (h1 K N 1).1 W k b hli hsp⟩
  choose F hF using hb
  let G : Submodule K (Fin N → K) → (Fin k → Fin N) → K := fun W =>
    if h : finrank K W = k then nrm (pl (F W h)) else 0
  set B := Real.exp (-c' + Fintype.card (InfinitePlace K) * Real.log k.factorial)
  refine Set.Finite.of_finite_image (f := G) ((finite_one_le (K := K) (ι := Fin k → Fin N) B).subset ?_) ?_
  · rintro _ ⟨W, ⟨hk, hc⟩, rfl⟩
    obtain ⟨hli, hsp, hdeg⟩ := hF W hk
    have hne := exists_plucker_ne_zero _ hli
    simp only [G, dif_pos hk]
    refine ⟨nrm_one _ hne, ?_⟩
    rw [nrm_height _ hne]
    have hl := log_mulHeight_plucker_le_neg_basisDegree (F W hk) hne
    rw [hdeg] at hl
    rw [← Real.exp_log (mulHeight_pos (pl (F W hk)))]
    exact Real.exp_le_exp.mpr (by linarith)
  · rintro W ⟨hk, _⟩ W' ⟨hk', _⟩ e
    simp only [G, dif_pos hk, dif_pos hk'] at e
    obtain ⟨hli, hsp, -⟩ := hF W hk
    obtain ⟨hli', hsp', -⟩ := hF W' hk'
    obtain ⟨a, ha, hpa⟩ := eq_smul_of_nrm _ _ (exists_plucker_ne_zero _ hli) (exists_plucker_ne_zero _ hli') e
    rw [← hsp, ← hsp']
    exact span_eq _ _ a ha hpa (exists_plucker_ne_zero _ hli')

end C
end TwistedTraceFormula

end
end
section
open NumberField Matrix Module Finset Filter
open AdelicSymplecticBasics (Pl Fv toV)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.C.MinorNorms
open TwistedTraceFormula.C
variable {K : Type} [Field K] [NumberField K] {N k : ℕ}
def HasNonzeroMaximalMinor {R : Type} [CommRing R] (b : Matrix (Fin N) (Fin k) R) : Prop := ∃ s : Fin k → Fin N, (b.submatrix s id).det ≠ 0
theorem nz_map {F : Type} [Field F] (φ : K →+* F) {b : Matrix (Fin N) (Fin k) K} (hb : HasNonzeroMaximalMinor b) : HasNonzeroMaximalMinor (b.map φ) := by
  obtain ⟨s, hs⟩ := hb
  refine ⟨s, ?_⟩
  show ((b.submatrix s id).map φ).det ≠ 0
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact (map_ne_zero φ).2 hs
theorem nuR_eq_gramDet (w : AutomorphicRepresentationsGL.RP K) (g : GL (Fin N) ℝ) (b : Matrix (Fin N) (Fin k) K) :
    nuR w g b = auxiliaryConstruction₅ ((g⁻¹).val * b.map (AutomorphicRepresentationsGL.reE w)) := by
  have := gram_eq (𝕜 := ℝ) ((g⁻¹).val * b.map (AutomorphicRepresentationsGL.reE w))
  rw [conjTranspose_eq_transpose_of_trivial] at this
  exact this
theorem nuC_eq_gramDet (w : AutomorphicRepresentationsGL.CP K) (g : GL (Fin N) ℂ) (b : Matrix (Fin N) (Fin k) K) :
    nuC w g b = auxiliaryConstruction₅ ((g⁻¹).val * b.map (AutomorphicRepresentationsGL.coE w)) := by
  unfold nuC; rw [gram_eq]; simp
theorem nuF_eq_maxMinorNorm (v : Pl K) (g : GL (Fin N) (Fv K v)) (b : Matrix (Fin N) (Fin k) K) :
    nuF v g b = muF ((g⁻¹).val * b.map (toV v)) := rfl
theorem norm_apply_le_maxEntryNorm {R : Type} [NormedRing R] {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n R) (a : m) (b : n) :
    ‖A a b‖ ≤ mxE A := le_ciSup (f := fun p : m × n => ‖A p.1 p.2‖) (Finite.bddAbove_range _) (a, b)
theorem maxEntryNorm_nonneg₂ {R : Type} [NormedRing R] {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n R) :
    0 ≤ mxE A := Real.iSup_nonneg fun _ => norm_nonneg _
theorem le_exp_max_zero_log (t : ℝ) (ht : 0 ≤ t) : t ≤ Real.exp (max 0 (Real.log t)) := by
  rcases ht.lt_or_eq with h | h
  · calc t = Real.exp (Real.log t) := (Real.exp_log h).symm
      _ ≤ _ := Real.exp_le_exp.2 (le_max_right _ _)
  · rw [← h]; exact (Real.exp_pos _).le
section arch
variable {𝕜 : Type} [RCLike 𝕜]
theorem gramDet_inv_mul_pos (g : GL (Fin N) 𝕜) (B : Matrix (Fin N) (Fin k) 𝕜) (hB : HasNonzeroMaximalMinor B) : 0 < auxiliaryConstruction₅ ((g⁻¹).val * B) := by
  obtain ⟨s, hs⟩ := hB
  have h1 := gramDet_pos_of_minor_ne_zero B s hs
  have h2 := gramDet_mul_le₂ ((g⁻¹).val * B) g.val (mxE g.val) (maxEntryNorm_nonneg₂ _) (norm_apply_le_maxEntryNorm _)
  rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul] at h2
  rcases (gramDet_nonneg ((g⁻¹).val * B)).lt_or_eq with h | h
  · exact h
  · rw [← h, mul_zero] at h2; linarith
theorem lipschitz_log_gramDet_mul_inv_le (g z : GL (Fin N) 𝕜) (B : Matrix (Fin N) (Fin k) 𝕜) (hB : HasNonzeroMaximalMinor B) :
    Real.log (auxiliaryConstruction₅ (((g * z)⁻¹).val * B)) ≤
      Real.log (auxiliaryConstruction₅ ((g⁻¹).val * B)) + 2 * k * max 0 (Real.log (N * mxE ((z⁻¹).val))) := by
  have e : ((g * z)⁻¹).val * B = (z⁻¹).val * ((g⁻¹).val * B) := by
    rw [_root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]
  have hp := gramDet_inv_mul_pos g B hB
  have hp' := gramDet_inv_mul_pos (g * z) B hB
  rw [e] at hp' ⊢
  set m := max 0 (Real.log (N * mxE ((z⁻¹).val)))
  have hm : (N : ℝ) * mxE ((z⁻¹).val) ≤ Real.exp m := le_exp_max_zero_log _ (by have := maxEntryNorm_nonneg₂ ((z⁻¹).val); positivity)
  have h := gramDet_mul_le₂ ((g⁻¹).val * B) (z⁻¹).val _ (maxEntryNorm_nonneg₂ _) (norm_apply_le_maxEntryNorm _)
  have h' : auxiliaryConstruction₅ ((z⁻¹).val * ((g⁻¹).val * B)) ≤ Real.exp (2 * k * m) * auxiliaryConstruction₅ ((g⁻¹).val * B) := by
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hp.le)
    rw [show 2 * (k : ℝ) * m = ((2 * k : ℕ) : ℝ) * m by push_cast; ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by have := maxEntryNorm_nonneg₂ ((z⁻¹).val); positivity) hm _
  calc _ ≤ Real.log (Real.exp (2 * k * m) * auxiliaryConstruction₅ ((g⁻¹).val * B)) := Real.log_le_log hp' h'
    _ = _ := by rw [Real.log_mul (Real.exp_pos _).ne' hp.ne', Real.log_exp]; ring
theorem grm_mul_of_mem_KU {u : GL (Fin N) 𝕜} (hu : u ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact 𝕜 (Fin N)) :
    ∀ k (A : Matrix (Fin N) (Fin k) 𝕜), auxiliaryConstruction₅ (u.val * A) = auxiliaryConstruction₅ A := by
  induction hu using Subgroup.closure_induction with
  | mem u hu => intro k A; exact gramDet_unitary_mul A _ hu
  | one => intro k A; simp
  | mul u v _ _ hu hv => intro k A; rw [Units.val_mul, Matrix.mul_assoc, hu, hv]
  | inv u _ hu =>
    intro k A
    have := hu k ((u⁻¹).val * A)
    rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul] at this; exact this.symm
end arch
section fin
variable {F : Type} [NormedField F] [IsUltrametricDist F]
theorem maxMinorNorm_inv_mul_pos (g : GL (Fin N) F) (B : Matrix (Fin N) (Fin k) F) (hB : HasNonzeroMaximalMinor B) : 0 < muF ((g⁻¹).val * B) := by
  obtain ⟨s, hs⟩ := hB
  have h1 := maxMinorNorm_pos B s hs
  have h2 := maxMinorNorm_mul_le ((g⁻¹).val * B) g.val (mxE g.val) (maxEntryNorm_nonneg₂ _) (norm_apply_le_maxEntryNorm _)
  rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul] at h2
  rcases (maxMinorNorm_nonneg ((g⁻¹).val * B)).lt_or_eq with h | h
  · exact h
  · rw [← h, mul_zero] at h2; linarith
theorem lipschitz_log_maxMinorNorm_mul_inv_le (g z : GL (Fin N) F) (B : Matrix (Fin N) (Fin k) F) (hB : HasNonzeroMaximalMinor B) :
    Real.log (muF (((g * z)⁻¹).val * B)) ≤
      Real.log (muF ((g⁻¹).val * B)) + k * max 0 (Real.log (mxE ((z⁻¹).val))) := by
  have e : ((g * z)⁻¹).val * B = (z⁻¹).val * ((g⁻¹).val * B) := by
    rw [_root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]
  have hp := maxMinorNorm_inv_mul_pos g B hB
  have hp' := maxMinorNorm_inv_mul_pos (g * z) B hB
  rw [e] at hp' ⊢
  set m := max 0 (Real.log (mxE ((z⁻¹).val)))
  have hm : mxE ((z⁻¹).val) ≤ Real.exp m := le_exp_max_zero_log _ (maxEntryNorm_nonneg₂ _)
  have h := maxMinorNorm_mul_le ((g⁻¹).val * B) (z⁻¹).val _ (maxEntryNorm_nonneg₂ _) (norm_apply_le_maxEntryNorm _)
  have h' : muF ((z⁻¹).val * ((g⁻¹).val * B)) ≤ Real.exp (k * m) * muF ((g⁻¹).val * B) := by
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hp.le)
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (maxEntryNorm_nonneg₂ _) hm _
  calc _ ≤ Real.log (Real.exp (k * m) * muF ((g⁻¹).val * B)) := Real.log_le_log hp' h'
    _ = _ := by rw [Real.log_mul (Real.exp_pos _).ne' hp.ne', Real.log_exp]; ring
end fin
theorem muF_integralGLSubgroup {v : Pl K} {u : GL (Fin N) (Fv K v)} (hu : u ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin N)) :
    ∀ k (A : Matrix (Fin N) (Fin k) (Fv K v)), muF (u.val * A) = muF A := by
  induction hu using Subgroup.closure_induction with
  | mem u hu =>
    intro k A
    apply le_antisymm
    · simpa using maxMinorNorm_mul_le A u.val 1 zero_le_one hu.1
    · have := maxMinorNorm_mul_le (u.val * A) (u⁻¹).val 1 zero_le_one hu.2
      rwa [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul, one_pow, one_mul] at this
  | one => intro k A; simp
  | mul u v _ _ hu hv => intro k A; rw [Units.val_mul, Matrix.mul_assoc, hu, hv]
  | inv u _ hu =>
    intro k A
    have := hu k ((u⁻¹).val * A)
    rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul] at this; exact this.symm
theorem eventually_norm_toV_le_one (a : K) : ∀ᶠ v in cofinite, ‖toV v a‖ ≤ 1 := AutomorphicRepresentationsGL.ev_int (algebraMap K (AutomorphicRepresentationsGL.FiniteAdeles₄ K) a)
theorem eventually_norm_toV_eq_one (a : K) (ha : a ≠ 0) : ∀ᶠ v in cofinite, ‖toV v a‖ = 1 := by
  filter_upwards [eventually_norm_toV_le_one a, eventually_norm_toV_le_one a⁻¹] with v h1 h2
  have : ‖toV v a‖ * ‖toV v a⁻¹‖ = 1 := by rw [← norm_mul, ← map_mul, mul_inv_cancel₀ ha, map_one, norm_one]
  refine le_antisymm h1 ?_
  nlinarith [norm_nonneg (toV v a), norm_nonneg (toV v a⁻¹)]
theorem GL_int (x : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) :
    ∀ᶠ v in cofinite, ∀ a b, ‖((GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) x).val) a b‖ ≤ 1 := by
  simp only [Filter.eventually_all]; intro a b; exact AutomorphicRepresentationsGL.ev_int _
theorem GL_int' (x : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) :
    ∀ᶠ v in cofinite, ∀ a b, ‖(((GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) x)⁻¹).val) a b‖ ≤ 1 := by
  filter_upwards [GL_int x⁻¹] with v h
  rwa [map_inv] at h
theorem finite_support_log_nuF (x : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) (b : Matrix (Fin N) (Fin k) K) (hb : HasNonzeroMaximalMinor b) :
    (Function.support fun v : Pl K => Real.log (nuF v (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) x) b)).Finite := by
  obtain ⟨s0, hs0⟩ := hb
  have h : ∀ᶠ v in cofinite, nuF v (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) x) b = 1 := by
    have ht : ∀ᶠ v in cofinite, ∀ t : Fin k → Fin N, ‖toV v (b.submatrix t id).det‖ ≤ 1 :=
      Filter.eventually_all.2 fun t => eventually_norm_toV_le_one _
    filter_upwards [GL_int x, GL_int' x, ht, eventually_norm_toV_eq_one _ hs0] with v h1 h2 ht h0
    set g := GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) x
    set B := b.map (toV v)
    have hB : ∀ t, (B.submatrix t id).det = toV v (b.submatrix t id).det := fun t => by
      rw [RingHom.map_det]; rfl
    have e1 : muF B = 1 := le_antisymm (maxMinorNorm_le _ _ zero_le_one fun t => by rw [hB]; exact ht t)
      (by simpa [hB, h0] using norm_minor_le_maxMinorNorm B s0)
    rw [nuF_eq_maxMinorNorm]
    apply le_antisymm
    · calc muF ((g⁻¹).val * B) ≤ 1 ^ k * muF B := maxMinorNorm_mul_le _ _ 1 zero_le_one h2
        _ = 1 := by rw [e1, one_pow, one_mul]
    · calc (1 : ℝ) = muF (g.val * ((g⁻¹).val * B)) := by rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul, e1]
        _ ≤ 1 ^ k * muF ((g⁻¹).val * B) := maxMinorNorm_mul_le _ _ 1 zero_le_one h1
        _ = _ := by rw [one_pow, one_mul]
  refine (Filter.eventually_cofinite.1 h).subset fun v hv => ?_
  intro h'; exact hv (by simp only [h', Real.log_one])
theorem lipschitz_finite_support_posLog_maxEntryNorm_inv (z : GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) :
    (Function.support fun v : Pl K => max 0 (Real.log (mxE ((GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) z)⁻¹).val))).Finite := by
  refine (Filter.eventually_cofinite.1 ((GL_int' z).mono fun v h => ?_)).subset fun v hv => hv
  have : mxE ((GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) z)⁻¹).val ≤ 1 := Real.iSup_le (fun p => h p.1 p.2) zero_le_one
  exact max_eq_left (Real.log_nonpos (maxEntryNorm_nonneg₂ _) this)
end TwistedTraceFormula.C.MinorNorms
end
end
section
open NumberField Matrix Module Finset Filter
open AdelicSymplecticBasics (Pl Fv toV)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.C.MinorNorms
open TwistedTraceFormula.C
variable {K : Type} [Field K] [NumberField K] {N k : ℕ}
theorem fs_le {f g h : Pl K → ℝ} (hf : (Function.support f).Finite) (hg : (Function.support g).Finite)
    (hh : (Function.support h).Finite) (c : ℝ) (H : ∀ v, f v ≤ g v + c * h v) :
    ∑ᶠ v, f v ≤ ∑ᶠ v, g v + c * ∑ᶠ v, h v := by
  classical
  set T := (hf.union (hg.union hh)).toFinset
  rw [finsum_eq_sum_of_support_subset f (s := T) (by intro v hv; simp [T, hv]),
    finsum_eq_sum_of_support_subset g (s := T) (by intro v hv; simp [T, hv]),
    finsum_eq_sum_of_support_subset h (s := T) (by intro v hv; simp [T, hv]), mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun v _ => H v
theorem log_ideleNorm_eq_sum (u : AutomorphicRepresentationsGL.IdeleGroup₃ K) : Real.log (AutomorphicRepresentationsGL.abI u) = ∑ w, Real.log |(u.1.1 w : ℝ)| +
    ∑ w, 2 * Real.log ‖(u.1.2 w : ℂ)‖ + ∑ᶠ v, Real.log ‖AutomorphicRepresentationsGL.ev v u.2.val‖ := by
  have h1 : ∀ w, 0 < |(u.1.1 w : ℝ)| := fun w => abs_pos.2 (u.1.1 w).ne_zero
  have h2 : ∀ w : AutomorphicRepresentationsGL.CP K, 0 < ‖(u.1.2 w : ℂ)‖ := fun w => norm_pos_iff.2 (u.1.2 w).ne_zero
  have h3 : ∀ v, 0 < ‖AutomorphicRepresentationsGL.ev v u.2.val‖ := fun v => norm_pos_iff.2 (u.2.isUnit.map (AutomorphicRepresentationsGL.ev v)).ne_zero
  have hA : 0 < ∏ w, |(u.1.1 w : ℝ)| := prod_pos fun w _ => h1 w
  have hB : 0 < ∏ w, ‖(u.1.2 w : ℂ)‖ ^ 2 := prod_pos fun w _ => pow_pos (h2 w) 2
  have hC : 0 < ∏ᶠ v, ‖AutomorphicRepresentationsGL.ev v u.2.val‖ := by
    have := AutomorphicRepresentationsGL.ideleNorm_pos₂ u
    unfold AutomorphicRepresentationsGL.abI at this
    exact pos_of_mul_pos_right this (mul_pos hA hB).le
  unfold AutomorphicRepresentationsGL.abI
  rw [Real.log_mul (mul_pos hA hB).ne' hC.ne', Real.log_mul hA.ne' hB.ne', Real.log_prod (fun w _ => (h1 w).ne'),
    Real.log_prod (fun w _ => (pow_pos (h2 w) 2).ne'), Real.log_finprod h3]
  simp only [Real.log_pow]; push_cast; rfl
theorem finite_support_log_norm_toV (d : K) (hd : d ≠ 0) : (Function.support fun v : Pl K => Real.log ‖toV v d‖).Finite :=
  (eventually_cofinite.1 ((eventually_norm_toV_eq_one d hd).mono fun v h =>
    (by rw [h, Real.log_one] : Real.log ‖toV v d‖ = 0))).subset fun v hv => hv
theorem prodF (d : K) (hd : d ≠ 0) : ∑ w : AutomorphicRepresentationsGL.RP K, Real.log |AutomorphicRepresentationsGL.reE w d| +
    ∑ w : AutomorphicRepresentationsGL.CP K, 2 * Real.log ‖AutomorphicRepresentationsGL.coE w d‖ + ∑ᶠ v, Real.log ‖toV v d‖ = 0 := by
  have := log_ideleNorm_eq_sum (AutomorphicRepresentationsGL.principalIdele₂ K (Units.mk0 d hd))
  rw [AutomorphicRepresentationsGL.ideleNorm_principal_eq_one, Real.log_one] at this
  exact this.symm
section mulP
variable {𝕜 : Type} [RCLike 𝕜]
theorem log_gramDet_inv_mul_map_mul (φ : K →+* 𝕜) (g : GL (Fin N) 𝕜) (E : Matrix (Fin N) (Fin k) K) (P : Matrix (Fin k) (Fin k) K)
    (hE : HasNonzeroMaximalMinor E) (hP : P.det ≠ 0) : Real.log (auxiliaryConstruction₅ ((g⁻¹).val * (E * P).map φ)) =
      2 * Real.log ‖φ P.det‖ + Real.log (auxiliaryConstruction₅ ((g⁻¹).val * E.map φ)) := by
  rw [Matrix.map_mul, ← Matrix.mul_assoc, gramDet_mul_right, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    Real.log_mul (pow_pos (norm_pos_iff.2 ((map_ne_zero φ).2 hP)) 2).ne' (gramDet_inv_mul_pos g _ (nz_map φ hE)).ne',
    Real.log_pow]
  push_cast; ring
end mulP
theorem log_nuF_mul_right (v : Pl K) (g : GL (Fin N) (Fv K v)) (E : Matrix (Fin N) (Fin k) K) (P : Matrix (Fin k) (Fin k) K)
    (hE : HasNonzeroMaximalMinor E) (hP : P.det ≠ 0) : Real.log (nuF v g (E * P)) = Real.log ‖toV v P.det‖ + Real.log (nuF v g E) := by
  rw [nuF_eq_maxMinorNorm, nuF_eq_maxMinorNorm, Matrix.map_mul, ← Matrix.mul_assoc, maxMinorNorm_mul_right, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    Real.log_mul (norm_pos_iff.2 ((map_ne_zero _).2 hP)).ne' (maxMinorNorm_inv_mul_pos g _ (nz_map _ hE)).ne']
theorem basisDegree_mul_right_of_det_ne_zero (x : AutomorphicRepresentationsGL.GA K (Fin N)) (E : Matrix (Fin N) (Fin k) K) (P : Matrix (Fin k) (Fin k) K)
    (hE : HasNonzeroMaximalMinor E) (hP : P.det ≠ 0) : degB x (E * P) = degB x E := by
  have hR : ∀ w, Real.log (nuR w (x.1.1 w) (E * P)) / 2 = Real.log |AutomorphicRepresentationsGL.reE w P.det| + Real.log (nuR w (x.1.1 w) E) / 2 := by
    intro w; rw [nuR_eq_gramDet, nuR_eq_gramDet, log_gramDet_inv_mul_map_mul _ _ _ _ hE hP, Real.norm_eq_abs]; ring
  have hC : ∀ w, Real.log (nuC w (x.1.2 w) (E * P)) = 2 * Real.log ‖AutomorphicRepresentationsGL.coE w P.det‖ + Real.log (nuC w (x.1.2 w) E) := by
    intro w; rw [nuC_eq_gramDet, nuC_eq_gramDet, log_gramDet_inv_mul_map_mul _ _ _ _ hE hP]
  have hF : ∑ᶠ v, Real.log (nuF v (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) x.2) (E * P)) =
      ∑ᶠ v, Real.log ‖toV v P.det‖ + ∑ᶠ v, Real.log (nuF v (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) x.2) E) := by
    rw [← finsum_add_distrib (finite_support_log_norm_toV _ hP) (finite_support_log_nuF _ _ hE)]
    exact finsum_congr fun v => log_nuF_mul_right _ _ _ _ hE hP
  have h0 := prodF _ hP
  unfold degB
  simp only [hR, hC, sum_add_distrib, hF]
  linarith
end TwistedTraceFormula.C.MinorNorms
end
end
section
open NumberField Matrix Module Finset Filter
open AdelicSymplecticBasics (Pl Fv toV)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.C.MinorNorms
open TwistedTraceFormula.C
variable {K : Type} [Field K] [NumberField K] {N k : ℕ}
theorem inv_left {R F : Type} [CommRing R] [CommRing F] (φ : R →+* F) (γ : GL (Fin N) R) (g : GL (Fin N) F)
    (B : Matrix (Fin N) (Fin k) R) :
    ((GeneralLinearGroup.map φ γ * g)⁻¹).val * (γ.val * B).map φ = (g⁻¹).val * B.map φ := by
  have h : ((GeneralLinearGroup.map φ γ)⁻¹).val * γ.val.map φ = 1 := by
    rw [← map_inv]
    show (γ⁻¹).val.map φ * γ.val.map φ = 1
    rw [← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero φ) (map_one φ)]
  rw [_root_.mul_inv_rev, Units.val_mul, Matrix.map_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc ((GeneralLinearGroup.map φ γ)⁻¹).val, h, Matrix.one_mul]
theorem basisDegree_rational_mul (γ : GL (Fin N) K) (x : AutomorphicRepresentationsGL.GA K (Fin N)) (B : Matrix (Fin N) (Fin k) K) :
    degB (AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ γ * x) (γ.val * B) = degB x B := by
  have hF : ∀ v : Pl K, GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) (AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ γ * x).2 =
      GeneralLinearGroup.map (toV v) γ * GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) x.2 := by
    intro v
    rw [show (AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ γ * x).2 = GeneralLinearGroup.map (algebraMap K (AutomorphicRepresentationsGL.FiniteAdeles₄ K)) γ * x.2 from rfl, map_mul]
    rfl
  have e1 : ∀ w, nuR w ((AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ γ * x).1.1 w) (γ.val * B) = nuR w (x.1.1 w) B := fun w => by
    rw [nuR_eq_gramDet, nuR_eq_gramDet]; exact congrArg auxiliaryConstruction₅ (inv_left (AutomorphicRepresentationsGL.reE w) γ (x.1.1 w) B)
  have e2 : ∀ w, nuC w ((AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ γ * x).1.2 w) (γ.val * B) = nuC w (x.1.2 w) B := fun w => by
    rw [nuC_eq_gramDet, nuC_eq_gramDet]; exact congrArg auxiliaryConstruction₅ (inv_left (AutomorphicRepresentationsGL.coE w) γ (x.1.2 w) B)
  have e3 : ∀ v, nuF v (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) (AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ γ * x).2) (γ.val * B) =
      nuF v (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) x.2) B := fun v => by
    rw [hF v, nuF_eq_maxMinorNorm, nuF_eq_maxMinorNorm, inv_left]
  unfold degB
  simp only [e1, e2, e3]
theorem basisDegree_mul_of_mem_KA {u : AutomorphicRepresentationsGL.GA K (Fin N)} (hu : u ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic K N) :
    ∀ (x : AutomorphicRepresentationsGL.GA K (Fin N)) (k : ℕ) (B : Matrix (Fin N) (Fin k) K), degB (x * u) B = degB x B := by
  induction hu using Subgroup.closure_induction with
  | mem u hu =>
    intro x k B
    obtain ⟨hR, hC, hF⟩ := hu
    have e1 : ∀ w, nuR w ((x * u).1.1 w) B = nuR w (x.1.1 w) B := fun w => by
      rw [nuR_eq_gramDet, nuR_eq_gramDet, show (x * u).1.1 w = x.1.1 w * u.1.1 w from rfl, _root_.mul_inv_rev, Units.val_mul,
        Matrix.mul_assoc]
      exact grm_mul_of_mem_KU (inv_mem (hR w)) _ _
    have e2 : ∀ w, nuC w ((x * u).1.2 w) B = nuC w (x.1.2 w) B := fun w => by
      rw [nuC_eq_gramDet, nuC_eq_gramDet, show (x * u).1.2 w = x.1.2 w * u.1.2 w from rfl, _root_.mul_inv_rev, Units.val_mul,
        Matrix.mul_assoc]
      exact grm_mul_of_mem_KU (inv_mem (hC w)) _ _
    have e3 : ∀ v, nuF v (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) (x * u).2) B = nuF v (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) x.2) B :=
      fun v => by
      rw [show (x * u).2 = x.2 * u.2 from rfl, map_mul, nuF_eq_maxMinorNorm, nuF_eq_maxMinorNorm, _root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc]
      exact muF_integralGLSubgroup (inv_mem (hF v)) _ _
    unfold degB; simp only [e1, e2, e3]
  | one => intro x k B; rw [mul_one]
  | mul u v _ _ hu hv => intro x k B; rw [← mul_assoc, hv, hu]
  | inv u _ hu => intro x k B; have := hu (x * u⁻¹) k B; rw [inv_mul_cancel_right] at this; exact this.symm
theorem basisDegree_sub_mul_lip_le (x z : AutomorphicRepresentationsGL.GA K (Fin N)) (B : Matrix (Fin N) (Fin k) K) (hB : HasNonzeroMaximalMinor B) :
    degB x B - k * lip z ≤ degB (x * z) B := by
  have e1 : ∀ w, Real.log (nuR w ((x * z).1.1 w) B) / 2 ≤
      Real.log (nuR w (x.1.1 w) B) / 2 + k * max 0 (Real.log (N * mxE ((z.1.1 w)⁻¹).val)) := fun w => by
    have := lipschitz_log_gramDet_mul_inv_le (x.1.1 w) (z.1.1 w) _ (nz_map (AutomorphicRepresentationsGL.reE w) hB)
    rw [nuR_eq_gramDet, nuR_eq_gramDet]; change Real.log (auxiliaryConstruction₅ (((x.1.1 w * z.1.1 w)⁻¹).val * _)) / 2 ≤ _; linarith
  have e2 : ∀ w, Real.log (nuC w ((x * z).1.2 w) B) ≤
      Real.log (nuC w (x.1.2 w) B) + k * (2 * max 0 (Real.log (N * mxE ((z.1.2 w)⁻¹).val))) := fun w => by
    have := lipschitz_log_gramDet_mul_inv_le (x.1.2 w) (z.1.2 w) _ (nz_map (AutomorphicRepresentationsGL.coE w) hB)
    rw [nuC_eq_gramDet, nuC_eq_gramDet]; change Real.log (auxiliaryConstruction₅ (((x.1.2 w * z.1.2 w)⁻¹).val * _)) ≤ _; linarith
  have e3 : ∀ v, Real.log (nuF v (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) (x * z).2) B) ≤
      Real.log (nuF v (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) x.2) B) +
        k * max 0 (Real.log (mxE ((GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) z.2)⁻¹).val)) := fun v => by
    rw [show (x * z).2 = x.2 * z.2 from rfl, map_mul, nuF_eq_maxMinorNorm, nuF_eq_maxMinorNorm]; exact lipschitz_log_maxMinorNorm_mul_inv_le _ _ _ (nz_map _ hB)
  have hF := fs_le (finite_support_log_nuF (x * z).2 B hB) (finite_support_log_nuF x.2 B hB) (lipschitz_finite_support_posLog_maxEntryNorm_inv z.2) k e3
  have sR := sum_le_sum fun w (_ : w ∈ (univ : Finset (AutomorphicRepresentationsGL.RP K))) => e1 w
  have sC := sum_le_sum fun w (_ : w ∈ (univ : Finset (AutomorphicRepresentationsGL.CP K))) => e2 w
  rw [sum_add_distrib, ← mul_sum] at sR sC
  unfold degB lip
  linarith
theorem lip_nonneg (z : AutomorphicRepresentationsGL.GA K (Fin N)) : 0 ≤ lip z := by
  unfold lip
  have h3 := finsum_nonneg (fun v : Pl K => le_max_left 0 (Real.log (mxE ((GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) z.2)⁻¹).val)))
  have h1 := sum_nonneg fun (w : AutomorphicRepresentationsGL.RP K) (_ : w ∈ univ) => le_max_left 0 (Real.log (N * mxE ((z.1.1 w)⁻¹).val))
  have h2 := sum_nonneg fun (w : AutomorphicRepresentationsGL.CP K) (_ : w ∈ univ) =>
    mul_nonneg zero_le_two (le_max_left 0 (Real.log (N * mxE ((z.1.2 w)⁻¹).val)))
  linarith
theorem gram_matrix_one {𝕜 : Type} [RCLike 𝕜] : auxiliaryConstruction₅ (1 : Matrix (Fin N) (Fin N) 𝕜) = 1 := by
  have := gram_eq (1 : Matrix (Fin N) (Fin N) 𝕜); simp at this; exact_mod_cast this.symm
theorem gramDet_eq_norm_det_sq {𝕜 : Type} [RCLike 𝕜] (M : Matrix (Fin N) (Fin N) 𝕜) : auxiliaryConstruction₅ M = ‖M.det‖ ^ 2 := by
  have := gramDet_mul_right (1 : Matrix (Fin N) (Fin N) 𝕜) M; rwa [Matrix.one_mul, gram_matrix_one, mul_one] at this
theorem log_det_inv {F : Type} [NormedField F] (g : GL (Fin N) F) : Real.log ‖(g⁻¹).val.det‖ = - Real.log ‖g.val.det‖ := by
  have h : ‖(g⁻¹).val.det‖ * ‖g.val.det‖ = 1 := by rw [← norm_mul, ← det_mul, Units.inv_mul, det_one, norm_one]
  have h1 : ‖(g⁻¹).val.det‖ ≠ 0 := fun h' => by rw [h', zero_mul] at h; exact zero_ne_one h
  have h2 : ‖g.val.det‖ ≠ 0 := fun h' => by rw [h', mul_zero] at h; exact zero_ne_one h
  have := Real.log_mul h1 h2; rw [h, Real.log_one] at this; linarith
theorem basisDegree_one_eq_log_ideleNorm_det (x : AutomorphicRepresentationsGL.GA K (Fin N)) : degB x (1 : Matrix (Fin N) (Fin N) K) = Real.log (AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet x)) := by
  have hm : ∀ {F : Type} [CommRing F] (φ : K →+* F), (1 : Matrix (Fin N) (Fin N) K).map φ = 1 :=
    fun φ => Matrix.map_one _ (map_zero φ) (map_one φ)
  have e1 : ∀ w, Real.log (nuR w (x.1.1 w) 1) / 2 = - Real.log |((AutomorphicRepresentationsGL.adelicDet x).1.1 w : ℝ)| := fun w => by
    rw [show ((AutomorphicRepresentationsGL.adelicDet x).1.1 w : ℝ) = (x.1.1 w).val.det from rfl, nuR_eq_gramDet, hm, Matrix.mul_one, gramDet_eq_norm_det_sq, Real.log_pow,
      log_det_inv, Real.norm_eq_abs]; push_cast; ring
  have e2 : ∀ w, Real.log (nuC w (x.1.2 w) 1) = - (2 * Real.log ‖((AutomorphicRepresentationsGL.adelicDet x).1.2 w : ℂ)‖) := fun w => by
    rw [show ((AutomorphicRepresentationsGL.adelicDet x).1.2 w : ℂ) = (x.1.2 w).val.det from rfl, nuC_eq_gramDet, hm, Matrix.mul_one, gramDet_eq_norm_det_sq, Real.log_pow,
      log_det_inv]; push_cast; ring
  have e3 : ∀ v, Real.log (nuF v (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) x.2) 1) = - Real.log ‖AutomorphicRepresentationsGL.ev v (AutomorphicRepresentationsGL.adelicDet x).2.val‖ :=
    fun v => by
    rw [show AutomorphicRepresentationsGL.ev v (AutomorphicRepresentationsGL.adelicDet x).2.val = (GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev v) x.2).val.det from RingHom.map_det _ _,
      nuF_eq_maxMinorNorm, hm, Matrix.mul_one, maxMinorNorm_eq_norm_det, log_det_inv]
  unfold degB
  simp only [e1, e2, e3, sum_neg_distrib, finsum_neg_distrib, log_ideleNorm_eq_sum]
  ring
end TwistedTraceFormula.C.MinorNorms
end
end
section
open NumberField Matrix Module Finset
open AdelicSymplecticBasics (Pl Fv toV)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.C
namespace MinorNorms
variable {K : Type} [Field K] [NumberField K] {N k : ℕ}
theorem hasNonzeroMaximalMinor_columnMatrix {b : Fin k → Fin N → K} (hb : LinearIndependent K b) : HasNonzeroMaximalMinor (columnMatrix₄ b) := by
  have hinj : LinearMap.ker (Matrix.toLin' (columnMatrix₄ b)) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc
    have : ∑ j, c j • b j = 0 := by
      rw [← hc]; ext a; simp [Matrix.toLin'_apply, mulVec, dotProduct, columnMatrix₄, mul_comm]
    exact funext (Fintype.linearIndependent_iff.1 hb c this)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ hinj
  have hL : LinearMap.toMatrix' g * columnMatrix₄ b = 1 := by
    rw [← LinearMap.toMatrix'_toLin' (columnMatrix₄ b), ← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id]
  by_contra h
  simp only [HasNonzeroMaximalMinor, not_exists, not_not] at h
  have := congrArg det hL
  rw [det_one, ← det_transpose, transpose_mul, cb, Finset.sum_eq_zero] at this
  · exact zero_ne_one this
  · intro f _
    rw [show (columnMatrix₄ b)ᵀ.submatrix id f = ((columnMatrix₄ b).submatrix f id)ᵀ from rfl, det_transpose, h f, mul_zero]
theorem span_basis (W : Submodule K (Fin N → K)) :
    Submodule.span K (Set.range fun j => ((Module.finBasis K W j : W) : Fin N → K)) = W := by
  have := congrArg (Submodule.map W.subtype) (Module.finBasis K W).span_eq
  rw [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp] at this; exact this
theorem linearIndependent_coe_finBasis (W : Submodule K (Fin N → K)) :
    LinearIndependent K fun j => ((Module.finBasis K W j : W) : Fin N → K) :=
  (Module.finBasis K W).linearIndependent.map' W.subtype W.ker_subtype
theorem basisDegree_columnMatrix_eq_deg (x : AutomorphicRepresentationsGL.GA K (Fin N)) (W : Submodule K (Fin N → K)) (k : ℕ) (b : Fin k → Fin N → K)
    (hb : LinearIndependent K b) (hW : Submodule.span K (Set.range b) = W) : degB x (columnMatrix₄ b) = deg x W := by
  have hk : k = finrank K W := by rw [← hW, finrank_span_eq_card hb, Fintype.card_fin]
  subst hk
  set e := Module.finBasis K W
  have hmem : ∀ j, b j ∈ W := fun j => hW ▸ Submodule.subset_span ⟨j, rfl⟩
  set P : Matrix (Fin (finrank K W)) (Fin (finrank K W)) K := Matrix.of fun i j => e.repr ⟨b j, hmem j⟩ i
  have hEP : columnMatrix₄ b = columnMatrix₄ (fun j => (e j : Fin N → K)) * P := by
    ext a j
    have := congrArg (fun y : W => (y : Fin N → K) a) (e.sum_repr ⟨b j, hmem j⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [columnMatrix₄, mul_apply, P, Matrix.of_apply]
    rw [← this]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hE : HasNonzeroMaximalMinor (columnMatrix₄ fun j => (e j : Fin N → K)) := hasNonzeroMaximalMinor_columnMatrix (linearIndependent_coe_finBasis W)
  have hP : P.det ≠ 0 := by
    obtain ⟨s, hs⟩ := hasNonzeroMaximalMinor_columnMatrix hb
    rw [hEP, minor_mul_right] at hs; exact right_ne_zero_of_mul hs
  unfold deg; rw [hEP, basisDegree_mul_right_of_det_ne_zero x _ _ hE hP]
theorem deg_left (x : AutomorphicRepresentationsGL.GA K (Fin N)) (γ : GL (Fin N) K) (W : Submodule K (Fin N → K)) :
    deg (AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ γ * x) (W.map (Matrix.toLin' γ.val)) = deg x W := by
  set b := fun j => ((Module.finBasis K W j : W) : Fin N → K)
  have hker : LinearMap.ker (Matrix.toLin' γ.val) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro m hm
    rw [Matrix.toLin'_apply] at hm
    have := congrArg (fun y => (γ⁻¹).val *ᵥ y) hm
    simpa [Matrix.mulVec_mulVec, Units.inv_mul] using this
  have hli : LinearIndependent K (Matrix.toLin' γ.val ∘ b) := (linearIndependent_coe_finBasis W).map' _ hker
  have hsp : Submodule.span K (Set.range (Matrix.toLin' γ.val ∘ b)) = W.map (Matrix.toLin' γ.val) := by
    rw [Set.range_comp, ← Submodule.map_span, span_basis]
  have hc : columnMatrix₄ (Matrix.toLin' γ.val ∘ b) = γ.val * columnMatrix₄ b := by
    ext a j; simp [columnMatrix₄, Matrix.toLin'_apply, mulVec, dotProduct, mul_apply]
  rw [← basisDegree_columnMatrix_eq_deg _ _ _ _ hli hsp, hc, basisDegree_rational_mul]; rfl
end MinorNorms
open MinorNorms in
theorem deg1 : DegreeInvariance := by
  intro K _ _ N x
  refine ⟨fun W k b hb hW => basisDegree_columnMatrix_eq_deg x W k b hb hW, fun γ W => deg_left x γ W,
    fun u hu W => basisDegree_mul_of_mem_KA hu x _ _, fun z W => basisDegree_sub_mul_lip_le x z _ (hasNonzeroMaximalMinor_columnMatrix (linearIndependent_coe_finBasis W)), lip_nonneg x, ?_⟩
  have hc : columnMatrix₄ (⇑(Pi.basisFun K (Fin N))) = 1 := by
    ext a j; simp [columnMatrix₄, Pi.basisFun_apply, Pi.single_apply, one_apply]
  rw [← basisDegree_columnMatrix_eq_deg x ⊤ N _ (Pi.basisFun K (Fin N)).linearIndependent (Pi.basisFun K (Fin N)).span_eq, hc, basisDegree_one_eq_log_ideleNorm_det]
end TwistedTraceFormula.C
end
end
