import Gln.Functoriality.SmallRank.RealGroups.UnitaryExponents.PartialSums
import Gln.ForMathlib.Compatibility.Lemmas
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalBaseChange.IteratedInduction
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.SphericalFunctions
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.GindikinKarpelevich
import Gln.Functoriality.SmallRank.AutomorphicForms.ArthurClozel.InducedModules
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.CyclicVectors
section
open NumberField Matrix Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.UnitaryExponents
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.G LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanFlathFactors ShintaniLocalBaseChange

def UnitaryQuotientUniqueness : Prop := ∀ (n : ℕ) (a : Fin n → ℤ × ℂ) (M₁ M₂ : Submodule ℂ (GL (Fin n) ℂ → ℂ)), Antitone (fun l => (a l).2.re) →
  Tw M₁ → Tw M₂ → IsIrreducibleAdmissibleLieKModule M₁ → IsIrreducibleAdmissibleLieKModule M₂ → Maps (MonoidHom.id _) (ComplexPrincipalSeries a) M₁ → Maps (MonoidHom.id _) (ComplexPrincipalSeries a) M₂ →
    Maps (MonoidHom.id _) M₁ M₂

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem eqPar (hL : UnitaryQuotientUniqueness) [IsTotallyComplex K] (π₁ π₂ : Cusp K (Fin n)) (h : ∀ w, π₁.parC w = π₂.parC w) :
    RankinSelbergTheory.SameInf π₁ π₂ := by
  have : IsEmpty (RP K) := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩
  refine ⟨fun w => isEmptyElim w, fun w => ?_⟩
  obtain ⟨M₁, t1, i1, k1⟩ := coreC π₁ w
  obtain ⟨M₂, t2, i2, k2⟩ := coreC π₂ w
  obtain ⟨a, a1, ea, ma⟩ := (LocalHarmonicAnalysis.parC_jC_iff_eq π₁ w _).2 rfl
  obtain ⟨b, b1, eb, mb⟩ := (LocalHarmonicAnalysis.parC_jC_iff_eq π₂ w _).2 rfl
  rw [span_principalSeriesKFinite] at ma mb
  have ga : IsGK (PrincipalSeriesSubmodule₂ fun i => chC (a i).1 (a i).2) := span_principalSeriesKFinite (𝕜 := ℂ) _ ▸ isGK_span_prin
  have gb : IsGK (PrincipalSeriesSubmodule₂ fun i => chC (b i).1 (b i).2) := span_principalSeriesKFinite (𝕜 := ℂ) _ ▸ isGK_span_prin
  have m1 := (k1 _ ga).1 ma
  have m2 := reorder a b a1 b1 (ea.symm.trans ((h w).trans eb)) ((k2 _ gb).1 mb)
  have m12 := hL n a M₁ M₂ a1 t1 t2 i1 i2 m1 m2
  exact ⟨M₁, ⟨i1, (k1 M₁ i1.1).2 (maps_refl i1)⟩, ⟨i1, (k2 M₁ i1.1).2 m12⟩⟩

theorem inf_emb (π : Cusp K (Fin n)) (w : CP K) : π.inf w.1.embedding = pz (π.parC w) := by
  have hτ : InfinitePlace.mk w.1.embedding = w.1 := InfinitePlace.mk_embedding w.1
  have hc : ¬ (InfinitePlace.mk w.1.embedding).IsReal := by
    rw [hτ]; exact InfinitePlace.not_isReal_iff_isComplex.2 w.2
  unfold Cusp.inf
  rw [dif_neg hc, if_pos (by rw [hτ])]
  congr 2
  exact Subtype.ext hτ

theorem inf_conj (π : Cusp K (Fin n)) (w : CP K) :
    π.inf (ComplexEmbedding.conjugate w.1.embedding) = antiholomorphicExponents (π.parC w) := by
  have hτ : InfinitePlace.mk (ComplexEmbedding.conjugate w.1.embedding) = w.1 := by
    rw [InfinitePlace.mk_conjugate_eq]; exact InfinitePlace.mk_embedding w.1
  have hc : ¬ (InfinitePlace.mk (ComplexEmbedding.conjugate w.1.embedding)).IsReal := by
    rw [hτ]; exact InfinitePlace.not_isReal_iff_isComplex.2 w.2
  have ne : ComplexEmbedding.conjugate w.1.embedding ≠ (InfinitePlace.mk (ComplexEmbedding.conjugate w.1.embedding)).embedding := by
    rw [hτ]
    intro e
    exact (InfinitePlace.isComplex_iff.1 w.2) e
  unfold Cusp.inf
  rw [dif_neg hc, if_neg ne]
  congr 2
  exact Subtype.ext hτ

theorem par_mem (π : Cusp K (Fin n)) (w : CP K) : HasComplexParameter (jC w) π.1 (π.parC w) := (LocalHarmonicAnalysis.parC_jC_iff_eq π w _).2 rfl

theorem h2_of (hM : ArchimedeanComponentProperty) (hL : UnitaryQuotientUniqueness) : H2 := by
  intro K _ _ _ n π₁ π₂ u1 u2 hi
  refine eqPar hL π₁ π₂ fun w => ?_
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    obtain ⟨a, -, ea, -⟩ := par_mem π₁ w
    obtain ⟨b, -, eb, -⟩ := par_mem π₂ w
    rw [ea, eb]; simp
  exact AutomorphicRepresentationsGL.ArchimedeanBaseChange.characters_eq_of_exponents_eq_of_abs_re_lt_half ((hM K n π₁ h0 u1).2 w _ (par_mem π₁ w)) ((hM K n π₂ h0 u2).2 w _ (par_mem π₂ w))
    (by rw [← inf_emb, ← inf_emb, hi]) (by rw [← inf_conj, ← inf_conj, hi])

theorem h1_of (hM : ArchimedeanComponentProperty) (hL : UnitaryQuotientUniqueness) : H1 := fun K _ _ _ n π₁ π₂ u1 u2 hi _ => h2_of hM hL K n π₁ π₂ u1 u2 hi

theorem pair_dir {φ ψ : Multiset (ℤ × ℂ)} {n : ℕ} (bφ : ∀ a ∈ φ, |a.2.re| ≤ n / 2) (bψ : ∀ a ∈ ψ, |a.2.re| ≤ n / 2)
    (hp : pz φ = pz ψ) (hq : antiholomorphicExponents φ = antiholomorphicExponents ψ) (nd : (pz ψ).Nodup)
    (sp : ∀ p ∈ pz ψ, ∀ p' ∈ pz ψ, p ≠ p' → 2 * (n : ℝ) < |p.re - p'.re|) (y) (hy : y ∈ φ) : y ∈ ψ := by
  have py : y.2 + (y.1 : ℂ) / 2 ∈ pz ψ := hp ▸ Multiset.mem_map_of_mem _ hy
  have qy : y.2 - (y.1 : ℂ) / 2 ∈ antiholomorphicExponents ψ := hq ▸ Multiset.mem_map_of_mem _ hy
  obtain ⟨x, hx, ex⟩ := Multiset.mem_map.1 py
  obtain ⟨x', hx', ex'⟩ := Multiset.mem_map.1 qy
  have b1 := abs_le.1 (bφ y hy)
  have b2 := abs_le.1 (bψ x' hx')
  have px' : x'.2 + (x'.1 : ℂ) / 2 ∈ pz ψ := Multiset.mem_map_of_mem _ hx'
  have e1 : x'.2 + (x'.1 : ℂ) / 2 = y.2 + (y.1 : ℂ) / 2 := by
    by_contra ne
    have := sp _ px' _ py ne
    have r := congrArg Complex.re ex'
    simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.intCast_re] at r
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.intCast_re] at this
    have : |x'.2.re + (x'.1 : ℝ) / 2 - (y.2.re + (y.1 : ℝ) / 2)| ≤ 2 * n := by
      rw [abs_le]; constructor <;> linarith
    linarith [this]
  have : x' = y := by
    have e2 := ex'
    have hk : ((x'.1 : ℂ)) = y.1 := by linear_combination e1 - e2
    have hu : x'.2 = y.2 := by linear_combination (e1 + e2) / 2
    exact Prod.ext (by exact_mod_cast hk) hu
  exact this ▸ hx'

theorem pair_eq {φ ψ : Multiset (ℤ × ℂ)} {n : ℕ} (bφ : ∀ a ∈ φ, |a.2.re| ≤ n / 2) (bψ : ∀ a ∈ ψ, |a.2.re| ≤ n / 2)
    (hp : pz φ = pz ψ) (hq : antiholomorphicExponents φ = antiholomorphicExponents ψ) (nd : (pz φ).Nodup)
    (sp : ∀ p ∈ pz φ, ∀ p' ∈ pz φ, p ≠ p' → 2 * (n : ℝ) < |p.re - p'.re|) : φ = ψ := by
  have n1 : φ.Nodup := Multiset.Nodup.of_map _ nd
  have n2 : ψ.Nodup := Multiset.Nodup.of_map _ (hp ▸ nd)
  refine (Multiset.Nodup.ext n1 n2).2 fun y => ⟨pair_dir bφ bψ hp hq (hp ▸ nd) (hp ▸ sp) y,
    pair_dir bψ bφ hp.symm hq.symm nd sp y⟩

theorem h0_of (hM : CrudeArchimedeanBound) (hL : UnitaryQuotientUniqueness) : H0 := by
  intro K _ _ _ n π₁ π₂ u1 u2 hi hs
  refine eqPar hL π₁ π₂ fun w => ?_
  have e1 := inf_emb π₁ w
  have := hs w.1.embedding
  rw [e1] at this
  exact pair_eq ((hM K n π₁ u1).2 w _ (par_mem π₁ w)) ((hM K n π₂ u2).2 w _ (par_mem π₂ w))
    (by rw [← inf_emb, ← inf_emb, hi]) (by rw [← inf_conj, ← inf_conj, hi]) this.1 this.2
end RankinSelbergTheory.UnitaryExponents
end
end
section
open NumberField Matrix Finset MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.UnitaryExponents
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis LocalHarmonicAnalysis.Lr
variable {n : ℕ}

abbrev chi (a : Fin n → ℤ × ℂ) : Fin n → ℂ → ℂ := fun i => chC (a i).1 (a i).2

abbrev OppositeRadicalPosition (a : Fin n → ℤ × ℂ) := {p : Fin n × Fin n // (a p.1).2.re < (a p.2).2.re}

def nMQ (a : Fin n → ℤ × ℂ) (Y : OppositeRadicalPosition a → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun r c => if h : (a r).2.re < (a c).2.re then Y ⟨(r, c), h⟩ else 0

def lowerUnipotentOfRadical (a : Fin n → ℤ × ℂ) (Y : OppositeRadicalPosition a → ℂ) : GL (Fin n) ℂ :=
  if h : (1 + nMQ a Y).det ≠ 0 then GeneralLinearGroup.mkOfDetNeZero _ h else 1

def LanglandsIntertwiningIntegralAtOne (a : Fin n → ℤ × ℂ) (φ : GL (Fin n) ℂ → ℂ) : ℂ := ∫ Y, φ (lowerUnipotentOfRadical a Y)

def Kill (a : Fin n → ℤ × ℂ) (φ : GL (Fin n) ℂ → ℂ) : Prop := ∃ v : GL (Fin n) ℂ → ℂ, Continuous v ∧
  Eqv (fun i x => (chi a i x)⁻¹) v ∧ v ≠ 0 ∧ ∀ g, ∫ k : MaximalCompactGL ℂ n, φ k * v (k * g) ∂hm _ = 0

def GindikinKarpelevichBlockParabolic : Prop := ∀ (n : ℕ) (a : Fin n → ℤ × ℂ), Antitone (fun l => (a l).2.re) →
  ∀ φ : GL (Fin n) ℂ → ℂ, Continuous φ → Eqv (chi a) φ → Integrable (fun Y => φ (lowerUnipotentOfRadical a Y))

def IntertwiningVanishesOnNoncyclic : Prop := ∀ (n : ℕ) (a : Fin n → ℤ × ℂ), Antitone (fun l => (a l).2.re) →
  ∀ φ : GL (Fin n) ℂ → ℂ, Continuous φ → Eqv (chi a) φ → Kill a φ → LanglandsIntertwiningIntegralAtOne a φ = 0

def NzQ : Prop := ∀ (n : ℕ) (a : Fin n → ℤ × ℂ), Antitone (fun l => (a l).2.re) →
  ∃ φ ∈ ComplexPrincipalSeries a, LanglandsIntertwiningIntegralAtOne a φ ≠ 0

def lowerLeftBlockMatrix {j l : ℕ} (X : Lr.LowerLeftBlockIndex (j + l) j → ℂ) : Matrix (Fin l) (Fin j) ℂ :=
  fun r c => X ⟨(Fin.natAdd j r, Fin.castAdd l c), by simp [Fin.natAdd, Fin.castAdd]⟩
def miN {j l : ℕ} (Y : Matrix (Fin l) (Fin j) ℂ) : Lr.LowerLeftBlockIndex (j + l) j → ℂ :=
  fun p => Y ⟨p.1.1.val - j, by omega⟩ ⟨p.1.2.val, p.2.1⟩

def JacobianLeftRightMul : Prop := ∀ (j l : ℕ) (a : GL (Fin j) ℂ) (d : GL (Fin l) ℂ) (F : (Lr.LowerLeftBlockIndex (j + l) j → ℂ) → ℂ),
  ∫ X, F (miN ((d.val * (lowerLeftBlockMatrix (j := j) (l := l) X : Matrix (Fin l) (Fin j) ℂ)) * a.val)) = ((‖d.val.det‖ ^ (2 * j) * ‖a.val.det‖ ^ (2 * l))⁻¹ : ℝ) * ∫ X, F X
end RankinSelbergTheory.UnitaryExponents
end
end
section
open Matrix MeasureTheory Finset Topology Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.UnitaryExponents
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.L
variable {j l : ℕ}

def BlockReindexed (g : Matrix (Fin (j + l)) (Fin (j + l)) ℂ) : Matrix (Fin j ⊕ Fin l) (Fin j ⊕ Fin l) ℂ :=
  reindex finSumFinEquiv.symm finSumFinEquiv.symm g
def bA (g : Matrix (Fin (j + l)) (Fin (j + l)) ℂ) := (BlockReindexed g).toBlocks₁₁
def bB (g : Matrix (Fin (j + l)) (Fin (j + l)) ℂ) := (BlockReindexed g).toBlocks₁₂
def bC (g : Matrix (Fin (j + l)) (Fin (j + l)) ℂ) := (BlockReindexed g).toBlocks₂₁
def bD (g : Matrix (Fin (j + l)) (Fin (j + l)) ℂ) := (BlockReindexed g).toBlocks₂₂

theorem blockReindexed_eq_fromBlocks (g : Matrix (Fin (j + l)) (Fin (j + l)) ℂ) : BlockReindexed g = fromBlocks (bA g) (bB g) (bC g) (bD g) :=
  (fromBlocks_toBlocks _).symm
theorem eq_reindex_fromBlocks (g : Matrix (Fin (j + l)) (Fin (j + l)) ℂ) :
    g = reindex finSumFinEquiv finSumFinEquiv (fromBlocks (bA g) (bB g) (bC g) (bD g)) := by
  rw [← blockReindexed_eq_fromBlocks, BlockReindexed]; simp
theorem blockReindexed_mul (g h : Matrix (Fin (j + l)) (Fin (j + l)) ℂ) : BlockReindexed (g * h) = BlockReindexed g * BlockReindexed h := by
  simp [BlockReindexed, submatrix_mul_equiv]
theorem Gs_bm_eq_fromBlocks (A : Matrix (Fin j) (Fin j) ℂ) (D : Matrix (Fin l) (Fin l) ℂ) : BlockReindexed (bm A D) = fromBlocks A 0 0 D := by
  simp [BlockReindexed, bm]
theorem blocks_mul (g h : Matrix (Fin (j + l)) (Fin (j + l)) ℂ) :
    bA (g * h) = bA g * bA h + bB g * bC h ∧ bB (g * h) = bA g * bB h + bB g * bD h ∧
    bC (g * h) = bC g * bA h + bD g * bC h ∧ bD (g * h) = bC g * bB h + bD g * bD h := by
  have := blockReindexed_mul g h
  rw [blockReindexed_eq_fromBlocks, blockReindexed_eq_fromBlocks g, blockReindexed_eq_fromBlocks h, fromBlocks_multiply] at this
  obtain ⟨a, b, c, d⟩ := fromBlocks_inj.1 this
  exact ⟨a, b, c, d⟩
theorem bC_eq_zero_of_blockTriangular {b : Matrix (Fin (j + l)) (Fin (j + l)) ℂ} (hb : b.BlockTriangular id) : bC b = 0 := by
  ext r c
  simp only [bC, BlockReindexed, toBlocks₂₁, reindex_apply, submatrix_apply, of_apply, Matrix.zero_apply]
  exact hb (show (Fin.castAdd l c : Fin (j + l)) < Fin.natAdd j r by simp [Fin.lt_def]; omega)

def OppositeRadicalCoordinate (g : Matrix (Fin (j + l)) (Fin (j + l)) ℂ) : Matrix (Fin l) (Fin j) ℂ := (bD g)⁻¹ * bC g
def leviComponent (g : Matrix (Fin (j + l)) (Fin (j + l)) ℂ) : Matrix (Fin (j + l)) (Fin (j + l)) ℂ :=
  bm (bA g - bB g * (bD g)⁻¹ * bC g) (bD g)

theorem Xc_leviComponent_blockTriangular_mul {b g : Matrix (Fin (j + l)) (Fin (j + l)) ℂ} (hb : b.BlockTriangular id) (hd : IsUnit (bD b).det)
    (hg : IsUnit (bD g).det) : OppositeRadicalCoordinate (b * g) = OppositeRadicalCoordinate g ∧ leviComponent (b * g) = bm (bA b) (bD b) * leviComponent g ∧ IsUnit (bD (b * g)).det := by
  obtain ⟨e1, e2, e3, e4⟩ := blocks_mul b g
  rw [bC_eq_zero_of_blockTriangular hb, Matrix.zero_mul, zero_add] at e3 e4
  have x : (bD (b * g))⁻¹ * bC (b * g) = (bD g)⁻¹ * bC g := by
    rw [e3, e4, Matrix.mul_inv_rev, Matrix.mul_assoc, ← Matrix.mul_assoc (bD b)⁻¹, Matrix.nonsing_inv_mul _ hd, Matrix.one_mul]
  refine ⟨x, ?_, by rw [e4, det_mul]; exact hd.mul hg⟩
  rw [leviComponent, leviComponent, blockDiagMatrix_mul₂, Matrix.mul_assoc (bB (b * g)), x, e1, e2, e4]
  congr 1
  rw [Matrix.add_mul, Matrix.mul_assoc (bB b) (bD g), ← Matrix.mul_assoc (bD g), Matrix.mul_nonsing_inv _ hg,
    Matrix.one_mul, Matrix.mul_sub, Matrix.mul_assoc (bB g) (bD g)⁻¹ (bC g), Matrix.mul_assoc (bA b) (bB g)]
  abel

theorem isUnit_det_lowerRightBlock_of_triangular {b : G ℂ (j + l)} (hb : b.val.BlockTriangular id) : IsUnit (bD b.val).det := by
  have h := b.det_ne_zero
  rw [eq_reindex_fromBlocks b.val, det_reindex_self, bC_eq_zero_of_blockTriangular hb, det_fromBlocks_zero₂₁] at h
  exact isUnit_iff_ne_zero.2 (right_ne_zero_of_mul h)

theorem bdiag_tri {b : Matrix (Fin (j + l)) (Fin (j + l)) ℂ} (hb : b.BlockTriangular id) :
    (bm (bA b) (bD b)).BlockTriangular id := by
  intro r c h
  obtain ⟨r, rfl⟩ := finSumFinEquiv.surjective r
  obtain ⟨c, rfl⟩ := finSumFinEquiv.surjective c
  rcases r with r | r <;> rcases c with c | c <;> simp only [bm, reindex_apply, submatrix_apply, Equiv.symm_apply_apply,
    fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply]
  · simp only [bA, BlockReindexed, toBlocks₁₁, reindex_apply, submatrix_apply, of_apply, Equiv.symm_symm]; exact hb h
  · simp only [bD, BlockReindexed, toBlocks₂₂, reindex_apply, submatrix_apply, of_apply, Equiv.symm_symm]; exact hb h

theorem bdiag_diag (b : Matrix (Fin (j + l)) (Fin (j + l)) ℂ) (i : Fin (j + l)) : bm (bA b) (bD b) i i = b i i := by
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  rcases i with i | i <;> simp [bm, bA, bD, BlockReindexed, toBlocks₁₁, toBlocks₂₂]

theorem blocks_nb (X : LowerLeftBlockIndex (j + l) j → ℂ) : bA (nb j X).val = 1 ∧ bB (nb j X).val = 0 ∧ bC (nb j X).val = lowerLeftBlockMatrix X ∧
    bD (nb j X).val = 1 := by
  have v : ∀ r c, (nb j X).val r c = (1 : Matrix _ _ ℂ) r c + nM j X r c := fun r c => rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext r c <;>
    simp only [bA, bB, bC, bD, BlockReindexed, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂, reindex_apply, submatrix_apply, of_apply,
      Equiv.symm_symm, v, nM, lowerLeftBlockMatrix, Matrix.one_apply, Matrix.zero_apply]
  · rw [dif_neg (fun h => by have := r.2; simp at h; omega), add_zero]; simp [Fin.ext_iff]
  · simp [Fin.ext_iff]; omega
  · simp [Fin.ext_iff]; intro h; omega
  · simp [Fin.ext_iff]

theorem conjTranspose_br_mul_self {k : G ℂ (j + l)} (hk : k ∈ MaximalCompactInterLevi ℂ (j + l) j) : (br k)ᴴ * br k = 1 := by
  have := mem_unitaryMaximalCompact.1 hk.1
  rw [val_eq_bm_of_mem_KM hk, conjTranspose_bm, blockDiagMatrix_mul₂, ← blockDiagMatrix_one] at this
  exact bm_inj_right this

theorem isUnit_det_lowerRightBlock_of_leviCompact {k : G ℂ (j + l)} (hk : k ∈ MaximalCompactInterLevi ℂ (j + l) j) : IsUnit (br k).det :=
  isUnit_iff_ne_zero.2 fun z => by
    have := congrArg det (conjTranspose_br_mul_self hk)
    rw [det_mul, z, mul_zero, det_one] at this
    exact zero_ne_one this

theorem blocks_of_mem_KM {k : G ℂ (j + l)} (hk : k ∈ MaximalCompactInterLevi ℂ (j + l) j) : bA k.val = tl k ∧ bB k.val = 0 ∧ bC k.val = 0 ∧ bD k.val = br k := by
  have := Gs_bm_eq_fromBlocks (tl k) (br k)
  rw [← val_eq_bm_of_mem_KM hk, blockReindexed_eq_fromBlocks] at this
  obtain ⟨a, b, c, d⟩ := fromBlocks_inj.1 this
  exact ⟨a, b, c, d⟩

theorem Xc_leviComponent_mul_nb_of_mem_KM {k : G ℂ (j + l)} (hk : k ∈ MaximalCompactInterLevi ℂ (j + l) j) (X : LowerLeftBlockIndex (j + l) j → ℂ) :
    IsUnit (bD (k * nb j X).val).det ∧ OppositeRadicalCoordinate (k * nb j X).val = lowerLeftBlockMatrix X ∧ leviComponent (k * nb j X).val = k.val := by
  obtain ⟨a1, b1, c1, d1⟩ := blocks_of_mem_KM hk
  obtain ⟨a2, b2, c2, d2⟩ := blocks_nb X
  obtain ⟨e1, e2, e3, e4⟩ := blocks_mul k.val (nb j X).val
  simp only [Units.val_mul] at *
  rw [a1, b1, c1, d1, a2, b2, c2, d2] at *
  simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] at e1 e2 e3 e4
  refine ⟨by rw [e4]; exact isUnit_det_lowerRightBlock_of_leviCompact hk, ?_, ?_⟩
  · rw [OppositeRadicalCoordinate, e3, e4, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_det_lowerRightBlock_of_leviCompact hk), Matrix.one_mul]
  · rw [leviComponent, e1, e2, e4, Matrix.zero_mul, Matrix.zero_mul, sub_zero, ← val_eq_bm_of_mem_KM hk]

theorem radical_levi_of_lower_block_form {g : Matrix (Fin (j + l)) (Fin (j + l)) ℂ} (hB : bB g = 0) (hD : bD g = 1) :
    OppositeRadicalCoordinate g = bC g ∧ leviComponent g = bm (bA g) 1 := by
  refine ⟨by rw [OppositeRadicalCoordinate, hD, inv_one, Matrix.one_mul], by rw [leviComponent, hB, hD, Matrix.zero_mul, Matrix.zero_mul, sub_zero]⟩

theorem det_blocks (g : Matrix (Fin (j + l)) (Fin (j + l)) ℂ) (hD : IsUnit (bD g).det) :
    g.det = (bD g).det * (bA g - bB g * (bD g)⁻¹ * bC g).det := by
  have := invertibleOfIsUnitDet _ hD
  conv_lhs => rw [eq_reindex_fromBlocks g]
  rw [det_reindex_self, det_fromBlocks₂₂, Matrix.invOf_eq_nonsing_inv]

theorem det_leviComponent_ne_zero {g : G ℂ (j + l)} (hD : IsUnit (bD g.val).det) : (leviComponent g.val).det ≠ 0 := by
  have h := g.det_ne_zero
  rw [det_blocks _ hD] at h
  rw [leviComponent, bm, det_reindex_self, det_fromBlocks_zero₂₁, mul_comm]; exact h

def mc (g : G ℂ (j + l)) : G ℂ (j + l) :=
  if h : (leviComponent g.val).det ≠ 0 then GeneralLinearGroup.mkOfDetNeZero _ h else 1
theorem mc_val {g : G ℂ (j + l)} (hD : IsUnit (bD g.val).det) : (mc g).val = leviComponent g.val := by
  rw [mc, dif_pos (det_leviComponent_ne_zero hD)]; rfl

theorem blocks_cont : Continuous (fun g : G ℂ (j + l) => bA g.val) ∧ Continuous (fun g : G ℂ (j + l) => bB g.val) ∧
    Continuous (fun g : G ℂ (j + l) => bC g.val) ∧ Continuous (fun g : G ℂ (j + l) => bD g.val) := by
  have c : Continuous fun g : G ℂ (j + l) => BlockReindexed g.val := Units.continuous_val.matrix_reindex _ _
  exact ⟨by show Continuous fun g : G ℂ (j + l) => (BlockReindexed g.val).submatrix Sum.inl Sum.inl; exact c.matrix_submatrix _ _,
    by show Continuous fun g : G ℂ (j + l) => (BlockReindexed g.val).submatrix Sum.inl Sum.inr; exact c.matrix_submatrix _ _,
    by show Continuous fun g : G ℂ (j + l) => (BlockReindexed g.val).submatrix Sum.inr Sum.inl; exact c.matrix_submatrix _ _,
    by show Continuous fun g : G ℂ (j + l) => (BlockReindexed g.val).submatrix Sum.inr Sum.inr; exact c.matrix_submatrix _ _⟩

theorem inv_contOn {m : ℕ} : ContinuousOn (fun M : Matrix (Fin m) (Fin m) ℂ => M⁻¹) {M | IsUnit M.det} := by
  intro M hM
  refine ContinuousAt.continuousWithinAt ?_
  have e : (fun M : Matrix (Fin m) (Fin m) ℂ => M⁻¹) = fun M => (M.det)⁻¹ • M.adjugate :=
    funext fun M => by rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [e]
  have c1 : Continuous fun M : Matrix (Fin m) (Fin m) ℂ => M.det := continuous_id.matrix_det
  have c2 : Continuous fun M : Matrix (Fin m) (Fin m) ℂ => M.adjugate := continuous_id.matrix_adjugate
  exact (c1.continuousAt.inv₀ (IsUnit.ne_zero hM)).smul c2.continuousAt

theorem Z_closed {S : Set (Matrix (Fin l) (Fin j) ℂ)} (hS : IsCompact S) :
    IsClosed {g : G ℂ (j + l) | IsUnit (bD g.val).det ∧ OppositeRadicalCoordinate g.val ∈ S} := by
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  obtain ⟨_, _, c3, c4⟩ := blocks_cont (j := j) (l := l)
  have cl : IsClosed {p : G ℂ (j + l) × S | bC p.1.val = bD p.1.val * p.2.1} :=
    isClosed_eq (c3.comp continuous_fst) ((c4.comp continuous_fst).matrix_mul (continuous_subtype_val.comp continuous_snd))
  convert isClosedMap_fst_of_compactSpace _ cl using 1
  ext g
  simp only [Set.mem_setOf_eq, Set.mem_image, Prod.exists, exists_and_right, exists_eq_right, Subtype.exists,
    exists_prop]
  constructor
  · rintro ⟨hD, hX⟩
    exact ⟨OppositeRadicalCoordinate g.val, hX, by rw [OppositeRadicalCoordinate, Matrix.mul_nonsing_inv_cancel_left _ _ hD]⟩
  · rintro ⟨X, hX, e⟩
    have h := g.det_ne_zero
    have f : fromBlocks (bA g.val) (bB g.val) (bC g.val) (bD g.val) =
        fromBlocks (bA g.val - bB g.val * X) (bB g.val) 0 (bD g.val) * fromBlocks 1 0 X 1 := by
      rw [fromBlocks_multiply, e]; simp
    rw [eq_reindex_fromBlocks g.val, det_reindex_self, f, det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_one,
      det_one, mul_one, mul_one] at h
    have hD : IsUnit (bD g.val).det := isUnit_iff_ne_zero.2 (right_ne_zero_of_mul h)
    refine ⟨hD, ?_⟩
    rw [OppositeRadicalCoordinate, e, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hD, Matrix.one_mul]; exact hX
end RankinSelbergTheory.UnitaryExponents
end
end
section
open Matrix MeasureTheory Finset Topology Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.UnitaryExponents
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.L
variable {j l : ℕ}

def αf (Y : Matrix (Fin l) (Fin j) ℂ) : ℝ := max 0 (1 - ‖(show Fin l → Fin j → ℂ from Y)‖)

theorem αf_cont : Continuous (αf (j := j) (l := l)) := by
  unfold αf; exact continuous_const.max (continuous_const.sub (continuous_norm.comp continuous_id))

def RightRadicalIntegral (φ : G ℂ (j + l) → ℂ) (m : G ℂ (j + l)) : ℂ := ∫ X, φ (m * nb j X)
def LeftRadicalIntegral (φ : G ℂ (j + l) → ℂ) (m : G ℂ (j + l)) : ℂ := ∫ X, φ (nb j X * m)

open scoped Classical in
def BigCellExtension (c : ℝ) (φ : G ℂ (j + l) → ℂ) (g : G ℂ (j + l)) : ℂ :=
  if IsUnit (bD g.val).det then (αf (OppositeRadicalCoordinate g.val) : ℂ) * ((‖(bD g.val).det‖ ^ (2 * c) : ℝ) : ℂ) * RightRadicalIntegral φ (mc g) else 0

def up (j : ℕ) (a : Fin (j + l) → ℤ × ℂ) (c : ℝ) : Fin (j + l) → ℤ × ℂ :=
  fun i => if j ≤ i.val then ((a i).1, (a i).2 + c) else a i

theorem Ef_mul_nb (c : ℝ) (φ : G ℂ (j + l) → ℂ) {k : G ℂ (j + l)} (hk : k ∈ MaximalCompactInterLevi ℂ (j + l) j) (X : LowerLeftBlockIndex (j + l) j → ℂ) :
    BigCellExtension c φ (k * nb j X) = (αf (lowerLeftBlockMatrix X) : ℂ) * RightRadicalIntegral φ k := by
  obtain ⟨u, x, m⟩ := Xc_leviComponent_mul_nb_of_mem_KM hk X
  have d1 : ‖(bD (k * nb j X).val).det‖ = 1 := by
    obtain ⟨a1, b1, c1, d1⟩ := blocks_of_mem_KM hk
    obtain ⟨e1, e2, e3, e4⟩ := blocks_mul k.val (nb j X).val
    rw [Units.val_mul, e4, d1, c1, (blocks_nb X).2.2.2, Matrix.zero_mul, zero_add, Matrix.mul_one]
    have := congrArg det (conjTranspose_br_mul_self hk)
    rw [det_mul, det_conjTranspose, det_one] at this
    have h2 : ‖(br k).det‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq]; exact_mod_cast (Complex.normSq_eq_conj_mul_self).trans this
    nlinarith [norm_nonneg (br k).det]
  rw [BigCellExtension, if_pos u, x, d1, Real.one_rpow, Complex.ofReal_one, mul_one, show mc (k * nb j X) = k from Units.ext (by
    rw [mc_val u, m])]

theorem complexCharacter_add_real (k : ℤ) (u : ℂ) (c : ℝ) {x : ℂ} (hx : x ≠ 0) :
    chC k (u + c) x = chC k u x * ((‖x‖ ^ (2 * c) : ℝ) : ℂ) := by
  rw [← show chC 0 (c : ℂ) x = ((‖x‖ ^ (2 * c) : ℝ) : ℂ) by
    rw [chC, zpow_zero, one_mul, Complex.ofReal_cpow (norm_nonneg _)]; push_cast; rfl, chC_mul _ _ _ _ hx, add_zero]

theorem blockTriangular_lowerRightBlock {b : Matrix (Fin (j + l)) (Fin (j + l)) ℂ} (hb : b.BlockTriangular id) : (bD b).BlockTriangular id := by
  intro r c h
  simp only [bD, BlockReindexed, toBlocks₂₂, reindex_apply, submatrix_apply, of_apply, Equiv.symm_symm]
  refine hb (show (finSumFinEquiv (Sum.inr c) : Fin (j + l)) < finSumFinEquiv (Sum.inr r) from ?_)
  rw [Fin.lt_def]; simp only [finSumFinEquiv_apply_right, Fin.val_natAdd]; exact Nat.add_lt_add_left (Fin.lt_def.1 h) j

theorem det_lowerRightBlock_of_triangular {b : Matrix (Fin (j + l)) (Fin (j + l)) ℂ} (hb : b.BlockTriangular id) :
    (bD b).det = ∏ i : Fin l, b (Fin.natAdd j i) (Fin.natAdd j i) := by
  rw [det_of_isUpperTriangular (blockTriangular_lowerRightBlock hb)]
  rfl

theorem cB_chi_up (a : Fin (j + l) → ℤ × ℂ) (c : ℝ) {b : G ℂ (j + l)} (hb : b.val.BlockTriangular id) :
    cB (chi (up j a c)) b = cB (chi a) b * ((‖(bD b.val).det‖ ^ (2 * c) : ℝ) : ℂ) := by
  rw [det_lowerRightBlock_of_triangular hb, norm_prod, ← Real.finsetProd_rpow _ _ (fun _ _ => norm_nonneg _), Complex.ofReal_prod, cB, cB,
    Fin.prod_univ_add, Fin.prod_univ_add, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    have : ¬ j ≤ (Fin.castAdd l i).val := by simp
    simp only [chi, up, if_neg this]
  · refine Finset.prod_congr rfl fun i _ => ?_
    have hx := tri_ne hb (Fin.natAdd j i)
    have : j ≤ (Fin.natAdd j i).val := by simp
    simp only [chi, up, if_pos this]
    rw [complexCharacter_add_real _ _ _ hx]; ring

theorem eqv_chi_up_Ef (a : Fin (j + l) → ℤ × ℂ) (c : ℝ) {φ : G ℂ (j + l) → ℂ} (e : Eqv (chi a) φ) :
    Eqv (chi (up j a c)) (BigCellExtension c φ) := by
  classical
  intro b g hb
  have hbD := isUnit_det_lowerRightBlock_of_triangular hb
  have e4 : bD (b * g).val = bD b.val * bD g.val := by
    obtain ⟨-, -, -, e4⟩ := blocks_mul b.val g.val
    rw [Units.val_mul, e4, bC_eq_zero_of_blockTriangular hb, Matrix.zero_mul, zero_add]
  by_cases hg : IsUnit (bD g.val).det
  · obtain ⟨x1, m1, u1⟩ := Xc_leviComponent_blockTriangular_mul hb hbD hg
    rw [← Units.val_mul] at x1 m1 u1
    have bt := bdiag_tri hb
    have bdet : (bm (bA b.val) (bD b.val)).det ≠ 0 := by
      rw [det_of_isUpperTriangular bt]
      exact Finset.prod_ne_zero_iff.2 fun i _ => by rw [bdiag_diag]; exact tri_ne hb i
    set bd : G ℂ (j + l) := GeneralLinearGroup.mkOfDetNeZero _ bdet
    have mm : mc (b * g) = bd * mc g := Units.ext (by rw [Units.val_mul, mc_val u1, m1, mc_val hg]; rfl)
    have cbd : cB (chi a) bd = cB (chi a) b := by
      simp only [cB]
      exact Finset.prod_congr rfl fun i _ => by rw [show bd.val = bm (bA b.val) (bD b.val) from rfl, bdiag_diag]
    have jj : RightRadicalIntegral φ (bd * mc g) = cB (chi a) b * RightRadicalIntegral φ (mc g) := by
      rw [RightRadicalIntegral, RightRadicalIntegral, ← cbd, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun X => ?_)
      simp only [mul_assoc]; exact e bd _ bt
    rw [BigCellExtension, if_pos u1, BigCellExtension, if_pos hg, x1, mm, jj, e4, det_mul, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
      cB_chi_up a c hb]
    push_cast; ring
  · have u1 : ¬ IsUnit (bD (b * g).val).det := by rw [e4, det_mul, IsUnit.mul_iff]; exact fun h => hg h.2
    rw [BigCellExtension, if_neg u1, BigCellExtension, if_neg hg, mul_zero]
end RankinSelbergTheory.UnitaryExponents
end
end
section
open NumberField Matrix MeasureTheory
open scoped Kronecker
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.WhittakerEstimates
open LocalHarmonicAnalysis.Lr (LowerLeftBlockIndex)
open RankinSelbergTheory.UnitaryExponents (lowerLeftBlockMatrix miN)
variable {j l : ℕ}
def eN : LowerLeftBlockIndex (j + l) j ≃ Fin l × Fin j where
  toFun p := (⟨p.1.1.val - j, by have := p.1.1.2; have := p.2.2; omega⟩, ⟨p.1.2.val, p.2.1⟩)
  invFun q := ⟨(Fin.natAdd j q.1, Fin.castAdd l q.2), by simp [Fin.natAdd, Fin.castAdd]⟩
  left_inv p := by
    have := p.2.2
    have := p.2.1
    refine Subtype.ext (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;> (simp [Fin.natAdd, Fin.castAdd]; try omega)
  right_inv q := by
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> simp [Fin.natAdd, Fin.castAdd]
def kA (a : Matrix (Fin j) (Fin j) ℂ) (d : Matrix (Fin l) (Fin l) ℂ) : Matrix (LowerLeftBlockIndex (j + l) j) (LowerLeftBlockIndex (j + l) j) ℂ :=
  (d ⊗ₖ aᵀ).submatrix eN eN
theorem det_kA (a : Matrix (Fin j) (Fin j) ℂ) (d : Matrix (Fin l) (Fin l) ℂ) :
    (kA a d).det = d.det ^ j * a.det ^ l := by
  rw [kA, det_submatrix_equiv_self, det_kronecker, det_transpose]; simp
theorem radicalCoordinates_mul_lowerLeftBlockMatrix (a : Matrix (Fin j) (Fin j) ℂ) (d : Matrix (Fin l) (Fin l) ℂ) (X : LowerLeftBlockIndex (j + l) j → ℂ) :
    miN ((d * (lowerLeftBlockMatrix (j := j) (l := l) X : Matrix (Fin l) (Fin j) ℂ)) * a) = (kA a d).mulVec X := by
  funext p
  have e1 : miN ((d * (lowerLeftBlockMatrix (j := j) (l := l) X : Matrix (Fin l) (Fin j) ℂ)) * a) p =
      ((d * (lowerLeftBlockMatrix (j := j) (l := l) X : Matrix (Fin l) (Fin j) ℂ)) * a) (eN p).1 (eN p).2 := rfl
  have e2 : ∀ r c, lowerLeftBlockMatrix (j := j) (l := l) X r c = X (eN.symm (r, c)) := fun _ _ => rfl
  have e3 : (kA a d).mulVec X p = ∑ x : Fin l × Fin j, (d ⊗ₖ aᵀ) (eN p) x * X (eN.symm x) := by
    simp only [mulVec, dotProduct, kA, submatrix_apply]
    exact (Equiv.sum_comp eN (fun x => (d ⊗ₖ aᵀ) (eN p) x * X (eN.symm x))).symm.trans rfl |>.symm ▸ (by
      simp only [Equiv.symm_apply_apply]) 
  rw [e1, e3, Fintype.sum_prod_type_right]
  simp only [mul_apply, Finset.sum_mul, e2, kroneckerMap_apply, transpose_apply]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun r _ => ?_
  ring
theorem jacobianLeftRightMul_holds : RankinSelbergTheory.UnitaryExponents.JacobianLeftRightMul := by
  intro j l a d F
  have hd : d.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 d.isUnit).ne_zero
  have ha : a.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 a.isUnit).ne_zero
  let L := (toLin' (kA a.val d.val)).restrictScalars ℝ
  have hL : |LinearMap.det L| = ‖d.val.det‖ ^ (2 * j) * ‖a.val.det‖ ^ (2 * l) := by
    rw [LinearMap.det_restrictScalars, LocalHarmonicAnalysis.Lr.A.abs_norm, LinearMap.det_toLin', det_kA, Complex.finrank_real_complex,
      norm_mul, norm_pow, norm_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm j, mul_comm l]
  have hp : 0 < ‖d.val.det‖ ^ (2 * j) * ‖a.val.det‖ ^ (2 * l) := by
    have := norm_pos_iff.2 hd
    have := norm_pos_iff.2 ha
    positivity
  have h0 : LinearMap.det L ≠ 0 := abs_pos.1 (hL ▸ hp)
  have me : MeasurableEmbedding L :=
    (LinearMap.equivOfDetNeZero L h0).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  have m := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (LowerLeftBlockIndex (j + l) j → ℂ)) h0
  have e : ∀ X : LowerLeftBlockIndex (j + l) j → ℂ, miN ((d.val * (lowerLeftBlockMatrix (j := j) (l := l) X : Matrix (Fin l) (Fin j) ℂ)) * a.val) = L X :=
    fun X => radicalCoordinates_mul_lowerLeftBlockMatrix _ _ X
  simp only [e]
  rw [← me.integral_map, m, integral_smul_measure, abs_inv, hL, ENNReal.toReal_ofReal (by positivity), Complex.real_smul]
end RankinSelbergTheory.WhittakerEstimates
end
end
section
open Matrix MeasureTheory Finset Topology Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.UnitaryExponents
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.L
variable {j l : ℕ}

theorem norm_exponent_torusCharacter (a : Fin (j + l) → ℤ × ℂ) : HasRealExponents (chi a) (fun i => (a i).2.re) := fun i x hx => by
  rw [chi, LocalHarmonicAnalysis.Lr.G.norm_complexCharacter _ _ hx, show dk ℂ = 2 from Complex.finrank_real_complex]; push_cast; ring_nf

theorem continuous_leftRadicalIntegral (a : Fin (j + l) → ℤ × ℂ) (an : Antitone fun i => (a i).2.re) (b : Brk (fun i => (a i).2.re) j)
    {φ : G ℂ (j + l) → ℂ} (hc : Continuous φ) (e : Eqv (chi a) φ) : Continuous (LeftRadicalIntegral φ) := by
  obtain ⟨B2, B20, hB2⟩ := bdK hc 1
  simp only [mul_one] at hB2
  have nc := continuous_nb (𝕜 := ℂ) (n := j + l) (j := j)
  refine continuous_iff_continuousAt.2 fun x => ?_
  obtain ⟨Ω, o1, o2⟩ := exists_compact_mem_nhds x
  obtain ⟨C, hC⟩ := exists_ph_mul_le_of_isCompact ext (fun i => (a i).2.re) o1
  refine continuousAt_of_dominated (bound := fun X => B2 * (C * ph (fun i => (a i).2.re) (nb j X)))
    (.of_forall fun y => Continuous.aestronglyMeasurable (by fun_prop))
    (mem_of_superset o2 fun y hy => ae_of_all _ fun X => (norm_le_mul_ph_of_eqv ext (norm_exponent_torusCharacter a) e hB2 _).trans
      (mul_le_mul_of_nonneg_left (hC _ hy _) B20))
    (((integrable_ph_nb ext mon gk (volume : Measure (LowerLeftBlockIndex (j + l) j → ℂ)) an b).const_mul C).const_mul B2)
    (.of_forall fun X => Continuous.continuousAt (by fun_prop))

theorem lowerLeftBlockMatrix_radicalCoordinates (Y : Matrix (Fin l) (Fin j) ℂ) : lowerLeftBlockMatrix (j := j) (miN Y) = Y := by
  ext r c; simp [lowerLeftBlockMatrix, miN]

theorem eq_of_Gs_eq {g h : Matrix (Fin (j + l)) (Fin (j + l)) ℂ} (e : BlockReindexed g = BlockReindexed h) : g = h :=
  (reindex _ _).injective e

def BlockSchurComplement₂ (g : Matrix (Fin (j + l)) (Fin (j + l)) ℂ) : Matrix (Fin j) (Fin j) ℂ := bA g - bB g * (bD g)⁻¹ * bC g

theorem isUnit_det_SM {g : G ℂ (j + l)} (hD : IsUnit (bD g.val).det) : IsUnit (BlockSchurComplement₂ g.val).det := by
  have := det_leviComponent_ne_zero hD
  rw [leviComponent, bm, det_reindex_self, det_fromBlocks_zero₂₁] at this
  exact isUnit_iff_ne_zero.2 (left_ne_zero_of_mul this)

theorem Gs_nb_eq_fromBlocks (X : LowerLeftBlockIndex (j + l) j → ℂ) : BlockReindexed (nb j X).val = fromBlocks 1 0 (lowerLeftBlockMatrix X) 1 := by
  obtain ⟨a, b, c, d⟩ := blocks_nb X
  rw [blockReindexed_eq_fromBlocks, a, b, c, d]

theorem leviPart_mul_oppositeUnipotent {g : G ℂ (j + l)} (hD : IsUnit (bD g.val).det) (X : LowerLeftBlockIndex (j + l) j → ℂ) :
    mc g * nb j X = nb j (miN (bD g.val * lowerLeftBlockMatrix X * (BlockSchurComplement₂ g.val)⁻¹)) * mc g := by
  refine Units.ext (eq_of_Gs_eq ?_)
  rw [Units.val_mul, Units.val_mul, blockReindexed_mul, blockReindexed_mul, Gs_nb_eq_fromBlocks, Gs_nb_eq_fromBlocks, mc_val hD, leviComponent, Gs_bm_eq_fromBlocks, lowerLeftBlockMatrix_radicalCoordinates, fromBlocks_multiply,
    fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul]
  rw [show bA g.val - bB g.val * (bD g.val)⁻¹ * bC g.val = BlockSchurComplement₂ g.val from rfl, Matrix.mul_assoc (bD g.val * lowerLeftBlockMatrix X),
    Matrix.nonsing_inv_mul _ (isUnit_det_SM hD), Matrix.mul_one]

theorem Jf_mc_eq_mul_Rf {g : G ℂ (j + l)} (hD : IsUnit (bD g.val).det) (φ : G ℂ (j + l) → ℂ) :
    RightRadicalIntegral φ (mc g) = (((‖(bD g.val).det‖ ^ (2 * j) * ‖((BlockSchurComplement₂ g.val)⁻¹).det‖ ^ (2 * l))⁻¹ : ℝ) : ℂ) * LeftRadicalIntegral φ (mc g) := by
  have hs := isUnit_det_SM hD
  have h1 : (bD g.val).det ≠ 0 := hD.ne_zero
  have h2 : ((BlockSchurComplement₂ g.val)⁻¹).det ≠ 0 := (Matrix.isUnit_nonsing_inv_det _ hs).ne_zero
  have := RankinSelbergTheory.WhittakerEstimates.jacobianLeftRightMul_holds j l (GeneralLinearGroup.mkOfDetNeZero _ h2) (GeneralLinearGroup.mkOfDetNeZero _ h1)
    (fun X => φ (nb j X * mc g))
  simp only [show ((GeneralLinearGroup.mkOfDetNeZero _ h1 : GL (Fin l) ℂ) : Matrix (Fin l) (Fin l) ℂ) = bD g.val from rfl,
    show ((GeneralLinearGroup.mkOfDetNeZero _ h2 : GL (Fin j) ℂ) : Matrix (Fin j) (Fin j) ℂ) = (BlockSchurComplement₂ g.val)⁻¹ from rfl] at this
  rw [RightRadicalIntegral, LeftRadicalIntegral, ← this]
  refine integral_congr_ae (.of_forall fun X => ?_)
  simp only
  rw [leviPart_mul_oppositeUnipotent hD]
theorem mat_cont {m : ℕ} : IsOpen {M : Matrix (Fin m) (Fin m) ℂ | IsUnit M.det} := by
  simp only [isUnit_iff_ne_zero]; exact isOpen_ne_fun continuous_id.matrix_det continuous_const

theorem continuous_Ef (a : Fin (j + l) → ℤ × ℂ) (an : Antitone fun i => (a i).2.re) (b : Brk (fun i => (a i).2.re) j)
    {φ : G ℂ (j + l) → ℂ} (hc : Continuous φ) (e : Eqv (chi a) φ) (c : ℝ) : Continuous (BigCellExtension c φ) := by
  classical
  obtain ⟨c1, c2, c3, c4⟩ := blocks_cont (j := j) (l := l)
  have Rc := continuous_leftRadicalIntegral a an b hc e
  have hU : IsOpen {g : G ℂ (j + l) | IsUnit (bD g.val).det} := mat_cont.preimage c4
  have mulC : ∀ {p q r : ℕ}, Continuous fun x : Matrix (Fin p) (Fin q) ℂ × Matrix (Fin q) (Fin r) ℂ => x.1 * x.2 :=
    continuous_fst.matrix_mul continuous_snd
  refine continuous_iff_continuousAt.2 fun g₀ => ?_
  by_cases h0 : IsUnit (bD g₀.val).det
  · have ev : BigCellExtension c φ =ᶠ[𝓝 g₀] fun g => (αf (OppositeRadicalCoordinate g.val) : ℂ) * ((‖(bD g.val).det‖ ^ (2 * c) : ℝ) : ℂ) *
        ((((‖(bD g.val).det‖ ^ (2 * j) * ‖((BlockSchurComplement₂ g.val)⁻¹).det‖ ^ (2 * l))⁻¹ : ℝ) : ℂ) * LeftRadicalIntegral φ (mc g)) := by
      filter_upwards [hU.mem_nhds h0] with g hg
      rw [BigCellExtension, if_pos hg, Jf_mc_eq_mul_Rf hg]
    refine ContinuousAt.congr ?_ ev.symm
    have dD : ContinuousAt (fun g : G ℂ (j + l) => (bD g.val)⁻¹) g₀ :=
      ContinuousAt.comp (g := fun M : Matrix (Fin l) (Fin l) ℂ => M⁻¹) (f := fun g : G ℂ (j + l) => bD g.val)
        (inv_contOn.continuousAt (mat_cont.mem_nhds h0)) c4.continuousAt
    have xc : ContinuousAt (fun g : G ℂ (j + l) => OppositeRadicalCoordinate g.val) g₀ :=
      ContinuousAt.comp (g := fun x : Matrix (Fin l) (Fin l) ℂ × Matrix (Fin l) (Fin j) ℂ => x.1 * x.2)
        (f := fun g : G ℂ (j + l) => ((bD g.val)⁻¹, bC g.val)) mulC.continuousAt (dD.prodMk c3.continuousAt)
    have p1 : ContinuousAt (fun g : G ℂ (j + l) => bB g.val * (bD g.val)⁻¹) g₀ :=
      ContinuousAt.comp (g := fun x : Matrix (Fin j) (Fin l) ℂ × Matrix (Fin l) (Fin l) ℂ => x.1 * x.2)
        (f := fun g : G ℂ (j + l) => (bB g.val, (bD g.val)⁻¹)) mulC.continuousAt (c2.continuousAt.prodMk dD)
    have p2 : ContinuousAt (fun g : G ℂ (j + l) => bB g.val * (bD g.val)⁻¹ * bC g.val) g₀ :=
      ContinuousAt.comp (g := fun x : Matrix (Fin j) (Fin l) ℂ × Matrix (Fin l) (Fin j) ℂ => x.1 * x.2)
        (f := fun g : G ℂ (j + l) => (bB g.val * (bD g.val)⁻¹, bC g.val)) mulC.continuousAt (p1.prodMk c3.continuousAt)
    have sm : ContinuousAt (fun g : G ℂ (j + l) => BlockSchurComplement₂ g.val) g₀ := c1.continuousAt.sub p2
    have si : ContinuousAt (fun g : G ℂ (j + l) => (BlockSchurComplement₂ g.val)⁻¹) g₀ :=
      ContinuousAt.comp (g := fun M : Matrix (Fin j) (Fin j) ℂ => M⁻¹) (f := fun g : G ℂ (j + l) => BlockSchurComplement₂ g.val)
        (inv_contOn.continuousAt (mat_cont.mem_nhds (isUnit_det_SM h0))) sm
    have bmc : Continuous fun x : Matrix (Fin j) (Fin j) ℂ × Matrix (Fin l) (Fin l) ℂ => bm x.1 x.2 := by
      unfold bm
      exact (continuous_fst.matrix_fromBlocks continuous_const continuous_const continuous_snd).matrix_reindex _ _
    have mcc : ContinuousAt mc g₀ := by
      rw [LocalHarmonicAnalysis.NumberFieldFlath.val_emb.continuousAt_iff]
      have : (Units.val ∘ mc) =ᶠ[𝓝 g₀] fun g => bm (BlockSchurComplement₂ g.val) (bD g.val) := by
        filter_upwards [hU.mem_nhds h0] with g hg; exact mc_val hg
      exact ContinuousAt.congr (ContinuousAt.comp (g := fun x : Matrix (Fin j) (Fin j) ℂ × Matrix (Fin l) (Fin l) ℂ => bm x.1 x.2)
        (f := fun g : G ℂ (j + l) => (BlockSchurComplement₂ g.val, bD g.val)) bmc.continuousAt (sm.prodMk c4.continuousAt)) this.symm
    have nD : ContinuousAt (fun g : G ℂ (j + l) => ‖(bD g.val).det‖) g₀ := (continuous_norm.comp c4.matrix_det).continuousAt
    have nS : ContinuousAt (fun g : G ℂ (j + l) => ‖((BlockSchurComplement₂ g.val)⁻¹).det‖) g₀ :=
      continuous_norm.continuousAt.comp (continuous_id.matrix_det.continuousAt.comp si)
    have n0 : ‖(bD g₀.val).det‖ ≠ 0 := norm_ne_zero_iff.2 h0.ne_zero
    have n1 : ‖((BlockSchurComplement₂ g₀.val)⁻¹).det‖ ≠ 0 := norm_ne_zero_iff.2 (Matrix.isUnit_nonsing_inv_det _ (isUnit_det_SM h0)).ne_zero
    refine ((Complex.continuous_ofReal.continuousAt.comp (αf_cont.continuousAt.comp xc)).mul
      (Complex.continuous_ofReal.continuousAt.comp (ContinuousAt.comp (g := fun x : ℝ => x ^ (2 * c))
        (f := fun g : G ℂ (j + l) => ‖(bD g.val).det‖) (Real.continuousAt_rpow_const _ _ (.inl n0)) nD))).mul
      ((Complex.continuous_ofReal.continuousAt.comp ((nD.pow _).mul (nS.pow _) |>.inv₀ (mul_ne_zero (pow_ne_zero _ n0) (pow_ne_zero _ n1)))).mul
        (Rc.continuousAt.comp mcc))
  · let S1' : Set (Matrix (Fin l) (Fin j) ℂ) := {Y | ‖(show Fin l → Fin j → ℂ from Y)‖ ≤ 1}
    have S1 : IsCompact S1' := by
      have h := isCompact_closedBall (0 : Fin l → Fin j → ℂ) 1
      have e : (Metric.closedBall (0 : Fin l → Fin j → ℂ) 1) = S1' := by
        ext Y; simp [S1', Metric.mem_closedBall, dist_zero_right]; rfl
      rw [e] at h; exact h
    have Zc := Z_closed S1
    have hn : g₀ ∈ {g : G ℂ (j + l) | IsUnit (bD g.val).det ∧ OppositeRadicalCoordinate g.val ∈ S1'}ᶜ := fun h => h0 h.1
    refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [Zc.isOpen_compl.mem_nhds hn] with g hg
    rw [BigCellExtension]
    split_ifs with hu
    · have : 1 < ‖(show Fin l → Fin j → ℂ from OppositeRadicalCoordinate g.val)‖ := by
        by_contra! h
        exact hg ⟨hu, h⟩
      rw [αf, max_eq_left (by linarith)]; simp
    · rfl
end RankinSelbergTheory.UnitaryExponents
end
end
section
open Matrix MeasureTheory Finset Topology Filter
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.UnitaryExponents
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.L
variable {j l : ℕ}

def LowerBlockRows (g : Matrix (Fin (j + l)) (Fin (j + l)) ℂ) : Matrix (Fin l) (Fin j ⊕ Fin l) ℂ := (BlockReindexed g).submatrix Sum.inr id
def Gram (g : Matrix (Fin (j + l)) (Fin (j + l)) ℂ) : Matrix (Fin l) (Fin l) ℂ := LowerBlockRows g * (LowerBlockRows g)ᴴ

theorem Rw_mul {q : Matrix (Fin (j + l)) (Fin (j + l)) ℂ} (hq : bC q = 0) (g : Matrix (Fin (j + l)) (Fin (j + l)) ℂ) :
    LowerBlockRows (q * g) = bD q * LowerBlockRows g := by
  ext r c
  simp only [LowerBlockRows, blockReindexed_mul, submatrix_apply, id, Matrix.mul_apply, Fintype.sum_sum_type]
  have : ∀ x, BlockReindexed q (Sum.inr r) (Sum.inl x) = 0 := fun x => by
    have := congrFun (congrFun hq r) x; simpa [bC, toBlocks₂₁] using this
  simp only [this, zero_mul, Finset.sum_const_zero, zero_add]
  rfl

theorem Gram_mul {q : Matrix (Fin (j + l)) (Fin (j + l)) ℂ} (hq : bC q = 0) (g : Matrix (Fin (j + l)) (Fin (j + l)) ℂ) :
    (Gram (q * g)).det = (bD q).det * (Gram g).det * star (bD q).det := by
  rw [Gram, Rw_mul hq, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (LowerBlockRows g), det_mul, det_mul,
    det_conjTranspose]
  simp only [Gram]; ring

theorem Gram_K {k : G ℂ (j + l)} (hk : k ∈ MaximalCompactGL ℂ (j + l)) : Gram k.val = 1 := by
  have h : k.val * k.valᴴ = 1 := mul_eq_one_comm.1 (mem_unitaryMaximalCompact.1 hk)
  have h2 : BlockReindexed k.val * (BlockReindexed k.val)ᴴ = 1 := by
    have e : (BlockReindexed k.val)ᴴ = BlockReindexed k.valᴴ := by ext r c; simp [BlockReindexed]
    rw [e, ← blockReindexed_mul, h]; ext r c; simp [BlockReindexed, Matrix.one_apply]
  ext r c
  have := congrFun (congrFun h2 (Sum.inr r)) (Sum.inr c)
  simpa [Gram, LowerBlockRows, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply] using this

theorem Gram_pos (g : G ℂ (j + l)) : ∃ r : ℝ, 0 < r ∧ (Gram g.val).det = r := by
  obtain ⟨b, k, hk, hb, rfl⟩ := iwasawa_decomposition₂ g
  have hd := isUnit_det_lowerRightBlock_of_triangular hb
  refine ⟨Complex.normSq (bD b.val).det, Complex.normSq_pos.2 hd.ne_zero, ?_⟩
  rw [Units.val_mul, Gram_mul (bC_eq_zero_of_blockTriangular hb), Gram_K hk, det_one, mul_one, ← Complex.mul_conj]; rfl

theorem det_gram_leviCompact_mul {k : G ℂ (j + l)} (hk : k ∈ MaximalCompactInterLevi ℂ (j + l) j) (y : Matrix (Fin (j + l)) (Fin (j + l)) ℂ) :
    (Gram (k.val * y)).det = (Gram y).det := by
  obtain ⟨-, -, c1, d1⟩ := blocks_of_mem_KM hk
  rw [Gram_mul c1, d1, mul_comm _ (Gram y).det, mul_assoc]
  have := congrArg det (conjTranspose_br_mul_self hk)
  rw [det_mul, det_conjTranspose, det_one] at this
  rw [show (br k).det * star (br k).det = 1 by rw [mul_comm]; exact this, mul_one]

def ζf (c : ℝ) (g : G ℂ (j + l)) : ℝ := ((Gram g.val).det.re) ^ (-c)

theorem ζ_pos (c : ℝ) (g : G ℂ (j + l)) : 0 < ζf c g := by
  obtain ⟨r, r0, e⟩ := Gram_pos g
  rw [ζf, e, Complex.ofReal_re]; exact Real.rpow_pos_of_pos r0 _

theorem zetaFactor_leviCompact_mul (c : ℝ) {k : G ℂ (j + l)} (hk : k ∈ MaximalCompactInterLevi ℂ (j + l) j) (y : G ℂ (j + l)) : ζf c (k * y) = ζf c y := by
  rw [ζf, ζf, Units.val_mul, det_gram_leviCompact_mul hk]

theorem ζ_tri (c : ℝ) {b : G ℂ (j + l)} (hb : b.val.BlockTriangular id) (g : G ℂ (j + l)) :
    ζf c (b * g) = ‖(bD b.val).det‖ ^ (-(2 * c)) * ζf c g := by
  obtain ⟨r, r0, e⟩ := Gram_pos g
  rw [ζf, ζf, Units.val_mul, Gram_mul (bC_eq_zero_of_blockTriangular hb), e, mul_comm _ (r : ℂ), mul_assoc,
    show star (bD b.val).det = (starRingEnd ℂ) (bD b.val).det from rfl, Complex.mul_conj,
    ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
    Real.mul_rpow r0.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  push_cast; ring_nf

theorem ζ_cont (c : ℝ) : Continuous (ζf (j := j) (l := l) c) := by
  have cg : Continuous fun g : G ℂ (j + l) => (Gram g.val).det.re := by
    have : Continuous fun g : G ℂ (j + l) => LowerBlockRows g.val :=
      (Units.continuous_val.matrix_reindex _ _).matrix_submatrix _ _
    exact Complex.continuous_re.comp ((this.matrix_mul this.matrix_conjTranspose).matrix_det)
  refine continuous_iff_continuousAt.2 fun g => ?_
  obtain ⟨r, r0, e⟩ := Gram_pos g
  exact ContinuousAt.comp (g := fun x : ℝ => x ^ (-c)) (Real.continuousAt_rpow_const _ _
    (.inl (by rw [e, Complex.ofReal_re]; exact r0.ne'))) cg.continuousAt

theorem cB_chi_up_inv (a : Fin (j + l) → ℤ × ℂ) (c : ℝ) {b : G ℂ (j + l)} (hb : b.val.BlockTriangular id) :
    cB (fun i x => (chi (up j a c) i x)⁻¹) b = cB (fun i x => (chi a i x)⁻¹) b * ((‖(bD b.val).det‖ ^ (-(2 * c)) : ℝ) : ℂ) := by
  rw [det_lowerRightBlock_of_triangular hb, norm_prod, ← Real.finsetProd_rpow _ _ (fun _ _ => norm_nonneg _), Complex.ofReal_prod, cB, cB,
    Fin.prod_univ_add, Fin.prod_univ_add, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    have : ¬ j ≤ (Fin.castAdd l i).val := by simp
    simp only [chi, up, if_neg this]
  · refine Finset.prod_congr rfl fun i _ => ?_
    have hx := tri_ne hb (Fin.natAdd j i)
    have : j ≤ (Fin.natAdd j i).val := by simp
    simp only [chi, up, if_pos this]
    rw [complexCharacter_add_real _ _ _ hx, mul_inv, Real.rpow_neg (norm_nonneg _), Complex.ofReal_inv]; ring

def vt (c : ℝ) (v : G ℂ (j + l) → ℂ) (g : G ℂ (j + l)) : ℂ := (ζf c g : ℂ) * v g

theorem equivariant_twist_shifted_exponent (a : Fin (j + l) → ℤ × ℂ) (c : ℝ) {v : G ℂ (j + l) → ℂ} (e : Eqv (fun i x => (chi a i x)⁻¹) v) :
    Eqv (fun i x => (chi (up j a c) i x)⁻¹) (vt c v) := fun b g hb => by
  rw [vt, vt, ζ_tri c hb, e b g hb, cB_chi_up_inv a c hb]; push_cast; ring

theorem dag (a : Fin (j + l) → ℤ × ℂ) (an : Antitone fun i => (a i).2.re) (b : Brk (fun i => (a i).2.re) j)
    {φ v : G ℂ (j + l) → ℂ} (hf : Continuous φ) (e : Eqv (chi a) φ) (hv : Continuous v)
    (ev : Eqv (fun i x => (chi a i x)⁻¹) v) (z : ∀ g, ∫ k : MaximalCompactGL ℂ (j + l), φ k * v (k * g) ∂hm _ = 0) :
    ∀ m, ∫ k : MaximalCompactInterLevi ℂ (j + l) j, RightRadicalIntegral φ k.1 * v (k.1 * m) ∂hm _ = 0 := by
  have hE : Ext ℂ := ext
  have hM : Mon ℂ := mon
  have hG : GK ℂ := gk
  have q : ∀ i, IsQuasiCharacter₂ (chi a i) := fun i => LocalHarmonicAnalysis.Lr.G.qcC _ _
  have N := norm_exponent_torusCharacter a
  have pc := continuous_ph (n := j + l) (𝕜 := ℂ) hE
  let μ : Measure (LowerLeftBlockIndex (j + l) j → ℂ) := volume
  obtain ⟨B, B0, b1⟩ := bdK hf 1
  obtain ⟨B', B0', b2⟩ := bdK hv 1
  simp only [mul_one] at b1 b2
  have db : LeviCompactIntegralBound j (fun i => (a i).2.re) φ v (B * B') := ⟨by positivity, fun x y => by
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (integrable_of_continuous_compactSpace _ (by fun_prop)) (.of_forall fun s => ?_)
    rw [norm_mul, mul_mul_mul_comm]
    exact mul_le_mul (norm_le_mul_ph_of_eqv hE N e b1 _) (norm_le_mul_ph_of_eqv hE N.inv ev b2 _) (norm_nonneg _) (mul_nonneg B0 (sphericalFunction_pos _ _).le)⟩
  obtain ⟨c1, c0, hc⟩ := big (j + l) j μ inferInstance
  have d := inDualPrincipalSeries_of_eqv_inv q e ev
  have z1 : ∀ m, ∫ X, inn φ v X m ∂μ = 0 := fun m =>
    tendsto_nhds_unique_of_eventuallyEq (lim hE hM hG μ an b hf hv db m).2 tendsto_const_nhds (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have := form (fun F a b => (hc F a b).2) hf hv d ht (fun y => ev _ y (at_tri ht)) m
      rw [z] at this
      refine (mul_eq_zero.1 this.symm).resolve_left (mul_ne_zero (by simpa using c0.ne') (prod_ne_zero_iff.2 fun i _ => ?_))
      have := tri_ne (at_tri (𝕜 := ℂ) (n := j + l) (j := j) ht) i
      exact mul_ne_zero (inv_ne_zero (qc_ne (q i) this)) (by simp [this]))
  intro m
  have nc := continuous_nb (𝕜 := ℂ) (n := j + l) (j := j)
  obtain ⟨D, D0, hD⟩ := bdK hv m
  have cI : Continuous fun p : (LowerLeftBlockIndex (j + l) j → ℂ) × MaximalCompactInterLevi ℂ (j + l) j => φ (p.2.1 * nb j p.1) * v (p.2.1 * m) := by fun_prop
  have I := prod_int μ (hm (MaximalCompactInterLevi ℂ (j + l) j)) (F := fun X k => φ (k.1 * nb j X) * v (k.1 * m)) cI
    (fun k => (integrable_mul_nb_and_integral_eq hE hM hG μ an b N hf e b1 k.2).1.mul_const _)
    (C := (B * ∫ X, ph (fun i => (a i).2.re) (nb j X) ∂μ) * D) fun k => by
      simp only [norm_mul, integral_mul_const]
      exact mul_le_mul (integrable_mul_nb_and_integral_eq hE hM hG μ an b N hf e b1 k.2).2.1 (hD _ k.2.1) (norm_nonneg _)
        (mul_nonneg B0 (integral_nonneg fun _ => (sphericalFunction_pos _ _).le))
  have := z1 m
  unfold inn at this
  rw [integral_integral_swap I] at this
  rw [← this]
  refine integral_congr_ae (.of_forall fun k => ?_)
  simp only [RightRadicalIntegral]; rw [integral_mul_const]

theorem continuous_vt (c : ℝ) {v : G ℂ (j + l) → ℂ} (hv : Continuous v) : Continuous (vt c v) :=
  (Complex.continuous_ofReal.comp (ζ_cont c)).mul hv

theorem kill_up (a : Fin (j + l) → ℤ × ℂ) (an : Antitone fun i => (a i).2.re) (b : Brk (fun i => (a i).2.re) j)
    {φ : G ℂ (j + l) → ℂ} (hf : Continuous φ) (e : Eqv (chi a) φ) (c : ℝ) (hk : Kill a φ) :
    Kill (up j a c) (BigCellExtension c φ) := by
  obtain ⟨v, hv, ev, v0, z⟩ := hk
  have D := dag a an b hf e hv ev z
  refine ⟨vt c v, continuous_vt c hv, equivariant_twist_shifted_exponent a c ev, fun h => v0 (funext fun x => ?_), fun g => ?_⟩
  · have := congrFun h x
    simp only [vt, Pi.zero_apply, mul_eq_zero, Complex.ofReal_eq_zero] at this
    exact this.resolve_left (ζ_pos c x).ne'
  obtain ⟨c1, c0, hc⟩ := big (j + l) j (volume : Measure (LowerLeftBlockIndex (j + l) j → ℂ)) inferInstance
  have q'' : ∀ i, IsQuasiCharacter₂ (chi (up j a c) i) := fun i => LocalHarmonicAnalysis.Lr.G.qcC _ _
  have Fc : Continuous fun x => BigCellExtension c φ x * vt c v (x * g) :=
    (continuous_Ef a an b hf e c).mul ((continuous_vt c hv).comp (continuous_mul_const g))
  have FD : EqD fun x => BigCellExtension c φ x * vt c v (x * g) := by
    have := inDualPrincipalSeries_of_eqv_inv q'' (eqv_chi_up_Ef a c e) (equivariant_twist_shifted_exponent a c ev) 1 g
    simpa only [mul_one] using this
  rw [(hc _ Fc FD).2]
  have inner : ∀ X : LowerLeftBlockIndex (j + l) j → ℂ, ∫ k : MaximalCompactInterLevi ℂ (j + l) j, BigCellExtension c φ (k.1 * nb j X) * vt c v (k.1 * nb j X * g) ∂hm _ = 0 :=
    fun X => by
    have : ∀ k : MaximalCompactInterLevi ℂ (j + l) j, BigCellExtension c φ (k.1 * nb j X) * vt c v (k.1 * nb j X * g) =
        ((αf (lowerLeftBlockMatrix X) : ℂ) * (ζf c (nb j X * g) : ℂ)) * (RightRadicalIntegral φ k.1 * v (k.1 * (nb j X * g))) := fun k => by
      rw [Ef_mul_nb c φ k.2, vt, mul_assoc k.1, zetaFactor_leviCompact_mul c k.2]; ring
    simp only [this, integral_const_mul, D, mul_zero]
  simp only [inner, integral_zero, mul_zero]
end RankinSelbergTheory.UnitaryExponents
end
end
section
open NumberField Matrix Finset MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.UnitaryQuotientLemmas
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.L RankinSelbergTheory.UnitaryExponents
variable {n : ℕ}

abbrev nu (a : Fin n → ℤ × ℂ) : Fin n → ℝ := fun l => (a l).2.re

theorem low {a : Fin n → ℤ × ℂ} (h : Antitone (nu a)) (Y) {r c : Fin n} (e : r ≤ c) : nMQ a Y r c = 0 := by
  unfold nMQ; rw [dif_neg (not_lt.2 (h e))]

theorem tri {a : Fin n → ℤ × ℂ} (h : Antitone (nu a)) (Y) : (1 + nMQ a Y).BlockTriangular OrderDual.toDual := fun r c e => by
  have e' : r < c := e
  simp [low h Y e'.le, Matrix.one_apply_ne e'.ne]

theorem det_one_add_radicalMatrix {a : Fin n → ℤ × ℂ} (h : Antitone (nu a)) (Y) : (1 + nMQ a Y).det = 1 := by
  rw [det_of_isLowerTriangular _ (tri h Y)]
  simp [low h Y le_rfl]

theorem radicalElement_val {a : Fin n → ℤ × ℂ} (h : Antitone (nu a)) (Y) : (lowerUnipotentOfRadical a Y).val = 1 + nMQ a Y := by
  unfold lowerUnipotentOfRadical; rw [dif_pos (by rw [det_one_add_radicalMatrix h]; exact one_ne_zero)]; rfl

theorem continuous_radicalElement₂ {a : Fin n → ℤ × ℂ} (h : Antitone (nu a)) : Continuous (lowerUnipotentOfRadical a) := val_emb.continuous_iff.2 (by
  have : (Units.val ∘ lowerUnipotentOfRadical a) = fun Y => 1 + nMQ a Y := funext fun Y => radicalElement_val h Y
  rw [this]
  refine continuous_const.add (continuous_matrix fun r c => ?_)
  unfold nMQ
  split_ifs <;> fun_prop)

theorem last {a : Fin n → ℤ × ℂ} (h : Antitone (nu a)) (e : ¬ ∀ r c, nu a r = nu a c) :
    ∃ j, j < n ∧ Brk (nu a) j ∧ ∀ r c : Fin n, j ≤ r.val → j ≤ c.val → nu a r = nu a c := by
  classical
  have n0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | p
    · exact absurd (fun r => r.elim0) e
    · exact p
  let la : Fin n := ⟨n - 1, by omega⟩
  have P : ∃ i, ∃ h : i < n, nu a ⟨i, h⟩ = nu a la := ⟨n - 1, la.2, rfl⟩
  have hj := Nat.find_spec P
  obtain ⟨jl, hv⟩ := hj
  have lo : ∀ r : Fin n, nu a la ≤ nu a r := fun r => h (Fin.le_def.2 (by simp [la]; omega))
  have up : ∀ r : Fin n, Nat.find P ≤ r.val → nu a r = nu a la := fun r hr =>
    le_antisymm ((h (Fin.le_def.2 hr)).trans hv.le) (lo r)
  refine ⟨Nat.find P, jl, ⟨jl.le, fun r c hr hc => ?_⟩, fun r c hr hc => (up r hr).trans (up c hc).symm⟩
  rw [up c hc]
  refine lt_of_le_of_ne (lo r) fun q => Nat.find_min P hr ⟨r.2, ?_⟩
  exact q.symm

variable {j l : ℕ}
structure Sp (a : Fin (j + l) → ℤ × ℂ) : Prop where
  anti : Antitone (nu a)
  breakAtIndex : Brk (nu a) j
  cst : ∀ r c : Fin (j + l), j ≤ r.val → j ≤ c.val → nu a r = nu a c

abbrev rs (a : Fin (j + l) → ℤ × ℂ) : Fin j → ℤ × ℂ := fun i => a (Fin.castAdd l i)

theorem Sp.anti' {a : Fin (j + l) → ℤ × ℂ} (s : Sp a) : Antitone (nu (rs a)) := fun x y h =>
  s.anti (Fin.le_def.2 (by simpa using h))

def eF {a : Fin (j + l) → ℤ × ℂ} (s : Sp a) : OppositeRadicalPosition (rs a) ⊕ LowerLeftBlockIndex (j + l) j → OppositeRadicalPosition a :=
  Sum.elim (fun p => ⟨(Fin.castAdd l p.1.1, Fin.castAdd l p.1.2), p.2⟩)
    fun p => ⟨p.1, s.breakAtIndex.2 _ _ p.2.1 p.2.2⟩

theorem bijective_radicalPositionSplit {a : Fin (j + l) → ℤ × ℂ} (s : Sp a) : Function.Bijective (eF s) := by
  constructor
  · rintro (⟨⟨p, q⟩, h⟩ | ⟨⟨p, q⟩, h⟩) (⟨⟨p', q'⟩, h'⟩ | ⟨⟨p', q'⟩, h'⟩) e
    · simp only [eF, Sum.elim_inl, Subtype.mk.injEq, Prod.mk.injEq] at e
      congr 3
      · exact Fin.castAdd_injective _ _ e.1
      · exact Fin.castAdd_injective _ _ e.2
    · simp only [eF, Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq, Prod.mk.injEq] at e
      have := h'.2; have := p.2
      rw [← e.1] at h'
      simp at h'; omega
    · simp only [eF, Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq, Prod.mk.injEq] at e
      have := h.2; have := p'.2
      rw [e.1] at h
      simp at h; omega
    · simp only [eF, Sum.elim_inr, Subtype.mk.injEq] at e
      simp only [Sum.inr.injEq, Subtype.mk.injEq]
      exact e
  · rintro ⟨⟨r, c⟩, h⟩
    by_cases hr : r.val < j
    · have hc : c.val < j := by
        by_contra q
        have : r ≤ c := Fin.le_def.2 (by omega)
        exact absurd h (not_lt.2 (s.anti this))
      refine ⟨.inl ⟨(⟨r, hr⟩, ⟨c, hc⟩), ?_⟩, ?_⟩
      · have e1 : Fin.castAdd l (⟨r, hr⟩ : Fin j) = r := Fin.ext rfl
        have e2 : Fin.castAdd l (⟨c, hc⟩ : Fin j) = c := Fin.ext rfl
        show (a (Fin.castAdd l _)).2.re < (a (Fin.castAdd l _)).2.re
        rw [e1, e2]; exact h
      · exact Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext rfl))
    · have hc : c.val < j := by
        by_contra q
        exact h.ne (s.cst _ _ (not_lt.1 hr) (not_lt.1 q))
      exact ⟨.inr ⟨(r, c), hc, not_lt.1 hr⟩, rfl⟩

def eQ {a : Fin (j + l) → ℤ × ℂ} (s : Sp a) : OppositeRadicalPosition (rs a) ⊕ LowerLeftBlockIndex (j + l) j ≃ OppositeRadicalPosition a := Equiv.ofBijective _ (bijective_radicalPositionSplit s)

theorem blockDiagonal_mul_radicalMatrix (A : Matrix (Fin j) (Fin j) ℂ) (X : LowerLeftBlockIndex (j + l) j → ℂ) :
    bm A (1 : Matrix (Fin l) (Fin l) ℂ) * nM j X = nM j X := by
  ext r c
  rw [Matrix.mul_apply, Fin.sum_univ_add]
  have z : ∀ i : Fin j, nM j X (Fin.castAdd l i) c = 0 := fun i => by
    unfold nM; rw [dif_neg]; simp
  simp only [z, mul_zero, Finset.sum_const_zero, zero_add]
  induction r using Fin.addCases with
  | left r => simp [bm, z]
  | right r =>
    simp [bm, Matrix.one_apply]

theorem blockDiagonal_castAdd_castAdd (A : Matrix (Fin j) (Fin j) ℂ) (D : Matrix (Fin l) (Fin l) ℂ) (r c) :
    bm A D (Fin.castAdd l r) (Fin.castAdd l c) = A r c := by simp [bm]
theorem blockDiagonal_castAdd_natAdd (A : Matrix (Fin j) (Fin j) ℂ) (D : Matrix (Fin l) (Fin l) ℂ) (r c) :
    bm A D (Fin.castAdd l r) (Fin.natAdd j c) = 0 := by simp [bm]
theorem blockDiagonal_natAdd_castAdd (A : Matrix (Fin j) (Fin j) ℂ) (D : Matrix (Fin l) (Fin l) ℂ) (r c) :
    bm A D (Fin.natAdd j r) (Fin.castAdd l c) = 0 := by simp [bm]
theorem blockDiagonal_natAdd_natAdd (A : Matrix (Fin j) (Fin j) ℂ) (D : Matrix (Fin l) (Fin l) ℂ) (r c) :
    bm A D (Fin.natAdd j r) (Fin.natAdd j c) = D r c := by simp [bm]

theorem radicalElement_eq_emb_mul_oppositeUnipotent {a : Fin (j + l) → ℤ × ℂ} (s : Sp a) (Y m X) (h1 : ∀ p, Y (eQ s (.inl p)) = m p)
    (h2 : ∀ p, Y (eQ s (.inr p)) = X p) : lowerUnipotentOfRadical a Y = emb l (lowerUnipotentOfRadical (rs a) m) * nb j X := by
  refine Units.ext ?_
  rw [radicalElement_val s.anti]
  show _ = bm (lowerUnipotentOfRadical (rs a) m).val 1 * (1 + nM j X)
  rw [radicalElement_val s.anti', mul_add, mul_one, blockDiagonal_mul_radicalMatrix]
  ext r c
  rw [Matrix.add_apply, Matrix.add_apply]
  induction r using Fin.addCases with
  | left r =>
    have z : ∀ c, nM j X (Fin.castAdd l r) c = 0 := fun c => by unfold nM; rw [dif_neg]; simp
    rw [z, add_zero]
    induction c using Fin.addCases with
    | left c =>
      rw [blockDiagonal_castAdd_castAdd, Matrix.add_apply, Matrix.one_apply, Matrix.one_apply]
      simp only [Fin.castAdd_inj]
      congr 1
      unfold nMQ
      by_cases q : (a (Fin.castAdd l r)).2.re < (a (Fin.castAdd l c)).2.re
      · rw [dif_pos q, dif_pos q]; exact h1 ⟨(r, c), q⟩
      · rw [dif_neg q, dif_neg q]
    | right c =>
      have lt : Fin.castAdd l r < Fin.natAdd j c := Fin.lt_def.2 (by simp; omega)
      rw [blockDiagonal_castAdd_natAdd, low s.anti _ lt.le, Matrix.one_apply_ne lt.ne, add_zero]
  | right r =>
    induction c using Fin.addCases with
    | left c =>
      have lt : Fin.castAdd l c < Fin.natAdd j r := Fin.lt_def.2 (by simp; omega)
      have b := s.breakAtIndex.2 (Fin.castAdd l c) (Fin.natAdd j r) (by simp) (by simp)
      rw [blockDiagonal_natAdd_castAdd, Matrix.one_apply_ne lt.ne', zero_add, zero_add]
      unfold nMQ nM
      rw [dif_pos b, dif_pos (by simp)]
      exact h2 ⟨(Fin.natAdd j r, Fin.castAdd l c), by simp, by simp⟩
    | right c =>
      have z : nM j X (Fin.natAdd j r) (Fin.natAdd j c) = 0 := by unfold nM; rw [dif_neg]; simp
      have w : nMQ a Y (Fin.natAdd j r) (Fin.natAdd j c) = 0 := by
        unfold nMQ
        rw [dif_neg (not_lt.2 (s.cst _ _ (by simp) (by simp)).ge)]
      rw [blockDiagonal_natAdd_natAdd, z, w, Matrix.one_apply, Matrix.one_apply]
      simp

theorem norm_det_eq_one_of_mem_unitary₂ {k : G ℂ j} (hk : k ∈ MaximalCompactGL ℂ j) : ‖k.val.det‖ = 1 := by
  have := congrArg Matrix.det (mem_unitaryMaximalCompact.1 hk)
  rw [det_mul, det_conjTranspose, det_one] at this
  have h2 : ‖k.val.det‖ ^ 2 = 1 := by
    have := congrArg norm this
    rw [norm_mul, norm_star, norm_one] at this
    rw [sq]; exact this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2

theorem sphericalSection_emb_mul (ν : Fin (j + l) → ℝ) (h : G ℂ j) (hd : ‖h.val.det‖ = 1) : ∃ k ∈ MaximalCompactGL ℂ j, ∀ g : G ℂ (j + l),
    ph ν (emb l h * g) = ph (fun i => ν (Fin.castAdd l i)) h * ph ν (emb l k * g) := by
  obtain ⟨b, k, hk, hb, rfl⟩ := iwasawa_decomposition₂ h
  refine ⟨k, hk, fun g => ?_⟩
  have pb : ∏ i, ‖b.val i i‖ = 1 := by
    rw [Units.val_mul, det_mul, norm_mul, norm_det_eq_one_of_mem_unitary₂ hk, mul_one, det_of_isUpperTriangular hb, norm_prod] at hd
    exact hd
  have e : ph (fun i => ν (Fin.castAdd l i)) (b * k) =
      ∏ i, ‖b.val i i‖ ^ (dk ℂ * (ν (Fin.castAdd l i) + (rhoB j i).re)) := by
    rw [ph_blockTriangular_mul ext _ hb, ← one_mul k, ph_mul_maximalCompact ext _ _ hk, sphericalFunction_one ext, mul_one]
  rw [map_mul, mul_assoc, ph_blockTriangular_mul ext _ (emb_tri hb), e]
  congr 1
  rw [Fin.prod_univ_add]
  have z : ∀ i : Fin l, ‖(emb l b).val (Fin.natAdd j i) (Fin.natAdd j i)‖ = 1 := fun i => by
    show ‖bm _ _ _ _‖ = 1
    rw [blockDiagonal_natAdd_natAdd]; simp
  simp only [z, Real.one_rpow, Finset.prod_const_one, mul_one]
  have w : ∀ i : Fin j, (emb l b).val (Fin.castAdd l i) (Fin.castAdd l i) = b.val i i := fun i => blockDiagonal_castAdd_castAdd _ _ _ _
  simp only [w]
  have p0 := fun i => norm_pos_iff.2 (tri_ne hb i)
  have : ∀ i : Fin j, ‖b.val i i‖ ^ (dk ℂ * (ν (Fin.castAdd l i) + (rhoB (j + l) (Fin.castAdd l i)).re)) =
      ‖b.val i i‖ ^ (dk ℂ * (ν (Fin.castAdd l i) + (rhoB j i).re)) * ‖b.val i i‖ ^ (dk ℂ * (l / 2 : ℝ)) := fun i => by
    rw [← Real.rpow_add (p0 i), rho_re, rho_re]
    congr 1; simp; ring
  simp only [this, Finset.prod_mul_distrib]
  rw [Real.finsetProd_rpow _ _ fun i _ => norm_nonneg _, pb, Real.one_rpow, mul_one]

def RadicalCoordinatesEquiv {a : Fin (j + l) → ℤ × ℂ} (s : Sp a) : ((OppositeRadicalPosition (rs a) → ℂ) × (LowerLeftBlockIndex (j + l) j → ℂ)) ≃ᵐ (OppositeRadicalPosition a → ℂ) :=
  (MeasurableEquiv.sumPiEquivProdPi fun _ : OppositeRadicalPosition (rs a) ⊕ LowerLeftBlockIndex (j + l) j => ℂ).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : OppositeRadicalPosition a => ℂ) (eQ s))

theorem measurePreserving_radicalCoordinatesEquiv {a : Fin (j + l) → ℤ × ℂ} (s : Sp a) : MeasurePreserving (RadicalCoordinatesEquiv s) volume volume :=
  (volume_measurePreserving_sumPiEquivProdPi_symm _).trans (volume_measurePreserving_piCongrLeft _ _)

theorem radicalCoordinatesEquiv_inl {a : Fin (j + l) → ℤ × ℂ} (s : Sp a) (m X p) : RadicalCoordinatesEquiv s (m, X) (eQ s (.inl p)) = m p := by
  simp [RadicalCoordinatesEquiv, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  rfl
theorem radicalCoordinatesEquiv_inr {a : Fin (j + l) → ℤ × ℂ} (s : Sp a) (m X p) : RadicalCoordinatesEquiv s (m, X) (eQ s (.inr p)) = X p := by
  simp [RadicalCoordinatesEquiv, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  rfl

theorem w_int {ν : Fin (j + l) → ℝ} (hi : Integrable (fun X : LowerLeftBlockIndex (j + l) j → ℂ => ph ν (nb j X)) (volume : Measure (LowerLeftBlockIndex (j + l) j → ℂ)))
    {k : G ℂ (j + l)} (hk : k ∈ MaximalCompactInterLevi ℂ (j + l) j) : Integrable (fun X : LowerLeftBlockIndex (j + l) j → ℂ => ph ν (nb j (cj k X))) (volume : Measure (LowerLeftBlockIndex (j + l) j → ℂ)) ∧
      ∫ X : LowerLeftBlockIndex (j + l) j → ℂ, ph ν (nb j (cj k X)) = ∫ X : LowerLeftBlockIndex (j + l) j → ℂ, ph ν (nb j X) := by
  have mc := (cj (𝕜 := ℂ) (n := j + l) (j := j) k).continuous_of_finiteDimensional.measurable.aemeasurable (μ := (volume : Measure (LowerLeftBlockIndex (j + l) j → ℂ)))
  have ce : Continuous fun X : LowerLeftBlockIndex (j + l) j → ℂ => ph ν (nb j X) := (continuous_ph ext ν).comp continuous_nb
  constructor
  · have := map_cj_eq_self (volume : Measure (LowerLeftBlockIndex (j + l) j → ℂ)) hk
    exact (integrable_map_measure ce.aestronglyMeasurable mc).1 (this.symm ▸ hi)
  · conv_rhs => rw [← map_cj_eq_self (volume : Measure (LowerLeftBlockIndex (j + l) j → ℂ)) hk]
    rw [integral_map mc ce.aestronglyMeasurable]

theorem int_step {a : Fin (j + l) → ℤ × ℂ} (s : Sp a) (ih : Integrable fun m => ph (nu (rs a)) (lowerUnipotentOfRadical (rs a) m)) :
    Integrable fun Y => ph (nu a) (lowerUnipotentOfRadical a Y) := by
  rw [← (measurePreserving_radicalCoordinatesEquiv s).integrable_comp_emb (RadicalCoordinatesEquiv s).measurableEmbedding]
  have hF : ((fun Y => ph (nu a) (lowerUnipotentOfRadical a Y)) ∘ RadicalCoordinatesEquiv s) = fun p => ph (nu a) (emb l (lowerUnipotentOfRadical (rs a) p.1) * nb j p.2) := by
    funext ⟨m, X⟩
    simp only [Function.comp]
    rw [radicalElement_eq_emb_mul_oppositeUnipotent s _ m X (radicalCoordinatesEquiv_inl s m X) (radicalCoordinatesEquiv_inr s m X)]
  rw [hF]
  have c1 := continuous_radicalElement₂ s.anti'
  have c2 := continuous_nb (𝕜 := ℂ) (n := j + l) (j := j)
  have c3 := emb_cont (𝕜 := ℂ) (j := j) (l := l)
  have c4 := continuous_ph (n := j + l) (𝕜 := ℂ) ext (nu a)
  have cF : Continuous fun p : (OppositeRadicalPosition (rs a) → ℂ) × (LowerLeftBlockIndex (j + l) j → ℂ) =>
      ph (nu a) (emb l (lowerUnipotentOfRadical (rs a) p.1) * nb j p.2) := by fun_prop
  rw [Measure.volume_eq_prod, integrable_prod_iff cF.aestronglyMeasurable]
  have hw := integrable_ph_nb (n := j + l) ext mon gk (volume : Measure (LowerLeftBlockIndex (j + l) j → ℂ)) s.anti s.breakAtIndex
  have key : ∀ m, ∃ k, k ∈ MaximalCompactInterLevi ℂ (j + l) j ∧ ∀ X, ph (nu a) (emb l (lowerUnipotentOfRadical (rs a) m) * nb j X) =
      ph (nu (rs a)) (lowerUnipotentOfRadical (rs a) m) * ph (nu a) (nb j (cj k X)) := fun m => by
    obtain ⟨k, hk, e⟩ := sphericalSection_emb_mul (nu a) (lowerUnipotentOfRadical (rs a) m) (by rw [radicalElement_val s.anti', det_one_add_radicalMatrix s.anti']; simp)
    have hk' := emb_K (l := l) hk
    refine ⟨_, hk', fun X => ?_⟩
    rw [e, mul_nb_eq_nb_cj_mul hk', ph_mul_maximalCompact ext _ _ hk'.1]
  constructor
  · refine .of_forall fun m => ?_
    obtain ⟨k, hk, e⟩ := key m
    simp only [e]
    exact (w_int hw hk).1.const_mul _
  · refine (ih.mul_const (∫ X : LowerLeftBlockIndex (j + l) j → ℂ, ph (nu a) (nb j X))).congr (.of_forall fun m => ?_)
    obtain ⟨k, hk, e⟩ := key m
    simp only [e, Real.norm_of_nonneg (mul_pos (sphericalFunction_pos _ _) (sphericalFunction_pos _ _)).le]
    rw [integral_const_mul, (w_int hw hk).2]

theorem integrable_sphericalSection_radicalElement (n : ℕ) : ∀ a : Fin n → ℤ × ℂ, Antitone (nu a) → Integrable fun Y => ph (nu a) (lowerUnipotentOfRadical a Y) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a h
    by_cases e : ∀ r c, nu a r = nu a c
    · have : IsEmpty (OppositeRadicalPosition a) := ⟨fun p => p.2.ne (e _ _)⟩
      rw [volume_pi, Measure.pi_of_empty _ 0]
      exact integrable_dirac (by simp)
    · obtain ⟨j, jn, b, c⟩ := last h e
      obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le jn.le
      have s : Sp a := ⟨h, b, c⟩
      exact int_step s (ih j jn _ s.anti')

theorem nm (a : Fin n → ℤ × ℂ) : HasRealExponents (chi a) (nu a) := fun i x hx => by
  have p := norm_pos_iff.2 hx
  simp only [chi, chC, norm_mul, norm_zpow, norm_div, Complex.norm_real, norm_norm, div_self p.ne', _root_.one_zpow, one_mul]
  rw [Complex.norm_cpow_eq_rpow_re_of_pos p]
  simp

theorem gindikinKarpelevichBlockParabolic₂ : GindikinKarpelevichBlockParabolic := fun n a h φ c e => by
  obtain ⟨B, -, hB⟩ := bdK c 1
  simp only [mul_one] at hB
  refine ((integrable_sphericalSection_radicalElement n a h).const_mul B).mono' (c.comp (continuous_radicalElement₂ h)).aestronglyMeasurable (.of_forall fun Y => ?_)
  exact norm_le_mul_ph_of_eqv ext (nm a) e hB _
end RankinSelbergTheory.UnitaryQuotientLemmas
end
end
section
open NumberField Matrix Finset MeasureTheory
open scoped InnerProductSpace ComplexConjugate
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.UnitaryExponents
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.G LocalHarmonicAnalysis.NumberFieldFlath.ArchimedeanFlathFactors LocalHarmonicAnalysis.Lr.L ShintaniLocalBaseChange
variable {n : ℕ}


theorem isLieCompactModuleMap_mulFn_comp {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] [DecidableEq ι] {H : Type} [Group H]
    {j : GL ι 𝕜 →* H} {P P' : Submodule ℂ (GL ι 𝕜 → ℂ)} {V V' : Submodule ℂ (H → ℂ)} {T}
    (c c' : GL ι 𝕜 →* ℂ) (hc : ∀ g, c g * c' g = 1) (sm : SmoothG c')
    (sc : SmoothG c) (C : H →* ℂ) (hj : ∀ g, C (j g) = c g) (hV : ∀ φ ∈ V, (C : H → ℂ) * φ ∈ V')
    (sP : ∀ f ∈ P', SmoothG f) (hP : ∀ f ∈ P', (c' : _ → ℂ) * f ∈ P) (t1 : IsGKModuleMap j P V T) :
    IsGKModuleMap j P' V' (mulFn C ∘ₗ T ∘ₗ mulFn c') := by
  refine fun y hy => ⟨hV _ (t1 _ (hP y hy)).1, fun k hk => funext fun g => ?_, fun X g => ?_⟩
  · show C g * T (⇑c' * rt k y) g = C (g * j k) * T (⇑c' * y) (g * j k)
    rw [show ⇑c' * rt k y = c k • rt k (⇑c' * y) from funext fun x => by
      simp only [rt, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, map_mul]; linear_combination (-c' x * y (x * k)) * hc k,
      map_smul, (t1 _ (hP y hy)).2.1 k hk, C.map_mul, hj]
    simp [rt, mul_assoc]
  · show HasDerivAt (fun t => C _ * T (⇑c' * y) _) (C g * T (⇑c' * lD X y) g) 0
    simp only [map_mul, hj]
    have d := hasDerivAt_lD_of_smoothG sc X 1
    have d' := hasDerivAt_lD_of_smoothG sm X 1
    simp only [one_mul] at d d'
    have s : lD X c 1 + lD X c' 1 = 0 := by
      have := d.mul d'
      simp only [expG_zero, map_one, mul_one, one_mul] at this
      exact this.unique ((hasDerivAt_const _ 1).congr_of_eventuallyEq (.of_forall fun t => hc _))
    have e : lD X (⇑c' * y) = lD X c' 1 • (⇑c' * y) + ⇑c' * lD X y := funext fun x => lD_eq_of_hasDerivAt (by
      simp only [Pi.mul_apply, map_mul]
      refine ((d'.const_mul (c' x)).mul (hasDerivAt_lD_of_smoothG (sP y hy) X x)).congr_deriv ?_
      simp [expG_zero]; ring)
    refine ((d.const_mul (C g)).mul ((t1 _ (hP y hy)).2.2 X g)).congr_deriv ?_
    rw [show lieDerivativeAlong _ X _ = _ from e, map_add, map_smul]
    simp only [expG_zero, map_one, mul_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination C g * T (⇑c' * y) g * s

def sh (a : Fin n → ℤ × ℂ) (u : ℂ) : Fin n → ℤ × ℂ := fun i => ((a i).1, (a i).2 + u)

theorem detCharacter_mul_mem_complexPrincipalSeries (a : Fin n → ℤ × ℂ) (u : ℂ) {f} (hf : f ∈ ComplexPrincipalSeries a) :
    (charCompDet (complexCharHom 0 u) : GL (Fin n) ℂ → ℂ) * f ∈ ComplexPrincipalSeries (sh a u) := by
  rw [ComplexPrincipalSeries, ← span_principalSeriesKFinite] at *
  refine span_map (mulFn (charCompDet (complexCharHom 0 u))) (fun f hf => mem_prin_congr (fun i x hx => ?_) (cdet_mul_mem_prin (contDiffOn_complexCharHom _ _) hf)) f hf
  show complexCharHom 0 u x * chC (a i).1 (a i).2 x = chC (a i).1 ((a i).2 + u) x
  rw [show complexCharHom 0 u x = chC 0 u x from rfl, chC_mul _ _ _ _ hx]; simp [add_comm]

theorem sh_anti {a : Fin n → ℤ × ℂ} (h : Antitone fun l => (a l).2.re) (u : ℂ) : Antitone fun l => (sh a u l).2.re :=
  fun x y hxy => by simp only [sh, Complex.add_re]; linarith [h hxy]

theorem sh_sh (a : Fin n → ℤ × ℂ) (u u' : ℂ) : sh (sh a u) u' = sh a (u + u') := by
  funext i; simp [sh, add_assoc]

theorem detCharacter_mul_detCharacter (u u' : ℂ) (g : GL (Fin n) ℂ) : charCompDet (complexCharHom 0 u) g * charCompDet (complexCharHom 0 u') g = charCompDet (complexCharHom 0 (u + u')) g := by
  show chC 0 u g.val.det * chC 0 u' g.val.det = chC 0 (u + u') g.val.det
  rw [chC_mul _ _ _ _ g.det_ne_zero]; simp

theorem detCharacter_zero (g : GL (Fin n) ℂ) : charCompDet (complexCharHom 0 0) g = 1 := by
  show chC 0 0 g.val.det = 1; simp [chC]

theorem detCharacter_of_mem_unitary (u : ℂ) {k : GL (Fin n) ℂ} (hk : k ∈ MaximalCompactGL ℂ n) : charCompDet (complexCharHom 0 u) k = 1 := by
  show chC 0 u k.val.det = 1
  rw [complexChar_eq_zpow_mul_exp _ _ k.det_ne_zero]
  have : ‖k.val.det‖ = 1 := by
    have h := congrArg Matrix.det (mem_unitaryMaximalCompact.1 hk)
    rw [det_mul, det_conjTranspose, det_one] at h
    have h2 : ‖k.val.det‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq]; exact_mod_cast (Complex.normSq_eq_conj_mul_self).trans h
    nlinarith [norm_nonneg k.val.det]
  simp [this]

theorem nc {M : Submodule ℂ (GL (Fin n) ℂ → ℂ)} (hT : Tw M) (a : Fin n → ℤ × ℂ) (a1 : Antitone fun l => (a l).2.re) {T}
    (t : IsGKModuleMap (MonoidHom.id _) (ComplexPrincipalSeries a) M T) (t0 : ∃ f ∈ ComplexPrincipalSeries a, T f ≠ 0) :
    ∃ v, Continuous v ∧ Eqv (fun i x => (chi a i x)⁻¹) v ∧ v ≠ 0 ∧
      ∀ f ∈ ComplexPrincipalSeries a, T f = 0 → ∀ g, ∫ k : MaximalCompactGL ℂ n, f k * v (k * g) ∂hm _ = 0 := by
  obtain ⟨σ, a₀, s, ha, rfl⟩ := hT
  set u := s / 2
  have e : ∀ g : GL (Fin n) ℂ, charCompDet (complexCharHom 0 u) g = Complex.exp (s * Real.log ‖g.val.det‖) := fun g => by
    rw [cdet_apply_eq_det]
    refine (complexChar_eq_zpow_mul_exp _ _ g.det_ne_zero).trans ?_
    rw [zpow_zero, one_mul]; congr 1; simp only [u]; ring
  have hc : ∀ g : GL (Fin n) ℂ, charCompDet (complexCharHom 0 (-u)) g * charCompDet (complexCharHom 0 u) g = 1 := fun g => by
    rw [detCharacter_mul_detCharacter, neg_add_cancel, detCharacter_zero]
  have q : ∀ g : GL (Fin n) ℂ, charCompDet (complexCharHom 0 (-u)) g * Complex.exp (s * Real.log ‖g.val.det‖) = (1 : GL (Fin n) ℂ → ℂ) g :=
    fun g => by rw [← e, hc]; rfl
  set a' := sh a (-u)
  have ga' : IsGK (ComplexPrincipalSeries a') := by unfold ComplexPrincipalSeries; exact span_principalSeriesKFinite (𝕜 := ℂ) _ ▸ isGK_span_prin
  have back : ∀ f ∈ ComplexPrincipalSeries a', (charCompDet (complexCharHom 0 u) : GL (Fin n) ℂ → ℂ) * f ∈ ComplexPrincipalSeries a := fun f hf => by
    have := detCharacter_mul_mem_complexPrincipalSeries a' u hf
    rwa [show sh a' u = a by simp only [a', sh_sh, neg_add_cancel]; funext i; simp [sh]] at this
  have t' := isLieCompactModuleMap_mulFn_comp (j := MonoidHom.id _) (P' := ComplexPrincipalSeries a') (V' := MatrixCoefficientModule σ a₀) (charCompDet (complexCharHom 0 (-u))) (charCompDet (complexCharHom 0 u)) hc
    (smoothG_cdet (contDiffOn_complexCharHom _ _)) (smoothG_cdet (contDiffOn_complexCharHom _ _)) (charCompDet (complexCharHom 0 (-u))) (fun g => rfl) (tw_mem q)
    (fun f hf => (ga' f hf).1) back t
  set T' := mulFn (charCompDet (complexCharHom 0 (-u))) ∘ₗ T ∘ₗ mulFn (charCompDet (complexCharHom 0 u))
  have cc : ∀ f : GL (Fin n) ℂ → ℂ, (fun x => charCompDet (complexCharHom 0 u) x * (((charCompDet (complexCharHom 0 (-u)) : GL (Fin n) ℂ → ℂ) * f) x)) = f :=
    fun f => funext fun g => by simp only [Pi.mul_apply]; rw [← mul_assoc, mul_comm (charCompDet _ g), hc, one_mul]
  have T'e : ∀ f, T' ((charCompDet (complexCharHom 0 (-u)) : GL (Fin n) ℂ → ℂ) * f) = (charCompDet (complexCharHom 0 (-u)) : GL (Fin n) ℂ → ℂ) * T f := fun f => by
    simp only [T', LinearMap.coe_comp, Function.comp_apply, mulFn, LinearMap.coe_mk, AddHom.coe_mk]
    rw [cc f]; rfl
  obtain ⟨f₁, hf₁, t₁⟩ := t0
  have y1 : (charCompDet (complexCharHom 0 (-u)) : GL (Fin n) ℂ → ℂ) * f₁ ∈ ComplexPrincipalSeries a' := detCharacter_mul_mem_complexPrincipalSeries a (-u) hf₁
  have nz : ∀ f, (charCompDet (complexCharHom 0 (-u)) : GL (Fin n) ℂ → ℂ) * f = 0 → f = 0 := fun f h => funext fun g => by
    have := congrFun h g
    simp only [Pi.mul_apply, Pi.zero_apply, mul_eq_zero] at this
    exact this.resolve_left fun z => by simpa [z] using hc g
  have A' := admissible_principalSeries_complex (fun i => (a' i).1) (fun i => (a' i).2) (sh_anti a1 _)
  have A := admissible_principalSeries_complex (fun i => (a i).1) (fun i => (a i).2) a1
  obtain ⟨u₀, hu₀⟩ := (t' _ y1).1
  obtain ⟨p, hp, ep⟩ := standardModule_coefficients ext Lr.inv n σ a₀ _ (ComplexPrincipalSeries a') T' ha A'.qc A'.le A'.gk t' u₀
  have u0 : u₀.1 ≠ 0 := fun z => t₁ (nz _ (by
    rw [← T'e, ← hu₀, show u₀ = 0 from Subtype.ext z, map_zero]))
  have p0 : p ≠ 0 := by
    rintro rfl
    have := ep _ y1 u₀ hu₀.symm 1
    rw [show σ.ρ 1 u₀.1 = u₀.1 from (ur σ).one _] at this
    exact u0 (by simpa [Lr.pr] using this)
  obtain ⟨k0, hk, h2⟩ : ∃ k ∈ MaximalCompactGL ℂ n, p k ≠ 0 := by
    by_contra! z
    refine p0 (funext fun g => ?_)
    obtain ⟨b, k, hk, hb, rfl⟩ := iwasawa_decomposition₂ g
    rw [fe A' hp b k hb, z k hk, mul_zero]; rfl
  have hp₀ := back p hp
  obtain ⟨v, x⟩ := ex_v ext A hp₀
  refine ⟨v, x.c, x.e, fun z => ?_, fun f hf tf g => ?_⟩
  · have := x.k k0 hk
    rw [z, Pi.zero_apply, Pi.mul_apply, detCharacter_of_mem_unitary _ hk, one_mul] at this
    exact h2 (by simpa using this.symm)
  · rw [← coefficient_inv_eq_integral_compact Lr.inv A x hf g]
    have y0 : T' ((charCompDet (complexCharHom 0 (-u)) : GL (Fin n) ℂ → ℂ) * f) = cf σ 1 a₀ 0 := by rw [T'e, tf, map_zero]; simp
    have := ep _ (detCharacter_mul_mem_complexPrincipalSeries a (-u) hf) 0 y0 g⁻¹
    simp only [ZeroMemClass.coe_zero, map_zero, inner_zero_right] at this
    simp only [Lr.pr] at this ⊢
    have e2 : ∀ k : MaximalCompactGL ℂ n, (starRingEnd ℂ) (p k) * ((charCompDet (complexCharHom 0 (-u)) : GL (Fin n) ℂ → ℂ) * f) (k * g⁻¹) =
        charCompDet (complexCharHom 0 (-u)) g⁻¹ * ((starRingEnd ℂ) (((charCompDet (complexCharHom 0 u) : GL (Fin n) ℂ → ℂ) * p) k) * f (k * g⁻¹)) := fun k => by
      simp only [Pi.mul_apply, map_mul, detCharacter_of_mem_unitary _ k.2, one_mul, map_one]; ring
    simp only [e2, integral_const_mul] at this
    refine (mul_eq_zero.1 this.symm).resolve_left ?_
    intro z; simpa [z] using hc g⁻¹

theorem lq_of (hI : GindikinKarpelevichBlockParabolic) (hK : IntertwiningVanishesOnNoncyclic) (hN : NzQ) : UnitaryQuotientUniqueness := by
  intro n a M₁ M₂ a1 t1 t2 i1 i2 m1 m2
  obtain ⟨T₁, g1, f₁, hf₁, n₁⟩ := m1
  obtain ⟨T₂, g2, f₂, hf₂, n₂⟩ := m2
  have gk : IsGK (ComplexPrincipalSeries a) := by unfold ComplexPrincipalSeries; exact span_principalSeriesKFinite (𝕜 := ℂ) _ ▸ isGK_span_prin
  have ct : ∀ f ∈ ComplexPrincipalSeries a, Continuous f := fun f hf => LocalHarmonicAnalysis.Lr.G.continuous_of_smoothG (gk f hf).1
  have eq : ∀ f ∈ ComplexPrincipalSeries a, Eqv (chi a) f := fun f hf => hf.2.2
  obtain ⟨v₁, c₁, e₁, z₁, k₁⟩ := nc t1 a a1 g1 ⟨f₁, hf₁, n₁⟩
  obtain ⟨v₂, c₂, e₂, z₂, k₂⟩ := nc t2 a a1 g2 ⟨f₂, hf₂, n₂⟩
  have sub : ∀ f ∈ ComplexPrincipalSeries a, T₁ f = 0 → T₂ f = 0 := by
    intro f hf h1
    by_contra h2
    let N₁ : Submodule ℂ (GL (Fin n) ℂ → ℂ) :=
      { carrier := {x | x ∈ ComplexPrincipalSeries a ∧ T₁ x = 0}
        zero_mem' := ⟨Submodule.zero_mem _, map_zero _⟩
        add_mem' := fun ha hb => ⟨Submodule.add_mem _ ha.1 hb.1, by rw [map_add, ha.2, hb.2, add_zero]⟩
        smul_mem' := fun c x hx => ⟨Submodule.smul_mem _ c hx.1, by rw [map_smul, hx.2, smul_zero]⟩ }
    have Qle : N₁.map T₂ ≤ M₂ := by rintro _ ⟨y, hy, rfl⟩; exact (g2 y hy.1).1
    have hQ : IsGK (N₁.map T₂) := by
      rintro _ ⟨y, hy, rfl⟩
      refine ⟨(i2.1 _ (g2 y hy.1).1).1, (i2.1 _ (g2 y hy.1).1).2.1, fun k hk => ⟨_, ⟨(gk y hy.1).2.2.1 k hk, ?_⟩,
        (g2 y hy.1).2.1 k hk⟩, fun X => ⟨_, ⟨(gk y hy.1).2.2.2 X, ?_⟩, lieCompactModuleMap_lieDerivative g2 hy.1 X⟩⟩
      · rw [(g1 y hy.1).2.1 k hk, hy.2]; rfl
      · rw [lieCompactModuleMap_lieDerivative g1 hy.1 X, hy.2]
        funext g; simp [lieDerivativeAlong]
    rcases i2.2.2.1 _ Qle hQ with e | e
    · exact h2 ((Submodule.mem_bot ℂ).1 (e.le ⟨f, ⟨hf, h1⟩, rfl⟩))
    obtain ⟨φ, hφ, nφ⟩ := hN n a a1
    obtain ⟨x, ⟨hx, hx1⟩, ex⟩ := e.ge (g2 φ hφ).1
    have hd : φ - x ∈ ComplexPrincipalSeries a := Submodule.sub_mem _ hφ hx
    have d : T₂ (φ - x) = 0 := by rw [map_sub, ex, sub_self]
    have l1 := hK n a a1 x (ct x hx) (eq x hx) ⟨v₁, c₁, e₁, z₁, k₁ x hx hx1⟩
    have l2 := hK n a a1 _ (ct _ hd) (eq _ hd) ⟨v₂, c₂, e₂, z₂, k₂ _ hd d⟩
    refine nφ ?_
    have := integral_add (hI n a a1 x (ct x hx) (eq x hx)) (hI n a a1 _ (ct _ hd) (eq _ hd))
    simp only [LanglandsIntertwiningIntegralAtOne, Pi.sub_apply, add_sub_cancel] at this l1 l2 ⊢
    rw [this, l1, l2, add_zero]
  let A := T₁.domRestrict (ComplexPrincipalSeries a)
  let B := T₂.domRestrict (ComplexPrincipalSeries a)
  have hker : LinearMap.ker A ≤ LinearMap.ker B := fun x hx => sub x.1 x.2 hx
  obtain ⟨S, hS⟩ := LinearMap.exists_extend (((LinearMap.ker A).liftQ B hker) ∘ₗ A.quotKerEquivRange.symm.toLinearMap)
  have key : ∀ x ∈ ComplexPrincipalSeries a, S (T₁ x) = T₂ x := fun x hx => by
    have := LinearMap.congr_fun hS ⟨A ⟨x, hx⟩, LinearMap.mem_range_self _ _⟩
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype, LinearEquiv.coe_coe,
      LinearMap.quotKerEquivRange_symm_apply_image, Submodule.liftQ_apply] at this
    exact this
  have on := LocalHarmonicAnalysis.Lr.G.onto gk i1 g1 ⟨f₁, hf₁, n₁⟩
  refine ⟨S, fun y hy => ?_, T₁ f₂, (g1 f₂ hf₂).1, by rw [key f₂ hf₂]; exact n₂⟩
  obtain ⟨x, hx, rfl⟩ := on y hy
  refine ⟨by rw [key x hx]; exact (g2 x hx).1, fun k hk => ?_, fun X g => ?_⟩
  · have h1 : rt k (T₁ x) = T₁ (rt k x) := ((g1 x hx).2.1 k hk).symm
    rw [h1, key _ ((gk x hx).2.2.1 k hk), key x hx]; exact (g2 x hx).2.1 k hk
  · rw [key x hx, show lieDerivativeAlong (MonoidHom.id _) X (T₁ x) = T₁ (lD X x) from (lieCompactModuleMap_lieDerivative g1 hx X).symm,
      key _ ((gk x hx).2.2.2 X)]
    exact (g2 x hx).2.2 X g
end RankinSelbergTheory.UnitaryExponents
end
end
section
open NumberField Matrix Finset MeasureTheory
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory.UnitaryQuotientLemmas
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis LocalHarmonicAnalysis.Lr LocalHarmonicAnalysis.Lr.L RankinSelbergTheory.UnitaryExponents ShintaniLocalBaseChange
variable {n : ℕ}

theorem ex1 (a : Fin n → ℤ × ℂ) : ∃ f ∈ ComplexPrincipalSeries a, f 1 = 1 := by
  let P : (GL (Fin n) ℂ → ℂ) → Prop := fun f => SmoothG f ∧ IsRightTranslationFinite (UnitaryMaximalCompact ℂ (Fin n)) f
  have m {f g} (a : P f) (b : P g) : P (f * g) := ⟨smoothG_mul a.1 b.1, LocalHarmonicAnalysis.Lr.G.finiteUnder_mul_of_finiteUnder a.2 b.2⟩
  have o : P 1 := ⟨smoothG_const 1, BadulescuRenardClassification.finiteUnder_of_rightTranslate_mem (ℂ ∙ 1) fun _ _ => Submodule.mem_span_singleton_self _⟩
  have pw {f} (a : P f) (k : ℕ) : P (f ^ k) := by
    induction k with
    | zero => exact o
    | succ k ih => exact pow_succ f k ▸ m ih a
  have en (i) : P fun g => g.val i i := ⟨⟨fun x => x i i, by fun_prop, fun _ => rfl⟩,
    have := FiniteDimensional.span_of_finite ℂ (Set.finite_range fun c (g : GL (Fin n) ℂ) => g.val i c)
    BadulescuRenardClassification.finiteUnder_of_rightTranslate_mem (Submodule.span ℂ (Set.range fun c (g : GL (Fin n) ℂ) => g.val i c)) fun k _ => by
      have : rt k (fun g : GL (Fin n) ℂ => g.val i i) = ∑ c, k.val c i • fun g : GL (Fin n) ℂ => g.val i c := by
        funext g; simp [rt, mul_apply, mul_comm]
      exact this ▸ sum_mem fun c _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)⟩
  have st {f} (a : P f) : P (star f) := ⟨smoothG_star a.1, finiteUnder_semilinear_map a.2 (starLinearEquiv ℂ (A := _ → ℂ)).toLinearMap
    fun k hk => ⟨k, hk, 1, (one_smul _ _).symm⟩⟩
  let F : GL (Fin n) ℂ → ℂ := ∏ i, (fun g => g.val i i) ^ (a i).1.toNat * star (fun g => g.val i i) ^ (-(a i).1).toNat
  have hF : P F := prod_induction _ P (fun _ _ => m) o fun i _ => m (pw (en i) _) (pw (st (en i)) _)
  obtain ⟨f, -, f1, -, f2⟩ := (LocalHarmonicAnalysis.Lr.ext n).2.2 (fun i => chC (a i).1 (a i).2) F (fun i => LocalHarmonicAnalysis.Lr.G.qcC _ _) fun t ht tb k _ => by
    have e : (t⁻¹).val = t.valᴴ := Units.inv_eq_of_mul_eq_one_left (mem_unitaryMaximalCompact.1 ht)
    have := tri_inv tb
    rw [e] at this
    simp only [F, prod_apply, Pi.mul_apply, Pi.pow_apply, Pi.star_apply, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    have r : (t * k).val i i = t.val i i * k.val i i := by
      rw [Units.val_mul, mul_apply, sum_eq_single i (fun c _ h => ?_) (by simp)]
      rcases h.lt_or_gt with h | h
      · rw [tb h, zero_mul]
      · rw [show t.val i c = 0 from star_eq_zero.1 (this.1 h), zero_mul]
    have s : star (t.val i i) = (t.val i i)⁻¹ := this.2 i
    have nz := tri_ne tb i
    have n1 : ‖t.val i i‖ = 1 := by
      have := congrArg norm s
      rw [norm_star, norm_inv] at this
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [sq, one_pow]; nth_rw 1 [this]; exact inv_mul_cancel₀ (norm_ne_zero_iff.2 nz))
    rw [r, star_mul', s, chC, n1, mul_pow, mul_pow, inv_pow, ← zpow_natCast (t.val i i), ← zpow_natCast (t.val i i)]
    conv_rhs => rw [← Int.toNat_sub_toNat_neg (a i).1, zpow_sub₀ (by simpa using nz)]
    simp; ring
  have := hF.2
  unfold IsRightTranslationFinite at this
  refine ⟨f, f2 hF.1 (Submodule.finiteDimensional_of_le (S₂ := (Submodule.span ℂ ((fun k => rt k F) ''
    (UnitaryMaximalCompact ℂ (Fin n) : Set _))).map (LinearMap.funLeft ℂ ℂ Subtype.val)) (Submodule.span_le.2 (by
      rintro _ ⟨k, rfl⟩; exact ⟨_, rightTranslate_mem_span_translates F k.2, rfl⟩))), ?_⟩
  rw [f1 1 (one_mem _)]
  simp [F]

theorem dec (g : G ℂ n) (L : ∀ r c : Fin n, r < c → g.val r c = 0) (D : ∀ r, g.val r r = 1) (i : ℕ) :
    ∃ (p : G ℂ n) (X : LowerLeftBlockIndex n i → ℂ), MemMaximalParabolic i p ∧ g = p * nb i X ∧
      ∀ q : LowerLeftBlockIndex n i, q.1.1.val = i → X q = g.val q.1.1 q.1.2 := by
  classical
  let e : Fin n → ℂ := fun c => if i ≤ c.val then 1 else 0
  have T : g.val.BlockTriangular OrderDual.toDual := fun r c h => L r c h
  have := g.invertible
  have Wl : ∀ r c : Fin n, r < c → (g⁻¹).val r c = 0 := fun r c h => by
    have t : (g⁻¹).val.BlockTriangular OrderDual.toDual := by
      rw [coe_units_inv]; exact blockTriangular_inv_of_blockTriangular T
    exact t h
  obtain ⟨w, hw⟩ : ∃ w, w = (g⁻¹).val := ⟨_, rfl⟩
  rw [← hw] at Wl
  have gw : g.val * w = 1 := by rw [hw]; exact g.mul_inv
  have wr : ∀ r, w r r = 1 := fun r => by
    have := congrFun (congrFun gw r) r
    rw [mul_apply, sum_eq_single r (fun d _ hd => ?_) (by simp), D, one_mul, one_apply_eq] at this
    · exact this
    · rcases lt_or_gt_of_ne hd with h | h
      · rw [Wl d r h, mul_zero]
      · rw [L r d h, zero_mul]
  let M := w * diagonal e * g.val
  let X : LowerLeftBlockIndex n i → ℂ := fun q => M q.1.1 q.1.2
  have hN : ∀ b : Fin n, b.val < i → ∀ d : Fin n, nM i X d b = e d * M d b := fun b hb d => by
    unfold nM
    by_cases h : i ≤ d.val
    · rw [dif_pos ⟨hb, h⟩]; simp [e, h, X]
    · rw [dif_neg (by tauto)]; simp [e, h]
  have ewe : diagonal e * w * diagonal e = w * diagonal e := by
    ext r c
    simp only [mul_diagonal, diagonal_mul]
    by_cases h1 : i ≤ c.val
    · by_cases h2 : i ≤ r.val
      · simp [e, h2]
      · have : r < c := Fin.lt_def.2 (by omega)
        simp [Wl r c this]
    · simp [e, h1]
  have G1 : g.val * diagonal e * M = diagonal e * g.val := calc
    _ = g.val * (diagonal e * w * diagonal e) * g.val := by simp only [M, Matrix.mul_assoc]
    _ = (g.val * w) * diagonal e * g.val := by rw [ewe]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [gw, Matrix.one_mul]
  refine ⟨g * (nb i X)⁻¹, X, ?_, by simp, ?_⟩
  · intro a b hb ha
    show (g.val * (1 - nM i X)) a b = 0
    have := congrFun (congrFun G1 a) b
    rw [Matrix.mul_assoc, mul_apply, diagonal_mul] at this
    simp only [diagonal_mul, ← hN b hb] at this
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_apply, mul_apply, this]
    simp [e, ha]
  · intro q hq
    show M q.1.1 q.1.2 = _
    obtain ⟨⟨r, b⟩, h1, h2⟩ := q
    simp only at hq ⊢
    show (w * diagonal e * g.val) r b = g.val r b
    rw [mul_apply, sum_eq_single r (fun c _ hc => ?_) (by simp)]
    · simp [e, hq, wr]
    · rw [mul_diagonal]
      rcases lt_or_gt_of_ne hc with h | h
      · have : c.val < i := by rw [← hq]; exact h
        simp [e, not_le.2 this]
      · rw [Wl r c h]; simp

theorem nQ_zero_eq_one {a : Fin n → ℤ × ℂ} (h : Antitone (nu a)) : lowerUnipotentOfRadical a 0 = 1 := Units.ext (by
  rw [radicalElement_val h]
  ext r c
  simp [nMQ])

theorem nzQ : NzQ := fun n a h => by
  have h' : Antitone (nu a) := h
  choose ψ p1 p2 p3 using psi (𝕜 := ℂ) n
  obtain ⟨f₀, h0, f1⟩ := ex1 a
  have mul : ∀ i, ∀ f ∈ ComplexPrincipalSeries a, ψ i * f ∈ ComplexPrincipalSeries a := fun i f hf => ⟨smoothG_mul (p1 i).1 hf.1, G.finiteUnder_mul_of_finiteUnder (p1 i).2.1 hf.2.1,
    fun b g hb => by simp only [Pi.mul_apply, p2 i b g (tri_P hb i), hf.2.2 b g hb]; ring⟩
  have pw : ∀ i m, ∀ f ∈ ComplexPrincipalSeries a, ψ i ^ m * f ∈ ComplexPrincipalSeries a := fun i m f hf => by
    induction m with
    | zero => simpa using hf
    | succ m ih => rw [pow_succ', mul_assoc]; exact mul i _ ih
  have pr : ∀ (N m : ℕ), (∏ i ∈ range m, ψ i ^ N) * f₀ ∈ ComplexPrincipalSeries a := fun N m => by
    induction m with
    | zero => simpa using h0
    | succ m ih => rw [prod_range_succ_comm, mul_assoc]; exact pw _ _ _ ih
  have hv : ∀ i Y, ∃ t : ℝ, ψ i (lowerUnipotentOfRadical a Y) = t ∧ 0 ≤ t ∧ t ≤ 1 ∧ ∀ q : OppositeRadicalPosition a, q.1.1.val = i → t ≤ (1 + ‖Y q‖ ^ 2)⁻¹ := fun i Y => by
    have v := radicalElement_val h' Y
    obtain ⟨p, X, hp, e, hX⟩ := dec (lowerUnipotentOfRadical a Y) (fun r c rc => by simp [v, low h' Y rc.le, Matrix.one_apply_ne rc.ne])
      (fun r => by simp [v, low h' Y le_rfl]) i
    have M := (mon n i i X 1 zero_le_one le_rfl).2.2.2.2
    have d0 : 0 < RowExteriorNorm i (nb i X) ^ 2 := pow_pos (rowExteriorNorm_pos _ _) 2
    refine ⟨(RowExteriorNorm i (nb i X) ^ 2)⁻¹, by rw [e, p2 i p _ hp, p3 i X], by positivity, ?_, fun q hq => ?_⟩
    · exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ‖X‖])
    · refine (inv_anti₀ (by positivity) M).trans (inv_anti₀ (by positivity) ?_)
      obtain ⟨⟨r, c⟩, hl⟩ := q
      simp only at hq hl ⊢
      have hc : c.val < i := by
        by_contra z
        have : r ≤ c := Fin.le_def.2 (by omega)
        exact absurd hl (not_lt.2 (h this))
      have x := hX ⟨(r, c), hc, hq.ge⟩ hq
      have y : Y ⟨(r, c), hl⟩ = X ⟨(r, c), hc, hq.ge⟩ := by
        have rc : r ≠ c := fun e => by rw [e] at hl; exact lt_irrefl _ hl
        rw [x, v]
        show Y _ = (1 + nMQ a Y) r c
        rw [Matrix.add_apply, Matrix.one_apply_ne rc]
        simp [nMQ, hl]
      have := norm_le_pi_norm X ⟨(r, c), hc, hq.ge⟩
      rw [y]
      gcongr
  let q : (OppositeRadicalPosition a → ℂ) → ℝ := fun Y => ∏ i ∈ range n, (ψ i (lowerUnipotentOfRadical a Y)).re
  have hre : ∀ i Y, ((ψ i (lowerUnipotentOfRadical a Y)).re : ℂ) = ψ i (lowerUnipotentOfRadical a Y) := fun i Y => by
    obtain ⟨t, e, -⟩ := hv i Y
    rw [e]; simp
  have hq : ∀ Y, (q Y : ℂ) = ∏ i ∈ range n, ψ i (lowerUnipotentOfRadical a Y) := fun Y => by
    simp only [q]; push_cast; exact prod_congr rfl fun i _ => hre i Y
  have nc := continuous_radicalElement₂ h'
  have qc : Continuous q := continuous_finsetProd _ fun i _ =>
    Complex.continuous_re.comp ((continuous_of_smoothG₄ (p1 i).1).comp nc)
  have r0 : ∀ i Y, 0 ≤ (ψ i (lowerUnipotentOfRadical a Y)).re := fun i Y => by
    obtain ⟨t, e, t0, -⟩ := hv i Y
    rw [e]; simpa using t0
  have r1 : ∀ i Y, (ψ i (lowerUnipotentOfRadical a Y)).re ≤ 1 := fun i Y => by
    obtain ⟨t, e, -, t1, -⟩ := hv i Y
    rw [e]; simpa using t1
  have q0 : ∀ Y, 0 ≤ q Y := fun Y => prod_nonneg fun i _ => r0 i Y
  have qle : ∀ Y, q Y ≤ 1 := fun Y => prod_le_one₀ (fun i _ => r0 i Y) fun i _ => r1 i Y
  have qall : ∀ Y (p : OppositeRadicalPosition a), q Y ≤ (1 + ‖Y p‖ ^ 2)⁻¹ := fun Y p => by
    have m : p.1.1.val ∈ range n := mem_range.2 p.1.1.2
    obtain ⟨t, e, t0, t1, t2⟩ := hv p.1.1.val Y
    have : (ψ p.1.1.val (lowerUnipotentOfRadical a Y)).re = t := by rw [e]; simp
    simp only [q]
    rw [← mul_prod_erase _ _ m, this]
    calc _ ≤ t * 1 := mul_le_mul_of_nonneg_left (prod_le_one₀ (fun i _ => r0 i Y) fun i _ => r1 i Y) t0
      _ ≤ _ := by rw [mul_one]; exact t2 p rfl
  have q2 : ∀ Y, q Y ≤ (1 + ‖Y‖ ^ 2)⁻¹ := fun Y => by
    rcases (q0 Y).eq_or_lt with z | qp
    · rw [← z]; positivity
    have s0 : 0 ≤ (q Y)⁻¹ - 1 := sub_nonneg.2 (one_le_inv₀ qp |>.2 (qle Y))
    have hR : ‖Y‖ ≤ √((q Y)⁻¹ - 1) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun p =>
      Real.le_sqrt_of_sq_le (by
        have := (le_inv_comm₀ qp (by positivity)).1 (qall Y p)
        linarith)
    have h2 : ‖Y‖ ^ 2 ≤ (q Y)⁻¹ - 1 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hR 2
      rwa [Real.sq_sqrt s0] at this
    exact (le_inv_comm₀ qp (by positivity)).2 (by linarith)
  have ψ1 : ∀ i, ψ i 1 = 1 := fun i => by simpa [lowerUnipotent_zero₄, RowExteriorNorm, iwasawaDiag_one ext] using p3 i 0
  have q1 : q 0 = 1 := by simp [q, nQ_zero_eq_one h', ψ1]
  obtain ⟨N, hN⟩ := laplace (volume : Measure (OppositeRadicalPosition a → ℂ)) ((continuous_of_smoothG₄ h0.1).comp nc) (gindikinKarpelevichBlockParabolic₂ n a h f₀ (continuous_of_smoothG₄ h0.1) h0.2.2)
    (by simp [nQ_zero_eq_one h', f1]) qc q1 q0 q2
  refine ⟨_, pr N n, ?_⟩
  unfold LanglandsIntertwiningIntegralAtOne
  convert hN using 3 with Y
  rw [hq, Pi.mul_apply, prod_apply, ← prod_pow]
  simp
end RankinSelbergTheory.UnitaryQuotientLemmas
end
end
