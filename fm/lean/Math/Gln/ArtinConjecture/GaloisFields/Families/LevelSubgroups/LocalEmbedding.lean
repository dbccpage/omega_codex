import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.CochainOperators.MonoidAction
set_option autoImplicit false
open IsDedekindDomain
open scoped RestrictedProduct
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalElementExistence

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  {n : Type*} [Fintype n] [DecidableEq n]

def ev (v : HeightOneSpectrum R) : FiniteAdeleRing R K →+* v.adicCompletion K :=
  RestrictedProduct.evalRingHom _ v

lemma one_entry_mem (v : HeightOneSpectrum R) (i j : n) :
    ((1 : Matrix n n (v.adicCompletion K)) i j) ∈ v.adicCompletionIntegers K := by
  by_cases hij : i = j
  · subst hij; rw [Matrix.one_apply_eq]; exact one_mem _
  · rw [Matrix.one_apply_ne hij]; exact zero_mem _

def locEntry (w : HeightOneSpectrum R) (i j : n) (x : w.adicCompletion K) : FiniteAdeleRing R K :=
  (RestrictedProduct.mk
    (Function.update (fun v : HeightOneSpectrum R => ((1 : Matrix n n (v.adicCompletion K)) i j)) w x)
    (by
      rw [Filter.eventually_cofinite]
      refine (Set.finite_singleton w).subset ?_
      intro v hv
      by_contra h
      apply hv
      rw [Function.update_of_ne h]
      exact one_entry_mem v i j) :
    Πʳ v : HeightOneSpectrum R, [v.adicCompletion K, v.adicCompletionIntegers K])

def localMatrixEmbedding₂ (w : HeightOneSpectrum R) (m : Matrix n n (w.adicCompletion K)) : Matrix n n (FiniteAdeleRing R K) :=
  fun i j => locEntry w i j (m i j)

lemma map_localMatrixEmbedding_self (w : HeightOneSpectrum R) (m : Matrix n n (w.adicCompletion K)) :
    (localMatrixEmbedding₂ w m).map (ev w) = m := by
  refine Matrix.ext fun i j => ?_
  show Function.update (fun v : HeightOneSpectrum R => ((1 : Matrix n n (v.adicCompletion K)) i j)) w (m i j) w = m i j
  rw [Function.update_self]

lemma map_localMatrixEmbedding_of_ne (w v : HeightOneSpectrum R) (h : v ≠ w) (m : Matrix n n (w.adicCompletion K)) :
    (localMatrixEmbedding₂ w m).map (ev v) = 1 := by
  refine Matrix.ext fun i j => ?_
  show Function.update (fun v : HeightOneSpectrum R => ((1 : Matrix n n (v.adicCompletion K)) i j)) w (m i j) v = _
  rw [Function.update_of_ne h]

lemma mat_ext {M M' : Matrix n n (FiniteAdeleRing R K)}
    (h : ∀ v : HeightOneSpectrum R, M.map (ev v) = M'.map (ev v)) : M = M' := by
  refine Matrix.ext fun i j => ?_
  exact Subtype.ext (funext fun v => congrFun (congrFun (h v) i) j)

lemma localMatrixEmbedding_mul (w : HeightOneSpectrum R) (m m' : Matrix n n (w.adicCompletion K)) :
    localMatrixEmbedding₂ w (m * m') = localMatrixEmbedding₂ w m * localMatrixEmbedding₂ w m' := by
  apply mat_ext
  intro v
  rw [Matrix.map_mul]
  by_cases h : v = w
  · subst h; rw [map_localMatrixEmbedding_self, map_localMatrixEmbedding_self, map_localMatrixEmbedding_self]
  · rw [map_localMatrixEmbedding_of_ne w v h, map_localMatrixEmbedding_of_ne w v h, map_localMatrixEmbedding_of_ne w v h, mul_one]

lemma localMatrixEmbedding_one (w : HeightOneSpectrum R) : localMatrixEmbedding₂ w (1 : Matrix n n (w.adicCompletion K)) = 1 := by
  apply mat_ext
  intro v
  rw [Matrix.map_one _ (map_zero _) (map_one _)]
  by_cases h : v = w
  · subst h; rw [map_localMatrixEmbedding_self]
  · rw [map_localMatrixEmbedding_of_ne w v h]

def locU (w : HeightOneSpectrum R) (a : GL n (w.adicCompletion K)) : GL n (FiniteAdeleRing R K) :=
  ⟨localMatrixEmbedding₂ w a.val, localMatrixEmbedding₂ w a.inv, by rw [← localMatrixEmbedding_mul, a.val_inv, localMatrixEmbedding_one],
    by rw [← localMatrixEmbedding_mul, a.inv_val, localMatrixEmbedding_one]⟩

end ArtinGaloisProofs.LocalElementExistence
