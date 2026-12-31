import Gln.ArtinConjecture.GaloisFields.Statements.EtaleLocalStructure.MinimalComplex
set_option autoImplicit false

open Matrix

namespace ArtinGaloisProofs.ComplexSummandSplitting

variable {R : Type} [CommRing R]

lemma transfer {r k rD : ℕ → ℕ}
    (d : ∀ i, Matrix (Fin (r (i + 1))) (Fin (r i)) R) (E : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R)
    (U : ∀ i, Matrix (Fin (r i)) (Fin (k i)) R) (V : ∀ i, Matrix (Fin (k i)) (Fin (r i)) R)
    (d1 : ∀ i, Matrix (Fin (k (i + 1))) (Fin (k i)) R)
    (dD : ∀ i, Matrix (Fin (rD (i + 1))) (Fin (rD i)) R)
    (f : ∀ i, Matrix (Fin (k i)) (Fin (rD i)) R) (g : ∀ i, Matrix (Fin (rD i)) (Fin (k i)) R)
    (hVU : ∀ i, V i * U i = 1) (hUV : ∀ i, U i * V i = E i)
    (hdU : ∀ i, d i * U i = U (i + 1) * d1 i) (hVd : ∀ i, V (i + 1) * d i = d1 i * V i)
    (hf : ∀ i, d1 i * f i = f (i + 1) * dD i) (hg : ∀ i, dD i * g i = g (i + 1) * d1 i)
    (hgf : ArtinGalois.Fam.ChainHomotopic dD (fun i => g i * f i) 1)
    (hfg : ArtinGalois.Fam.ChainHomotopic d1 (fun i => f i * g i) 1) :
    (∀ i, d i * (U i * f i) = (U (i + 1) * f (i + 1)) * dD i) ∧
    (∀ i, dD i * (g i * V i) = (g (i + 1) * V (i + 1)) * d i) ∧
    ArtinGalois.Fam.ChainHomotopic dD (fun i => (g i * V i) * (U i * f i)) 1 ∧
    ArtinGalois.Fam.ChainHomotopic d (fun i => (U i * f i) * (g i * V i)) E := by
  refine ⟨fun i => ?_, fun i => ?_, ?_, ?_⟩
  · rw [← Matrix.mul_assoc, hdU, Matrix.mul_assoc, hf, ← Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc, hg, Matrix.mul_assoc, ← hVd, ← Matrix.mul_assoc]
  · have e : (fun i => (g i * V i) * (U i * f i)) = fun i => g i * f i := by
      funext i
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (V i), hVU, Matrix.one_mul]
    rw [e]
    exact hgf
  · obtain ⟨h, h0, hs⟩ := hfg
    have key : ∀ i, U i * f i * (g i * V i) - E i = U i * (f i * g i - 1) * V i := fun i => by
      rw [← hUV i]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
    refine ⟨fun i => U i * h i * V (i + 1), ?_, fun i => ?_⟩
    · have h0' : f 0 * g 0 - 1 = h 0 * d1 0 := h0
      show U 0 * f 0 * (g 0 * V 0) - E 0 = _
      rw [key, h0']
      simp only [Matrix.mul_assoc]
      rw [← hVd]
    · have hs' : f (i + 1) * g (i + 1) - 1 = d1 i * h i + h (i + 1) * d1 (i + 1) := hs i
      show U (i + 1) * f (i + 1) * (g (i + 1) * V (i + 1)) - E (i + 1) = _
      rw [key, hs', Matrix.mul_add, Matrix.add_mul]
      congr 1
      · simp only [← Matrix.mul_assoc]
        rw [← hdU]
      · simp only [Matrix.mul_assoc]
        rw [← hVd]

lemma summand {r k : ℕ → ℕ}
    (d : ∀ i, Matrix (Fin (r (i + 1))) (Fin (r i)) R) (E : ∀ i, Matrix (Fin (r i)) (Fin (r i)) R)
    (U : ∀ i, Matrix (Fin (r i)) (Fin (k i)) R) (V : ∀ i, Matrix (Fin (k i)) (Fin (r i)) R)
    (hd : ∀ i, d (i + 1) * d i = 0) (hc : ArtinGalois.Fam.IsChain d E)
    (hVU : ∀ i, V i * U i = 1) (hUV : ∀ i, U i * V i = E i) :
    (∀ i, d i * U i = U (i + 1) * (V (i + 1) * d i * U i)) ∧
    (∀ i, V (i + 1) * d i = (V (i + 1) * d i * U i) * V i) ∧
    (∀ i, (V (i + 1 + 1) * d (i + 1) * U (i + 1)) * (V (i + 1) * d i * U i) = 0) := by
  have hEU : ∀ i, E i * U i = U i := fun i => by rw [← hUV i, Matrix.mul_assoc, hVU, Matrix.mul_one]
  have hVE : ∀ i, V i * E i = V i := fun i => by rw [← hUV i, ← Matrix.mul_assoc, hVU, Matrix.one_mul]
  have h1 : ∀ i, d i * U i = U (i + 1) * (V (i + 1) * d i * U i) := fun i => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hUV, ← hc i, Matrix.mul_assoc, hEU]
  have h2 : ∀ i, V (i + 1) * d i = (V (i + 1) * d i * U i) * V i := fun i => by
    rw [Matrix.mul_assoc, hUV, Matrix.mul_assoc, hc i, ← Matrix.mul_assoc, hVE]
  refine ⟨h1, h2, fun i => ?_⟩
  rw [Matrix.mul_assoc, ← h1 i, Matrix.mul_assoc (V (i + 1 + 1)), ← Matrix.mul_assoc (d (i + 1)), hd,
    Matrix.zero_mul, Matrix.mul_zero]

lemma rank_zero {k rD : ℕ → ℕ} {K : Type} [Field K] (ρ : R →+* K)
    (dD : ∀ i, Matrix (Fin (rD (i + 1))) (Fin (rD i)) R)
    (f : ∀ i, Matrix (Fin (k i)) (Fin (rD i)) R) (g : ∀ i, Matrix (Fin (rD i)) (Fin (k i)) R)
    (h0 : ∀ i a b, ρ (dD i a b) = 0) (hgf : ArtinGalois.Fam.ChainHomotopic dD (fun i => g i * f i) 1)
    (i : ℕ) (hk : k (i + 1) = 0) : rD (i + 1) = 0 := by
  obtain ⟨h, -, hs⟩ := hgf
  have hz : ∀ j, (dD j).map ρ = 0 := fun j => by
    ext a b
    exact h0 j a b
  have hgf0 : g (i + 1) * f (i + 1) = 0 := by
    ext a b
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    exact absurd c.isLt (by omega)
  have e : g (i + 1) * f (i + 1) - 1 = dD i * h i + h (i + 1) * dD (i + 1) := hs i
  rw [hgf0] at e
  have e' := congrArg (fun M => Matrix.map M ρ) e
  simp [Matrix.map_add, Matrix.map_mul, hz, Matrix.map_sub, Matrix.map_one] at e'
  by_contra hne
  haveI : NeZero (rD (i + 1)) := ⟨hne⟩
  exact one_ne_zero (α := K) (by simpa using congrFun (congrFun e' 0) 0)

end ArtinGaloisProofs.ComplexSummandSplitting
