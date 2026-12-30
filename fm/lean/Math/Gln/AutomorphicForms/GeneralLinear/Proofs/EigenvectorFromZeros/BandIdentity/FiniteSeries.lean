import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.BandIdentity.LogDeterminant

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem scalarMatrix_commute_left {R : Type} [CommRing R] (t : Rˣ) (x : GL (Fin m) R) : blockScalarDiagonal m t * x = x * blockScalarDiagonal m t := by
  apply Units.ext
  show (diagonal fun a : Fin m => if a.val < m then (t : R) else 1) * x.val =
    x.val * diagonal fun a : Fin m => if a.val < m then (t : R) else 1
  ext a b
  simp [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]

theorem rep (hh : St_hpR) (X : Dat k m) (hB : X.Bas) (j : ℕ) :
    ∃ μ μ' : GL (Fin m) (X.v.adicCompletion k) →₀ ℂ, (∀ x ∈ μ.support, ‖x.val.det‖ = q X.v ^ j) ∧
      IsSmallerCompactInvariant X.v (hp (ep X.v X.ϖ) m j X.Φ) ∧ IsSmallerCompactInvariant X.v (hp (ep' X.v X.ϖ) m j X.Φ) ∧
      (∀ g, hp (ep X.v X.ϖ) m j X.Φ g = μ.sum fun x c => c * X.Φ (g * uh (finitePlaceEmbedding X.v x))) ∧
      ∀ g, hp (ep' X.v X.ϖ) m j X.Φ g = μ'.sum fun x c => c * X.Φ (g * uh (finitePlaceEmbedding X.v x)) := by
  obtain ⟨C, hC⟩ := hh k m X.v X.ϖ hB.unif
  obtain ⟨μ, μ', h1, -, -, -, h5⟩ := hC j
  obtain ⟨a, b, c⟩ := h5 X.Φ hB.kH
  exact ⟨μ, μ', fun x hx => (h1 x hx).2, a, b, fun g => (c g).1, fun g => (c g).2⟩

theorem sum_tr {v : Pl k} (Φ P : G k (m + 1) → ℂ) (μ : GL (Fin m) (v.adicCompletion k) →₀ ℂ)
    (hP : ∀ g, P g = μ.sum fun x c => c * Φ (g * uh (finitePlaceEmbedding v x))) (t : G k (m + 1)) (w : ℂ)
    (ht : ∀ x, t * uh (finitePlaceEmbedding v x) = uh (finitePlaceEmbedding v x) * t) (hw : ∀ g, Φ (g * t) = w * Φ g) (g : G k (m + 1)) :
    P (g * t) = w * P g := by
  rw [hP, hP, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_assoc g t, ht, ← mul_assoc, hw]; ring

theorem tr (X : Dat k m) (t : G k (m + 1)) (w : ℂ)
    (h1 : ∀ j g, hp (ep X.v X.ϖ) m j X.Φ (g * t) = w * hp (ep X.v X.ϖ) m j X.Φ g)
    (h2 : ∀ j g, hp (ep' X.v X.ϖ) m j X.Φ (g * t) = w * hp (ep' X.v X.ϖ) m j X.Φ g)
    (hd : t * uh (finitePlaceEmbedding X.v (blockScalarDiagonal m X.ϖ)) = uh (finitePlaceEmbedding X.v (blockScalarDiagonal m X.ϖ)) * t) (g : G k (m + 1)) :
    X.A (g * t) = w * X.A g ∧ X.B (g * t) = w * X.B g := by
  constructor
  · unfold Dat.A
    rw [← tsum_mul_left]
    refine tsum_congr fun j => ?_
    rw [h1]; ring
  · unfold Dat.B
    have e : (∑' j : ℕ, X.α⁻¹ ^ j * hp (ep' X.v X.ϖ) m j X.Φ (g * t * uh (finitePlaceEmbedding X.v (blockScalarDiagonal m X.ϖ)))) =
        w * ∑' j : ℕ, X.α⁻¹ ^ j * hp (ep' X.v X.ϖ) m j X.Φ (g * uh (finitePlaceEmbedding X.v (blockScalarDiagonal m X.ϖ))) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun j => ?_
      rw [mul_assoc g t, hd, ← mul_assoc, h2]; ring
    rw [e]; ring

theorem tr_ne (c : St_cmp) (hh : St_hpR) (X : Dat k m) (hB : X.Bas) {u : Pl k} (hu : u ≠ X.v)
    (x : GL (Fin m) (u.adicCompletion k)) (w : ℂ) (hw : ∀ g, X.Φ (g * uh (finitePlaceEmbedding u x)) = w * X.Φ g) (g : G k (m + 1)) :
    X.A (g * uh (finitePlaceEmbedding u x)) = w * X.A g ∧ X.B (g * uh (finitePlaceEmbedding u x)) = w * X.B g := by
  have ht : ∀ y, uh (finitePlaceEmbedding u x) * uh (finitePlaceEmbedding X.v y) = uh (finitePlaceEmbedding X.v y) * uh (finitePlaceEmbedding u x : G k m) := fun y => by
    rw [← map_mul, ← map_mul, comm_ne c hu]
  refine tr X _ w (fun j g => ?_) (fun j g => ?_) (ht _) g
  · obtain ⟨μ, μ', -, -, -, h4, -⟩ := rep hh X hB j
    exact sum_tr X.Φ _ μ h4 _ w ht hw g
  · obtain ⟨μ, μ', -, -, -, -, h5⟩ := rep hh X hB j
    exact sum_tr X.Φ _ μ' h5 _ w ht hw g

theorem tr_v (hh : St_hpR) (X : Dat k m) (hB : X.Bas) (x : GL (Fin m) (X.v.adicCompletion k)) (hx : x ∈ KO X.v m)
    (g : G k (m + 1)) : X.A (g * uh (finitePlaceEmbedding X.v x)) = 1 * X.A g ∧ X.B (g * uh (finitePlaceEmbedding X.v x)) = 1 * X.B g := by
  refine tr X _ 1 (fun j g => ?_) (fun j g => ?_) ?_ g
  · obtain ⟨μ, μ', -, h2, -, -, -⟩ := rep hh X hB j
    rw [one_mul]; exact h2 x hx g
  · obtain ⟨μ, μ', -, -, h3, -, -⟩ := rep hh X hB j
    rw [one_mul]; exact h3 x hx g
  · rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, scalarMatrix_commute_left]

theorem mem_centreMirabolicSet_of_mem_trivialOnSet {S : Finset (Pl k)} {g : G k (m + 1)} (hg : g ∈ Y1 S) : g ∈ CentreMirabolicLocus S := by
  refine ⟨hg.1, fun u hu b hb => ?_⟩
  rw [hg.2 u hu]
  show (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) _) (Fin.last m) b = 0
  refine Matrix.one_apply_ne fun e => ?_
  rw [← e] at hb; simp at hb

theorem hp_cont (hh : St_hpR) (X : Dat k m) (hB : X.Bas) (j : ℕ) : Continuous (hp (ep X.v X.ϖ) m j X.Φ) := by
  obtain ⟨μ, μ', -, -, -, h4, -⟩ := rep hh X hB j
  obtain ⟨r, hc, -⟩ := hB.mg
  rw [funext h4]
  refine continuous_finsetSum _ fun x _ => continuous_const.mul (hc.comp (continuous_id.mul continuous_const))

theorem A_fin (hA : St_Acv) (X : Dat k m) (hB : X.Bas) (hV : X.Van) {g : G k (m + 1)} (hg : g ∈ Y1 X.S) (a : ℝ) :
    ∃ J : ℕ, ∀ h : G k m, a ≤ lnd h → X.A (uh h * g) = ∑ j ∈ Finset.range J, X.α ^ j * hp (ep X.v X.ϖ) m j X.Φ (uh h * g) := by
  obtain ⟨J, hJ⟩ := hA k m X hB hV g (mem_centreMirabolicSet_of_mem_trivialOnSet hg) a
  refine ⟨J, fun h hh => tsum_eq_sum fun j hj => ?_⟩
  have := hJ j (by simpa using hj) h 0 hh
  rw [col_zero, one_mul] at this
  rw [this, mul_zero]

end GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds
