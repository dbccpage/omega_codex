import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.ThreeLinesBanachRepresentations

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.EisensteinSums
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays

section matrices
variable {R : Type} [CommRing R] {n : ℕ}
def pm (σ : Equiv.Perm (Fin n)) : GL (Fin n) R := ⟨(1 : Matrix _ _ R).submatrix σ (Equiv.refl _), (1 : Matrix _ _ R).submatrix (Equiv.refl _) σ,
  by rw [submatrix_mul_equiv]; simp, by rw [submatrix_mul_equiv]; simp⟩
def wb (i l : ℕ) : GL (Fin (i + l)) R := pm (finAddFlip.trans (finCongr (add_comm l i)))
end matrices

section
variable {k : Type} [Field k] [NumberField k] {i l : ℕ}
structure BigCellDecomposition₂ (k : Type) [Field k] [NumberField k] (i l : ℕ) where
  u : Blk (i + l) i → Ad k
  a : G k i
  d : G k l
  x : Blk (i + l) l → Ad k
  κ : G k (i + l)
def BigCellDecomposition₂.el (D : BigCellDecomposition₂ k i l) : G k (i + l) := uni D.u * bl D.a D.d * wb i l * uni D.x * D.κ
def BigCellDecomposition₂.IsAdaptedToPlaces (S : Finset (Pl k)) (D : BigCellDecomposition₂ k i l) : Prop := (∀ v ∉ S, ∀ p, pv v (D.x p) = 0) ∧ glInfiniteComponent D.κ = 1 ∧ (∀ v ∈ S, gv v D.κ = 1) ∧ ∀ v, gv v D.κ ∈ KO v (i + l)
def rho (S : Finset (Pl k)) (M : (Ad k)ˣ) (b : (Blk (i + l) l → EE k) → ℝ) (x : Blk (i + l) l → Ad k) : ℝ :=
  if ∀ v ∈ S, ∀ p, ‖pv v (x p)‖ ≤ ‖pv v M.val‖ then b fun p => pinf (x p) else 0
def BigCellDecomposition₂.vl (S : Finset (Pl k)) (M : (Ad k)ˣ) (b : (Blk (i + l) l → EE k) → ℝ) (Φ : G k i → ℂ) (Φ' : G k l → ℂ) (z : ℂ) (D : BigCellDecomposition₂ k i l) : ℂ :=
  exp (((l : ℂ) * lnd D.a - i * lnd D.d) / 2 - z * lnd D.d) * Φ D.a * Φ' D.d * rho S M b D.x
def sec (S : Finset (Pl k)) (M : (Ad k)ˣ) (b : (Blk (i + l) l → EE k) → ℝ) (Φ : G k i → ℂ) (Φ' : G k l → ℂ) (z : ℂ) (g : G k (i + l)) : ℂ :=
  if h : ∃ D : BigCellDecomposition₂ k i l, D.IsAdaptedToPlaces S ∧ D.el = g then h.choose.vl S M b Φ Φ' z else 0
variable (k i l) in
def RationalParabolicSubgroup : Subgroup (GL (Fin (i + l)) k) := Subgroup.closure {γ | ∃ u a d, γ = uni (i := i) u * bl a d}
abbrev RationalParabolicCosets (k : Type) [Field k] [NumberField k] (i l : ℕ) : Type := Quotient (QuotientGroup.rightRel (RationalParabolicSubgroup k i l))
def eis (f : G k (i + l) → ℂ) (g : G k (i + l)) : ℂ := ∑' γ : RationalParabolicCosets k i l, f (rat γ.out * g)
structure SecD (S : Finset (Pl k)) (M : (Ad k)ˣ) (b : (Blk (i + l) l → EE k) → ℝ) (Φ : G k i → ℂ) (Φ' : G k l → ℂ) : Prop where
  md : IsModulus₂ S M
  lt : ∀ v ∈ S, ‖pv v M.val‖ < 1
  lev : Lev Set.univ M Φ ∧ Lev Set.univ M Φ'
  cont : Continuous Φ ∧ Continuous Φ' ∧ Continuous b
  cpt : HasCompactSupport b
  pos : ∀ x, 0 ≤ b x
end

def BigCellFactorsUnique : Prop := ∀ (R : Type) [CommRing R] (i l : ℕ) (u u' : Blk (i + l) i → R) (a a' : GL (Fin i) R) (d d' : GL (Fin l) R) (x x' : Blk (i + l) l → R),
  uni u * bl a d * wb i l * uni x = uni u' * bl a' d' * wb i l * uni x' → u = u' ∧ a = a' ∧ d = d' ∧ x = x'
def St_cell : Prop := ∀ (K : Type) [Field K] (i l : ℕ) (γ : GL (Fin (i + l)) K), ∃ (u : Blk (i + l) i → K) (a : GL (Fin i) K) (d : GL (Fin l) K) (ξ : Blk (i + l) l → K) (σ : Equiv.Perm (Fin (i + l))),
  γ = uni u * bl a d * wb i l * uni ξ * pm σ
def St_min : Prop := ∀ (R : Type) [CommRing R] (i l : ℕ) (d : Matrix (Fin l) (Fin l) R) (ξ : Matrix (Fin l) (Fin i) R) (B : Matrix (Fin l) (Fin l ⊕ Fin i) R), fromCols 1 ξ = d * B →
  1 = d.det * (B.submatrix id Sum.inl).det ∧ ∀ a b, ξ a b = d.det * (B.submatrix id fun j => if j = a then Sum.inr b else Sum.inl j).det
def BigCellSectionWellDefined : Prop := ∀ (k : Type) [Field k] [NumberField k] (i l : ℕ) (S : Finset (Pl k)) M b (Φ : G k i → ℂ) (Φ' : G k l → ℂ) (z : ℂ), SecD S M b Φ Φ' →
  ∀ D : BigCellDecomposition₂ k i l, D.IsAdaptedToPlaces S → sec S M b Φ Φ' z D.el = D.vl S M b Φ Φ' z
def BigCellSectionInvariance : Prop := ∀ (k : Type) [Field k] [NumberField k] (i l : ℕ) (S : Finset (Pl k)) M b (Φ : G k i → ℂ) (Φ' : G k l → ℂ) (z : ℂ), SecD S M b Φ Φ' →
  (∀ (u : Blk (i + l) i → Ad k) g, sec S M b Φ Φ' z (uni u * g) = sec S M b Φ Φ' z g) ∧
  (IsInvariantRationalUnipotentFromRow i Φ → IsInvariantRationalUnipotentFromRow l Φ' → ∀ γ ∈ RationalParabolicSubgroup k i l, ∀ g, sec S M b Φ Φ' z (rat γ * g) = sec S M b Φ Φ' z g) ∧
  ∀ (t : (Ad k)ˣ) (w w' : ℂ), (∀ g, Φ (blockScalarDiagonal i t * g) = w * Φ g) → (∀ g, Φ' (blockScalarDiagonal l t * g) = w' * Φ' g) →
    ∀ g, sec S M b Φ Φ' z (blockScalarDiagonal (i + l) t * g) = w * w' * exp (-z * l * ln t) * sec S M b Φ Φ' z g
def BigCellSectionLevel : Prop := ∀ (k : Type) [Field k] [NumberField k] (i l : ℕ) (S : Finset (Pl k)) M b (Φ : G k i → ℂ) (Φ' : G k l → ℂ) (z : ℂ), SecD S M b Φ Φ' → Lev Set.univ (M ^ 2) (sec S M b Φ Φ' z)
def ContinuousOfLevelOfArchimedean : Prop := ∀ (k : Type) [Field k] [NumberField k] (n : ℕ) M (F : G k n → ℂ), Lev Set.univ M F → (∀ g, Continuous fun y : GL (Fin n) (EE k) => F (g * jE y)) → Continuous F
def BigCellSectionContinuous : Prop := ∀ (k : Type) [Field k] [NumberField k] (i l : ℕ) (S : Finset (Pl k)) M b (Φ : G k i → ℂ) (Φ' : G k l → ℂ), SecD S M b Φ Φ' →
  Continuous fun p : ℂ × G k (i + l) => sec S M b Φ Φ' p.1 p.2

end GeneralLinearForms.EisensteinSums
