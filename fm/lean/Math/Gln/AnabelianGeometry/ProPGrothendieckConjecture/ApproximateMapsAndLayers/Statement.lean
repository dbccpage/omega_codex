import Mathlib
noncomputable section
namespace ProPGrothendieck.FieldOfNormsTowers
open Function Set Filter Topology
section
variable {k : Type} [Field k]
abbrev LaurentSeriesAut (k : Type) [Field k] : Type := LaurentSeries k ≃ₐ[k] LaurentSeries k
def tt (k : Type) [Field k] : LaurentSeries k := HahnSeries.single 1 1
def PreservesLaurentValuation {k' : Type} [Field k'] (f : LaurentSeries k → LaurentSeries k') : Prop := ∀ a, (f a).orderTop = a.orderTop
def Lw (G : Subgroup (LaurentSeriesAut k)) (n : ℕ) : Subgroup G := .closure {g | ((n + 1 : ℤ) : WithTop ℤ) ≤ (g.1 (tt k) - tt k).orderTop}
structure IsArithmeticallyProfiniteAutGroup (G : Subgroup (LaurentSeriesAut k)) : Prop where
  vp : ∀ g ∈ G, PreservesLaurentValuation g
  cl : ∀ g : LaurentSeriesAut k, PreservesLaurentValuation g → (∀ n : ℤ, ∃ h ∈ G, (n : WithTop ℤ) ≤ (g (tt k) - h (tt k)).orderTop) → g ∈ G
  fi : ∀ n, (Lw G n).index ≠ 0
  dv : ¬ Summable fun n => ((Lw G n).index : ℝ)⁻¹
variable (K L : Type) [Field K] [NormedField L] [Algebra K L]
abbrev FiniteGaloisSubextension : Type := FiniteGaloisIntermediateField K L
variable {K L}
def IsUniformizerOfSet (M : Set L) (π : L) : Prop := π ∈ M ∧ π ≠ 0 ∧ ‖π‖ < 1 ∧ ∀ b ∈ M, ‖b‖ < 1 → ‖b‖ ≤ ‖π‖
def Lo (M : FiniteGaloisSubextension K L) (n : ℕ) : Subgroup (L ≃ₐ[K] L) := .closure {σ | ∀ π, IsUniformizerOfSet (M.1 : Set L) π → ∀ a ∈ M.1, ‖a‖ ≤ 1 → ‖σ a - a‖ ≤ ‖π‖ ^ (n + 1)}
def ph (M : FiniteGaloisSubextension K L) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, ((Lo M (i + 1)).relIndex (Lo M 0) : ℝ)⁻¹
def SubextensionRelativeNorm (M M' : FiniteGaloisSubextension K L) (a : L) : L := ∏ᶠ q : M.1.fixingSubgroup ⧸ M'.1.fixingSubgroup.subgroupOf M.1.fixingSubgroup, (q.out : L ≃ₐ[K] L) a
variable (K L)
def Up (u : ℝ) : Subgroup (L ≃ₐ[K] L) := ⨅ (M : FiniteGaloisSubextension K L) (n : ℕ) (_ : ph M n < u), Lo M (n + 1)
structure IsTotallyRamifiedGaloisLocal (p : ℕ) : Prop where
  ul : IsUltrametricDist L
  ga : IsGalois K L
  cp : IsComplete (range (algebraMap K L))
  un : ∃ π, IsUniformizerOfSet (range (algebraMap K L)) π
  ch : ‖(p : L)‖ < 1
  pf : ∀ a : K, ‖algebraMap K L a‖ ≤ 1 → ∃ b : K, ‖algebraMap K L (b ^ p - a)‖ < 1
  tr : ∀ a : L, ‖a‖ ≤ 1 → ∃ b : K, ‖a - algebraMap K L b‖ < 1
def NormCompatibleFamilies : Set (FiniteGaloisSubextension K L → L) := {x | (∀ M, x M ∈ M.1) ∧ ∀ M M', M ≤ M' → SubextensionRelativeNorm M M' (x M') = x M}
variable {K L}
structure IsFieldOfNormsRealisation (p : ℕ) {G : Subgroup (LaurentSeriesAut k)} (θ : (L ≃ₐ[K] L) ≃* G) (j : LaurentSeries k → FiniteGaloisSubextension K L → L) : Prop where
  lf : IsTotallyRamifiedGaloisLocal K L p
  ap : ∀ u, IsOpen (Up K L u : Set (L ≃ₐ[K] L))
  bj : BijOn j univ (NormCompatibleFamilies K L)
  mu : ∀ a b, j (a * b) = j a * j b
  ad : ∀ a b M, Tendsto (fun M' => SubextensionRelativeNorm M M' (j a M' + j b M')) atTop (𝓝 (j (a + b) M))
  vl : ∀ a, ‖j a ⊥‖ ≤ 1 ↔ 0 ≤ a.orderTop
  eq : ∀ σ a M, j ((θ σ).1 a) M = σ (j a M)
end
def ForallLaurentAutSubgroups (R : ∀ (p : ℕ) (k : Type) [Field k], Subgroup (LaurentSeriesAut k) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectField k] (G : Subgroup (LaurentSeriesAut k)), IsArithmeticallyProfiniteAutGroup G → R p k G
def IsRealisedByFieldOfNorms (p : ℕ) {k : Type} [Field k] (G : Subgroup (LaurentSeriesAut k)) : Prop := ∃ (K L : Type) (_ : Field K) (_ : NormedField L) (_ : Algebra K L) (θ : (L ≃ₐ[K] L) ≃* G) (j : _), IsFieldOfNormsRealisation p θ j
def ForallFieldOfNormsRealisations (R : ∀ (p : ℕ) (k K L : Type) [Field k] [Field K] [NormedField L] [Algebra K L] (G : Subgroup (LaurentSeriesAut k)), ((L ≃ₐ[K] L) ≃* G) → (LaurentSeries k → FiniteGaloisSubextension K L → L) → Prop) : Prop :=
  ForallLaurentAutSubgroups fun p k _ G => ∀ (K L : Type) [Field K] [NormedField L] [Algebra K L] θ j, IsFieldOfNormsRealisation p θ j → R p k K L G θ j
def FieldOfNormsRealisationExistence : Prop := ForallLaurentAutSubgroups fun p _ _ G => IsRealisedByFieldOfNorms p G
def FieldOfNormsRealisationUniqueness : Prop := ForallFieldOfNormsRealisations fun _ k K L _ _ _ _ G _ j => ForallFieldOfNormsRealisations fun _ k' K' L' _ _ _ _ G' _ j' => ∀ f : LaurentSeries k ≃+* LaurentSeries k', PreservesLaurentValuation f →
  (∀ g ∈ G, ∃ g' ∈ G', ∀ a, f (g a) = g' (f a)) → (∀ g' ∈ G', ∃ g ∈ G, ∀ a, f (g a) = g' (f a)) →
  ∃! F : L ≃+* L', (∀ a, ‖F a‖ ≤ 1 ↔ ‖a‖ ≤ 1) ∧ F '' range (algebraMap K L) = range (algebraMap K' L') ∧ ∀ (M : FiniteGaloisSubextension K L) (M' : FiniteGaloisSubextension K' L'), F '' M.1 = M'.1 → ∀ a, j' (f a) M' = F (j a M)
def ExistsInfiniteLaurentAutSubgroup : Prop := ∀ q : ℕ, q.Prime → ¬ ForallLaurentAutSubgroups fun p _ _ G => p = q → Finite G
end ProPGrothendieck.FieldOfNormsTowers
