import Gln.GaussianModel.AllRanks.ShtukaLowerBound.MatrixSpan
import Gln.GaussianModel.MaassForms.Variety.Classes
import Gln.GaussianModel.MaassForms.RichFields.UltraproductSubfields

noncomputable section
namespace Grand.Lower
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology
variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {ι : Type} [Fintype ι]

structure Densities where
  𝒰 : Ultrafilter ℕ
  le_atTop : (𝒰 : Filter ℕ) ≤ atTop
  r : ℕ → ℝ
  one_le (n) : 1 ≤ r n
  tendsto : Tendsto r 𝒰 atTop

theorem Densities.pos (d : Densities) (n) : 0 < d.r n := one_pos.trans_le (d.one_le n)

instance (d : Densities) : Unbounded (d.𝒰 : Filter ℕ) := ⟨⟨id, d.le_atTop⟩⟩

variable (k ι) in
structure Cycle where
  Φ : Lin
  [tensor : Tensor Φ]
  [complete : Complete Φ]
  V : Variety Φ ι
  top : V.field = ⊤
  val : ℝ → ∀ {κ : Type} [Finite κ], Ω.Sub κ → Φ.Sub κ
  const {κ : Type} [Finite κ] {A : Ω.Sub κ} (r) : k A → V.const (val r A)
  emb (d : Densities) : ∃ j : SitedFieldEmbedding Ω (FieldUltrapower d.𝒰 Φ), ∀ {κ : Type} [Finite κ] (A : Ω.Sub κ), j A = ulim d.𝒰 fun n => val (d.r n) A

attribute [instance] Cycle.tensor Cycle.complete

namespace Cycle
variable (C : Cycle k ι) (d : Densities) (h : ι → Height k ⊤)

@[reducible] def family : Varieties (fun _ : ℕ => C.Φ) ι := { 𝒰 := d.𝒰, term _ := C.V, unit := d.r, unit_pos := d.pos }

def HasHeights : Prop := ∀ (i) {κ : Type} [Finite κ] (A : Ω.Sub κ), ∀ Λ ≥ 0,
  Tendsto (fun n => tiltHt (Λ * d.r n) ((C.V.height i).emb (C.val (d.r n) A)) / d.r n) d.𝒰 (𝓝 (tiltHt Λ ((h i).emb A)))

def Imitates (x : ℕ → InvertibleMatrixClass C.Φ) (ρ : ∀ i, InvertibleMatrixClass (h i).L) : Prop :=
  ∀ (u : InvertibleMatrixClass Ω) (a : ℕ → Auto C.Φ), Tendsto (fun n => dist (a n).1.graph (C.val (d.r n) u.graph)) d.𝒰 (𝓝 0) →
    ∀ i, ∀ ε > disc (u.map (h i).emb) (ρ i), ∀ᶠ n in d.𝒰, tiltHt (d.r n) ((C.V.height i).emb (matrixClass (a n) / x n).graph) ≤ ε * d.r n

def Ample (ρ : ι → ∀ i, InvertibleMatrixClass (h i).L) (c : ℝ) : Prop := ∃ x : ι → ℕ → InvertibleMatrixClass C.Φ, (∀ j, C.Imitates d h (x j) (ρ j)) ∧
  ∀ᶠ s in (C.family d).slow, c • ((C.family d).scale s).rulings ≤ (C.family d).up s (∑ j, (C.family d).cls fun n => pairSys C.V.const (x j n))

end Cycle
end Grand.Lower
