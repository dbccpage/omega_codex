import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Existence
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.FundamentalEigenform
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open Matrix Filter Topology NumberField IsDedekindDomain
namespace ArtinSoluble.L.Op
open Z.K (cob)
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK cpt finitePlaceInclusion₂)
open C.Rec (Pole M)
open Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈}
  {K : IntermediateField ℚ Qb} [NumberField K] [Algebra k K] {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → PField p}
  [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ}
  {R δ δ' : Type} [CommRing R] [Fintype δ] [DecidableEq δ] [Fintype δ'] [DecidableEq δ']

namespace Frame
variable (X : Frame Q K 𝒦)

variable [Algebra (Witt p) R] [Algebra (Z2 p) R] [TopologicalSpace R] [IsRing p R] {𝒱 : Weight N} {t : ∀ v, Pole p ((F v).Idx N) → 𝒱.End (𝒦 v) R}

end Frame

theorem nonempty_zeta (pos : 0 < N) (𝔭 : Periods Q) (X : Frame Q K 𝒦) : Nonempty (Zeta F N 𝔭 X) := by
  have := X.totallyComplex
  obtain ⟨𝔣, a, e⟩ := fundEigen K N pos
  have b : Module.Basis (Idx F N) k (Matrix (Fin N) (Fin N) K) := (Module.finBasis k _).reindex (Fintype.equivFinOfCardEq (by
    rw [X.card_idx, top, Module.finrank_matrix, ← Module.finrank_mul_finrank ℚ k K, Q.rank]; simp)).symm
  have := NeZero.of_pos pos
  have := b.index_nonempty
  obtain ⟨ρ, h⟩ := ZetaOperatorExistence.exists_rep b
  choose κ hκ using 𝔭.plus.exists_kernel (J := Idx F N)
  exact ⟨⟨pos, b, ρ, h, (⨅ i : Fin N, (entryLinearMap k K i ⟨0, pos⟩).ker).comap b.equivFun.symm.toLinearMap,
    fun l => by rw [Submodule.mem_comap, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, Submodule.mem_iInf]; rfl, κ, hκ, 𝔣, a, e⟩⟩

end ArtinSoluble.L.Op
