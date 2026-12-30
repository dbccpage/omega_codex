import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.ConeExponentials
open Filter Topology
noncomputable section
namespace ArtinSoluble.L.Blk.BlockBundleRank
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {R C : Type}
  [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormOneClass R] [IsUltrametricDist R] [CompleteSpace R]
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C]
  {δ δ' : Kˣ →ₜ* Rˣ} {σ : Emb p K}

open Classical in
theorem exists_expStar (F : Frame K) (hp : p ≠ 2) (h : Shift (Pi.single σ 1) δ' δ) :
    ∃ e : H δ →ₗ[R] R ⧸ Ideal.span {wt δ σ}, LinearMap.ker e = LinearMap.range (F.shift h) ∧
      ∀ x, ∃ a y, e x = Ideal.Quotient.mk _ a ∧ F.shift h y = wt δ σ • x ∧
        ∀ (C : Type) [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C] (f : R →+* C) (η η')
          (s : Spec f δ η) (s' : Spec f δ' η') (t : Shift (Pi.single σ 1) η' η), IsLin p f → f (wt δ σ) = 0 →
            s'.map y = f a • F.exp η' σ ∧ (f a = 0 → s.map x ∈ LinearMap.range (F.shift t)) := Sen.exists_star F hp h

end ArtinSoluble.L.Blk.BlockBundleRank
