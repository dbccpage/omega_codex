import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.InverseNormEmbeddings
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.AnalyticPairing
open ArtinAllFields.EF.An ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology
variable {p N : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K]

theorem algebraMap_nrmInv (x : GL (Fin N) K) (hx : ‖Matrix.det (x : Vec.Mat K N)‖ = 1) :
    algebraMap (NormalClosureIntegers K) ℂ_[p] (nrmInv x) = ∏ σ : Emb p K, embIn ℂ_[p] σ (Matrix.det (x : Vec.Mat K N)) ^ (-(N : ℤ)) :=
  algebraMap_nrmInv_aux x hx

end ArtinAllFieldsProofs.AnalyticPairing
