import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.Frame.Defs
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.Frame.MixedValuePullback
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.AnalyticPairing.Frame
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Vec ArtinSoluble.L.Vec.Val ArtinSoluble.L.Loc
open ArtinSoluble.C.Rec (M Pole)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {N : ℕ} (F : Model 𝔈 K)

theorem value_aux_mixed (𝔉 : Frame N F) (j : ℕ) {Ψ : Mat K N × Mat K N → ℂ_[p]} {m M : ℕ} (hm : 1 ≤ m) {T : ℂ_[p]}
    (hT : ‖T‖ = cyc p m) {κ : (Two N F →₀ ℕ) → Pole p (Two N F) → ℂ_[p]}
    (hκ : IsWeilKernel 𝔈 𝔉.ω 𝔉.o 𝔉.γ T (𝔉.g j) κ) {h : (Two N F → ℕ) → ℂ_[p]}
    (per : ∀ k k', (∀ i, k i ≡ k' i [MOD p ^ M]) → h k = h k')
    (hW : ∀ i, ∀ k ∈ ord 𝔉, Res.at' ((setting 𝔉 j hm hT).v k) ((setting 𝔉 j hm hT).W i) ^ p ^ M = 1)
    (hh : ∀ m, ‖mahlerCoefficient (centre 𝔉.o T) (fun k => h k) m‖ ≤ (‖T‖ ^ (p ^ 3 + 1)) ^ m.degree)
    (eΨ : (setting 𝔉 j hm hT).Ψ (fun ζ => avg (p ^ M) fun k => h k * ∏ i, (ζ i)⁻¹ ^ k i) = Ψ) (hΨ : IsCc Ψ)
    (hu : ∀ k, Ψ k ≠ 0 → IsUnit k.1 ∧ IsUnit k.2) (w : Emb p K → ℕ) {n : ℕ} (C : Fin n → ℂ_[p])
    (f f' : Fin n → Emb p K → MvPolynomial (Fin N × Fin N) ℂ_[p]) (P : Mat K N → ℂ_[p]) (d : ℕ)
    (hP : ∀ x : Two N F → 𝔈.X, Δ F x ≠ 0 → ∀ κ' : Mat K N,
      Δ F x * ∑ t, C t * mNum F (f t) (f' t) w x * (mixedDiffOpPoly F (f t) (f' t) w).eval (row F x κ') = P κ')
    (hd : ∀ (c : ℚ_[p]) (κ' : Mat K N), P (c • κ') = algebraMap ℚ_[p] ℂ_[p] c ^ d * P κ') {c : ℂ_[p]}
    (hc : c * (jacobian (idx N F) (𝔉.b j)).det * ((p : ℂ_[p]) ^ (2 * (m + j)))⁻¹ ^ (Fintype.card (Two N F) + d) = 1)
    (a : Pole p (Two N F)) :
    HasSum (fun m => mahlerCoefficient (centre 𝔉.o T) (fun k => h k * P (latPt (𝔉.b j) k)) m * κ m a)
      ((c • 𝔈.pull (𝔉.change m) (mPol F Ψ C f f' fun σ => (w σ + N : ℕ))) a) :=
  value_aux_mixed_aux F 𝔉 j hm hT hκ per hW hh eΨ hΨ hu w C f f' P d hP hd hc a

end ArtinAllFieldsProofs.AnalyticPairing.Frame
