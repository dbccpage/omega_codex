import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticPairing.Frame.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.AnalyticPairing.Frame.HomogeneousBlockScaling
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Vec ArtinSoluble.L.Vec.Val ArtinSoluble.L.Loc
open Matrix
open ArtinSoluble.C.Rec (M Pole)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {N : ℕ} (F : Model 𝔈 K)

abbrev km (κ : Mat K N) (σ : Emb p K) : Matrix (Fin N) (Fin N) ℂ_[p] := κ.map (embIn ℂ_[p] σ)

def rightMatrixFactor (x : Two N F → 𝔈.X) (κ : Mat K N) (σ : Emb p K) : Matrix (Fin N) (Fin N) ℂ_[p] :=
  bif side σ then cy F x (F.emb.symm σ).2 * km κ σ else (cx F x (F.emb.symm σ).2)⁻¹

def leftMatrixFactor (x : Two N F → 𝔈.X) (κ : Mat K N) (σ : Emb p K) : Matrix (Fin N) (Fin N) ℂ_[p] :=
  bif side σ then (cy F x (F.emb.symm σ).2)⁻¹ else km κ σ * cx F x (F.emb.symm σ).2

omit [FiniteDimensional ℚ_[p] K] in
theorem det_ne {x : Two N F → 𝔈.X} (h : Δ F x ≠ 0) : (∀ i, (cy F x i).det ≠ 0) ∧ ∀ i, (cx F x i).det ≠ 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · simpa [Δ, Finset.prod_eq_zero_iff, hN.ne'] using h

omit [FiniteDimensional ℚ_[p] K] in
theorem leftMatrixFactor_mul_rightMatrixFactor {x : Two N F → 𝔈.X} (h : Δ F x ≠ 0) (κ : Mat K N) (σ : Emb p K) :
    leftMatrixFactor F x κ σ * rightMatrixFactor F x κ σ = km κ σ := by
  obtain ⟨hy, hx⟩ := det_ne F h
  obtain ⟨⟨_ | _, i⟩, rfl⟩ := F.emb.surjective σ <;> simp [rightMatrixFactor, leftMatrixFactor, hx, hy]

theorem term {x : Two N F → 𝔈.X} (h : Δ F x ≠ 0) (κ : Mat K N)
    (f f' : Emb p K → MvPolynomial (Fin N × Fin N) ℂ_[p]) (w : Emb p K → ℕ) :
    Δ F x * (mNum F f f' w x * (mixedDiffOpPoly F f f' w).eval (row F x κ)) =
      ∏ σ, (f σ).eval (fun e => rightMatrixFactor F x κ σ e.1 e.2) * (f' σ).eval (fun e => leftMatrixFactor F x κ σ e.1 e.2) * (km κ σ).det ^ w σ := by
  obtain ⟨hy, hx⟩ := det_ne F h
  simp only [prod_emb F, Δ, mNum, mixedDiffOpPoly, Model.num, Model.weightDetPolynomial, map_mul, map_prod, map_pow, MvPolynomial.eval_rename,
    Function.comp_def, row_inl, row_inr, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have ed (A : Matrix (Fin N) (Fin N) ℂ_[p]) : (mvPolynomialX (Fin N) (Fin N) ℂ_[p]).det.eval (fun e => A e.1 e.2) = A.det := by
    rw [RingHom.map_det, mvPolynomialX_mapMatrix_eval]
  rw [show F.coord true (F.emb (!true, i)) (fun j => x (.inl j)) = cx F x i from rfl,
    show F.coord false (F.emb (!false, i)) (fun j => x (.inr j)) = cy F x i from rfl]
  simp only [ed, _root_.zpow_neg, zpow_natCast]
  simp [rightMatrixFactor, leftMatrixFactor, km, -map_mul]
  have := hx i; have := hy i
  field_simp; ring

theorem eval_smul_of_homogeneous {I S : Type} [CommRing S] {P : MvPolynomial I S} {d : ℕ} (hP : P.IsHomogeneous d)
    (c : S) (v : I → S) : P.eval (fun i => c * v i) = c ^ d * P.eval v := by
  simp only [MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hd : ∑ i ∈ q.support, q i = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hP (MvPolynomial.mem_support_iff.1 hq)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd]
  ring

theorem block_smul_poly {Q : MvPolynomial (Fin N × Fin N) ℂ_[p]} {d : ℕ} (hQ : Q.IsHomogeneous d) (k : ℕ) (c : ℚ_[p])
    (κ : Mat K N) (σ : Emb p K) :
    (km (c • κ) σ).det ^ k * (Q.eval fun e => km (c • κ) σ e.1 e.2) =
      algebraMap ℚ_[p] ℂ_[p] c ^ (N * k + d) * ((km κ σ).det ^ k * Q.eval fun e => km κ σ e.1 e.2) := by
  simp only [km, Val.map_smul']
  rw [← algebraMap_smul ℂ_[p] c]
  simp only [det_smul, Fintype.card_fin, Matrix.smul_apply, smul_eq_mul, eval_smul_of_homogeneous hQ]
  ring

end ArtinAllFieldsProofs.AnalyticPairing.Frame.HomogeneousBlockScaling
