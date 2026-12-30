import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.StationaryPhase
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.WeightRepresentationProperties
noncomputable section
open Filter Topology Function Matrix
namespace ArtinSoluble.L.Vec
open C.Rec Loc
namespace Val
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {N : ℕ}
  (F : Model 𝔈 K) (x : Two N F → 𝔈.X)

def cx (i : Fin F.a) : Matrix (Fin N) (Fin N) ℂ_[p] := F.coord true (F.emb (false, i)) (x ∘ .inl)
def cy (i : Fin F.a) : Matrix (Fin N) (Fin N) ℂ_[p] := F.coord false (F.emb (true, i)) (x ∘ .inr)

def Δ : ℂ_[p] := (∏ i, (cy F x i).det ^ N) * ∏ i, (cx F x i).det ^ N

theorem map_smul' (σ : Emb p K) (c : ℚ_[p]) (κ : Mat K N) : (c • κ).map (embIn ℂ_[p] σ) = c • κ.map (embIn ℂ_[p] σ) :=
  Matrix.ext fun r s => (cEmb σ).toLinearMap.map_smul c (κ r s)

def row : Mat K N →ₗ[ℚ_[p]] Two N F → ℂ_[p] where
  toFun κ := Sum.elim (fun i => (cy F x i.1 * κ.map (embIn ℂ_[p] (F.emb (true, i.1)))) i.2.2 i.2.1)
    fun i => (κ.map (embIn ℂ_[p] (F.emb (false, i.1))) * cx F x i.1) i.2.2 i.2.1
  map_add' a b := by ext (i | i) <;> simp [Matrix.map_add, mul_add, add_mul]
  map_smul' c a := by ext (i | i) <;> simp [map_smul']

@[simp] theorem row_inl (κ i) : row F x κ (.inl i) = (cy F x i.1 * κ.map (embIn ℂ_[p] (F.emb (true, i.1)))) i.2.2 i.2.1 := rfl
@[simp] theorem row_inr (κ i) : row F x κ (.inr i) = (κ.map (embIn ℂ_[p] (F.emb (false, i.1))) * cx F x i.1) i.2.2 i.2.1 := rfl

theorem sum_emb {A : Type} [AddCommMonoid A] (f : Emb p K → A) : ∑ σ, f σ = ∑ i, f (F.emb (true, i)) + ∑ i, f (F.emb (false, i)) := by
  rw [← F.emb.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]

theorem prod_emb {A : Type} [CommMonoid A] (f : Emb p K → A) :
    ∏ σ, f σ = (∏ i, f (F.emb (true, i))) * ∏ i, f (F.emb (false, i)) := by
  rw [← F.emb.prod_comp, Fintype.prod_prod_type, Fintype.prod_bool]

theorem row_den (κ : Mat K N) : ∑ j, row F x κ j * den N F j x =
    ∑ σ : Emb p K, (κ.map (embIn ℂ_[p] σ) * (F.coord true σ (x ∘ .inl) * F.coord false σ (x ∘ .inr))).trace := by
  have tr (A B : Matrix (Fin N) (Fin N) ℂ_[p]) : ∑ r, ∑ c, A c r * B r c = (A * B).trace := Finset.sum_comm
  simp only [sum_emb F, Fintype.sum_sum_type, Fintype.sum_prod_type, row_inl, row_inr, den, Sum.elim_inl, Sum.elim_inr, tr, cx, cy]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_
  · rw [mul_assoc, trace_mul_comm, mul_assoc]
  · rw [mul_assoc]

variable (N) in
def idx : Two N F ≃ Emb p K × Fin N × Fin N :=
  (Equiv.boolProdEquivSum _ |>.trans (Equiv.sumComm _ _)).symm.trans ((Equiv.prodAssoc _ _ _).symm.trans (F.emb.prodCongr (Equiv.prodComm _ _)))

@[simp] theorem idx_inl (i) : idx N F (.inl i) = (F.emb (true, i.1), i.2.2, i.2.1) := rfl
@[simp] theorem idx_inr (i) : idx N F (.inr i) = (F.emb (false, i.1), i.2.2, i.2.1) := rfl

open Kronecker in
theorem det_row (b : Two N F → Mat K N) : (Matrix.of fun i => row F x (b i)).det = (jacobian (idx N F) b).det * Δ F x := by
  have : (Matrix.of fun i => row F x (b i)) = jacobian (idx N F) b * fromBlocks
      ((blockDiagonal fun i => (1 : Matrix (Fin N) (Fin N) ℂ_[p]) ⊗ₖ (cy F x i)ᵀ).submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _)) 0 0
      ((blockDiagonal fun i => cx F x i ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ_[p])).submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _)) := by
    ext i (j | j) <;> simp [mul_apply, jacobian, blockDiagonal_apply, Fintype.sum_prod_type, one_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [this, det_mul, det_fromBlocks_zero₁₂, det_submatrix_equiv_self, det_submatrix_equiv_self]
  simp [det_kronecker, Δ]

theorem Δ_pt {k : Mat K N × Mat K N} (h : IsUnit k.1 ∧ IsUnit k.2) : Δ F (pt₂ F k) ≠ 0 := by
  have {g : Mat K N} (h : IsUnit g) (σ : Emb p K) : (g.map (embIn ℂ_[p] σ)).det ≠ 0 :=
    ((isUnit_iff_isUnit_det _).1 (h.map (embIn ℂ_[p] σ).mapMatrix)).ne_zero
  simp [Δ, cx, cy, pt₂, F.coord_pt, Finset.prod_eq_zero_iff, this h.1, this h.2]

variable (𝒱 : Weight N) (w : Emb p K → ℕ)

def poly (κ : Mat K N) (u v : Emb p K → 𝒱.d) : ℂ_[p] :=
  ∏ σ, 𝒱.ρ (κ.map (embIn ℂ_[p] σ)) (u σ) (v σ) * (κ.map (embIn ℂ_[p] σ)).det ^ w σ

def degree : ℕ := ∑ σ, (∑ i, 𝒱.hw i + N * w σ)

theorem poly_smul (c : ℚ_[p]) (κ : Mat K N) (u v) : poly 𝒱 w (c • κ) u v = algebraMap ℚ_[p] ℂ_[p] c ^ degree 𝒱 w * poly 𝒱 w κ u v := by
  rw [degree, ← Finset.prod_pow_eq_pow_sum, poly, poly, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun σ _ => ?_
  rw [map_smul', ← algebraMap_smul ℂ_[p] c, 𝒱.ρ_smul, det_smul, Matrix.smul_apply, smul_eq_mul, Fintype.card_fin]; ring

theorem eval_entry (u v) (σ : Emb p K) (A : Matrix (Fin N) (Fin N) ℂ_[p]) :
    (entry 𝒱 u v σ).eval (fun e => A e.1 e.2) = 𝒱.ρ A (u σ) (v σ) := MvPolynomial.eval_map ..

def num₂ (u t v : Emb p K → 𝒱.d) (x : Two N F → 𝔈.X) : ℂ_[p] :=
  F.num true (entry 𝒱 t v) (fun σ => (w σ + N : ℕ)) (x ∘ .inl) * F.num false (entry 𝒱 u t) (fun σ => (w σ + N : ℕ)) (x ∘ .inr)
def diffOpProduct (u t v : Emb p K → 𝒱.d) : MvPolynomial (Two N F) ℂ_[p] :=
  MvPolynomial.rename .inl (F.weightDetPolynomial true (entry 𝒱 t v) fun σ => (w σ + N : ℕ)) *
    MvPolynomial.rename .inr (F.weightDetPolynomial false (entry 𝒱 u t) fun σ => (w σ + N : ℕ))

include 𝒱 in
theorem N_ne : N ≠ 0 := let ⟨i, _⟩ := 𝒱.isLeast.1; i.pos.ne'

theorem mul_sum_num_mul_eval_dop_eq_poly (h : Δ F x ≠ 0) (κ : Mat K N) (u v) :
    Δ F x * ∑ t, num₂ F 𝒱 w u t v x * (diffOpProduct F 𝒱 w u t v).eval (row F x κ) = poly 𝒱 w κ u v := by
  obtain ⟨hy, hx⟩ : (∀ i, (cy F x i).det ≠ 0) ∧ ∀ i, (cx F x i).det ≠ 0 := by simpa [Δ, Finset.prod_eq_zero_iff, N_ne 𝒱] using h
  let k (σ : Emb p K) := κ.map (embIn ℂ_[p] σ)
  let A (σ : Emb p K) := bif side σ then cy F x (F.emb.symm σ).2 * k σ else (cx F x (F.emb.symm σ).2)⁻¹
  let B (σ : Emb p K) := bif side σ then (cy F x (F.emb.symm σ).2)⁻¹ else k σ * cx F x (F.emb.symm σ).2
  have e (σ) : 𝒱.ρ (κ.map (embIn ℂ_[p] σ)) = 𝒱.ρ (B σ) * 𝒱.ρ (A σ) := by
    rw [← map_mul]; congr 1
    obtain ⟨⟨_ | _, i⟩, rfl⟩ := F.emb.surjective σ <;> simp [A, B, k, hx, hy]
  simp only [poly, e, mul_apply, Finset.sum_mul]
  rw [Finset.prod_univ_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [prod_emb F, Δ, num₂, diffOpProduct, Model.num, Model.weightDetPolynomial, map_mul, map_prod, map_pow, MvPolynomial.eval_rename, Function.comp_def, row_inl, row_inr,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have ed (A : Matrix (Fin N) (Fin N) ℂ_[p]) : (mvPolynomialX (Fin N) (Fin N) ℂ_[p]).det.eval (fun e => A e.1 e.2) = A.det := by
    rw [RingHom.map_det, mvPolynomialX_mapMatrix_eval]
  rw [show F.coord true (F.emb (!true, i)) (fun j => x (.inl j)) = cx F x i from rfl,
    show F.coord false (F.emb (!false, i)) (fun j => x (.inr j)) = cy F x i from rfl]
  simp only [eval_entry, ed, _root_.zpow_neg, zpow_natCast]
  simp [A, B, k, -map_mul]
  have := hx i; have := hy i
  field_simp; ring

variable {F 𝒱}

theorem exists_nat_weights_of_pos {y : Pt K} (h : Pos F 𝒱 y) : ∃ w : Emb p K → ℕ, (∀ σ, integerWeights y.χ σ + 𝒱.shift = (w σ + N : ℕ)) ∧
    size 𝒱 y.χ = (degree 𝒱 w + Fintype.card (F.Idx N) : ℕ) := by
  have (σ : Emb p K) : ∃ w : ℕ, integerWeights y.χ σ + 𝒱.shift = (w + N : ℕ) := by
    obtain ⟨⟨s, i⟩, rfl⟩ := F.emb.surjective σ
    have := (h s).pos i
    exact ⟨(𝒱.low + integerWeights y.χ (F.emb (s, i)) - 1).toNat, by unfold Weight.shift; omega⟩
  choose w hw using this
  refine ⟨w, hw, Int.ediv_eq_of_eq_mul_right two_ne_zero ?_⟩
  have this (σ) : 𝒱.doubledWeightSize (integerWeights y.χ σ) = 2 * (∑ i, 𝒱.hw i + N * w σ : ℕ) + N ^ 2 := by
    have := 𝒱.two_mul_deg (integerWeights y.χ σ)
    rw [hw] at this; push_cast at this ⊢; linarith
  simp only [this]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Nat.cast_sum, ← degree, sum_emb F]
  simp; ring

theorem extendZero_val {A R : Type} [Monoid A] [Zero R] (Φ : Aˣ → R) (g : Aˣ) : ext0 Φ g = Φ g := Units.val_injective.extend_apply ..
theorem extendZero_of_not_isUnit {A R : Type} [Monoid A] [Zero R] (Φ : Aˣ → R) {g : A} (h : ¬ IsUnit g) : ext0 Φ g = 0 := extend_apply' _ _ _ h

theorem twist_apply {S k R : Type} [Fintype S] [DecidableEq S] [Field k] [Field R] (e : S → k →+* R) (χ : kˣ →* Rˣ) (g : GL (Fin N) k) (u v) :
    𝒱.twist e χ g u v = χ g.det * ∏ σ, e σ g.det ^ 𝒱.shift * 𝒱.ρ (g.1.map (e σ)) (u σ) (v σ) := by
  refine congrArg ((χ g.det : R) * ·) (Finset.prod_congr rfl fun σ _ => ?_)
  simp only [Weight.rep, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_zpow_eq_zpow_val, GeneralLinearGroup.val_det_apply, RingHom.map_det]
  rfl

theorem loc_eq {χ : Kˣ →ₜ* ℂ_[p]ˣ} (hw : ∀ σ, integerWeights χ σ + 𝒱.shift = (w σ + N : ℕ)) (g : GL (Fin N) K) (u v) :
    𝒱.loc (χ * algHom fun _ => -(N : ℤ)) g u v = sm χ g.det * poly 𝒱 w g.1 u v := by
  have e1 (χ ψ : Kˣ →ₜ* ℂ_[p]ˣ) (d) : ((χ * ψ).toMonoidHom d : ℂ_[p]) = χ d * ψ d := rfl
  have e2 (χ ψ : Kˣ →ₜ* ℂ_[p]ˣ) (d) : ((χ / ψ) d : ℂ_[p]) = χ d * ((ψ d)⁻¹ : ℂ_[p]ˣ) := rfl
  rw [Weight.loc, twist_apply, e1, sm, e2, Units.val_inv_eq_inv_val, algHom_apply, algHom_apply, mul_assoc, mul_assoc, poly,
    ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine congrArg _ (Finset.prod_congr rfl fun σ _ => ?_)
  rw [show (g.1.map (embIn ℂ_[p] σ)).det = embIn ℂ_[p] σ g.det from (RingHom.map_det _ _).symm]
  have h0 := (g.det.isUnit.map (embIn ℂ_[p] σ)).ne_zero
  generalize embIn ℂ_[p] σ g.det = d at h0
  rw [eq_sub_of_add_eq' (hw σ), zpow_sub₀ h0, _root_.zpow_neg, zpow_natCast, zpow_natCast]
  field_simp; ring

theorem katz_eq {χ : Kˣ →ₜ* ℂ_[p]ˣ} (hw : ∀ σ, integerWeights χ σ + 𝒱.shift = (w σ + N : ℕ)) {I : Type} [Fintype I] (b : I → Mat K N) (C : 𝒱.End K ℂ_[p]) :
    katz 𝒱 b χ C = fun k : I →₀ ℕ => ext0 (fun u => (sm χ u : ℂ_[p])) (latPt b k).det * ∑ v, ∑ u, C v u * poly 𝒱 w (latPt b k) u v := by
  ext k; unfold katz
  generalize latPt b k = g
  by_cases h : IsUnit g
  swap
  · rw [extendZero_of_not_isUnit _ h, extendZero_of_not_isUnit _ (mt (isUnit_iff_isUnit_det g).2 h), zero_mul]
  obtain ⟨g, rfl⟩ := h
  rw [extendZero_val, ← GeneralLinearGroup.val_det_apply, extendZero_val]
  simp only [trace, Matrix.diag_apply, mul_apply, Finset.mul_sum, loc_eq w hw, mul_left_comm (C _ _)]

theorem eventually_periodic {I : Type} [Fintype I] (b₀ : I → Mat K N) : ∀ᶠ j : ℕ in atTop, ∀ h : Kˣ → ℂ_[p], IsLocallyConstant h →
    ∀ᶠ M : ℕ in atTop, ∀ k k' : I → ℕ, (∀ i, k i ≡ k' i [MOD p ^ M]) →
      ext0 h (latPt (fun i => (p : ℚ_[p]) ^ (2 * j) • b₀ i) k).det = ext0 h (latPt (fun i => (p : ℚ_[p]) ^ (2 * j) • b₀ i) k').det := by
  let f (y : ℚ_[p] × (I → ℤ_[p])) : K := (1 + ∑ i, (y.2 i : ℚ_[p]) • y.1 • b₀ i).det
  have hc : Continuous ((↑) : ℤ_[p] → ℚ_[p]) := continuous_subtype_val
  have hf : Continuous f := Continuous.matrix_det (by fun_prop)
  have lim := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := p))
  filter_upwards [(lim.comp (tendsto_id.const_mul_atTop' two_pos)).eventually (isCompact_univ.eventually_forall_of_forall_eventually
    (P := fun c k => f (c, k) ≠ 0) fun k _ => hf.continuousAt.eventually_ne (by simp [f]))] with j hj h hh
  let g (k : I → ℤ_[p]) : Kˣ := .mk0 (f ((p : ℚ_[p]) ^ (2 * j), k)) (hj k trivial)
  have hg : Continuous g := Units.isEmbedding_val₀.continuous_iff.2 (hf.comp (by fun_prop))
  obtain ⟨δ, h0, hδ⟩ := lebesgue_number_lemma_of_metric isCompact_univ (hh.comp_continuous hg).isOpen_fiber fun k _ => Set.mem_iUnion.2 ⟨_, rfl⟩
  filter_upwards [Metric.tendsto_nhds.1 lim δ h0] with M hM k k' e
  have eg (k : I → ℕ) : (latPt (fun i => (p : ℚ_[p]) ^ (2 * j) • b₀ i) k).det = g fun i => k i := by
    simp only [g, f, latPt, Units.val_mk0, PadicInt.coe_natCast, Nat.cast_smul_eq_nsmul]
  rw [eg, eg, extendZero_val, extendZero_val]
  obtain ⟨c, hc⟩ := hδ (fun i => k i) trivial
  refine Eq.trans (hc (Metric.mem_ball_self h0)) (Eq.symm (hc ((dist_pi_lt_iff h0).2 fun i => lt_of_le_of_lt ?_ hM)))
  simpa [dist_eq_norm] using (PadicInt.norm_int_le_pow_iff_dvd (p := p) (n := M)).2 (by simpa using (e i).dvd : (p : ℤ) ^ M ∣ k' i - k i)

end Val

end ArtinSoluble.L.Vec
