import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main02
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.BreuilKisinFactorisation.BreuilKisinSubring
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.BreuilKisinFactorisation.ThetaMap
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.BreuilKisinFactorisation.XiComponents
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.BreuilKisinFactorisation.RowRank
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.BreuilKisinMatrixChain
open PadicHodge ArtinAllFieldsProofs.PotentialDiagonalisability
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime]

theorem exists_over {K E : PadicCoeffField p} (τ : SgK K E) : ∃ σ : Sg E, Lies σ τ := by
  let t : K →ₐ[ℚ_[p]] Qp p := E.val.comp τ
  let g0 : Qp p →ₐ[ℚ_[p]] Qp p := t.liftNormal (Qp p)
  have hg0 : ∀ b : K, g0 b = τ b := fun b => AlgHom.liftNormal_commutes t (Qp p) b
  let g : Qp p ≃ₐ[ℚ_[p]] Qp p := AlgEquiv.ofBijective g0 (Algebra.IsAlgebraic.algHom_bijective g0)
  refine ⟨(g.symm : Qp p →ₐ[ℚ_[p]] Qp p).comp E.val, fun b => ?_⟩
  show g.symm (τ b : Qp p) = b
  rw [← hg0]
  show g.symm (g (b : Qp p)) = b
  exact g.symm_apply_apply _

theorem liftLam_of {K E : PadicCoeffField p} {n : ℕ} (L : SgK K E → Fin n → ℕ) {σ : Sg E} {τ : SgK K E}
    (h : Lies σ τ) (l : Fin n) : liftLam L σ l = L τ l := by
  have hc : Lies σ (⟨τ, h⟩ : ∃ τ, Lies σ τ).choose := (⟨τ, h⟩ : ∃ τ, Lies σ τ).choose_spec
  unfold liftLam
  rw [dif_pos ⟨τ, h⟩, lies_unique hc h]

theorem liftLam_none {K E : PadicCoeffField p} {n : ℕ} (L : SgK K E → Fin n → ℕ) {σ : Sg E}
    (h : ¬ ∃ τ : SgK K E, Lies σ τ) (l : Fin n) : liftLam L σ l = 0 := by
  unfold liftLam
  rw [dif_neg h]

variable {K E : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] E] {n : ℕ}

theorem lamOfK_succ {N : ℕ} (st : Fin (N + 1) → SgK K E × ℕ) (τ : SgK K E) (l : Fin n) :
    lamOfK n st τ l = lamOfK n (Fin.tail st) τ l + if (st 0).1 = τ ∧ l.val < (st 0).2 then 1 else 0 := by
  unfold lamOfK
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ, add_comm]
  rfl

theorem lamOfK_nil (st : Fin 0 → SgK K E × ℕ) (τ : SgK K E) (l : Fin n) : lamOfK n st τ l = 0 := by
  simp [lamOfK]

theorem lamOfK_top {N : ℕ} (st : Fin (N + 1) → SgK K E × ℕ)
    (hst : ∀ i j, i < j → (st i).1 = (st j).1 → (st j).2 ≤ (st i).2) (l : Fin n)
    (hl : ¬ l.val < (st 0).2) : lamOfK n st (st 0).1 l = 0 := by
  unfold lamOfK
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro i - ⟨h1, h2⟩
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · exact hl h2
  · have := hst 0 j.succ (Fin.succ_pos j) h1.symm
    omega

theorem lamOfK_pos {N : ℕ} (st : Fin (N + 1) → SgK K E × ℕ) (l : Fin n) (hl : l.val < (st 0).2) :
    lamOfK n st (st 0).1 l ≠ 0 := by
  unfold lamOfK
  exact Finset.card_ne_zero_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ 0, rfl, hl⟩)

theorem thetaDeRham_xi_pow (hB : T.BdRPlusProperties p) (k : ℕ) : thD p (aD p (xi p) ^ k) = if k = 0 then 1 else 0 := by
  have xi0 : thD p (aD p (xi p)) = 0 := by
    rw [← RingHom.mem_ker, hB.ker]; exact Ideal.mem_span_singleton_self _
  split_ifs with h
  · rw [h, pow_zero, map_one]
  · rw [map_pow, xi0, zero_pow h]

theorem row_step (hB : T.BdRPlusProperties p) (hC : T.Cmp p) {π : Qp p} (hπ : π ∈ K) (hπ1 : ‖π‖ < 1) {u : Fl p}
    (hu : ((PreTilt.untilt u : PadicComplexIntegers₃ p) : ℂ_[p]) = algebraMap (Qp p) ℂ_[p] π) {σ : Sg E} {τ : SgK K E}
    (hl : Lies σ τ) (𝒜 : Matrix (Fin n) (Fin n) (IntegersTensorAinf E)) (hS : ∀ i j, 𝒜 i j ∈ BreuilKisinCoeffSubmodule K E u)
    (lam : Sg E → Fin n → ℕ) (a : ℕ) (hpos : ∀ l : Fin n, l.val < a → lam σ l ≠ 0)
    (hzero : ∀ l : Fin n, ¬ l.val < a → lam σ l = 0) (H H' : GL (Fin n) (BdRPlusWithCoefficients p (OE E)))
    (e : 𝒜.map tD = H.val * Del lam (AlgHom.id _ _) * H'.val) :
    ∃ (f : IntegersTensorAinf E →+* ℂ_[p]) (q : GL (Fin n) (OE E)), IsTh σ f ∧
      ∀ i j : Fin n, i.val < a → f ((q.val.map (algebraMap (OE E) (IntegersTensorAinf E)) * 𝒜) i j) = 0 := by
  obtain ⟨f, f', th, hf, hf'⟩ := exists_th hB hC σ
  choose A₀ hA₀ using fun i j => th_breuilKisinCoeffSubmodule hπ hπ1 hu hl th (hS i j)
  let Ae : Matrix (Fin n) (Fin n) E := (Matrix.of A₀).map (toE E)
  let ψ : E →+* ℂ_[p] := (algebraMap (Qp p) ℂ_[p]).comp σ.toRingHom
  have hAc : Ae.map ψ = 𝒜.map f := Matrix.ext fun i j => (hA₀ i j).symm
  have hDc : (Del lam (AlgHom.id ℤ_[p] (OE E))).map f' =
      Matrix.diagonal fun l => thD p (aD p (xi p) ^ lam σ l) := by
    rw [Del_cmp hC, Matrix.diagonal_map (map_zero f')]
    congr 1; funext l; exact hf' _
  have hAf : 𝒜.map f = H.val.map f' * (Del lam (AlgHom.id ℤ_[p] (OE E))).map f' * H'.val.map f' := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, ← e, Matrix.map_map]
    congr 1; funext r; exact hf r
  have hHu : IsUnit (H.val.map f').det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact (Matrix.isUnits_det_units H).map f'
  have hH'u : IsUnit (H'.val.map f').det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact (Matrix.isUnits_det_units H').map f'
  set a' := min a n with ha'
  have hlt : ∀ l : Fin n, l.val < a ↔ l.val < a' := fun l => by
    have := l.2; constructor <;> intro h <;> simp only [ha', lt_min_iff] at * <;> omega
  have hr : (Ae.map ψ).rank + a' = n := by
    rw [hAc, hAf, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hH'u,
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ hHu, hDc, Matrix.rank_diagonal]
    have e1 : Fintype.card {l // thD p (aD p (xi p) ^ lam σ l) ≠ 0} =
        Fintype.card {l : Fin n // ¬ l.val < a'} :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun l => by
        rw [thetaDeRham_xi_pow hB, ← hlt]
        by_cases h : l.val < a
        · simp [hpos l h, h]
        · simp [hzero l h, h])
    rw [e1, Fintype.card_subtype_compl, card_lt_fin (min_le_right a n), Fintype.card_fin]
    omega
  obtain ⟨W, hW⟩ := zero_rows ψ Ae a' hr
  obtain ⟨q, hq⟩ := rows_vanish E Ae a' W hW
  refine ⟨f, q, th, fun i j hi => ?_⟩
  have h0 : ψ ((q.val.map (toE E) * Ae) i j) = 0 := by rw [hq i j ((hlt i).1 hi), map_zero]
  rw [Matrix.mul_apply, map_sum] at h0
  rw [Matrix.mul_apply, map_sum, ← h0]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, map_mul, Matrix.map_apply, isTh_const th, hA₀ l j]
  rfl

end ArtinAllFieldsProofs.BreuilKisinMatrixChain
