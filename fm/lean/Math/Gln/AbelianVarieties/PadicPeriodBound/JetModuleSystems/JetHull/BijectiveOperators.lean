import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetHull.ModuloSmallSubspace
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetHull.BlockDiagonal
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.JetHull.LimitStatements
import Gln.AbelianVarieties.MumfordTate.TateForms.LinearAlgebra.RankEstimates.MatrixApproximation


open Filter Topology Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open PeriodBoundJetGap.Gap (WOn)
open PP PeriodBoundConeSystems
open PeriodBoundJetGap (Fld)
section
variable {F k τ ι κ : Type} [Field F] [Field k] {i ν n : ℕ} [Fintype ι] [Fintype κ]
def rh (ρ : FieldMatrixRepresentation F k) (ι : Type) [Fintype ι] [DecidableEq ι] : Matrix ι ι k →+* Matrix (ι × ρ.B) (ι × ρ.B) F where
  toFun := ρ.m
  map_one' := ρ.m_one
  map_mul' := ρ.m_mul
  map_zero' := by ext; simp [FieldMatrixRepresentation.m]
  map_add' := ρ.m_add
theorem r_int (ρ : FieldMatrixRepresentation F k) {a c : ℤ} (h : (a : k) = c) : (a : F) = c := by
  have := congrFun₂ (congrArg ρ.r h) (Classical.arbitrary _) (Classical.arbitrary _)
  simpa [Matrix.intCast_apply] using this
abbrev PointNilpotentModule.rp (m : PointNilpotentModule k τ i) (ρ : FieldMatrixRepresentation F k) : PointNilpotentModule F τ i where
  κ := m.κ × ρ.B
  w x := m.w x.1
  φ := (rh ρ _).comp m.φ
  blk v _ _ h u := r_int ρ (m.blk v _ _ (ρ.m_ne h) u)
  nil v := by
    have := congrArg (rh ρ _) (m.nil v)
    rw [map_pow, map_sub, map_zero] at this
    convert this
    ext ⟨x, a⟩ ⟨y, c⟩
    by_cases h : x = y <;> simp [rh, FieldMatrixRepresentation.m, h, diagonal_apply, Matrix.intCast_apply, apply_ite (Int.cast : ℤ → F)]
abbrev scal (k B : Type) [Field k] [Fintype B] [DecidableEq B] [Nonempty B] : FieldMatrixRepresentation k k := { B := B, r := scalar B }
def Tw3 (m m' : PointNilpotentModule k τ i) (θ : Matrix m'.κ m.κ k) (ν : ℕ) (n : ℝ) : Prop := ∃ (β β' : Type) (_ : Fintype β) (_ : Fintype β')
  (δ : Matrix β m.κ k) (δ' : Matrix m'.κ β' k), card β + card β' ≤ n ∧
    ∀ P : MvPolynomial τ ℤ, (∀ v, P.degreeOf v ≤ ν) → ∃ (X : Matrix m'.κ β k) (Y : Matrix β' m.κ k), θ * m.φ P = m'.φ P * θ + (X * δ + δ' * Y)
variable {m m' : PointNilpotentModule k τ i} {θ : Matrix m'.κ m.κ k} {η : ℝ}
theorem Tw3.two (h : Tw3 m m' θ ν (η * card m.κ)) : Tw2 m m' θ ν η := by
  obtain ⟨β, β', _, _, δ, δ', c, h⟩ := h
  refine ⟨LinearMap.ker δ.mulVecLin, LinearMap.range δ'.mulVecLin, ?_, fun P d u a => ?_⟩
  · have a := congrArg (Nat.cast (R := ℝ)) δ.mulVecLin.finrank_range_add_finrank_ker
    have b : (δ.rank : ℝ) ≤ _ := Nat.cast_le.2 (rank_le_card_height δ)
    have b' : (δ'.rank : ℝ) ≤ _ := Nat.cast_le.2 (rank_le_card_width δ')
    rw [Module.finrank_fintype_fun_eq_card, Nat.cast_add] at a
    unfold rank at b b'; linarith
  · obtain ⟨X, Y, e⟩ := h P d
    have a : δ *ᵥ u = 0 := a
    rw [mulVec_mulVec, mulVec_mulVec, e, add_mulVec, add_sub_cancel_left, add_mulVec, ← mulVec_mulVec, a, mulVec_zero, zero_add, ← mulVec_mulVec]
    exact ⟨_, rfl⟩
theorem Tw3.rp (h : Tw3 m m' θ ν η) (ρ : FieldMatrixRepresentation F k) : Tw3 (m.rp ρ) (m'.rp ρ) (ρ.m θ) ν (η * card ρ.B) := by
  obtain ⟨β, β', _, _, δ, δ', c, h⟩ := h
  refine ⟨_, _, inferInstance, inferInstance, ρ.m δ, ρ.m δ', ?_, fun P d => ?_⟩
  · simp only [card_prod, Nat.cast_mul, ← add_mul]; gcongr
  · obtain ⟨X, Y, e⟩ := h P d
    exact ⟨ρ.m X, ρ.m Y, by have := congrArg ρ.m e; simp only [ρ.m_mul, ρ.m_add] at this; exact this⟩
omit [Fintype ι] [Fintype κ] in
theorem scal_m (B : Type) [Fintype B] [DecidableEq B] [Nonempty B] (t : Matrix κ ι k) : (scal k B).m t = t ⊗ₖ 1 := by
  ext x y; simp [FieldMatrixRepresentation.m, diagonal_apply, one_apply]
theorem kronecker_block_identity {β γ : Type} [Fintype β] [Fintype γ] [DecidableEq ι] [DecidableEq κ] {θ : Matrix κ ι k} {φ : Matrix ι ι k} {φ' : Matrix κ κ k} {X : Matrix κ β k} {δ : Matrix β ι k} {D}
    {a : Matrix (κ × ι) γ k} {e : Matrix γ (ι × κ) k} (x : θ * φ = φ' * θ + X * δ) (h : D = a * e) :
    (θ ⊗ₖ θᵀ + D) * (φ : Matrix ι ι k) ⊗ₖ (1 : Matrix κ κ k) = (φ' : Matrix κ κ k) ⊗ₖ (1 : Matrix ι ι k) * (θ ⊗ₖ θᵀ + D) +
      (fromCols (X ⊗ₖ θᵀ) (-(φ' ⊗ₖ (1 : Matrix ι ι k) * a)) * fromRows (δ ⊗ₖ (1 : Matrix κ κ k)) e + a * (e * φ ⊗ₖ (1 : Matrix κ κ k))) := by
  rw [fromCols_mul_fromRows, Matrix.add_mul, Matrix.mul_add, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, x, h]
  simp only [add_kronecker, Matrix.neg_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
  abel
theorem IntertwinesOffShare.three (h : IntertwinesOffShare m m' θ ν η) (D : Matrix (m'.κ × m.κ) (m.κ × m'.κ) k) :
    Tw3 (m.rp (scal k m'.κ)) (m'.rp (scal k m.κ)) (θ ⊗ₖ θᵀ + D) ν (η * card (m.κ × m'.κ) + 2 * D.rank) := by
  obtain ⟨U, c, h⟩ := h
  obtain ⟨a, e, hD⟩ := rank_fac D
  let q := (Module.finBasis k ((m.κ → k) ⧸ U)).equivFun
  refine ⟨_, _, inferInstance, inferInstance, fromRows (LinearMap.toMatrix' (q.toLinearMap ∘ₗ U.mkQ) ⊗ₖ (1 : Matrix m'.κ m'.κ k)) e, a, ?_, fun P d => ?_⟩
  · have := congrArg (Nat.cast (R := ℝ)) U.finrank_quotient_add_finrank
    rw [Module.finrank_fintype_fun_eq_card, Nat.cast_add] at this
    simp only [card_sum, card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add]
    nlinarith [(Nat.cast_nonneg (card m'.κ) : (0 : ℝ) ≤ _)]
  · obtain ⟨X, x⟩ : ∃ X : Matrix m'.κ (Fin _) k, θ * m.φ P = m'.φ P * θ + X * LinearMap.toMatrix' (q.toLinearMap ∘ₗ U.mkQ) := by
      refine ⟨LinearMap.toMatrix' (U.liftQ (toLin' (θ * m.φ P - m'.φ P * θ)) (fun u a => ?_) ∘ₗ q.symm.toLinearMap), ?_⟩
      · rw [LinearMap.mem_ker, toLin'_apply, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, h P d u a, sub_self]
      · erw [← LinearMap.toMatrix'_comp]
        rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc U.mkQ, q.symm_comp, LinearMap.id_comp, U.liftQ_mkQ,
          LinearMap.toMatrix'_toLin', add_sub_cancel]
    change ∃ X Y, _ * (scal k _).m _ = (scal k _).m _ * _ + _
    rw [scal_m, scal_m]
    exact ⟨_, _, kronecker_block_identity x hD⟩
theorem pad (e : ι ≃ κ) (t : Matrix κ ι k) : ∃ D : Matrix κ ι k, Bij (t + D) ∧ D.rank + t.rank ≤ card ι := by
  obtain ⟨D, u, r⟩ := MumfordTateTateForms.N.exists_isUnit_add_rank_le (t.submatrix e id)
  obtain ⟨s, rfl⟩ : ∃ s : Matrix κ ι k, D = s.submatrix e id := ⟨D.submatrix e.symm id, by simp⟩
  have R : ∀ x : Matrix κ ι k, (x.submatrix e id).rank = x.rank := fun x => rank_submatrix x e (.refl _)
  refine ⟨s, ?_, by rwa [R, R] at r⟩
  have := (e.arrowCongr (.refl k)).bijective.comp ⟨mulVec_injective_iff_isUnit.2 u, mulVec_surjective_iff_isUnit.2 u⟩
  refine (congrArg Function.Bijective (funext fun v => funext fun x => ?_)).mp this
  simp [mulVec, dotProduct]
theorem cnt [Fintype τ] (m : ℕ) : ∀ α : τ → ℕ, ∑ v, α v ≤ m → ∃ f : Fin m → Option τ, (fun v => ∑ i, if f i = some v then 1 else 0) = α := by
  induction m with
  | zero => exact fun α h => ⟨default, funext fun v => by simpa using (Finset.sum_eq_zero_iff.1 (Nat.le_zero.1 h) v (Finset.mem_univ _)).symm⟩
  | succ m ih =>
    intro α h
    by_cases z : ∃ v, α v ≠ 0
    · obtain ⟨v, z⟩ := z
      obtain ⟨γ, rfl⟩ : ∃ γ : τ → ℕ, α = Pi.single v 1 + γ := ⟨α - Pi.single v 1, funext fun u => by
        simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply]; split_ifs with e <;> [subst e; skip] <;> omega⟩
      obtain ⟨f, rfl⟩ := ih γ (by simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ, if_true] at h; omega)
      exact ⟨Fin.cons (some v) f, funext fun u => by
        simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Pi.add_apply, Pi.single_apply, Option.some.injEq, eq_comm (a := u)]⟩
    · exact ⟨fun _ => none, funext fun v => by simpa using (not_not.1 (not_exists.1 z v)).symm⟩
theorem cnt_le [Fintype τ] (𝓜 : Finset (τ → ℕ)) (n : ℕ) : ∑ α : 𝓜, (n - ∑ v, α.1 v) ≤ n * (card τ + 1) ^ (n - 1) := by
  rw [Finset.sum_coe_sort 𝓜 fun α => n - ∑ v, α v, ← Finset.sum_filter_ne_zero, mul_comm]
  refine (Finset.sum_le_card_nsmul _ _ n fun _ _ => Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ ?_)
  refine (Finset.card_le_card_of_surjOn (s := Finset.univ) _ fun α a => (cnt (n - 1) α ?_).imp fun _ e => ⟨by simp, e⟩).trans (by simp)
  have := (Finset.mem_filter.1 a).2; omega
theorem Bij.rp {t : Matrix κ ι k} (h : Bij t) (ρ : FieldMatrixRepresentation F k) : Bij (ρ.m t) :=
  let ⟨s, a, c⟩ := h.inv; bij_of (s := ρ.m s) (by rw [← ρ.m_mul, a, ρ.m_one]) (by rw [← ρ.m_mul, c, ρ.m_one])
end

variable {F k : ℕ → Type} [∀ j, Field (F j)] [∀ j, Field (k j)] {W : ∀ j, LeveledPartitionPartyModel (F j)} {rp : ∀ j, FieldMatrixRepresentation (F j) (k j)} {b : Base}
  (L : StableSubobjectLattices W rp b) {ι κ : ExponentialSizeIndexSets b}
theorem op_par {θ : Mat k κ ι} (q : IsQuasiIsomorphism₂ θ) (B : ∀ j, Bij (θ j)) {z z'} (h : Tight W (ι := ι) z) (h' : Tight W (ι := κ) z')
    (d : Tendsto (fun j => dist (op ((rp j).m (θ j)) (ds fun x => z j x.1)) (ds fun x => z' j x.1)) b.U (𝓝 0)) : L.op θ (L.par z) = L.par z' := by
  have hv : ∀ j x, val (L.mp (θ j) x) = val x := fun j x => by rw [L.val_e, L.val_e, L.e_mp, ((B j).rp _).lg, ((B j).rp (rp j)).card]
  let E : ∀ j, LengthPreservingMonotoneMap (L.T κ j) (Tm (W j) (κ.ι j × (rp j).B)) := fun j =>
    ⟨⟨fun x _ => L.e x, fun _ _ l _ => OrderHomClass.mono L.e l⟩, fun x => (val_eq_inv_card_mul_length _).trans (L.val_e x).symm, funext fun _ => L.e.map_top'⟩
  let f : ∀ j, LengthPreservingMonotoneMap (L.T ι j) (L.T κ j) := fun j => ⟨_, hv j, L.ext' (by
    obtain ⟨s, -, c⟩ := ((B j).rp (rp j)).inv
    rw [L.e_mp, TopHomClass.map_top, TopHomClass.map_top, Sub.map_top c])⟩
  have u := (ultraproductMap_lim (L.U ι) (L.U κ) f (L.ui h)).1
  rw [L.op_eq q, StableSubobjectLattices.par, fil_lim _ _ _ (L.ui h) u fun c => L.op_cls _ _ _]
  refine dist_eq_zero.1 (tendsto_nhds_unique ((L.U κ).tendsto_dist u (L.ui h')) (d.congr fun j => ?_))
  rw [← (LengthPreservingMonotoneMap.iso (e := E j) fun x y => funext fun _ => L.e_inf x y).1.dist_eq]
  congr 1 <;> refine block_filtration_ext fun c => ?_
  · rw [op_step ((B j).rp _), directSum_step]
    exact ((L.e_mp (θ j) _).trans (congrArg _ (L.lattice_directSum_eq fun a => (z j a).step c))).symm
  · rw [directSum_step]; exact (L.lattice_directSum_eq fun a => (z' j a).step c).symm

end JetModuleSystems.U
