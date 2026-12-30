import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.Main02
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.BreuilKisinFactorisation.BreuilKisinSubring
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.BreuilKisinFactorisation.ThetaMap
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.BreuilKisinFactorisation.XiComponents
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.BreuilKisinFactorisation.RowRank
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.BreuilKisinFactorisation.StepWeights
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.BreuilKisinMatrixChain
open PadicHodge ArtinAllFieldsProofs.PotentialDiagonalisability
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime]
variable {K E : PadicCoeffField p} [FiniteDimensional ℚ_[p] K] [FiniteDimensional ℚ_[p] E] {n : ℕ}

theorem xi_mem_nonZeroDivisors₂ (X : DistinguishedElementData K E) (τ : SgK K E) : X.ξ τ ∈ nonZeroDivisors (IntegersTensorAinf E) := by
  obtain ⟨u, hu⟩ := X.prod
  have hx : (1 : OE E) ⊗ₜ[ℤ_[p]] xi p ∈ nonZeroDivisors (IntegersTensorAinf E) := one_tmul_xi_mem_nonZeroDivisors fl1
  have hx' : (∏ τ, X.ξ τ) * ↑u ∈ nonZeroDivisors (IntegersTensorAinf E) := by rw [hu]; exact hx
  have h1 := (mul_mem_nonZeroDivisors.1 hx').1
  obtain ⟨z, hz⟩ := Finset.dvd_prod_of_mem X.ξ (Finset.mem_univ τ)
  rw [hz] at h1
  exact (mul_mem_nonZeroDivisors.1 h1).1

theorem exists_mul_eq_of_mul_eq_list_prod_xi_mul (hB : T.BdRPlusProperties p) (hC : T.Cmp p) (X : DistinguishedElementData K E) (d : IntegersTensorAinf E) (hd : IsUnit (tD d)) (P : IntegersTensorAinf E) :
    ∀ L : List (SgK K E), (∃ c ∈ BreuilKisinCoeffSubmodule K E X.u, d * c = (L.map X.ξ).prod * P) →
      ∃ c ∈ BreuilKisinCoeffSubmodule K E X.u, d * c = P := by
  intro L
  induction L with
  | nil => intro h; simpa using h
  | cons τ L ih =>
    rintro ⟨c, hc, e⟩
    obtain ⟨σ, hσ⟩ := exists_over τ
    obtain ⟨f, f', th, hf, -⟩ := exists_th hB hC σ
    have hfd : f d ≠ 0 := by rw [hf]; exact (hd.map f').ne_zero
    have hk := X.ker σ τ f hσ th
    have hfc : f c = 0 := by
      have := congrArg f e
      rw [map_mul, List.map_cons, List.prod_cons, map_mul, map_mul, hk.1, zero_mul, zero_mul] at this
      exact (mul_eq_zero.1 this).resolve_left hfd
    obtain ⟨s, hs, rfl⟩ := hk.2 c hc hfc
    refine ih ⟨s, hs, ?_⟩
    rw [List.map_cons, List.prod_cons, mul_left_comm, mul_assoc] at e
    exact (mul_cancel_left_mem_nonZeroDivisors (xi_mem_nonZeroDivisors₂ X τ)).1 e

theorem exists_mul_eq_one_of_mul_eq_prod_xi_pow (hB : T.BdRPlusProperties p) (hC : T.Cmp p) (X : DistinguishedElementData K E) (d : IntegersTensorAinf E) (hd : IsUnit (tD d)) :
    ∀ M : ℕ, (∃ c ∈ BreuilKisinCoeffSubmodule K E X.u, d * c = (∏ τ, X.ξ τ) ^ M) → ∃ c ∈ BreuilKisinCoeffSubmodule K E X.u, d * c = 1 := by
  intro M
  induction M with
  | zero => rintro ⟨c, hc, e⟩; exact ⟨c, hc, by rw [e, pow_zero]⟩
  | succ M ih =>
    rintro ⟨c, hc, e⟩
    refine ih (exists_mul_eq_of_mul_eq_list_prod_xi_mul hB hC X d hd _ Finset.univ.toList ⟨c, hc, ?_⟩)
    rw [e, Finset.prod_map_toList, pow_succ']

theorem chain_zero (hB : T.BdRPlusProperties p) (hC : T.Cmp p) (X : DistinguishedElementData K E) (𝒜 : Matrix (Fin n) (Fin n) (IntegersTensorAinf E))
    (hS : ∀ i j, 𝒜 i j ∈ BreuilKisinCoeffSubmodule K E X.u) (H H' : GL (Fin n) (BdRPlusWithCoefficients p (OE E))) (e : 𝒜.map tD = H.val * H'.val)
    (hd : ∃ (M : ℕ) (c : IntegersTensorAinf E), c ∈ BreuilKisinCoeffSubmodule K E X.u ∧ 𝒜.det * c = (∏ τ, X.ξ τ) ^ M) :
    ∃ h : GL (Fin n) (IntegersTensorAinf E), (∀ a b, h.val a b ∈ BreuilKisinCoeffSubmodule K E X.u ∧ h⁻¹.val a b ∈ BreuilKisinCoeffSubmodule K E X.u) ∧ h.val = 𝒜 := by
  have hu : IsUnit (tD 𝒜.det) := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, e, ← Units.val_mul]
    exact Matrix.isUnits_det_units _
  obtain ⟨M, c, hc, hdc⟩ := hd
  obtain ⟨c₁, hc₁, e₁⟩ := exists_mul_eq_one_of_mul_eq_prod_xi_pow hB hC X _ hu M ⟨c, hc, hdc⟩
  let U : (IntegersTensorAinf E)ˣ := ⟨𝒜.det, c₁, e₁, by rw [mul_comm]; exact e₁⟩
  have hdet : IsUnit 𝒜.det := ⟨U, rfl⟩
  refine ⟨Matrix.nonsingInvUnit 𝒜 hdet, fun a b => ⟨hS a b, ?_⟩, rfl⟩
  show 𝒜⁻¹ a b ∈ BreuilKisinCoeffSubmodule K E X.u
  rw [Matrix.inv_def, show 𝒜.det = ↑U from rfl, Ring.inverse_unit, Matrix.smul_apply, smul_eq_mul]
  refine breuilKisinCoeffSubmodule_mul₂ hc₁ ?_
  let 𝒜S : Matrix (Fin n) (Fin n) (BreuilKisinSubalgebra K E X.u) := Matrix.of fun i j => ⟨𝒜 i j, hS i j⟩
  have e2 : (BreuilKisinSubalgebra K E X.u).val.toRingHom.mapMatrix 𝒜S = 𝒜 := Matrix.ext fun _ _ => rfl
  rw [← e2, ← RingHom.map_adjugate]
  exact (𝒜S.adjugate a b).2

theorem lam_split {N : ℕ} (st : Fin (N + 1) → SgK K E × ℕ) (σ : Sg E) (l : Fin n) :
    liftLam (lamOfK n st) σ l =
      liftLam (lamOfK n (Fin.tail st)) σ l + if Lies σ (st 0).1 ∧ l.val < (st 0).2 then 1 else 0 := by
  by_cases hex : ∃ τ : SgK K E, Lies σ τ
  · obtain ⟨τ', h'⟩ := hex
    rw [liftLam_of _ h', liftLam_of _ h', lamOfK_succ]
    by_cases h1 : (st 0).1 = τ'
    · subst h1; simp [h']
    · have h2 : ¬ Lies σ (st 0).1 := fun h => h1 (lies_unique h h')
      simp [h1, h2]
  · rw [liftLam_none _ hex, liftLam_none _ hex]
    have h2 : ¬ Lies σ (st 0).1 := fun h => hex ⟨_, h⟩
    simp [h2]

set_option maxHeartbeats 1600000 in
theorem chain_step (hB : T.BdRPlusProperties p) (hC : T.Cmp p) (hs : Splits K E) {π : Qp p} (hπ : π ∈ K)
    (hπ1 : ‖π‖ < 1) (X : DistinguishedElementData K E)
    (hu : ((PreTilt.untilt X.u : PadicComplexIntegers₃ p) : ℂ_[p]) = algebraMap (Qp p) ℂ_[p] π) {N : ℕ}
    (st : Fin (N + 1) → SgK K E × ℕ) (hst : ∀ i j, i < j → (st i).1 = (st j).1 → (st j).2 ≤ (st i).2)
    (𝒜 : Matrix (Fin n) (Fin n) (IntegersTensorAinf E)) (hS : ∀ i j, 𝒜 i j ∈ BreuilKisinCoeffSubmodule K E X.u) (H H' : GL (Fin n) (BdRPlusWithCoefficients p (OE E)))
    (e : 𝒜.map tD = H.val * Del (liftLam (lamOfK n st)) (AlgHom.id _ _) * H'.val)
    (hd : ∃ (M : ℕ) (c : IntegersTensorAinf E), c ∈ BreuilKisinCoeffSubmodule K E X.u ∧ 𝒜.det * c = (∏ τ, X.ξ τ) ^ M) :
    ∃ (q : GL (Fin n) (OE E)) (𝒜' : Matrix (Fin n) (Fin n) (IntegersTensorAinf E)) (H₁ : GL (Fin n) (BdRPlusWithCoefficients p (OE E))),
      (∀ i j, 𝒜' i j ∈ BreuilKisinCoeffSubmodule K E X.u) ∧
      𝒜 = (q⁻¹).val.map (algebraMap (OE E) (IntegersTensorAinf E)) * Dm n (X.ξ (st 0).1) (st 0).2 * 𝒜' ∧
      𝒜'.map tD = H₁.val * Del (liftLam (lamOfK n (Fin.tail st))) (AlgHom.id _ _) * H'.val ∧
      (∃ (M : ℕ) (c : IntegersTensorAinf E), c ∈ BreuilKisinCoeffSubmodule K E X.u ∧ 𝒜'.det * c = (∏ τ, X.ξ τ) ^ M) := by
  obtain ⟨σ, hσ⟩ := exists_over (st 0).1
  set a := (st 0).2 with ha
  set τ₁ := (st 0).1 with hτ₁
  have hpos : ∀ l : Fin n, l.val < a → liftLam (lamOfK n st) σ l ≠ 0 := fun l hl => by
    rw [liftLam_of _ hσ]; exact lamOfK_pos st l hl
  have hzero : ∀ l : Fin n, ¬ l.val < a → liftLam (lamOfK n st) σ l = 0 := fun l hl => by
    rw [liftLam_of _ hσ]; exact lamOfK_top st hst l hl
  obtain ⟨f, q, th, hq⟩ := row_step hB hC hπ hπ1 hu hσ 𝒜 hS _ a hpos hzero H H' e
  set q' := q.val.map (algebraMap (OE E) (IntegersTensorAinf E)) with hq'
  have hq'S : ∀ i j, (q' * 𝒜) i j ∈ BreuilKisinCoeffSubmodule K E X.u := fun i j => by
    rw [Matrix.mul_apply]
    refine sum_mem fun l _ => ?_
    rw [hq', Matrix.map_apply, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (hS l j)
  have row : ∀ i j, i.val < a → ∃ s ∈ BreuilKisinCoeffSubmodule K E X.u, (q' * 𝒜) i j = X.ξ τ₁ * s :=
    fun i j hi => (X.ker σ τ₁ f hσ th).2 _ (hq'S i j) (hq i j hi)
  choose! w hw hw' using row
  let 𝒜' : Matrix (Fin n) (Fin n) (IntegersTensorAinf E) := Matrix.of fun i j => if i.val < a then w i j else (q' * 𝒜) i j
  have h𝒜'S : ∀ i j, 𝒜' i j ∈ BreuilKisinCoeffSubmodule K E X.u := fun i j => by
    simp only [𝒜', Matrix.of_apply]
    split_ifs with h
    exacts [hw i j h, hq'S i j]
  have e1 : Dm n (X.ξ τ₁) a * 𝒜' = q' * 𝒜 := by
    ext i j
    by_cases h : i.val < a <;> simp [Dm, 𝒜', h, ← hw' i j]
  have hqinv : (q⁻¹).val.map (algebraMap (OE E) (IntegersTensorAinf E)) * q' = 1 := by
    rw [hq', ← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.map_one _ (map_zero _) (map_one _)]
  have h𝒜 : 𝒜 = (q⁻¹).val.map (algebraMap (OE E) (IntegersTensorAinf E)) * Dm n (X.ξ τ₁) a * 𝒜' := by
    rw [Matrix.mul_assoc, e1, ← Matrix.mul_assoc, hqinv, Matrix.one_mul]
  obtain ⟨v, hv⟩ := exists_unit_tD_xi_eq_cmp_mul hB hC hs X τ₁
  set η := cmp E hC (fun σ' => if Lies σ' τ₁ then aD p (xi p) else 1) with hη
  have hDRA : T.DeRhamRingEmbedding p (OE E) := drs (OE E) (nat.fin E inferInstance).1
  have ηn : η ∈ nonZeroDivisors (BdRPlusWithCoefficients p (OE E)) := by
    have : η * cmp E hC (fun σ' => if Lies σ' τ₁ then 1 else aD p (xi p)) = xiD p (OE E) := by
      rw [hη, ← map_mul, xiD, ← jD_aD_eq_rD_iR, ← cmp_const hC]
      congr 1; funext σ'; by_cases h : Lies σ' τ₁ <;> simp [h]
    exact (mul_mem_nonZeroDivisors.1 (this ▸ hDRA.nzd)).1
  have eΔ : Del (liftLam (lamOfK n st)) (AlgHom.id ℤ_[p] (OE E)) =
      Dm n η a * Del (liftLam (lamOfK n (Fin.tail st))) (AlgHom.id _ _) := by
    rw [Del_cmp hC, Del_cmp hC, Dm, Matrix.diagonal_mul_diagonal]
    congr 1; funext l
    split_ifs with hl
    · rw [hη, ← map_mul]; congr 1; funext σ'
      rw [lam_split st σ' l]
      by_cases h' : Lies σ' τ₁ <;> simp [h', hl, pow_succ', ← hτ₁, ← ha]
    · rw [one_mul]; congr 1; funext σ'
      rw [lam_split st σ' l]
      simp [hl, ← ha]
  obtain ⟨Q, hQ⟩ : ∃ Q : GL (Fin n) (BdRPlusWithCoefficients p (OE E)), Q.val = q'.map tD * H.val :=
    ⟨Matrix.GeneralLinearGroup.map tD (Matrix.GeneralLinearGroup.map (algebraMap (OE E) (IntegersTensorAinf E)) q) * H, rfl⟩
  have e2 : Dm n (η * v) a * 𝒜'.map tD = Q.val * Del (liftLam (lamOfK n st)) (AlgHom.id _ _) * H'.val := by
    rw [← hv, ← partialDiagonal_map, ← Matrix.map_mul, e1, Matrix.map_mul, e, hQ]
    simp only [Matrix.mul_assoc]
  obtain ⟨H₁, hH⟩ := chain_alg ηn v a Q H' _ (Del (liftLam (lamOfK n (Fin.tail st))) (AlgHom.id _ _))
    (by rw [← eΔ]; exact e2) fun i j hi hj => by
    have e2' : Dm n (η * v) a * 𝒜'.map tD * H'⁻¹.val = Q.val * Del (liftLam (lamOfK n st)) (AlgHom.id _ _) := by
      rw [e2, Units.mul_inv_cancel_right]
    have := congrFun (congrFun e2' i) j
    rw [Del_cmp hC, Matrix.mul_diagonal, Matrix.mul_assoc, Dm, Matrix.diagonal_mul, if_pos hi] at this
    have hsum : cmp E hC (fun σ' => aD p (xi p) ^ liftLam (lamOfK n st) σ' j) *
        cmp E hC (fun σ' => if Lies σ' τ₁ then 1 else 0) +
        η * cmp E hC (fun σ' => if Lies σ' τ₁ then 0 else 1) = 1 := by
      rw [hη, ← map_mul, ← map_mul, ← map_add, ← map_one (cmp E hC)]
      congr 1; funext σ'
      by_cases h' : Lies σ' τ₁
      · have ht : lamOfK n st τ₁ j = 0 := lamOfK_top st hst j hj
        simp [h', liftLam_of _ h', ht]
      · simp [h']
    have e3 : Q.val i j = Q.val i j * cmp E hC (fun σ' => aD p (xi p) ^ liftLam (lamOfK n st) σ' j) *
        cmp E hC (fun σ' => if Lies σ' τ₁ then 1 else 0) +
        η * (Q.val i j * cmp E hC (fun σ' => if Lies σ' τ₁ then 0 else 1)) := by
      conv_lhs => rw [← mul_one (Q.val i j), ← hsum]
      ring
    rw [e3, ← this]
    exact dvd_add (((dvd_mul_right η _).mul_right _).mul_right _) (dvd_mul_right _ _)
  obtain ⟨M, c, hc, hdc⟩ := hd
  refine ⟨q, 𝒜', H₁, h𝒜'S, h𝒜, hH, M,
    ((q⁻¹).val.map (algebraMap (OE E) (IntegersTensorAinf E))).det * (Dm n (X.ξ τ₁) a).det * c, ?_, ?_⟩
  · refine breuilKisinCoeffSubmodule_mul₂ (breuilKisinCoeffSubmodule_mul₂ ?_ ?_) hc
    · rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact const_mem_breuilKisinCoeffSubmodule _
    · rw [Dm, Matrix.det_diagonal]
      refine (BreuilKisinSubalgebra K E X.u).prod_mem fun l _ => ?_
      split_ifs
      exacts [X.ξS τ₁, (BreuilKisinSubalgebra K E X.u).one_mem]
  · rw [← hdc]
    conv_rhs => rw [h𝒜, Matrix.det_mul, Matrix.det_mul]
    ring

theorem chain (hB : T.BdRPlusProperties p) (hC : T.Cmp p) (hs : Splits K E) {π : Qp p} (hπ : π ∈ K)
    (hπ1 : ‖π‖ < 1) (X : DistinguishedElementData K E)
    (hu : ((PreTilt.untilt X.u : PadicComplexIntegers₃ p) : ℂ_[p]) = algebraMap (Qp p) ℂ_[p] π) :
    ∀ (N : ℕ) (st : Fin N → SgK K E × ℕ), (∀ i j, i < j → (st i).1 = (st j).1 → (st j).2 ≤ (st i).2) →
    ∀ (𝒜 : Matrix (Fin n) (Fin n) (IntegersTensorAinf E)), (∀ i j, 𝒜 i j ∈ BreuilKisinCoeffSubmodule K E X.u) →
    ∀ (H H' : GL (Fin n) (BdRPlusWithCoefficients p (OE E))), 𝒜.map tD = H.val * Del (liftLam (lamOfK n st)) (AlgHom.id _ _) * H'.val →
    (∃ (M : ℕ) (c : IntegersTensorAinf E), c ∈ BreuilKisinCoeffSubmodule K E X.u ∧ 𝒜.det * c = (∏ τ, X.ξ τ) ^ M) →
    ∃ h : Fin (N + 1) → GL (Fin n) (IntegersTensorAinf E),
      (∀ i a b, (h i).val a b ∈ BreuilKisinCoeffSubmodule K E X.u ∧ (h i)⁻¹.val a b ∈ BreuilKisinCoeffSubmodule K E X.u) ∧ X.mat st h = 𝒜 := by
  intro N
  induction N with
  | zero =>
    intro st _ 𝒜 hS H H' e hd
    have h0 : ∀ σ l, liftLam (lamOfK n st) σ l = 0 := fun σ l => by
      by_cases hex : ∃ τ : SgK K E, Lies σ τ
      · obtain ⟨τ', h'⟩ := hex; rw [liftLam_of _ h', lamOfK_nil]
      · exact liftLam_none _ hex l
    have hΔ : Del (liftLam (lamOfK n st)) (AlgHom.id ℤ_[p] (OE E)) = 1 := by
      rw [Del_cmp hC]
      simp only [h0, pow_zero]
      rw [show (fun _ : Sg E => (1 : BdRPlus p)) = 1 from rfl, map_one, Matrix.diagonal_one]
    rw [hΔ, Matrix.mul_one] at e
    obtain ⟨h, h1, h2⟩ := chain_zero hB hC X 𝒜 hS H H' e hd
    exact ⟨fun _ => h, fun _ => h1, by rw [DistinguishedElementData.mat, tup_fin_one_eq_apply_zero, h2]⟩
  | succ N ih =>
    intro st hst 𝒜 hS H H' e hd
    obtain ⟨q, 𝒜', H₁, h1, h2, h3, h4⟩ := chain_step hB hC hs hπ hπ1 X hu st hst 𝒜 hS H H' e hd
    obtain ⟨h', j1, j2⟩ := ih (Fin.tail st) (fun i j hij => hst i.succ j.succ (Fin.succ_lt_succ_iff.2 hij))
      𝒜' h1 H₁ H' h3 h4
    refine ⟨Fin.cons (Matrix.GeneralLinearGroup.map (algebraMap (OE E) (IntegersTensorAinf E)) q⁻¹) h', fun i => ?_, ?_⟩
    · induction i using Fin.cases with
      | zero =>
        intro a b
        simp only [Fin.cons_zero]
        refine ⟨const_mem_breuilKisinCoeffSubmodule _, ?_⟩
        rw [← map_inv, inv_inv]
        exact const_mem_breuilKisinCoeffSubmodule _
      | succ i => simpa only [Fin.cons_succ] using j1 i
    · rw [DistinguishedElementData.mat, tupleProduct_succ, h2, ← j2, DistinguishedElementData.mat]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rfl

end ArtinAllFieldsProofs.BreuilKisinMatrixChain
