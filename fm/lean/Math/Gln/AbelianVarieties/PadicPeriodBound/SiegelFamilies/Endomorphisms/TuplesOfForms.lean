import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Endomorphisms.Pullback
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.DiscMatrix.IntegersAtPlace
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.CompletedBase.ConstantsAndDenominators

open Complex Matrix MvPolynomial Filter Topology
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing
namespace B
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {z : Fin n → ℂ} {K : IntermediateField ℚ ℂ}

theorem P_sub : Φ.P z = (2 * Real.pi * I : ℂ) • (Φ.per z).submatrix zi id := (Z.top_per Φ z).symm
theorem η_sub : Φ.η z = (2 * Real.pi * I : ℂ) • (Φ.per z).submatrix wi id := (Z.bot_per Φ z).symm
theorem deRhamMatrix_properties (u : IsUnit (Φ.per z).det) {φ : Mx g ℤ} {a : Mat ℂ g} (hP : Φ.P z * φ.map ((↑) : ℤ → ℂ) = a * Φ.P z) :
    Φ.η z * φ.map ((↑) : ℤ → ℂ) = (dRm Φ z φ).submatrix wi zi * Φ.P z + (dRm Φ z φ).submatrix wi wi * Φ.η z ∧ (∀ k l, dRm Φ z φ (zi k) (wi l) = 0) ∧
      ∀ t, φ.map ((↑) : ℤ → ℂ) *ᵥ dir Φ z t = ∑ s, dRm Φ z φ s t • dir Φ z s := by
  have e : dRm Φ z φ * Φ.per z = Φ.per z * φ.map ((↑) : ℤ → ℂ) := nonsing_inv_mul_cancel_right _ _ u
  refine ⟨?_, fun k l => ?_, fun t => ?_⟩
  · rw [P_sub, η_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, ← smul_add]
    congr 1
    ext k s
    exact (congrFun (congrFun e (wi k)) s).symm.trans (Fin.sum_univ_add _)
  · rw [P_sub, Matrix.mul_smul, Matrix.smul_mul, smul_right_inj two_pi_I_ne_zero] at hP
    have : (dRm Φ z φ).submatrix zi id = a * (Φ.per z * (Φ.per z)⁻¹).submatrix zi id :=
      (congrArg (fun M : Matrix (Fin g) (Fin (g + g)) ℂ => M * (Φ.per z)⁻¹) hP).trans (Matrix.mul_assoc _ _ _)
    rw [mul_nonsing_inv _ u] at this
    refine (congrFun (congrFun this k) (wi l)).trans (mul_apply.trans (Finset.sum_eq_zero fun s _ => mul_eq_zero_of_right _ (one_apply_ne fun h => ?_)))
    have := congrArg Fin.val h
    simp at this
    omega
  · have : φ.map ((↑) : ℤ → ℂ) * (Φ.per z)⁻¹ = (Φ.per z)⁻¹ * dRm Φ z φ := by
      rw [dRm, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ u]
    simp only [dir, mulVec_smul, smul_comm (dRm Φ z φ _ t), ← Finset.smul_sum, mulVec_mulVec, this]
    congr 1
    ext i
    simp [mul_apply, mul_comm]
theorem shift (u : IsUnit (Φ.per z).det) (c : Fin g → ℂ) : ∃ x, Φ.P z *ᵥ x = 0 ∧ Φ.η z *ᵥ x = c := by
  obtain ⟨x, hx⟩ : ∃ x, Φ.per z *ᵥ x = (2 * Real.pi * I : ℂ)⁻¹ • Fin.append 0 c := ⟨(Φ.per z)⁻¹ *ᵥ _, by rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]⟩
  refine ⟨x, funext fun k => ?_, funext fun k => ?_⟩
  · rw [P_sub, smul_mulVec]
    exact (congrArg (_ * ·) (congrFun hx (zi k))).trans ((mul_inv_cancel_left₀ two_pi_I_ne_zero _).trans (Fin.append_left _ _ k))
  · rw [η_sub, smul_mulVec]
    exact (congrArg (_ * ·) (congrFun hx (wi k))).trans ((mul_inv_cancel_left₀ two_pi_I_ne_zero _).trans (Fin.append_right _ _ k))

theorem LO_ev (f : FiniteDimensional ℚ K) (hK : Φ.fld z ≤ K) : ForAllMultiples fun b => Φ.b ∣ b → FibreCoefficientSubring Φ z (IntegersAwayFrom₂ K b) ≤ IntegersAwayFrom₂ K b := by
  obtain ⟨M, a, k⟩ := ForAllMultiples.all fun h : (insert Φ.a (insert (fun τ => (aeval (Φ.y τ) Φ.d)⁻¹) (Set.range fun i τ => Φ.y τ i)) : Set (Fn n)) =>
    fieldRow.2.2.2 K f _ (hK (Z.reg_fld Φ z (Algebra.subset_adjoin h.2)))
  refine ⟨M, a, fun b b0 d e => Subring.closure_le.2 ?_⟩
  rintro _ (h | ⟨h, hh, rfl⟩)
  · exact h
  induction hh using Algebra.adjoin_induction with
  | mem x hx => exact k b b0 d ⟨x, hx⟩
  | algebraMap r => exact LevelRing.K.localisedIntegers_mono (le_sup_left.trans hK) b0 e r.2
  | add _ _ _ _ a b => exact add_mem a b
  | mul _ _ _ _ a b => exact mul_mem a b
theorem le_LO {O : Subring ℂ} : O ≤ FibreCoefficientSubring Φ z O := fun _ h => Subring.subset_closure (.inl h)

theorem noeth [FiniteDimensional ℚ K] {b} {A : Subring (Tot Φ {z} → ℂ)} {X : Dat A 0 g Φ.ι} (m : Model Φ {z} (IntegersAwayFrom₂ K b) Fin.elim0 A X)
    (hb : FibreCoefficientSubring Φ z (IntegersAwayFrom₂ K b) ≤ IntegersAwayFrom₂ K b) : IsNoetherianRing A := by
  obtain ⟨s, f, s1, s2⟩ := S.integerRing_exists_finite_span K
  let t : Set (Tot Φ {z} → ℂ) := Pi.constRingHom _ ℂ '' insert (b : ℂ)⁻¹ s ∪ ((Set.range fun p : _ × _ => X.u p.1 p.2) ∪ Set.range fun p : _ × _ => X.ph p.1 p.2)
  have e : Subring.closure t = A := by
    refine le_antisymm (Subring.closure_le.2 ?_) fun x hx => m_all m (V := (Subring.closure t).comap A.subtype) (fun x hx => ?_)
      (fun i j => Subring.subset_closure (.inr (.inl ⟨(i, j), rfl⟩))) (fun i j => Subring.subset_closure (.inr (.inr ⟨(i, j), rfl⟩))) ⟨x, hx⟩
    · rintro _ (⟨c, hc, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩)
      · obtain ⟨y, hy⟩ := L_of m (c := c) (le_LO (Subring.subset_closure (hc.imp_right fun h => mem_localizedIntegers_one_iff.1 (s1 h))))
        exact (funext hy : y.1.1 = Pi.constRingHom _ ℂ c) ▸ y.1.2
      all_goals exact Subtype.prop _
    · obtain ⟨c, hc, e⟩ := of_L m ⟨x, hx⟩
      have : IntegersAwayFrom₂ K b ≤ (Subring.closure t).comap (Pi.constRingHom _ ℂ) := Subring.closure_le.2 (by
        rintro c (rfl | hc)
        · exact Subring.subset_closure (.inl ⟨_, .inl rfl, rfl⟩)
        · exact (Submodule.span_le (p := ((Subring.closure t).comap (Pi.constRingHom _ ℂ)).toAddSubgroup.toIntSubmodule)).2
            (fun c h => Subring.subset_closure (.inl ⟨_, .inr h, rfl⟩)) (s2 c (mem_localizedIntegers_one_iff.2 hc)))
      exact ((funext e : x.1 = Pi.constRingHom _ ℂ c).symm ▸ this (hb hc) : x.1 ∈ Subring.closure t)
  have := is_noetherian_subring_closure t (((f.insert _).image _).union ((Set.finite_range _).union (Set.finite_range _)))
  rwa [e] at this

theorem FibreProperties.prod_ne (h : FibreProperties Φ z K) {β : Type} (s : Finset β) {F : β → MP Φ.ι ℂ} (a : ∀ b, frm Φ z (F b) ≠ 0) : frm Φ z (∏ b ∈ s, F b) ≠ 0 :=
  Finset.prod_induction F (frm Φ z · ≠ 0) (fun _ _ => h.mul_ne) (fun e => by simpa [frm] using congrFun e 0) fun b _ => a b

theorem FibreProperties.tup (h : FibreProperties Φ z K) {φ : Mx g ℤ} {a : Mat ℂ g} (d : φ.det ≠ 0) (hP : Φ.P z * φ.map ((↑) : ℤ → ℂ) = a * Φ.P z) (t : Tup Φ z a K) :
    ∃ (τ : Type) (_ : Fintype τ) (e : ℕ) (H : τ → Φ.ι → MP Φ.ι ℂ), (∀ t i, (H t i).IsHomogeneous e) ∧ (∀ t i, H t i ∈ PolynomialsWithCoeffsInField Φ.ι K) ∧
      (∀ t i j v, frm Φ z (H t i) v * Φ.θ j z (a *ᵥ v) = frm Φ z (H t j) v * Φ.θ i z (a *ᵥ v)) ∧ (∀ t i, frm Φ z (H t i) ≠ 0) ∧
      ∀ v, ∃ t i, frm Φ z (H t i) v ≠ 0 := by
  obtain ⟨e, s, H, a1, a2⟩ := t
  refine ⟨{t // ∀ i, frm Φ z (H t i) ≠ 0}, Fintype.ofFinite _, e, fun t => H t, fun t i => (a1 t i).1, fun t i => (a1 t i).2.1, fun t i => (a1 t i).2.2,
    fun t => t.2, fun v => ?_⟩
  obtain ⟨t, i, hi⟩ := a2 v
  refine ⟨⟨t, fun j e => h.ne j (funext fun w => ?_)⟩, i, hi⟩
  obtain ⟨x, rfl⟩ := h.onto w
  have u : IsUnit (φ.map ((↑) : ℤ → ℂ)).det := ((Int.cast_det φ).symm.trans_ne (Int.cast_ne_zero.2 d)).isUnit
  have := eq_zero_of_entire_mul_eq_zero (h.df _) ((h.th j).1.comp (differentiable_matrix_mulVec a)) (Function.ne_iff.2 ⟨v, hi⟩) (fun v => ((a1 t i).2.2 j v).trans (by simp [e]))
    (Φ.P z *ᵥ (φ.map ((↑) : ℤ → ℂ))⁻¹ *ᵥ rc x)
  rwa [Function.comp, mulVec_mulVec, ← hP, mulVec_mulVec, mul_nonsing_inv_cancel_right _ _ u] at this
end B
end MumfordTateTateForms.LG.LevelRing
