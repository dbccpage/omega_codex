import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.GaloisActionBdRComponents
open PadicHodge
open scoped Matrix

variable {p : ℕ} [Fact p.Prime]

def gS {E : PadicCoeffField p} (g : Γ p) : Sg E ≃ Sg E where
  toFun σ := (AlgEquiv.toAlgHom g).comp σ
  invFun σ := (AlgEquiv.toAlgHom g.symm).comp σ
  left_inv σ := by ext a; simp
  right_inv σ := by ext a; simp

theorem galoisSmulEmbedding_apply {E : PadicCoeffField p} (g : Γ p) (σ : Sg E) (a : E) : gS g σ a = g (σ a) := rfl
theorem galoisEmbeddingAction_symm_apply {E : PadicCoeffField p} (g : Γ p) (σ : Sg E) (a : E) : (gS g).symm σ a = g.symm (σ a) := rfl

theorem isUnit_algebraMap_deRham (hB : T.BdRPlusProperties p) {x : Qp p} (hx : x ≠ 0) : IsUnit (algClosureToBdRPlus p x) := by
  obtain ⟨f, -, hf⟩ := hB.alg
  rw [← hf]; exact (IsUnit.mk0 x hx).map f

theorem idem_mul_zero (hB : T.BdRPlusProperties p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {e e' : Sg E → BdRPlusWithCoefficients p (OE E)}
    (he : IsIdem E e) (he' : IsIdem E e') {σ τ : Sg E} (hne : σ ≠ τ) : e τ * e' σ = 0 := by
  obtain ⟨f, -, hf⟩ := hB.alg
  obtain ⟨b, hb⟩ := DFunLike.ne_iff.1 hne
  have b0 : b ≠ 0 := by rintro rfl; simp at hb
  have key : ∃ a : OE E, σ ⟨(a : Qp p), a.2.1⟩ ≠ τ ⟨(a : Qp p), a.2.1⟩ := by
    by_cases hn : ‖(b : Qp p)‖ ≤ 1
    · exact ⟨⟨(b : Qp p), b.2, hn⟩, by simpa using hb⟩
    · refine ⟨⟨((b⁻¹ : E) : Qp p), (b⁻¹ : E).2, ?_⟩, ?_⟩
      · rw [IntermediateField.coe_inv, norm_inv]
        exact inv_le_one_of_one_le₀ (le_of_lt (not_le.1 hn))
      · show σ b⁻¹ ≠ τ b⁻¹
        rw [map_inv₀, map_inv₀]; exact fun h => hb (inv_injective h)
  obtain ⟨a, ha⟩ := key
  have h1 : coeffAinfToBdRPlus p (OE E) (aR p (OE E) a) * e τ * e' σ =
      jD p (OE E) (algClosureToBdRPlus p (τ ⟨(a : Qp p), a.2.1⟩)) * e τ * e' σ := by rw [he.2 τ a]
  have h2 : e τ * (coeffAinfToBdRPlus p (OE E) (aR p (OE E) a) * e' σ) =
      e τ * (jD p (OE E) (algClosureToBdRPlus p (σ ⟨(a : Qp p), a.2.1⟩)) * e' σ) := by rw [he'.2 σ a]
  have h3 : (jD p (OE E) (algClosureToBdRPlus p (τ ⟨(a : Qp p), a.2.1⟩)) - jD p (OE E) (algClosureToBdRPlus p (σ ⟨(a : Qp p), a.2.1⟩))) *
      (e τ * e' σ) = 0 := by linear_combination -h1 + h2
  have hu : IsUnit (jD p (OE E) (algClosureToBdRPlus p (τ ⟨(a : Qp p), a.2.1⟩)) -
      jD p (OE E) (algClosureToBdRPlus p (σ ⟨(a : Qp p), a.2.1⟩))) := by
    rw [← map_sub, ← hf, ← map_sub]
    exact ((IsUnit.mk0 _ (sub_ne_zero.2 (Ne.symm ha))).map f).map _
  exact hu.mul_right_eq_zero.1 h3

theorem idem_unique (hB : T.BdRPlusProperties p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {e e' : Sg E → BdRPlusWithCoefficients p (OE E)}
    (he : IsIdem E e) (he' : IsIdem E e') : e = e' := by
  have half : ∀ {e e' : Sg E → BdRPlusWithCoefficients p (OE E)}, IsIdem E e → IsIdem E e' → ∀ σ, e' σ = e σ * e' σ := by
    intro e e' he he' σ
    conv_lhs => rw [← one_mul (e' σ), ← he.1.complete, Finset.sum_mul]
    exact Finset.sum_eq_single σ (fun τ _ hτ => idem_mul_zero hB he he' (Ne.symm hτ)) (by simp)
  funext σ
  calc e σ = e' σ * e σ := half he' he σ
    _ = e σ * e' σ := mul_comm _ _
    _ = e' σ := (half he he' σ).symm

theorem deRhamGalois_idempotent (hB : T.BdRPlusProperties p) (hC : T.Cmp p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (g : Γ p) (σ : Sg E) :
    gD _ g (eS E σ) = eS E (gS g σ) := by
  have hI : IsIdem E (fun τ => gD (OE E) g (eS E ((gS g).symm τ))) := by
    refine ⟨?_, fun τ a => ?_⟩
    · exact (CompleteOrthogonalIdempotents.equiv (gS g).symm).2 ((hC.idem E).1.map (gD (OE E) g))
    · have k := congrArg (gD (OE E) g) ((hC.idem E).2 ((gS g).symm τ) a)
      simp only [map_mul, gD_rD_eq_rD_galois, Mor.morphism_map_coeff, hC.jσ, hB.alg_σ, galoisEmbeddingAction_symm_apply, AlgEquiv.apply_symm_apply] at k
      exact k
  have := congrFun (idem_unique hB hI (hC.idem E)) (gS g σ)
  simpa using this

theorem gD_cmp_eq_cmp_permuted (hB : T.BdRPlusProperties p) (hC : T.Cmp p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (g : Γ p)
    (b : Sg E → BdRPlus p) : gD _ g (cmp E hC b) = cmp E hC fun σ => σDp g (b ((gS g).symm σ)) := by
  simp only [cmp_apply, map_sum, map_mul, deRhamGalois_idempotent hB hC, hC.jσ]
  exact Fintype.sum_equiv (gS g) _ _ (fun τ => by simp)

theorem component_deRhamGalois (hB : T.BdRPlusProperties p) (hC : T.Cmp p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (g : Γ p) (σ : Sg E)
    (y : BdRPlusWithCoefficients p (OE E)) : cS hC σ (gD _ g y) = σDp g (cS hC ((gS g).symm σ) y) := by
  obtain ⟨b, rfl⟩ := (cmp E hC).surjective y
  rw [gD_cmp_eq_cmp_permuted hB hC, cS_cmp, cS_cmp]

end ArtinAllFieldsProofs.GaloisActionBdRComponents
