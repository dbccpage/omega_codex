import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.SelmerCount.AntisymmetricMatrices
set_option autoImplicit false
open scoped Matrix Classical
noncomputable section
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.BImp ArtinGalois.Sel

namespace ArtinGaloisProofs.ComplexConjugationFixedMatrices

lemma cc_gal {F : Fld} (h : AutomorphyLiftingStatement.TR F) {c : G} (hc : RegularReciprocity.St.IsComplexConjugationElement c) : c ∈ Gal F := by
  obtain ⟨φ, hφ⟩ := hc
  have : FiniteDimensional ℚ F := h.1
  have : NumberField F := ⟨⟩
  have : NumberField.IsTotallyReal F := h.2
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_
  apply φ.injective
  rw [hφ]
  let ψ : F →+* ℂ := φ.comp (algebraMap F Qb)
  have hr : NumberField.ComplexEmbedding.IsReal ψ :=
    NumberField.InfinitePlace.isReal_mk_iff.1 (NumberField.IsTotallyReal.isReal (NumberField.InfinitePlace.mk ψ))
  exact RingHom.congr_fun (NumberField.ComplexEmbedding.isReal_iff.1 hr) ⟨x, hx⟩

lemma cc_sq' {c : G} (hc : RegularReciprocity.St.IsComplexConjugationElement c) : c * c = 1 := by
  obtain ⟨φ, hφ⟩ := hc
  refine AlgEquiv.ext fun x => φ.injective ?_
  simp [AlgEquiv.mul_apply, hφ]

lemma cc_moves {δ s : Qb} {F : Fld} (ok : Ok δ s F) {c : G} (hc : RegularReciprocity.St.IsComplexConjugationElement c) : c δ ≠ δ := by
  obtain ⟨φ, hφ⟩ := hc
  obtain ⟨d, hd, hδ⟩ := ok.im
  intro h
  have h1 : (starRingEnd ℂ) (φ δ) = φ δ := by
    have := hφ δ
    rw [h] at this
    exact this.symm
  have h2 : φ δ ^ 2 = -(d : ℂ) := by rw [← map_pow, hδ]; simp
  have h3 : (((φ δ).re : ℝ) : ℂ) = φ δ := Complex.conj_eq_iff_re.1 h1
  rw [← h3] at h2
  have h4 : ((φ δ).re) ^ 2 = -(d : ℝ) := by exact_mod_cast h2
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  nlinarith [sq_nonneg (φ δ).re]

lemma sym {n : ℕ} {A : Type} [CommRing A] {δ : Qb} {F : Fld} {r₀ : Rep n A} (hom : IsTwistedGroupHom (chi δ) (Gal F) r₀) {c : G}
    (hcF : c ∈ Gal F) (hcc : c * c = 1) (hm : c δ ≠ δ) : (r₀ c).valᵀ = (r₀ c).val := by
  have h1 : r₀ 1 = 1 := by
    have := hom 1 (one_mem _) 1 (one_mem _)
    simp only [mul_one, chi, th] at this
    simpa using this.symm
  have h2 := hom c hcF c hcF
  rw [hcc, h1] at h2
  have hch : chi δ c = -1 := by simp [chi, hm]
  rw [hch, th, if_neg (by decide)] at h2
  have h3 : inverseTranspose₆ (r₀ c) = (r₀ c)⁻¹ := eq_inv_of_mul_eq_one_right h2.symm
  have h4 : ((r₀ c)⁻¹).valᵀ = ((r₀ c)⁻¹).val := congrArg Units.val h3
  have h5 : ((r₀ c)⁻¹).val * (r₀ c).valᵀ = 1 := by
    rw [← h4, ← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]
  calc (r₀ c).valᵀ = ((r₀ c).val * ((r₀ c)⁻¹).val) * (r₀ c).valᵀ := by rw [Units.mul_inv, Matrix.one_mul]
    _ = (r₀ c).val := by rw [Matrix.mul_assoc, h5, Matrix.mul_one]

lemma am_eq {p : ℕ} [Fact p.Prime] (E : Cf p) (δ : Qb) (r₀ : Rep p (OE E)) (m : ℕ) {c : G} (hm : c δ ≠ δ)
    (x : Matrix (Fin p) (Fin p) (IntegersModPrimePow₃ E m)) :
    am E δ r₀ m c x = -((push (Ideal.Quotient.mk _) r₀ c).val * xᵀ * ((push (Ideal.Quotient.mk _) r₀ c)⁻¹).val) := by
  ext i j
  simp only [am, adA, adM, AddMonoidHom.mk'_apply, if_neg hm, Matrix.neg_apply, Matrix.mul_apply, Matrix.transpose_apply,
    smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

end ArtinGaloisProofs.ComplexConjugationFixedMatrices

open ArtinGaloisProofs.ComplexConjugationFixedMatrices in
theorem ArtinGalois.Sel.complexConjugationFixedCount_holds : ArtinGalois.Sel.ComplexConjugationFixedCount := by
  unfold ArtinGalois.Sel.ComplexConjugationFixedCount
  intro p _ δ s F E r₀ m hp ok hl c hc
  have hm := cc_moves ok hc
  have hcF := cc_gal ok.tr hc
  have hcc := cc_sq' hc
  have hX : (push (Ideal.Quotient.mk (Ideal.span {(p : OE E) ^ m})) r₀ c).valᵀ =
      (push (Ideal.Quotient.mk (Ideal.span {(p : OE E) ^ m})) r₀ c).val := by
    show ((r₀ c).val.map _)ᵀ = (r₀ c).val.map _
    rw [← Matrix.transpose_map, sym hl.hom hcF hcc hm]
  have hR : ∀ a : IntegersModPrimePow₃ E m, a + a = 0 → a = 0 :=
    two_cancel p m ((Fact.out : p.Prime).odd_of_ne_two hp) (by
      rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : OE E) ^ m})), ← map_pow,
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span rfl)
  rw [← fixed_card hR _ hX]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun x => by rw [am_eq E δ r₀ m hm x])
