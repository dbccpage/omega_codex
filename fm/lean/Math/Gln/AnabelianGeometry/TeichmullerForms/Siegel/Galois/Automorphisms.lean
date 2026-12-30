import Gln.ZilberPink.Siegel.ProjectiveModels.ComplexAutomorphisms
import Gln.ZilberPink.Siegel.ProjectiveModels.Conjugates

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Siegel.Galois
open Filter Topology

theorem exists_automorphism {E : Type} [Field E] [Countable E] (f f' : E →+* ℂ) :
    ∃ σ : ℂ ≃+* ℂ, ∀ x, σ (f x) = f' x := by
  let i := RingEquiv.ofBijective _ f.rangeRestrictField_bijective
  obtain ⟨σ, h⟩ := (SiegelZilberPink.F.complexAutExtension_holds f.fieldRange i.surjective.countable).1 (f'.comp i.symm.toRingHom)
  exact ⟨σ, fun x => (h (i x)).trans (congrArg f' (i.symm_apply_apply x))⟩

theorem countable_closure {X : Set ℂ} (hX : X.Countable) : Countable (Subfield.closure X) :=
  Cardinal.mk_le_aleph0_iff.1 ((Subfield.cardinalMk_closure_le_max X).trans (max_le hX.le_aleph0 le_rfl))

theorem exists_finset_agree {X T : Set ℂ} (hX : X.Countable) (hT : T.Finite)
    (h : ∀ t ∈ T, IsAlgebraic (Subfield.closure X) t) :
    ∃ S : Finset ℂ, ↑S ⊆ X ∧ ∀ σ : ℂ ≃+* ℂ, (∀ x ∈ S, σ x = x) →
      ∃ α : ℂ ≃+* ℂ, (∀ x ∈ X, α x = σ x) ∧ ∀ t ∈ T, α t = t := by
  let F := ⨅ x : X, 𝓟 {σ : ℂ ≃+* ℂ | σ x = x}
  suffices ∀ᶠ σ : ℂ ≃+* ℂ in F, ∃ α : ℂ ≃+* ℂ, (∀ x ∈ X, α x = σ x) ∧ ∀ t ∈ T, α t = t by
    obtain ⟨S, hS, h⟩ := (hasBasis_iInf_principal_finite _).eventually_iff.1 this
    exact ⟨(hS.image Subtype.val).toFinset, by simp, fun σ hσ =>
      h (Set.mem_iInter₂.2 fun x hx => hσ x (by simpa using hx))⟩
  have fix {x} (hx : x ∈ Subfield.closure X) : ∀ᶠ σ : ℂ ≃+* ℂ in F, σ x = x := by
    induction hx using Subfield.closure_induction with
    | mem x hx => exact mem_iInf_of_mem (⟨x, hx⟩ : X) (mem_principal_self _)
    | one => simp
    | add x y _ _ a b => filter_upwards [a, b] with σ a b using by rw [map_add, a, b]
    | neg x _ a => simpa using a
    | inv x _ a => simpa using a
    | mul x y _ _ a b => filter_upwards [a, b] with σ a b using by rw [map_mul, a, b]
  have hK := countable_closure hX
  have hXK := Subfield.subset_closure (s := X)
  generalize Subfield.closure X = K at h fix hK hXK
  have := hT.to_subtype
  let f : MvPolynomial T K →ₐ[K] ℂ := MvPolynomial.aeval Subtype.val
  let f' (σ : ℂ ≃+* ℂ) : MvPolynomial T K →+* ℂ := MvPolynomial.eval₂Hom (σ.toRingHom.comp K.subtype) Subtype.val
  have same (P) : ∀ᶠ σ in F, f' σ P = f P := by
    filter_upwards [P.support.eventually_all.2 fun m _ => fix (P.coeff m).2] with σ hσ
    exact Finset.sum_congr rfl fun m hm => congrArg (· * _) (hσ m hm)
  have : Algebra.IsIntegral K f.range := by
    rw [← Algebra.adjoin_eq_range]
    exact .adjoin fun t ht => (h t ht).isIntegral
  have : (RingHom.ker f).IsMaximal := Ideal.Quotient.maximal_of_isField _ <|
    (Ideal.quotientKerEquivRange f).toMulEquiv.isField (isField_of_isIntegral_of_isField' (Field.toIsField K))
  let := Ideal.Quotient.field (RingHom.ker f)
  have : Countable (MvPolynomial T K) :=
    Cardinal.mk_le_aleph0_iff.1 (MvPolynomial.cardinalMk_le_max.trans (by simp [hT.countable]))
  have := (Ideal.Quotient.mk_surjective (I := RingHom.ker f)).countable
  obtain ⟨s, hs⟩ : (RingHom.ker f).FG := IsNoetherian.noetherian _
  filter_upwards [s.eventually_all.2 fun P _ => same P] with σ hσ
  have hle : RingHom.ker f ≤ RingHom.ker (f' σ) :=
    hs.ge.trans (Ideal.span_le.2 fun P hP => (hσ P hP).trans (hs.le (Ideal.subset_span hP)))
  obtain ⟨α, hα⟩ := exists_automorphism (Ideal.Quotient.lift (RingHom.ker f) f.toRingHom fun _ => id)
    (Ideal.Quotient.lift _ (f' σ) hle)
  have key (P) : α (f P) = f' σ P := hα (Ideal.Quotient.mk _ P)
  refine ⟨α, fun x hx => ?_, fun t ht => by simpa [f, f'] using key (.X ⟨t, ht⟩)⟩
  have := key (.C ⟨x, hXK hx⟩)
  rwa [MvPolynomial.aeval_C, MvPolynomial.eval₂Hom_C] at this

theorem isAlgebraic_of_isOfFinOrder {z : ℂ} (h : IsOfFinOrder z) : IsAlgebraic ℚ z :=
  let ⟨_, hk, h⟩ := h.exists_pow_eq_one
  .of_pow hk (h ▸ isAlgebraic_one)

variable (ι : AlgebraicClosure ℚ →+* ℂ)

theorem countable_algebraicClosure : Countable (AlgebraicClosure ℚ) :=
  Set.countable_univ_iff.1 ((Algebraic.countable ℚ _).mono fun x _ => (AlgebraicClosure.isAlgebraic ℚ).1 x)

theorem isAlgebraic_iff_mem_range {z : ℂ} : IsAlgebraic ℚ z ↔ z ∈ Set.range ι := by
  refine ⟨fun h => ?_, fun ⟨x, h⟩ => h ▸ ((AlgebraicClosure.isAlgebraic ℚ).1 x).algHom ι.toRatAlgHom⟩
  let := ι.toAlgebra
  exact minpoly.mem_range_of_degree_eq_one (AlgebraicClosure ℚ) z
    (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible h.isIntegral.tower_top))

theorem exists_extension (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    ∃ α : ℂ ≃+* ℂ, ∀ x, α (ι x) = ι (σ x) :=
  have := countable_algebraicClosure
  exists_automorphism ι (ι.comp σ.toRingEquiv.toRingHom)

theorem exists_restriction (α : ℂ ≃+* ℂ) :
    ∃ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, ∀ x, α (ι x) = ι (σ x) := by
  let := ι.toAlgebra
  have : IsAlgClosure ℚ (AlgebraicClosure ℚ) := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  exact ⟨α.toRingHom.toRatAlgHom.restrictNormal' _, fun x =>
    (α.toRingHom.toRatAlgHom.restrictNormal_commutes (AlgebraicClosure ℚ) x).symm⟩

theorem eventually_fixed (x : AlgebraicClosure ℚ) :
    ∀ᶠ σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ in 𝓝 1, σ x = x :=
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
  (stabilizer_isOpen_of_isIntegral (K := ℚ) x).mem_nhds rfl

end MainClauses.AnabelianReciprocity.Forms.Siegel.Galois
