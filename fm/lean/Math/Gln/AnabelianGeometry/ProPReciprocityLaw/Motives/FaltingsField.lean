import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.FaltingsDictionary
import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.SubvarietiesGalois
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Galois.Faltings

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Motives.Adelic
open Filter Topology Matrix Forms.Siegel Forms.Siegel.Galois

open AbelianUniformBounds (ProfiniteIntegerRing FixingAutomorphisms)

theorem eventually_exists_extension (ι : AlgebraicClosure ℚ →+* ℂ) {P : (ℂ ≃+* ℂ) → Prop}
    (h : ∀ᶠ σ in globalGalois ℂ, P σ) :
    ∀ᶠ s : Gal(AlgebraicClosure ℚ/ℚ) in 𝓝 1, ∃ σ, P σ ∧ ∀ x, σ (ι x) = ι (s x) := by
  obtain ⟨T, hT, h⟩ := (hasBasis_iInf_principal_finite _).eventually_iff.1 h
  have := hT.to_subtype
  have := countable_algebraicClosure
  let f : MvPolynomial T (AlgebraicClosure ℚ) →+* ℂ := MvPolynomial.eval₂Hom ι Subtype.val
  have : Countable (MvPolynomial T (AlgebraicClosure ℚ)) :=
    Cardinal.mk_le_aleph0_iff.1 (MvPolynomial.cardinalMk_le_max.trans (by simp))
  have := (Ideal.Quotient.mk_surjective (I := RingHom.ker f)).countable
  obtain ⟨G, hG⟩ : (RingHom.ker f).FG := IsNoetherian.noetherian _
  filter_upwards [G.eventually_all.2 fun Q _ => Q.support.eventually_all.2 fun m _ =>
    eventually_fixed (Q.coeff m)] with s hs
  have fixed : Set.EqOn (MvPolynomial.mapEquiv T s.toRingEquiv) id G := fun Q hQ => by
    ext m
    by_cases hm : Q.coeff m = 0
    · simp [MvPolynomial.coeff_map, hm]
    · simpa [MvPolynomial.coeff_map] using hs Q hQ m (by simpa using hm)
  let s' := Ideal.quotientEquiv (RingHom.ker f) (RingHom.ker f) (MvPolynomial.mapEquiv T s.toRingEquiv) <| by
    rw [← hG, Ideal.map_span]
    exact congrArg Ideal.span fixed.image_eq_self.symm
  obtain ⟨σ, hσ⟩ := Forms.Prym.Embeddings.exists_conj f.kerLift (f.kerLift.comp s'.toRingHom)
    f.kerLift_injective (f.kerLift_injective.comp s'.injective)
  have key (Q) : σ (f Q) = f (MvPolynomial.mapEquiv T s.toRingEquiv Q) := hσ (Ideal.Quotient.mk _ Q)
  exact ⟨σ, h (Set.mem_iInter₂.2 fun t ht => by simpa [f] using key (.X ⟨t, ht⟩)),
    fun x => by simpa [f] using key (.C x)⟩

variable {p : ℕ} [Fact p.Prime] {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem isAlgebraic_of_isModulus (hΩ : Family.IsPeriodMatrix Ω) {t : ℂ} (ht : IsModulus Ω t) :
    IsAlgebraic (Family.moduliField Ω) t := by
  obtain ht | ⟨y, z, rfl⟩ := ht
  · exact (isAlgebraic_of_isOfFinOrder ht).tower_top _
  have key (y) : ratTheta Ω y = Family.theta Ω fun i => Fin.append (α := ℚ) (-y ∘ .inr) (y ∘ .inl) i := by
    rw [theta_eq_realTheta]
    exact congrArg (realTheta Ω) (by ext (i | i) <;> simp [toForms, -Fin.natAdd_eq_addNat])
  rw [key, key]
  exact Family.Varieties.isAlgebraic_theta hΩ _ _

theorem isAlgebraic_moduliField (hS : IsDefinedOver ∅ Ω) : Algebra.IsAlgebraic ℚ (Family.moduliField Ω) := by
  have := IntermediateField.isAlgebraic_adjoin (K := ℚ) (S := (∅ : Set ℂ)) (by simp)
  refine IntermediateField.isAlgebraic_adjoin ?_
  rintro ζ ((hζ : ζ ^ 32 = 1) | ⟨β, β', rfl⟩)
  exacts [.of_pow (n := 32) (by simp) (hζ ▸ isIntegral_one), ((hS β β').restrictScalars ℚ).isIntegral]

theorem exists_representation_of_eventually (hΩ : Family.IsPeriodMatrix Ω) (hS : IsDefinedOver ∅ Ω)
    {P : Matrix (Fin (g + g)) (Fin (g + g)) ℤ_[p] → Prop}
    (h : ∀ᶠ σ in globalGalois ℂ, ∀ γ, Family.IsTateMatrix σ Ω Ω γ → P γ) :
    ∃ (k : IntermediateField ℚ ℂ) (c : FixingAutomorphisms k →* FixingAutomorphisms k) (ρ : FixingAutomorphisms k →* _), FiniteDimensional ℚ k ∧ AbelianUniformBounds.IsBar c ∧
      (∀ α, IsConjugate α.1 Ω Ω (ρ α)) ∧ ∀ α, P (ofForms ((ρ α).map (toPadic p))) := by
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
  have := isAlgebraic_moduliField hS
  have ι : AlgebraicClosure ℚ →+* ℂ := (IsAlgClosed.lift (R := ℚ)).toRingHom
  obtain ⟨T, hT, moduli, fix⟩ := exists_moduli hΩ (q := 32) (by simp)
  obtain ⟨k, hk, ⟨c, hc⟩, H⟩ := exists_numberField_of_eventually ι <| eventually_exists_extension ι <|
    h.and (hT.eventually_all.2 fun t _ => Subvarieties.eventually_apply_eq t)
  choose s H hs using H
  choose σ H hσ using H
  have same (α : FixingAutomorphisms k) (t) (ht : IsAlgebraic (Family.moduliField Ω) t) : σ α t = α.1 t := by
    obtain ⟨x, rfl⟩ := (isAlgebraic_iff_mem_range ι).1 (ht.restrictScalars ℚ)
    rw [hs, hσ]
  obtain ⟨ρ, hρ, hρ₁⟩ := exists_representation (k := k) (q := 32) (by simp) fun α => fix _ fun t ht =>
    (same α t (isAlgebraic_of_isModulus hΩ (moduli t ht))).symm.trans ((H α).2 t ht)
  exact ⟨k, c, ρ, hk, hc, hρ, fun α =>
    (H α).1 _ (Family.Varieties.isTateMatrix_congr hΩ (same α) (isTateMatrix p (hρ α) (hρ₁ α)))⟩

end MainClauses.AnabelianReciprocity.ProP.Motives.Adelic
