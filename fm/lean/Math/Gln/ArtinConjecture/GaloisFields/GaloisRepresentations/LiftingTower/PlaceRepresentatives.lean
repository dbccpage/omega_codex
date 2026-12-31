import Gln.ArtinConjecture.GaloisFields.Statements.Deformations.IntermediateStatements
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting

set_option autoImplicit false
open scoped NumberField Pointwise Classical
open NumberField DworkFamily.St ArtinGalois.Data ArtinGalois.Lift

noncomputable section
namespace ArtinGaloisProofs.ImageUnderFieldExtension

lemma mem_Gal {k : Fld} {g : AbsGaloisRat} : g ∈ Gal k ↔ ∀ x ∈ k, g x = x := CharactersWithLocalConditions.mem_Gal

lemma Gal_anti {k k' : Fld} (h : k ≤ k') : Gal k' ≤ Gal k := CharactersWithLocalConditions.Gal_anti h

lemma trans_primes (k : Fld) (P Q : Ideal Zb) [P.IsPrime] [Q.IsPrime]
    (h : P.under (𝓞 k) = Q.under (𝓞 k)) : ∃ g ∈ Gal k, Q = g • P := CharactersWithLocalConditions.trans_primes k P Q h

lemma mem_Ine_conj {P : Ideal Zb} {σ g : AbsGaloisRat} (hg : g ∈ Ine (σ • P)) : σ⁻¹ * g * σ ∈ Ine P := by
  intro x
  have h := Ideal.mem_pointwise_smul_iff_inv_smul_mem.1 (hg (σ • x))
  rw [smul_sub, inv_smul_smul] at h
  rw [mul_smul, mul_smul]
  exact h

lemma Ine_le_Dec (P : Ideal Zb) : Ine P ≤ DecompositionGroupAt P := CharactersWithLocalConditions.Ine_le_Dec P

lemma exists_cc (φ : Qb →+* ℂ) : ∃ c : AbsGaloisRat, ∀ z, φ (c z) = star (φ z) := by
  let _ : Algebra Qb ℂ := φ.toAlgebra
  have : IsScalarTower ℚ Qb ℂ := IsScalarTower.of_algebraMap_eq fun q => (map_ratCast φ q).symm
  have : Normal ℚ Qb := CharactersWithLocalConditions.instGal.to_normal
  refine ⟨AlgEquiv.restrictNormal (Complex.conjAe.restrictScalars ℚ) Qb, fun z => ?_⟩
  exact AlgEquiv.restrictNormal_commutes (Complex.conjAe.restrictScalars ℚ) Qb z

lemma totReal_of_totallyReal {F : Fld} (h : AutomorphyLiftingStatement.TR F) : TotReal F := by
  rintro c ⟨φ, hφ⟩ x hx
  have : FiniteDimensional ℚ F := h.1
  have : NumberField F := ⟨⟩
  have : IsTotallyReal F := h.2
  apply φ.injective
  rw [hφ]
  let ψ : F →+* ℂ := φ.comp (algebraMap F Qb)
  have hr : ComplexEmbedding.IsReal ψ :=
    InfinitePlace.isReal_mk_iff.1 (IsTotallyReal.isReal (InfinitePlace.mk ψ))
  exact RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 hr) ⟨x, hx⟩

lemma totallyReal_of_totReal {F : Fld} (hfd : FiniteDimensional ℚ F) (h : TotReal F) : AutomorphyLiftingStatement.TR F := by
  refine ⟨hfd, ⟨fun v => InfinitePlace.isReal_iff.2 (ComplexEmbedding.isReal_iff.2 ?_)⟩⟩
  let _ : Algebra F ℂ := v.embedding.toAlgebra
  have : Algebra.IsAlgebraic F Qb := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  let φ : Qb →ₐ[F] ℂ := IsAlgClosed.lift
  obtain ⟨c, hc⟩ := exists_cc φ.toRingHom
  refine RingHom.ext fun x => ?_
  have hx : φ (x : Qb) = v.embedding x := φ.commutes x
  have hfix := h c ⟨φ.toRingHom, hc⟩ (x : Qb) x.2
  have hh := hc (x : Qb)
  rw [hfix] at hh
  rw [ComplexEmbedding.conjugate_coe_eq, ← hx]
  exact hh.symm

lemma sign {x : Qb} {q : ℚ} (hx : x ^ 2 = (q : Qb)) (g : AbsGaloisRat) : g x = x ∨ g x = -x := by
  apply sq_eq_sq_iff_eq_or_eq_neg.1
  rw [← map_pow, hx, map_ratCast]

lemma inv_fix {x : Qb} {q : ℚ} (hx : x ^ 2 = (q : Qb)) (g : AbsGaloisRat) : g⁻¹ x = g x := by
  apply g.injective
  have h : g (g⁻¹ x) = x := g.apply_symm_apply x
  rw [h]
  rcases sign hx g with h | h
  · rw [h, h]
  · rw [h, map_neg, h, neg_neg]

lemma mul_fix {x : Qb} {q : ℚ} (hx : x ^ 2 = (q : Qb)) {a a' b b' : AbsGaloisRat} (ha : a x = a' x) (hb : b x = b' x) :
    (a * b) x = (a' * b') x := by
  show a (b x) = a' (b' x)
  rcases sign hx b' with h | h <;> simp [hb, h, ha]

lemma mem_Gal_adjoin {g : AbsGaloisRat} {x : Qb} (h : g x = x) : g ∈ Gal (IntermediateField.adjoin ℚ {x}) := by
  have h1 : IntermediateField.adjoin ℚ {x} ≤ IntermediateField.fixedField (Subgroup.zpowers g) := by
    rw [IntermediateField.adjoin_simple_le_iff, IntermediateField.mem_fixedField_iff]
    exact fun k hk => (Subgroup.zpowers_le.2 (show g ∈ MulAction.stabilizer AbsGaloisRat x from h)) hk
  exact (IntermediateField.le_iff_le _ _).1 h1 (Subgroup.mem_zpowers g)

lemma mem_gal_adjoin_of_fixes {δ : Qb} {F : Fld} {g : AbsGaloisRat} (hg : g ∈ Gal F) (h : g δ = δ) : g ∈ Gal (kF δ F) := by
  show g ∈ (F ⊔ IntermediateField.adjoin ℚ {δ}).fixingSubgroup
  rw [IntermediateField.fixingSubgroup_sup]
  exact ⟨hg, mem_Gal_adjoin h⟩

lemma mem_gal_and_fixes_of_mem_gal_adjoin {δ : Qb} {F : Fld} {g : AbsGaloisRat} (hg : g ∈ Gal (kF δ F)) : g ∈ Gal F ∧ g δ = δ :=
  ⟨Gal_anti le_sup_left hg,
    mem_Gal.1 hg δ (le_sup_right (a := F) (IntermediateField.mem_adjoin_simple_self ℚ δ))⟩

lemma eq_top_of_prime {F F' : Fld} [FiniteDimensional ℚ F'] (hle : F ≤ F') {l : ℕ} (hl : l.Prime)
    (hd : Module.finrank ℚ F' = l * Module.finrank ℚ F) (M : Subgroup AbsGaloisRat) (h1 : Gal F' ≤ M) (h2 : M ≤ Gal F)
    {σ : AbsGaloisRat} (hσ : σ ∈ M) (hσ' : σ ∉ Gal F') : M = Gal F := by
  have hopen : IsOpen (M : Set AbsGaloisRat) := Subgroup.isOpen_mono h1 (IntermediateField.fixingSubgroup_isOpen F')
  let C : ClosedSubgroup AbsGaloisRat := ⟨M, Subgroup.isClosed_of_isOpen M hopen⟩
  let L : Fld := IntermediateField.fixedField M
  have hM : Gal L = M := InfiniteGalois.fixingSubgroup_fixedField C
  have hFL : F ≤ L := (IntermediateField.le_iff_le _ _).2 h2
  have hLF : L ≤ F' := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup F']
    exact IntermediateField.fixedField_le h1
  have : FiniteDimensional ℚ L := FiniteDimensional.of_injective (IntermediateField.inclusion hLF).toLinearMap
    (IntermediateField.inclusion hLF).injective
  obtain ⟨a, ha⟩ := IntermediateField.finrank_dvd_of_le_right hFL
  have hdvd := IntermediateField.finrank_dvd_of_le_right hLF
  have : FiniteDimensional ℚ F := FiniteDimensional.of_injective (IntermediateField.inclusion hle).toLinearMap
    (IntermediateField.inclusion hle).injective
  have hpos : 0 < Module.finrank ℚ F := Module.finrank_pos
  rw [hd, ha, mul_comm l, Nat.mul_dvd_mul_iff_left hpos] at hdvd
  rcases hl.eq_one_or_self_of_dvd a hdvd with rfl | rfl
  · rw [mul_one] at ha
    rw [← hM, ← IntermediateField.eq_of_le_of_finrank_eq hFL ha.symm]
  · have : L = F' := IntermediateField.eq_of_le_of_finrank_eq hLF (by rw [ha, hd, mul_comm])
    exact absurd (this ▸ hM.symm ▸ hσ : σ ∈ Gal F') hσ'

lemma exists_reps (F : Fld) [FiniteDimensional ℚ F] (B : Finset ℕ) (hB : ∀ l ∈ B, 0 < l) (p : ℕ) :
    ∃ Z : Finset (Ideal Zb),
      (∀ P ∈ Z, P.IsMaximal ∧ (p : Zb) ∉ P ∧ ∃ l ∈ B, (l : Zb) ∈ P) ∧
      (∀ P ∈ Z, ∀ P' ∈ Z, LieOverSamePlace F P P' → P = P') ∧
      ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → (∃ l ∈ B, (l : Zb) ∈ P) → ∃ P₀ ∈ Z, LieOverSamePlace F P₀ P := by
  have : NumberField F := ⟨⟩
  let S : Set (Ideal Zb) := {P | P.IsMaximal ∧ (p : Zb) ∉ P ∧ ∃ l ∈ B, (l : Zb) ∈ P}
  let U : Set (Ideal (𝓞 F)) := (fun P : Ideal Zb => P.under (𝓞 F)) '' S
  have hU : U.Finite := by
    have hfin : ∀ l ∈ B, {Q : Ideal (𝓞 F) | (l : 𝓞 F) ∈ Q}.Finite := by
      intro l hl
      let J : Ideal (𝓞 F) := Ideal.span {(l : 𝓞 F)}
      have hJ : J ≠ ⊥ := by simpa [J] using (hB l hl).ne'
      have : Finite (𝓞 F ⧸ J) := Ideal.finiteQuotientOfFreeOfNeBot J hJ
      refine Set.Finite.of_finite_image (f := fun Q => Ideal.map (Ideal.Quotient.mk J) Q)
        (Set.toFinite _) ?_
      intro Q hQ Q' hQ' e
      have hle : ∀ R : Ideal (𝓞 F), (l : 𝓞 F) ∈ R →
          (R.map (Ideal.Quotient.mk J)).comap (Ideal.Quotient.mk J) = R := fun R hR => by
        rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
          Ideal.mk_ker, sup_eq_left, Ideal.span_singleton_le_iff_mem]
        exact hR
      rw [← hle Q hQ, ← hle Q' hQ']
      exact congrArg _ e
    refine (B.finite_toSet.biUnion hfin).subset ?_
    rintro Q ⟨P, ⟨-, -, l, hl, hlP⟩, rfl⟩
    refine Set.mem_biUnion hl ?_
    show (l : 𝓞 F) ∈ P.under (𝓞 F)
    simpa [Ideal.under] using hlP
  choose f hf using fun Q (h : Q ∈ hU.toFinset) => (hU.mem_toFinset.1 h : Q ∈ U)
  refine ⟨hU.toFinset.attach.image fun Q => f Q.1 Q.2, ?_, ?_, ?_⟩
  · intro P hP
    obtain ⟨Q, -, rfl⟩ := Finset.mem_image.1 hP
    exact (hf Q.1 Q.2).1
  · intro P hP P' hP' h
    obtain ⟨Q, -, rfl⟩ := Finset.mem_image.1 hP
    obtain ⟨Q', -, rfl⟩ := Finset.mem_image.1 hP'
    have : Q = Q' := Subtype.ext (((hf Q.1 Q.2).2.symm.trans h).trans (hf Q'.1 Q'.2).2)
    rw [this]
  · intro P h1 h2 h3
    have hQ : P.under (𝓞 F) ∈ hU.toFinset := hU.mem_toFinset.2 ⟨P, ⟨h1, h2, h3⟩, rfl⟩
    exact ⟨_, Finset.mem_image.2 ⟨⟨_, hQ⟩, Finset.mem_attach _ _, rfl⟩, (hf _ hQ).2⟩

end ArtinGaloisProofs.ImageUnderFieldExtension
