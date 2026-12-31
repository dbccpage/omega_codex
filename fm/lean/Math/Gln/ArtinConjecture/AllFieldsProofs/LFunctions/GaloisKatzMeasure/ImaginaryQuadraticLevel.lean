import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.AdelicComparison
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzUniqueness.CriticalCharacter
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRelations.LevelAbove
import Gln.ArtinConjecture.AllFieldsProofs.ClassFieldTheory.AlgebraicHeckeCharacters.ComplexEmbeddings
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PlacesAboveP
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open NumberField IsDedekindDomain
open scoped Classical
namespace ArtinAllFieldsLemmas.FiniteOrderTwistDensity
open ArtinSoluble ArtinSoluble.Z ArtinAllFieldsProofs.Z.G

variable {p : ℕ} [Fact p.Prime]

theorem fieldE_fix (B : Base p) : (fieldE B).fixingSubgroup = B.E.toSubgroup :=
  InfiniteGalois.fixingSubgroup_fixedField
    (⟨B.E.toSubgroup, B.E.isClosed⟩ : ClosedSubgroup GQ)

theorem fieldE_quad (B : Base p) : Module.finrank ℚ (fieldE B) = 2 := by
  rw [IntermediateField.finrank_eq_fixingSubgroup_index Qb, fieldE_fix, B.index]

theorem fieldE_complex (B : Base p) [NumberField (fieldE B)] : IsTotallyComplex (fieldE B) := by
  refine ⟨fun v => ?_⟩
  rw [← InfinitePlace.not_isReal_iff_isComplex, InfinitePlace.isReal_iff]
  intro h
  obtain ⟨g, hg⟩ := ArtinAllFieldsProofs.Z.G.embSurj_holds (fieldE B) v.embedding
  have : (B.E.toSubgroup).Normal := Subgroup.normal_of_index_eq_two B.index
  have key : g⁻¹ * Qb.conj * g ∈ B.E.toSubgroup := by
    rw [← fieldE_fix, IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    have e : Qb.toC (Qb.conj (g x)) = Qb.toC (g x) := by
      rw [Qb.toComplex_conj]
      have := RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 h) ⟨x, hx⟩
      rw [← hg] at this
      exact this
    show g.symm (Qb.conj (g x)) = x
    rw [Qb.toC.injective e, AlgEquiv.symm_apply_apply]
  have := this.conj_mem _ key g
  apply B.imaginary
  have e : g * (g⁻¹ * Qb.conj * g) * g⁻¹ = Qb.conj := by group
  rwa [e] at this

theorem exists_mem_levelOf (B : Base p) {K : IntermediateField ℚ Qb} [NumberField K] {S : Set QPlace}
    (hS : B.IsModulus false K.fixingSubgroup S (B.P false)) (σ : K →+* ℂ) (w : ArtinAllFieldsProofs.Z.FinitePlaceType K)
    (hw : ArtinSoluble.Z.K.Induces B.ι σ w) : w ∈ levelOf K S := by
  obtain ⟨g, hg⟩ := ArtinAllFieldsProofs.Z.G.embSurj_holds K σ
  refine ⟨B.inducedPlace g, ?_, ?_⟩
  · have hm : ∀ Φ : Set GQ, g ∈ Φ → B.inducedPlace g ∈ placesOf B.ι Φ := fun Φ h =>
      (B.placesOf_eq Φ).ge ⟨g, h, rfl⟩
    by_cases hgE : g ∈ B.E
    · exact hS.sub (hm _ (show g ∈ B.type false from iff_of_true hgE rfl))
    · exact (hS.ConjugatePlaces_subset (hm _ (show g ∈ B.type (!false) from iff_of_false hgE (by decide)))).1
  · ext x
    rw [Ideal.under_def, Ideal.mem_comap, hw x, ← hg, B.ind_inducedPlace g]
    rw [← UniformSpace.Completion.norm_coe (B.emb g _)]
    show ‖(B.emb g ((algebraMap (𝓞 K) AlgebraicIntegers₃ x : AlgebraicIntegers₃) : Qb) : ℂ_[p])‖ < 1 ↔ _
    rw [B.coe_emb]
    rfl

theorem isLevel (B : Base p) [NumberField (fieldE B)] {K : IntermediateField ℚ Qb} [NumberField K]
    [Algebra (fieldE B) K] {S : Set QPlace} (hS : B.IsModulus false K.fixingSubgroup S (B.P false)) :
    ArtinAllFieldsProofs.Z.IsLevel B.ι (fieldE B) (embE B) K (levelOf K S) where
  finite := by
    refine Set.Finite.subset (hS.finS.finite.biUnion (t := fun q =>
      {w : ArtinAllFieldsProofs.Z.FinitePlaceType K | (q : 𝓞 K) ≠ 0 ∧ (q : 𝓞 K) ∈ w.asIdeal}) fun q _ => ?_) ?_
    · by_cases hq : (q : 𝓞 K) = 0
      · simp [hq]
      · refine (Ideal.finite_factors (I := Ideal.span {(q : 𝓞 K)}) (by simpa using hq)).subset ?_
        rintro w ⟨-, hw⟩
        exact (Ideal.dvd_span_singleton).2 hw
    · rintro w ⟨v, hv, hvw⟩
      refine Set.mem_iUnion₂.2 ⟨v.char, ⟨v, hv, rfl⟩, ?_, ?_⟩
      · exact Nat.cast_ne_zero.2 v.char_prime.ne_zero
      · rw [← hvw, Ideal.under_def, Ideal.mem_comap, map_natCast]
        exact v.char_mem
  P_sub := fun w ⟨σ, _, hw⟩ => exists_mem_levelOf B hS σ w hw
  ConjugatePlaces_subset := fun w ⟨σ, _, hw⟩ => exists_mem_levelOf B hS σ w hw

theorem exists_lam_crit (B : Base p) [NumberField (fieldE B)] {K : IntermediateField ℚ Qb} [NumberField K]
    [Algebra (fieldE B) K] {S : Set QPlace} (hS : B.IsModulus false K.fixingSubgroup S (B.P false)) :
    ∃ lam : ArtinAllFieldsProofs.Z.Gal K (levelOf K S) →* ℂ_[p]ˣ, ArtinAllFieldsProofs.Z.Cont lam ∧
      ∀ ε : ArtinAllFieldsProofs.Z.Gal K (levelOf K S) →* ℂ_[p]ˣ, ArtinAllFieldsProofs.Z.Cont ε → (∃ n : ℕ, 0 < n ∧ ∀ g, ε g ^ n = 1) →
        ∃ k, ArtinAllFieldsProofs.Z.IsCrit B.ι (fieldE B) (embE B) (lam * ε) k := by
  obtain ⟨lam, hc, hl⟩ := ArtinAllFieldsLemmas.KatzCriticalCharacter.exists_lam B.ι (embE B) (fieldE_quad B) (fieldE_complex B)
    (isLevel B hS)
  refine ⟨lam, hc, fun ε hε ⟨n, hn, hp⟩ => ⟨ArtinAllFieldsProofs.Z.U.k12 (fieldE B) (embE B) K, ?_, fun σ => ?_⟩⟩
  · obtain ⟨N, -, hN⟩ := ArtinAllFieldsLemmas.KatzCriticalCharacter.exists_near (p := p) 0
      (Filter.inter_mem (ArtinAllFieldsLemmas.KatzCriticalCharacter.ker_nhds ε hε hn hp)
        (ArtinAllFieldsLemmas.KatzCriticalCharacter.allUnits_open.mem_nhds (one_mem _)))
    refine ⟨N, fun y hy => ?_⟩
    obtain ⟨e1, e2⟩ := hN y hy
    rw [MonoidHom.mul_apply, e1, mul_one]
    exact hl y e2
  · constructor
    · intro h; rw [ArtinAllFieldsProofs.Z.U.k12, if_pos h]; norm_num
    · intro h; rw [ArtinAllFieldsProofs.Z.U.k12, if_neg h]; norm_num

end ArtinAllFieldsLemmas.FiniteOrderTwistDensity
