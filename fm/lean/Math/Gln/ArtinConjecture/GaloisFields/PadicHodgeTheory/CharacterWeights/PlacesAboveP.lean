import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CharacterWeights.DualAndTensor

set_option autoImplicit false
open DworkFamily.St
open ArtinGalois.Fam
open ArtinGalois.Data (LieOverSamePlace Over IsAbelianProPQuotient₂)
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.CharacterHodgeTateWeights

theorem isRepL_of {p n : ℕ} [Fact p.Prime] {F : Fld} {P : Ideal Zb} {j : Qb →+* Ql p} {ρ : Rep p n}
    (fd : FiniteDimensional ℚ F) (h : Ind j P) (r : IsRep F ρ) : IsContinuousRepOnOpenSubgroup (localGaloisSubgroup j F P) (pullbackToLocalGalois j ρ) := by
  refine ⟨open_loc F h fd, fun a ha b hb => ?_, ?_⟩
  · change ρ (res j (a * b)) = ρ (res j a) * ρ (res j b)
    rw [map_mul]
    exact r.1 _ (mem_locR_iff.1 ha).2 _ (mem_locR_iff.1 hb).2
  · exact r.2.comp ((PadicHodge.trans p).inj j).2.1.continuousOn fun g hg => (mem_locR_iff.1 hg).2

theorem cc_sq {c : AbsGaloisRat} (h : RegularReciprocity.St.IsComplexConjugationElement c) : c * c = 1 := by
  obtain ⟨φ, hφ⟩ := h
  exact AlgEquiv.ext fun z => φ.injective (by rw [AlgEquiv.mul_apply, hφ, hφ, star_star]; rfl)

theorem cc_inv {c : AbsGaloisRat} (h : RegularReciprocity.St.IsComplexConjugationElement c) : c⁻¹ = c := (eq_inv_of_mul_eq_one_left (cc_sq h)).symm

theorem samePl_mono {k k' : Fld} (h : k ≤ k') {P P' : Ideal Zb} (e : LieOverSamePlace k' P P') : LieOverSamePlace k P P' := by
  unfold LieOverSamePlace at e ⊢
  ext x
  have hx : algebraMap (NumberField.RingOfIntegers k') Zb
      (NumberField.RingOfIntegers.mapRingHom (IntermediateField.inclusion h).toRingHom x)
      = algebraMap (NumberField.RingOfIntegers k) Zb x := Subtype.ext rfl
  rw [Ideal.under, Ideal.under, Ideal.mem_comap, Ideal.mem_comap, ← hx, ← Ideal.mem_comap, ← Ideal.mem_comap]
  exact SetLike.ext_iff.1 e _

theorem natCast_mem_under_ringOfIntegers_iff {A : Fld} {Q : Ideal Zb} {m : ℕ} :
    (m : NumberField.RingOfIntegers A) ∈ Q.under (NumberField.RingOfIntegers A) ↔ (m : Zb) ∈ Q := by
  rw [Ideal.under_def, Ideal.mem_comap, map_natCast]

section data
variable {B : Base} {D : Datum B} (A : F0 D)

theorem c0_not_trivial : ¬ FixesBaseFieldPointwise (B := B) A.c0 := fun ht => by
  obtain ⟨φ, hφ⟩ := A.hc0
  let ψ : B.E →+* ℂ := φ.comp (algebraMap B.E Qb)
  have hr : NumberField.ComplexEmbedding.IsReal ψ := by
    rw [NumberField.ComplexEmbedding.isReal_iff]
    refine RingHom.ext fun x => ?_
    rw [NumberField.ComplexEmbedding.conjugate_coe_eq]
    show star (φ (x : Qb)) = φ (x : Qb)
    rw [← hφ, ht _ x.2]
  exact (NumberField.InfinitePlace.isComplex_mk_iff.1
    (NumberField.IsTotallyComplex.isComplex (NumberField.InfinitePlace.mk ψ))) hr

theorem e_split {P : Ideal Zb} (hP : Over B.p P) :
    P.under (NumberField.RingOfIntegers B.E) ≠ (A.c0 • P).under (NumberField.RingOfIntegers B.E) := by
  intro heq
  have hp0 : B.p.Prime := Fact.out
  have : P.IsPrime := hP.1.isPrime
  have key : ∀ e : RamanujanSelberg.Pl B.E, (B.p : NumberField.RingOfIntegers B.E) ∈ e.asIdeal →
      e.asIdeal = P.under (NumberField.RingOfIntegers B.E) := fun e he => by
    obtain ⟨Q, hQ, hQe⟩ := ArtinGaloisProofs.LevelGaloisStability.exists_over e
    have : Q.IsPrime := hQ.isPrime
    have hQp : (B.p : Zb) ∈ Q := natCast_mem_under_ringOfIntegers_iff.1 (hQe ▸ he)
    have hbot : P.under (NumberField.RingOfIntegers (⊥ : Fld)) = Q.under (NumberField.RingOfIntegers (⊥ : Fld)) :=
      Ideal.ext fun a => by
        obtain ⟨m, rfl⟩ := AutomorphyLiftingStatement.bot_int a
        rw [AutomorphyLiftingStatement.under_bot hp0 hP.1 hP.2, AutomorphyLiftingStatement.under_bot hp0 hQ hQp]
    rcases ArtinGaloisProofs.LevelGaloisStability.two (B := B) (k := ⊥) (A := B.E) (fun g _ ht => ht) (AutomorphyLiftingStatement.Gal_bot A.c0) (c0_not_trivial A)
      P Q hbot with h | h
    · rw [← hQe, h]
    · rw [← hQe, h, ← heq]
  obtain ⟨v, v', hvv', hv, hv'⟩ := B.spl
  exact hvv' (IsDedekindDomain.HeightOneSpectrum.ext ((key v hv).trans (key v' hv').symm))

theorem coefficientField_le_placeField : B.E ≤ A.Gv := A.hE.trans A.hGv.1

theorem conj_small_not {P : Ideal Zb} (hP : Over B.p P) (h : LieOverSamePlace A.Gv P (A.c0 • A.Pv)) :
    ¬ LieOverSamePlace A.Gv (A.c0 • P) (A.c0 • A.Pv) := fun h' => by
  have a := samePl_mono (coefficientField_le_placeField A) h
  have b := samePl_mono (coefficientField_le_placeField A) h'
  unfold LieOverSamePlace at a b
  exact e_split A hP (a.trans b.symm)

theorem chosenPlace_over_p : Over B.p A.Pv := by
  refine ⟨A.hPv.1, ?_⟩
  have := D.hvv
  rw [← A.hPv.2] at this
  exact natCast_mem_under_ringOfIntegers_iff.1 this

theorem above_p_not_conj {σ : Qb →+* Ql B.p} {P : Ideal Zb} (hσ : Ind σ P)
    (hE : ∀ x ∈ B.E, σ x = B.jp x) : ¬ LieOverSamePlace A.Gv P (A.c0 • A.Pv) := fun h => by
  obtain ⟨P0, -, -, h0⟩ := (PadicHodge.trans B.p).ind B.jp
  have a : LieOverSamePlace B.E A.Pv P0 := A.vp A.Pv P0 A.hPv h0
  have b : LieOverSamePlace B.E P P0 := by
    unfold LieOverSamePlace
    ext x
    rw [Ideal.under_def, Ideal.under_def, Ideal.mem_comap, Ideal.mem_comap, hσ, h0]
    have hx : ((algebraMap (NumberField.RingOfIntegers B.E) Zb x : Zb) : Qb) ∈ B.E := by
      show ((x : B.E) : Qb) ∈ B.E
      exact (x : B.E).2
    rw [hE _ hx]
  have c := samePl_mono (coefficientField_le_placeField A) h
  unfold LieOverSamePlace at a b c
  exact e_split A (chosenPlace_over_p A) (a.trans (b.symm.trans c))

end data
end ArtinGaloisProofs.CharacterHodgeTateWeights
