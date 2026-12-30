import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.TiltNorm
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.Polytope.UnitMoves
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ColumnSumUnitMoves
open PadicHodge ArtinAllFieldsProofs.PotentialDiagonalisability
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {n N : ℕ} {𝒦 E : PadicCoeffField p} [FiniteDimensional ℚ_[p] 𝒦] [FiniteDimensional ℚ_[p] E]

theorem dec (X : DistinguishedElementData 𝒦 E) (y : X.S) (hy : y ≠ 0) :
    ∃ k : ℕ, Associated y ((⟨X.u, X.uS⟩ : X.S) ^ k) := by
  have := X.isDiscreteValuationRing₈
  exact IsDiscreteValuationRing.associated_pow_irreducible hy X.unifS

theorem u_not_unit (X : DistinguishedElementData 𝒦 E) : ¬ IsUnit X.u := fun h => by
  have := (fl1.dvd _ 1).1 h.dvd
  have h1 := X.u1
  simp [nF] at this h1
  linarith

theorem red_assoc (X : DistinguishedElementData 𝒦 E) (y : X.S) (h : Associated (y : Fl p) X.u) :
    Associated y (⟨X.u, X.uS⟩ : X.S) := by
  have y0 : y ≠ 0 := fun e => X.u0 (by simpa [e] using h.symm)
  obtain ⟨k, hk⟩ := dec X y y0
  have h2 : Associated (X.u ^ k) (X.u ^ 1) := by
    have := hk.map X.S.subtype
    rw [pow_one]
    exact (this.symm.trans h : _)
  have k1 : k = 1 := le_antisymm ((pow_dvd_pow_iff X.u0 (u_not_unit X)).1 h2.dvd)
    ((pow_dvd_pow_iff X.u0 (u_not_unit X)).1 h2.symm.dvd)
  rw [k1, pow_one] at hk
  exact hk

theorem red_unit (X : DistinguishedElementData 𝒦 E) (y : X.S) (h : IsUnit (y : Fl p)) : IsUnit y := by
  obtain ⟨k, hk⟩ := dec X y (fun e => h.ne_zero (by simp [e]))
  have h2 := hk.map X.S.subtype
  have k0 : k = 0 := by
    by_contra c
    refine u_not_unit X (isUnit_of_dvd_unit (dvd_trans (dvd_pow_self X.u c) ?_) h)
    simpa using h2.symm.dvd
  rw [k0, pow_zero] at hk
  exact (associated_one_iff_isUnit.1 hk)

theorem act' (X : DistinguishedElementData 𝒦 E) (st : Fin N → SgK 𝒦 E × ℕ) :
    (X.sf n st).Act (⟨X.u, X.uS⟩ : X.S) fun ψ i => ψ = X.j (st i).1 := by
  refine ⟨fun e => X.u0 (congrArg Subtype.val e), fun h => u_not_unit X (h.map X.S.subtype),
    fun ψ i => ⟨fun e => red_assoc X _ ?_, fun e => red_unit X _ (X.inact _ _ e)⟩⟩
  subst e
  exact X.act _

theorem related_of_columnSum_steps (X : DistinguishedElementData 𝒦 E) (st : Fin N → SgK 𝒦 E × ℕ) (w w' : SpecialFibreComponents E → Fin N → Equiv.Perm (Fin n))
    (hf : ∀ ψ : SpecialFibreComponents E, frobeniusInvComponent ψ ≠ ψ)
    (hs : Relation.ReflTransGen
      (PhiModuleTheory.P.Step p frobeniusInvComponent (PhiModuleTheory.P.A1.cs (X.sf n st) (fun ψ i => ψ = X.j (st i).1) fun _ _ => 1))
      (PhiModuleTheory.P.A1.cs (X.sf n st) (fun ψ i => ψ = X.j (st i).1) w)
      (PhiModuleTheory.P.A1.cs (X.sf n st) (fun ψ i => ψ = X.j (st i).1) w')) :
    PadicHodge.TriangularMinors.DiagonalTypeRel (X.sf n st) w w' := by
  have := X.isDiscreteValuationRing₈
  have : Finite (X.sf n st).J := PadicHodge.O.J_fin
  refine PhiModuleTheory.P.A1.related_of_reflTransGen_step (X.sf n st) PhiModuleTheory.P.letters PhiModuleTheory.P.column_swap_via_frobenius (p := p) (act' X st)
    PhiModuleTheory.P.FrobeniusOnEmbeddings.prev_inj ?_ hf w w' hs
  exact Associated.of_eq (Subtype.ext rfl)

end ArtinAllFieldsProofs.ColumnSumUnitMoves
