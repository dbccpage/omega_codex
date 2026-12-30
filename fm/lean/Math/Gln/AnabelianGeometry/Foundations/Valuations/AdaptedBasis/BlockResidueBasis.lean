import Gln.AnabelianGeometry.Foundations.Valuations.AdaptedBasis.BlockCount

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

section
variable {F L : Type} [Field F] [Field L] [Algebra F L] {A : ValuationSubring F} {t : F}
  {S : Finset (ValuationSubring L)} {hS : ∀ O', O' ∈ S ↔ O'.comap (algebraMap F L) = A}
  {e : ValuationSubring L → ℕ}
  (hfd : ∀ O' (h : O' ∈ S), letI := (residueFieldMapOver₂ A O' ((hS O').1 h)).toAlgebra
    FiniteDimensional (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField O'))

theorem block_residues_form_basis {pi : ValuationSubring L → L} {z : TvI A S hS e → L}
    (H : IsAdaptedValuationFamily A t S e pi indexValuationRing indexLevel z (indexResidueLift hfd))
    {κ : Type} [Fintype κ] (eqv : TvI A S hS e ≃ κ) (i : κ)
    (hO : tvO S e (indexBlockNumber (eqv.symm i)) ∈ S) :
    letI := (residueFieldMapOver₂ A _ ((hS _).1 hO)).toAlgebra
    ∃ β : Module.Basis {j // indexBlockNumber (eqv.symm j) = indexBlockNumber (eqv.symm i)} (IsLocalRing.ResidueField A)
        (IsLocalRing.ResidueField (tvO S e (indexBlockNumber (eqv.symm i)))),
      ∀ j, β j = residueOrZero₂ (tvO S e (indexBlockNumber (eqv.symm i))) (indexResidueLift hfd (eqv.symm j)) := by
  set B := tvO S e (indexBlockNumber (eqv.symm i)) with hBdef
  have hBA := (hS B).1 hO
  letI := (residueFieldMapOver₂ A B hBA).toAlgebra
  have hxB : indexValuationRing (eqv.symm i) = B := (tvO_indexBlockNumber _).symm
  set x := eqv.symm i with hx
  let v : {j // indexBlockNumber (eqv.symm j) = indexBlockNumber x} → IsLocalRing.ResidueField B :=
    fun j => residueOrZero₂ B (indexResidueLift hfd (eqv.symm j))
  have hmemF : ∀ j : {j // indexBlockNumber (eqv.symm j) = indexBlockNumber x},
      eqv.symm j.1 ∈ Finset.univ.filter (fun k : TvI A S hS e => indexValuationRing k = B ∧ indexLevel k = indexLevel x) := by
    intro j
    obtain ⟨h1, h2⟩ := indexBlockNumber_eq.mp j.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.trans hxB, h2⟩
  let ψ : {j // indexBlockNumber (eqv.symm j) = indexBlockNumber x} →
      (Finset.univ.filter (fun k : TvI A S hS e => indexValuationRing k = B ∧ indexLevel k = indexLevel x)) :=
    fun j => ⟨eqv.symm j.1, hmemF j⟩
  have hψ : Function.Injective ψ := by
    intro j j' h
    apply Subtype.ext
    exact eqv.symm.injective (congrArg Subtype.val h)
  have hli : LinearIndependent (IsLocalRing.ResidueField A) v :=
    (H.2.2.2.2.2.2.2.2 B hBA (indexLevel x)).comp ψ hψ
  have hsp : ⊤ ≤ Submodule.span (IsLocalRing.ResidueField A) (Set.range v) := by
    have hβ := (residueBasisAbove A S hS hfd B hO).span_eq
    rw [← hβ]
    apply Submodule.span_mono
    rintro _ ⟨l, rfl⟩
    have hk : nthValuationRingAbove S x.1.1 = B := hxB
    have hl : l.1 < residueDegreeAbove A S hS (nthValuationRingAbove S x.1.1) := by rw [hk]; exact l.2
    have hlF : l.1 < S.sup (residueDegreeAbove A S hS) + 1 :=
      Nat.lt_succ_of_le ((Nat.le_of_lt l.2).trans (Finset.le_sup (f := residueDegreeAbove A S hS) hO))
    let x' : TvI A S hS e := ⟨(x.1.1, x.1.2.1, ⟨l.1, hlF⟩), x.2.1, hl⟩
    have hbl : indexBlockNumber (eqv.symm (eqv x')) = indexBlockNumber x := by
      rw [Equiv.symm_apply_apply]; rfl
    refine ⟨⟨eqv x', hbl⟩, ?_⟩
    show residueOrZero₂ B (indexResidueLift hfd (eqv.symm (eqv x'))) = _
    rw [Equiv.symm_apply_apply]
    show residueOrZero₂ B (residueBasisLift A S hS hfd (nthValuationRingAbove S x.1.1) l.1) = _
    rw [hk]
    exact residue_residueBasisLift_eq A S hS hfd B hO l.1 l.2
  exact ⟨Module.Basis.mk hli hsp, fun j => Module.Basis.mk_apply hli hsp j⟩

end
