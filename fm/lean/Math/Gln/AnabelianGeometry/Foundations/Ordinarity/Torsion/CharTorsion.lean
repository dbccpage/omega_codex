import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.OrdinaryCover.Statements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.ClassicalTheorems
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.BasicProperties
import Gln.AnabelianGeometry.Foundations.Ordinarity.Existence.CommutingFrobeniusPower
import Gln.AnabelianGeometry.Foundations.Ordinarity.Torsion.TorsionPlacesFinite
import Gln.AnabelianGeometry.Foundations.Ordinarity.Torsion.EquivalentHypotheses
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.ReductionToHypotheses

namespace PadicSections
namespace O

def QTorsionAddSubgroup (A : Type*) [AddCommGroup A] (q : ℕ) : AddSubgroup A where
  carrier := {x | q • x = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq] at *
    rw [smul_add, hx, hy, add_zero]
  neg_mem' := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at *
    rw [smul_neg, hx, neg_zero]

theorem finite_torsion_of_independent_card_le {A : Type*} [AddCommGroup A] (q d : ℕ) (hq : q.Prime)
    (h : ∀ (s : ℕ) (x : Fin s → A), (∀ i, q • x i = 0) →
      (∀ n : Fin s → ℤ, ∑ i, n i • x i = 0 → ∀ i, (q : ℤ) ∣ n i) → s ≤ d) :
    {x : A | q • x = 0}.Finite := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by have := hq.pos; omega⟩
  haveI : Fact (m + 1).Prime := ⟨hq⟩
  let T := QTorsionAddSubgroup A (m + 1)
  letI : Module (ZMod (m + 1)) T := AddCommGroup.zmodModule (n := m + 1) fun x =>
    Subtype.ext (by rw [AddSubgroup.coe_nsmul]; exact x.2)
  have hr : Module.rank (ZMod (m + 1)) T ≤ d := by
    apply rank_le
    intro s hs
    let e := s.equivFin
    refine h s.card (fun i => ((e.symm i : T) : A)) (fun i => (e.symm i : T).2) ?_
    intro n hn i
    have hl2 := hs.comp _ e.symm.injective
    rw [Fintype.linearIndependent_iff] at hl2
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (hl2 (fun i => (n i : ZMod (m + 1))) ?_ i)
    apply Subtype.ext
    simpa [Int.cast_smul_eq_zsmul] using hn
  have hfree : Module.Free (ZMod (m + 1)) T := Module.Free.of_divisionRing (ZMod (m + 1)) T
  have hlt : Module.rank (ZMod (m + 1)) T < Cardinal.aleph0 := lt_of_le_of_lt hr (Cardinal.natCast_lt_aleph0)
  have hMF : Module.Finite (ZMod (m + 1)) T := by
    let b := Module.Basis.ofVectorSpace (ZMod (m + 1)) T
    obtain ⟨fi⟩ := b.nonempty_fintype_index_of_rank_lt_aleph0 hlt
    have hfi : Finite (Module.Basis.ofVectorSpaceIndex (ZMod (m + 1)) T) := @Finite.of_fintype _ fi
    exact Module.Finite.of_basis (ι := Module.Basis.ofVectorSpaceIndex (ZMod (m + 1)) T) b
  have hfin : Finite T := by
    haveI := hMF
    exact Module.finite_of_finite (ZMod (m + 1)) (M := T)
  exact Set.finite_coe_iff.1 hfin

universe u

open PadicSections.B

theorem pic0_char_torsion_finite_of_dlog (hB : PadicSections.V.CurveBasicProperties.{u}) (hH0 : PadicSections.V.HolomorphicFormsDimEqGenus.{u})
    (hDH : ∀ q, DlogHolomorphic.{u} q) (hDI : ∀ q, DlogIndependent.{u} q) : PicZeroCharQTorsionFinite.{u} := by
  intro q k F _ _ _ _ _ hq hF
  obtain ⟨⟨g, hg⟩, -⟩ := hB k F hF
  obtain ⟨hfd, -⟩ := hH0 k F hF g hg
  apply finite_torsion_of_independent_card_le q (Module.finrank k (BoundedPoleForms k F 0)) hq
  intro s x hx hind
  choose D hD using fun i => QuotientAddGroup.mk_surjective (x i)
  have hqD : ∀ i, ∃ f : F, f ≠ 0 ∧ IsDivOf k F f (q • ((D i : DegreeZeroDivisors k F) : HDiv k F)) := by
    intro i
    have h0 := hx i
    rw [← hD i, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_nsmul] at h0
    exact h0
  choose f hf0 hfD using hqD
  have hli := hDI q k F hq hF s f (fun i => (D i : HDiv k F)) (fun i => ⟨hf0 i, hfD i⟩) ?_
  · have hmem : ∀ i, dlog (k := k) (f i) ∈ BoundedPoleForms k F 0 := fun i =>
      hDH q k F hq hF (f i) (D i) (hf0 i) (hfD i)
    let v : Fin s → BoundedPoleForms k F 0 := fun i => ⟨dlog (k := k) (f i), hmem i⟩
    have hv : LinearIndependent k v := LinearIndependent.of_comp (BoundedPoleForms k F 0).subtype hli
    simpa using hv.fintype_card_le_finrank
  · intro n hn
    apply hind n
    have h1 : (∑ i, n i • D i : DegreeZeroDivisors k F) ∈ (Prin k F).addSubgroupOf (DegreeZeroDivisors k F) := by
      rw [AddSubgroup.mem_addSubgroupOf]
      simpa using hn
    rw [← QuotientAddGroup.eq_zero_iff] at h1
    simpa [hD] using h1

theorem finite_pic0Tors_char (hB : PadicSections.V.CurveBasicProperties.{u}) (hH0 : PadicSections.V.HolomorphicFormsDimEqGenus.{u})
    (hDH : ∀ q, DlogHolomorphic.{u} q) (hDI : ∀ q, DlogIndependent.{u} q) : PicZeroCharTorsionFinite.{u} := by
  intro k F _ _ _ _ hF p hp hc
  exact Set.finite_coe_iff.mpr (pic0_char_torsion_finite_of_dlog hB hH0 hDH hDI p k F hp hF)

theorem pic0_char_torsion_finite_of_cartier (hB : PadicSections.V.CurveBasicProperties.{u}) (hH0 : PadicSections.V.HolomorphicFormsDimEqGenus.{u})
    (hP : ∀ q, PadicSections.Z.OCaInPlace.{u} q) (hD : ∀ q, PadicSections.Z.ValueZPowUniformizer.{u} q)
    (hF : ∀ q, PadicSections.Z.FrobeniusUniformizerPowersSpan.{u} q) (hS : ∀ q, PadicSections.Z.FormPullbackInjCoprimeDeg.{u} q) :
    PicZeroCharQTorsionFinite.{u} ∧ PicZeroCharTorsionFinite.{u} := by
  have hDH : ∀ q, DlogHolomorphic.{u} q := fun q =>
    (PadicSections.Z.cartier_properties_of_hypotheses q (hP q) (hD q) (hF q) (hS q) (existsPrincipalDivisor_of_base q hB)).2.2.2.1
  have hDI : ∀ q, DlogIndependent.{u} q := fun q =>
    (PadicSections.Z.cartier_properties_of_hypotheses q (hP q) (hD q) (hF q) (hS q) (existsPrincipalDivisor_of_base q hB)).2.2.2.2.1
  exact ⟨pic0_char_torsion_finite_of_dlog hB hH0 hDH hDI, finite_pic0Tors_char hB hH0 hDH hDI⟩

theorem pic0_char_torsion_finite_of_riemannRoch (hB : PadicSections.V.CurveBasicProperties.{u}) (hRRK : PadicSections.V.RiemannRochCanonical₂.{u})
    (hBH : PadicSections.V.HolomorphicFormsDimOfBasic.{u}) (hDH : ∀ q, DlogHolomorphic.{u} q) (hDI : ∀ q, DlogIndependent.{u} q) :
    PicZeroCharQTorsionFinite.{u} :=
  pic0_char_torsion_finite_of_dlog hB (hBH hB hRRK) hDH hDI

end O
end PadicSections
