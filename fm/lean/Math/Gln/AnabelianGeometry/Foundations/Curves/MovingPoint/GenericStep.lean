import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FibreDifference.DivisiblePicard
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoint.Main
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.AvoidingFiniteSetsStatement
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.PointwiseAndGeneric
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Statement
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.PlaceBelow
import Gln.AnabelianGeometry.Foundations.Curves.MovingPoint.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoint.PointwiseToGeneric

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B MvPolynomial

theorem sa_vSplGenT_holds : MovingPointGenericAvoiding := by
  intro k F _ _ _ p l n hs y₀ N m W₁ ph hP
  obtain ⟨hac, -, hchar, hp, -, hF, -⟩ := hs
  obtain ⟨hW, hli, hL, hpt⟩ := hP
  classical
  haveI := hac
  obtain ⟨-, hunif, hdivF, -, hinf, -, -⟩ := PadicSections.V.CBaseT_base k F hF
  have : Nonempty (HPlace k F) := by haveI := hinf; infer_instance
  obtain ⟨t, ht⟩ := hunif (Classical.arbitrary _)
  have hd : PadicSections.O.dd (k := k) t ≠ 0 := dd_ne_of_isUnif hF ht
  obtain ⟨J, hJ⟩ := exists_hasseDerivative_jets (k := k) (F := F) p hac hchar hp hF t hd n
  have hNU := PadicSections.V.finite_not_isUnif_sub_const PadicSections.V.CBaseT_base hF hd
  obtain ⟨S, hS⟩ := hF.1
  let gs : Finset F := S ∪ {t} ∪ Finset.univ.image ph ∪
    Finset.univ.image (fun ir : Fin n × Fin m => J ir.1 (ph ir.2))
  let T₀ : Finset (HPlace k F) := hNU.toFinset ∪ W₁.support ∪ {y₀}
  obtain ⟨q, b, PrescribedPlaces, hT, hgs, hregb, hpole, hsep⟩ := exists_generators_separating_places hF gs T₀
  have hreg : ∀ Q : HPlace k F, Q ∉ PrescribedPlaces → ∀ a ∈ GeneratedSubalgebra k b, a ∈ Q.1 := fun Q hQ =>
    mem_place_of_mem_adjoin Q _ (by rintro _ ⟨s, rfl⟩; exact hregb Q hQ s)
  have : IsFractionRing (GeneratedSubalgebra k b) F :=
    isFractionRing_adjoin_of_adjoin_eq_top (Set.range b) (S : Set F) hS (fun x hx => hgs x (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx))))
  have htA : t ∈ GeneratedSubalgebra k b := hgs t (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self t))))
  have htnc : t ∉ Set.range (algebraMap k F) := by
    rintro ⟨c, rfl⟩
    exact hd ((KaehlerDifferential.D k F).map_algebraMap c)
  have hnc : ∃ a ∈ GeneratedSubalgebra k b, a ∉ Set.range (algebraMap k F) := ⟨t, htA, htnc⟩
  have hq := nonempty_index_of_nonconstant_mem b htA htnc
  have hunifP : ∀ Q : HPlace k F, Q ∉ PrescribedPlaces → ∃ c : k, IsUnif Q (t - algebraMap k F c) := by
    intro Q hQ
    by_contra h
    exact hQ (hT (Finset.mem_union_left _ (Finset.mem_union_left _ (hNU.mem_toFinset.2 h))))
  let phA : Fin m → GeneratedSubalgebra k b := fun r => ⟨ph r, hgs _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem ph (Finset.mem_univ r))))⟩
  let jp : Fin n → Fin m → GeneratedSubalgebra k b := fun i r =>
    ⟨J i (ph r), hgs _ (by simp only [gs, Finset.mem_union, Finset.mem_image]; exact Or.inr ⟨(i, r), Finset.mem_univ _, rfl⟩)⟩
  have hG₀ : ∀ Q : HPlace k F, Q ∉ PrescribedPlaces →
      (((n : ℤ) • W₁ + Finsupp.single y₀ 1 : HDiv k F)) Q = 0 := by
    intro Q hQ
    have h1 : Q ∉ W₁.support := fun h => hQ (hT (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
    have h2 : Q ≠ y₀ := fun h => hQ (hT (Finset.mem_union_right _ (Finset.mem_singleton.2 h)))
    rw [Finsupp.notMem_support_iff] at h1
    simp [h1, Finsupp.single_apply, Ne.symm h2]
  haveI := hq
  obtain ⟨S', hS'⟩ := hpt PrescribedPlaces
  let Wb : Finset (HPlace k F) := PrescribedPlaces ∪ S'
  let Good := ↥((Wb : Set (HPlace k F))ᶜ)
  have hGoodInf : Infinite Good := ((Wb.finite_toSet).infinite_compl).to_subtype
  have hwP : ∀ w : Good, w.1 ∉ PrescribedPlaces := fun w h =>
    w.2 (Finset.mem_coe.2 (Finset.mem_union_left _ h))
  have hsol : ∀ w : Good, ∃ (Z : Fin N → HPlace k F) (a : Fin m → k), (∀ j, Z j ∉ PrescribedPlaces) ∧
      (∀ j, Z j ≠ w.1) ∧ (∀ i j, i ≠ j → Z i ≠ Z j) ∧
      IsDivOf k F (∑ r, a r • ph r) ((n : ℤ) • ∑ j, Finsupp.single (Z j) (1 : ℤ) +
        Finsupp.single w.1 1 - (n : ℤ) • W₁ - Finsupp.single y₀ 1) :=
    fun w => hS' w.1 (fun h => w.2 (Finset.mem_coe.2 (Finset.mem_union_right _ h)))
  choose Zc ac hZP hZw hZZ hdv using hsol
  have hr0 : ∀ w : Good, ∃ r, ac w r ≠ 0 := by
    intro w
    by_contra h
    push Not at h
    have e : (∑ r, ac w r • ph r) = 0 := by simp [h]
    have := hdv w
    rw [e] at this
    exact not_isDivOf_zero hunif w.1 this
  choose r0c hr0c using hr0
  have hσw : ∀ (w : Good) (j : Fin N), ∃ s, ValueAtPlace₂ hF (Zc w j) (b s) ≠ ValueAtPlace₂ hF w.1 (b s) :=
    fun w j => hsep _ _ (hZP w j) (hwP w) (hZw w j)
  choose σwc hσwc using hσw
  have hσp : ∀ (w : Good) (i j : Fin N), ∃ s,
      i < j → ValueAtPlace₂ hF (Zc w i) (b s) ≠ ValueAtPlace₂ hF (Zc w j) (b s) := by
    intro w i j
    by_cases hij : i < j
    · obtain ⟨s, hs⟩ := hsep _ _ (hZP w i) (hZP w j) (hZZ w i j (ne_of_lt hij))
      exact ⟨s, fun _ => hs⟩
    · exact ⟨Classical.arbitrary _, fun h => absurd h hij⟩
  choose σpc hσpc using hσp
  let κ : Good → Fin m × (Fin N → Fin q) × (Fin N → Fin N → Fin q) :=
    fun w => (r0c w, σwc w, σpc w)
  obtain ⟨⟨r0, σw, σp⟩, exists_place_above₆⟩ := Finite.exists_infinite_fiber κ
  have hnz : ∀ s : GeneratedSubalgebra k b, s ≠ 0 → algebraMap (GeneratedSubalgebra k b) (JetRelationRing k b phA jp r0 σw σp) s ≠ 0 := by
    intro s hs0
    have hs0' : (s : F) ≠ 0 := fun h => hs0 (Subtype.ext h)
    have hZs : {Q : HPlace k F | Q.1.valuation (s : F) ≠ 1}.Finite :=
      PadicSections.V.finite_places_valuation_ne_one hunif hdivF hs0'
    have hB : {w : Good | w.1 ∈ {Q : HPlace k F | Q.1.valuation (s : F) ≠ 1}}.Finite :=
      hZs.preimage Subtype.val_injective.injOn
    have hfib' : (κ ⁻¹' {(r0, σw, σp)}).Infinite := Set.infinite_coe_iff.1 exists_place_above₆
    obtain ⟨w, hwf, hwB⟩ := (hfib'.diff hB).nonempty
    simp only [Set.mem_preimage, Set.mem_singleton_iff, κ, Prod.mk.injEq] at hwf
    obtain ⟨e1, e2, e3⟩ := hwf
    have hv1 : w.1.1.valuation (s : F) = 1 := by
      by_contra h; exact hwB h
    obtain ⟨χ, hχ⟩ := exists_point_of_solution_at_place hF b PrescribedPlaces hreg t hunifP J hJ phA jp (fun i r => rfl) _ hG₀
      w.1 (hwP w) (Zc w) (hZP w) (hZw w) (hZZ w) (ac w) (by rw [← sub_sub]; exact hdv w)
      r0 (by rw [← e1]; exact hr0c w) σw σp (by rw [← e2]; exact hσwc w)
      (by rw [← e3]; exact hσpc w)
    intro h0
    have h1 := hχ s
    rw [h0, map_zero] at h1
    have hsp := valueAtPlace₂_spec hF w.1 (hreg _ (hwP w) s s.2)
    rw [← h1, map_zero, sub_zero] at hsp
    exact absurd hv1 (ne_of_lt hsp)
  obtain ⟨K₁, _, _, hfd, G, hGc⟩ :=
    exists_finite_extension_ringHom_over_fractionField (A := GeneratedSubalgebra k b) (R := JetRelationRing k b phA jp r0 σw σp) (K := F) hnz
  letI : Algebra k K₁ := ((algebraMap F K₁).comp (algebraMap k F)).toAlgebra
  haveI : IsScalarTower k F K₁ := IsScalarTower.of_algebraMap_eq (fun c => rfl)
  have hK : IsFunField k K₁ := isFunField_of_finiteDimensional₅ hF
  have hG : ∀ a : GeneratedSubalgebra k b, G (algebraMap (GeneratedSubalgebra k b) _ a) = IsScalarTower.toAlgHom k F K₁ a :=
    fun a => hGc a
  choose zz Qf hQf using fun j : Fin N => valueAtPlace_below_copy hF hK hnc (CopyAlgHom G _ hG j)
  obtain ⟨-, hunifK, hdivK, -, -, -, -⟩ := PadicSections.V.CBaseT_base k K₁ hK
  have hbad : ((⋃ v, {P : HPlace k K₁ |
      G (Ideal.Quotient.mk (Ideal.span (JetRelationSet k b phA jp r0 σw σp)) (X v)) ∉ P.1}) ∪
      ⋃ s, {P : HPlace k K₁ | IsScalarTower.toAlgHom k F K₁ (b s) ∉ P.1}).Finite :=
    (Set.finite_iUnion fun v => PadicSections.V.finite_places_not_regular hunifK hdivK _).union
      (Set.finite_iUnion fun s => PadicSections.V.finite_places_not_regular hunifK hdivK _)
  refine ⟨K₁, inferInstance, inferInstance, hK, IsScalarTower.toAlgHom k F K₁, zz,
    fun r => G (Ideal.Quotient.mk _ (CoefficientVariable k b r)), hbad.toFinset, hW, hli, hL, fun P hPb => ?_⟩
  have hX : ∀ v, G (Ideal.Quotient.mk _ (X v)) ∈ P.1 := fun v => by
    by_contra h; exact hPb (hbad.mem_toFinset.2 (Or.inl (Set.mem_iUnion.2 ⟨v, h⟩)))
  have hyb : ∀ s, IsScalarTower.toAlgHom k F K₁ (b s) ∈ P.1 := fun s => by
    by_contra h; exact hPb (hbad.mem_toFinset.2 (Or.inr (Set.mem_iUnion.2 ⟨s, h⟩)))
  exact generic_specialization_at_place hF hK PrescribedPlaces hpole t hunifP J hJ phA jp (fun i r => rfl) y₀ W₁ hW hli hL hG₀
    r0 σw σp G hG zz Qf hQf P hX hyb

end G
end PadicSections

end
