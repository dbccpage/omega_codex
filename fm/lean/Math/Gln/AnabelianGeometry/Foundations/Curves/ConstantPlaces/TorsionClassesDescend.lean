import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Curves.ConstantPlaces.DivisorsAndValues
import Gln.AnabelianGeometry.Foundations.Valuations.TowerPlaces.ValuationExtension
import Gln.AnabelianGeometry.Foundations.Valuations.RingOverPlace.Main
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.Main
import Gln.AnabelianGeometry.Foundations.Curves.GenusConstantExtension.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.BaseDatumFunctionField
import Gln.AnabelianGeometry.Foundations.Curves.ConstantPoints.GenericPlaceUnique
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.ClosedRankOne
import Gln.AnabelianGeometry.Foundations.Curves.GoodReduction.EqualCharacteristic

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V PadicSections.G.UnramifiedGaloisCover PadicSections.G.FrobeniusTraceConstantExtension

theorem mem_div0_iff_sum_eq_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    (hdeg : ∀ V : HPlace K F, V.deg = 1) (D : HDiv K F) :
    D ∈ DegreeZeroDivisors K F ↔ (D.sum fun _ n => n) = 0 := by
  change HDiv.deg D = 0 ↔ _
  unfold HDiv.deg
  simp only [hdeg, Nat.cast_one, mul_one]

theorem sum_mapDomain_int_coeff {α β : Type} (f : α → β) (D : α →₀ ℤ) :
    ((Finsupp.mapDomain f D).sum fun _ n => n) = D.sum fun _ n => n :=
  Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)

section
variable {k K Om F : Type} [Field k] [Field K] [Algebra k K] [Field Om] [Algebra K Om]
  [Algebra k Om] [IsScalarTower k K Om] [Field F] [Algebra Om F] [Algebra K F]

theorem mem_principal_of_conDiv_mem_principal (hB : IsBaseChangeFunctionField k K Om F) (cP : HPlace k K → HPlace Om F)
    (hcP : ∀ P, (cP P).1.comap (algebraMap K F) = P.1) (D : HDiv k K)
    (hD : conDiv cP D ∈ Prin Om F) : D ∈ Prin k K := by
  classical
  have hk : IsAlgClosed k := hB.1
  have hL := hB.2.1
  have hA : IsAlgClosed Om := hB.2.2.1
  have hAlg := hB.2.2.2.1
  obtain ⟨-, -, -, -, hInf, -, -⟩ := CBaseT_base k K hL
  obtain ⟨-, -, -, -, -, hdegF, -⟩ := CBaseT_base Om F (isFunField_of_isBaseChangeFunctionField hB)
  have P1 : HPlace k K := (Infinite.nonempty (HPlace k K)).some
  obtain ⟨O, hO⟩ := exists_valuationSubring_comap_eq₆ (algebraMap K Om) P1.1
  obtain ⟨hS, hkO, hsurj⟩ := rank_one_over_place k K Om hk hL hA hAlg O P1 hO
  let e : k →+* IsLocalRing.ResidueField O :=
    { toFun := fun c => IsLocalRing.residue O ⟨algebraMap k Om c, hkO c⟩
      map_one' := by rw [← map_one (IsLocalRing.residue O)]; congr 1; ext; simp
      map_mul' := fun a b => by rw [← map_mul]; congr 1; ext; simp
      map_zero' := by rw [← map_zero (IsLocalRing.residue O)]; congr 1; ext; simp
      map_add' := fun a b => by rw [← map_add]; congr 1; ext; simp }
  have he : Function.Surjective e := fun b => by
    obtain ⟨c, h, hc⟩ := hsurj b; exact ⟨c, hc⟩
  let eq := RingEquiv.ofBijective e ⟨e.injective, he⟩
  letI : Algebra (IsLocalRing.ResidueField O) K := ((algebraMap k K).comp eq.symm.toRingHom).toAlgebra
  have hcompat : ∀ (c : k) (h : algebraMap k Om c ∈ O),
      algebraMap (IsLocalRing.ResidueField O) K (IsLocalRing.residue O ⟨_, h⟩) =
        algebraMap k K c := by
    intro c h
    show algebraMap k K (eq.symm (IsLocalRing.residue O ⟨_, h⟩)) = _
    have h1 : IsLocalRing.residue O ⟨_, h⟩ = eq c := rfl
    rw [h1, RingEquiv.symm_apply_apply]
  have hC3 : ConstantReductionRankOne := constantCurve_goodReduction_of_genus_invariant genusInvariantUnderConstantExtension_main F0_holds.1 F0_holds.2.1
  obtain ⟨G, hGL, -, -, -, hRed⟩ := hC3 k Om O hS hkO hsurj K hcompat hL F hB.2.2.2.2.1
    hB.2.2.2.2.2.1 hB.2.2.2.2.2.2
  have hBase : BaseReductionDatum :=
    base_reduction_datum_of_funField hC3 F0_holds.1 F0_holds.2.2.1 (funFieldPlacesUnique_of_genericPlaceUnique generic_place_unique)
  obtain ⟨R, hRG⟩ := hBase k K Om F hB ∅ P1 Set.finite_empty (Set.notMem_empty P1) O hO
    hcompat G hGL
  subst hRG
  let τ : HPlace k K → HPlace (IsLocalRing.ResidueField O) K := fun V =>
    ⟨V.1, fun b => by show algebraMap k K (eq.symm b) ∈ V.1; exact V.2.1 _, V.2.2⟩
  have hτinj : Function.Injective τ := fun V V' h =>
    Subtype.ext (congrArg (fun W : HPlace (IsLocalRing.ResidueField O) K => W.1) h)
  have hredPt : ∀ P (hP : (cP P).deg = 1), R.Gr.redPt2 R.h (cP P) hP = τ P := fun P hP =>
    (R.h (cP P) hP).2 _ _ (R.h (cP P) hP).1.choose_spec.1 (hRed (cP P) (τ P) (hcP P))
  have hredDiv : R.Gr.redDiv2 R.h (conDiv cP D) = Finsupp.mapDomain τ D := by
    have key : ∀ P, (if hV : (cP P).deg = 1 then
        Finsupp.singleAddHom (R.Gr.redPt2 R.h (cP P) hV) else
        (0 : ℤ →+ HDiv (IsLocalRing.ResidueField O) K)) = Finsupp.singleAddHom (τ P) := by
      intro P; rw [dif_pos (hdegF (cP P)), hredPt]
    simp only [GoodRed.redDiv2, conDiv, Finsupp.mapDomain.addMonoidHom_apply,
      Finsupp.liftAddHom_apply]
    rw [Finsupp.sum_mapDomain_index (fun _ => map_zero _) (fun _ _ _ => map_add _ _ _)]
    simp only [key]
    rfl
  have h1 := R.hp _ hD
  rw [hredDiv] at h1
  obtain ⟨f, hf0, hf⟩ := h1
  refine ⟨f, hf0, fun V t ht => ?_⟩
  have h2 := hf (τ V) t ht
  rwa [Finsupp.mapDomain_apply_of_injective hτinj] at h2

theorem exists_conDiv_mk_eq_of_torsion (hB : IsBaseChangeFunctionField k K Om F) (cP : HPlace k K → HPlace Om F)
    (hcP : ∀ P, (cP P).1.comap (algebraMap K F) = P.1) (n : ℕ) (hn0 : (n : k) ≠ 0)
    (y : PicardZero Om F) (hy : n • y = 0) : ∃ (D : DegreeZeroDivisors k K) (D' : DegreeZeroDivisors Om F),
      (D' : HDiv Om F) = conDiv cP (D : HDiv k K) ∧ (QuotientAddGroup.mk D' : PicardZero Om F) = y := by
  classical
  have hk : IsAlgClosed k := hB.1
  have hL := hB.2.1
  have hA : IsAlgClosed Om := hB.2.2.1
  have hAlg := hB.2.2.2.1
  obtain ⟨-, -, -, -, hInf, hdegK, -⟩ := CBaseT_base k K hL
  obtain ⟨-, -, -, -, -, hdegF, -⟩ := CBaseT_base Om F (isFunField_of_isBaseChangeFunctionField hB)
  have P1 : HPlace k K := (Infinite.nonempty (HPlace k K)).some
  obtain ⟨O, hO⟩ := exists_valuationSubring_comap_eq₆ (algebraMap K Om) P1.1
  obtain ⟨hS, hkO, hsurj⟩ := rank_one_over_place k K Om hk hL hA hAlg O P1 hO
  let e : k →+* IsLocalRing.ResidueField O :=
    { toFun := fun c => IsLocalRing.residue O ⟨algebraMap k Om c, hkO c⟩
      map_one' := by rw [← map_one (IsLocalRing.residue O)]; congr 1; ext; simp
      map_mul' := fun a b => by rw [← map_mul]; congr 1; ext; simp
      map_zero' := by rw [← map_zero (IsLocalRing.residue O)]; congr 1; ext; simp
      map_add' := fun a b => by rw [← map_add]; congr 1; ext; simp }
  have he : Function.Surjective e := fun b => by
    obtain ⟨c, h, hc⟩ := hsurj b; exact ⟨c, hc⟩
  let eq := RingEquiv.ofBijective e ⟨e.injective, he⟩
  letI : Algebra (IsLocalRing.ResidueField O) K := ((algebraMap k K).comp eq.symm.toRingHom).toAlgebra
  have hcompat : ∀ (c : k) (h : algebraMap k Om c ∈ O),
      algebraMap (IsLocalRing.ResidueField O) K (IsLocalRing.residue O ⟨_, h⟩) =
        algebraMap k K c := by
    intro c h
    show algebraMap k K (eq.symm (IsLocalRing.residue O ⟨_, h⟩)) = _
    have h1 : IsLocalRing.residue O ⟨_, h⟩ = eq c := rfl
    rw [h1, RingEquiv.symm_apply_apply]
  have hC3 : ConstantReductionRankOne := constantCurve_goodReduction_of_genus_invariant genusInvariantUnderConstantExtension_main F0_holds.1 F0_holds.2.1
  obtain ⟨G, hGL, -, -, -, hRed⟩ := hC3 k Om O hS hkO hsurj K hcompat hL F hB.2.2.2.2.1
    hB.2.2.2.2.2.1 hB.2.2.2.2.2.2
  have hBase : BaseReductionDatum :=
    base_reduction_datum_of_funField hC3 F0_holds.1 F0_holds.2.2.1 (funFieldPlacesUnique_of_genericPlaceUnique generic_place_unique)
  obtain ⟨R, hRG⟩ := hBase k K Om F hB ∅ P1 Set.finite_empty (Set.notMem_empty P1) O hO
    hcompat G hGL
  subst hRG
  let τ : HPlace k K → HPlace (IsLocalRing.ResidueField O) K := fun V =>
    ⟨V.1, fun b => by show algebraMap k K (eq.symm b) ∈ V.1; exact V.2.1 _, V.2.2⟩
  have hτinj : Function.Injective τ := fun V V' h =>
    Subtype.ext (congrArg (fun W : HPlace (IsLocalRing.ResidueField O) K => W.1) h)
  have hredPt : ∀ P (hP : (cP P).deg = 1), R.Gr.redPt2 R.h (cP P) hP = τ P := fun P hP =>
    (R.h (cP P) hP).2 _ _ (R.h (cP P) hP).1.choose_spec.1 (hRed (cP P) (τ P) (hcP P))
  have hredDiv : ∀ D : HDiv k K, R.Gr.redDiv2 R.h (conDiv cP D) = Finsupp.mapDomain τ D := by
    intro D
    have key : ∀ P, (if hV : (cP P).deg = 1 then
        Finsupp.singleAddHom (R.Gr.redPt2 R.h (cP P) hV) else
        (0 : ℤ →+ HDiv (IsLocalRing.ResidueField O) K)) = Finsupp.singleAddHom (τ P) := by
      intro P; rw [dif_pos (hdegF (cP P)), hredPt]
    simp only [GoodRed.redDiv2, conDiv, Finsupp.mapDomain.addMonoidHom_apply,
      Finsupp.liftAddHom_apply]
    rw [Finsupp.sum_mapDomain_index (fun _ => map_zero _) (fun _ _ _ => map_add _ _ _)]
    simp only [key]
    rfl
  have hdesc : ∀ D : HDiv k K, Finsupp.mapDomain τ D ∈ Prin (IsLocalRing.ResidueField O) K →
      D ∈ Prin k K := by
    intro D h1
    obtain ⟨f, hf0, hf⟩ := h1
    refine ⟨f, hf0, fun V t ht => ?_⟩
    have h2 := hf (τ V) t ht
    rwa [Finsupp.mapDomain_apply_of_injective hτinj] at h2
  have hRc : IsAlgClosed (IsLocalRing.ResidueField O) := hS.2.2.1
  obtain ⟨-, -, -, -, -, hdegR, -⟩ := CBaseT_base (IsLocalRing.ResidueField O) K R.Gr.isFunField_reduction
  let τi : HPlace (IsLocalRing.ResidueField O) K → HPlace k K := fun W => ⟨W.1, fun c => by
      have h3 : algebraMap k K c = algebraMap (IsLocalRing.ResidueField O) K (eq c) := by
        show _ = algebraMap k K (eq.symm (eq c)); rw [RingEquiv.symm_apply_apply]
      rw [h3]; exact W.2.1 _, W.2.2⟩
  have hττi : τ ∘ τi = id := funext fun W => rfl
  obtain ⟨D'0, rfl⟩ := QuotientAddGroup.mk_surjective y
  have hE0 : R.Gr.redDiv2 R.h (D'0 : HDiv Om F) ∈ DegreeZeroDivisors (IsLocalRing.ResidueField O) K :=
    R.hd _ D'0.2
  have hDE : Finsupp.mapDomain τ (Finsupp.mapDomain τi (R.Gr.redDiv2 R.h (D'0 : HDiv Om F))) =
      R.Gr.redDiv2 R.h (D'0 : HDiv Om F) := by
    rw [← Finsupp.mapDomain_comp, hττi, Finsupp.mapDomain_id]
  set D : HDiv k K := Finsupp.mapDomain τi (R.Gr.redDiv2 R.h (D'0 : HDiv Om F)) with hDdef
  have hD0 : D ∈ DegreeZeroDivisors k K := by
    rw [mem_div0_iff_sum_eq_zero hdegK, hDdef, sum_mapDomain_int_coeff]; exact (mem_div0_iff_sum_eq_zero hdegR _).1 hE0
  have hcD : conDiv cP D ∈ DegreeZeroDivisors Om F := by
    rw [mem_div0_iff_sum_eq_zero hdegF, conDiv, Finsupp.mapDomain.addMonoidHom_apply, sum_mapDomain_int_coeff]
    exact (mem_div0_iff_sum_eq_zero hdegK D).1 hD0
  refine ⟨⟨D, hD0⟩, ⟨conDiv cP D, hcD⟩, rfl, ?_⟩
  have hnE : n • R.Gr.redDiv2 R.h (D'0 : HDiv Om F) ∈ Prin (IsLocalRing.ResidueField O) K := by
    have h1 : ((n • D'0 : DegreeZeroDivisors Om F) : HDiv Om F) ∈ Prin Om F := by
      have h4 : (QuotientAddGroup.mk (n • D'0) : PicardZero Om F) = 0 := by
        rw [QuotientAddGroup.mk_nsmul]; exact hy
      rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h4; exact h4
    have h2 := R.hp _ h1
    rwa [AddSubgroup.coe_nsmul, map_nsmul] at h2
  have hnD : n • D ∈ Prin k K := by
    apply hdesc
    have h5 : Finsupp.mapDomain τ (n • D) = n • Finsupp.mapDomain τ D :=
      map_nsmul (Finsupp.mapDomain.addMonoidHom τ) n D
    rw [h5, hDE]; exact hnE
  obtain ⟨f, hf0, hf⟩ := hnD
  have hnC : n • conDiv cP D ∈ Prin Om F := by
    rw [← map_nsmul]; exact ⟨_, (map_ne_zero _).2 hf0, isDivOf_algebraMap_conDiv hB cP hcP hf0 hf⟩
  have hxn : (QuotientAddGroup.mk ⟨conDiv cP D, hcD⟩ - QuotientAddGroup.mk D'0 : PicardZero Om F) ∈
      Pic0Tors Om F n := by
    show n • (QuotientAddGroup.mk ⟨conDiv cP D, hcD⟩ - QuotientAddGroup.mk D'0 : PicardZero Om F) = 0
    rw [smul_sub, hy, sub_zero, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_nsmul]
    exact hnC
  have hxr : R.Gr.pic0Red2 R.h R.hd R.hp
      (QuotientAddGroup.mk ⟨conDiv cP D, hcD⟩ - QuotientAddGroup.mk D'0 : PicardZero Om F) = 0 := by
    rw [map_sub, sub_eq_zero]
    simp only [GoodRed.pic0Red2, QuotientAddGroup.map_mk]
    congr 1
    apply Subtype.ext
    show R.Gr.redDiv2 R.h (conDiv cP D) = R.Gr.redDiv2 R.h (D'0 : HDiv Om F)
    rw [hredDiv, hDE]
  have hnR : (n : IsLocalRing.ResidueField O) ≠ 0 := by
    intro h; apply hn0; apply e.injective; rw [map_natCast, h, map_zero]
  have hx0 := F0_holds.2.2.2.2.2.1 Om O F K (isClosedEquicharValuedField_iff_closedRankOne.1 hS) inferInstance hdegF R.Gr R.nd R.h
    R.hd R.hp n hnR _ hxn hxr
  rw [sub_eq_zero] at hx0
  exact hx0
end

end G
end PadicSections
