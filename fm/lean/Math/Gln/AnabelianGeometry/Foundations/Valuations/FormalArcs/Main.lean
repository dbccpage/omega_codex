import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Equidistribution.WeightZeroSystems
import Gln.AnabelianGeometry.Foundations.Valuations.FormalArcs.FrobeniusFixedSubfield
import Gln.AnabelianGeometry.Foundations.Valuations.FormalArcs.ExistsArc
import Gln.AnabelianGeometry.Foundations.Valuations.FormalArcs.ResidueEquiv
import Gln.AnabelianGeometry.Foundations.Valuations.FormalArcs.FrobeniusElement

noncomputable section
open Classical

namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution

open PadicSections.G.FunctionFieldLanglands.RankOneNormInvariance PadicSections.G.FunctionFieldLanglands.FrobeniusOnBase PadicSections.G.FunctionFieldLanglands.ArcValuationRing

theorem arc_holds : Arc := by
  intro ka kb _ _ _ l _ A _ _ _ a n z hB hN hsm hna hn hza hrat
  obtain ⟨hfin, hcl, -⟩ := hB
  haveI : Fintype ka := Fintype.ofFinite ka
  haveI : IsAlgClosed kb := hcl.isAlgClosed
  haveI : Algebra.IsAlgebraic ka kb := hcl.isAlgebraic
  obtain ⟨r, hpp, hcard⟩ := FiniteField.card ka (ringChar ka)
  set p := ringChar ka with hpdef
  haveI : Fact p.Prime := ⟨hpp⟩
  set M := (r : ℕ) * n with hMdef
  have hM : 1 ≤ M := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero r.ne_zero (by omega))
  have hQ : Nat.card ka ^ n = p ^ M := by
    rw [Nat.card_eq_fintype_card, hcard, ← pow_mul]
  haveI : CharP kb p := charP_of_injective_algebraMap (algebraMap ka kb).injective p
  haveI : ExpChar kb p := ExpChar.prime hpp
  let F := PadicSections.G.FunctionFieldLanglands.ArcFiniteSubfield.sub kb p M
  haveI : Finite F := PadicSections.G.FunctionFieldLanglands.ArcFiniteSubfield.finite_sub kb p M hpp.one_lt hM
  have memF : ∀ x : kb, x ∈ F ↔ x ^ (p ^ M) = x := PadicSections.G.FunctionFieldLanglands.ArcFiniteSubfield.mem_sub p M
  have hka : ∀ c : ka, algebraMap ka kb c ∈ F := by
    intro c
    rw [memF, ← map_pow, ← hQ, Nat.card_eq_fintype_card, FiniteField.pow_card_pow]
  letI : Algebra ka F := ((algebraMap ka kb).codRestrict F hka).toAlgebra
  have hzF : ∀ x, z x ∈ F := fun x => by rw [memF, ← hQ]; exact hrat x
  let zF : A →ₐ[ka] F :=
    { toRingHom := (z.toRingHom).codRestrict F hzF
      commutes' := fun c => Subtype.ext (z.commutes c) }
  have hzFa : zF a ≠ 0 := fun h => hza (congrArg Subtype.val h)
  haveI : Algebra.Smooth ka (Localization.Away a) := hsm
  obtain ⟨j, hjinj, hjcc⟩ := PadicSections.G.FunctionFieldLanglands.SmoothArcExistence.exists_arc ka A a hN.1 F zF hzFa
  haveI : CharP F p := (Algebra.charP_iff F kb p).2 inferInstance
  have hF : ∀ c : F, c ^ (p ^ M) = c := fun c => Subtype.ext ((memF c).1 c.2)
  let g0 : A →+* LaurentSeries F := (HahnSeries.ofPowerSeries ℤ F).comp j
  have hg0 : Function.Injective g0 := (HahnSeries.ofPowerSeries_injective).comp hjinj
  let iK : FractionRing A →+* LaurentSeries F := IsFractionRing.lift hg0
  letI : Algebra (FractionRing A) (LaurentSeries F) := iK.toAlgebra
  obtain ⟨g, hgO, hgv⟩ := PadicSections.G.FunctionFieldLanglands.ArcFrobenius.frob F (FractionRing A) p M hF
  have hιA : ∀ x : A, ι F (FractionRing A) (algebraMap A (FractionFieldClosure A) x) =
      algebraMap (LaurentSeries F) (LaurentSeriesAlgClosure F) (g0 x) := by
    intro x
    rw [IsScalarTower.algebraMap_apply A (FractionRing A) (FractionFieldClosure A), (ι F (FractionRing A)).commutes,
      IsScalarTower.algebraMap_apply (FractionRing A) (LaurentSeries F) (LaurentSeriesAlgClosure F)]
    congr 1
    exact IsFractionRing.lift_algebraMap hg0 x
  have hnormA : ∀ x : A, ‖ι F (FractionRing A) (algebraMap A (FractionFieldClosure A) x)‖ < 1 ↔ z x = 0 := by
    intro x
    rw [hιA, norm_alg]
    show ‖((j x : PowerSeries F) : LaurentSeries F)‖ < 1 ↔ _
    rw [norm_coe_lt, hjcc]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  have hmemA : ∀ x : A, algebraMap A (FractionFieldClosure A) x ∈ O F (FractionRing A) := by
    intro x; rw [mem_O, hιA, norm_alg]; exact norm_coe_le (j x)
  obtain ⟨x0, hx0, hzx0⟩ : ∃ x0 : A, x0 ≠ 0 ∧ z x0 = 0 := by
    by_contra hcon
    push Not at hcon
    apply hna
    have hinj : Function.Injective z := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      by_contra h
      exact hcon x h hx
    exact ⟨fun x => (isAlgebraic_algHom_iff z hinj).1 (Algebra.IsAlgebraic.isAlgebraic (z x))⟩
  haveI hKc := charP_algebraicClosure_of_algebra F (FractionRing A) p
  haveI hRc := charP_res p (O F (FractionRing A))
  have hCRd : IsClosedEquicharRankOneValuedField (FractionFieldClosure A) (O F (FractionRing A)) := by
    refine ⟨inferInstance, ?_, PadicSections.G.FunctionFieldLanglands.AlgClosedResidueField₂.isAlgClosed_residue _, rank_one, ?_⟩
    · refine ne_top (algebraMap A (FractionRing A) x0)
        (by rw [map_ne_zero_iff _ (IsFractionRing.injective A (FractionRing A))]; exact hx0) ?_
      have := (hnormA x0).2 hzx0
      rwa [IsScalarTower.algebraMap_apply A (FractionRing A) (FractionFieldClosure A), (ι F _).commutes] at this
    · rw [ringChar.eq (FractionFieldClosure A) p, ringChar.eq (IsLocalRing.ResidueField (O F (FractionRing A))) p]
  haveI : CharP ka p := ringChar.charP ka
  haveI : CharP A p := charP_of_injective_algebraMap (algebraMap ka A).injective p
  letI : Algebra (ZMod p) A := ZMod.algebra A p
  letI : Algebra (ZMod p) (IsLocalRing.ResidueField (O F (FractionRing A))) := ZMod.algebra _ p
  letI : Algebra (ZMod p) kb := ZMod.algebra kb p
  letI : Algebra (ZMod p) ka := ZMod.algebra ka p
  haveI : IsScalarTower (ZMod p) ka kb := IsScalarTower.of_algebraMap_eq (fun c =>
    congrArg (fun f : ZMod p →+* kb => f c)
      (Subsingleton.elim (algebraMap (ZMod p) kb) ((algebraMap ka kb).comp (algebraMap (ZMod p) ka))))
  haveI : Algebra.IsAlgebraic (ZMod p) ka := Algebra.IsIntegral.isAlgebraic
  haveI : Algebra.IsAlgebraic (ZMod p) kb := Algebra.IsAlgebraic.trans (ZMod p) ka kb
  haveI : Algebra.IsAlgebraic (ZMod p) (IsLocalRing.ResidueField (O F (FractionRing A))) :=
    ⟨resid_alg_K (F := F) (K := FractionRing A) p⟩
  haveI : IsAlgClosed (IsLocalRing.ResidueField (O F (FractionRing A))) :=
    PadicSections.G.FunctionFieldLanglands.AlgClosedResidueField₂.isAlgClosed_residue _
  let tA : A →+* O F (FractionRing A) := (algebraMap A (FractionFieldClosure A)).codRestrict (O F (FractionRing A)) hmemA
  let t : A →ₐ[ZMod p] IsLocalRing.ResidueField (O F (FractionRing A)) :=
    { toRingHom := (IsLocalRing.residue _).comp tA
      commutes' := fun c => congrArg (fun f : ZMod p →+* _ => f c)
        (Subsingleton.elim (((IsLocalRing.residue _).comp tA).comp (algebraMap (ZMod p) A))
          (algebraMap (ZMod p) (IsLocalRing.ResidueField (O F (FractionRing A))))) }
  let zZ : A →ₐ[ZMod p] kb :=
    { toRingHom := z.toRingHom
      commutes' := fun c => congrArg (fun f : ZMod p →+* _ => f c)
        (Subsingleton.elim (z.toRingHom.comp (algebraMap (ZMod p) A)) (algebraMap (ZMod p) kb)) }
  have hker : RingHom.ker zZ ≤ RingHom.ker t := by
    intro x hx
    rw [RingHom.mem_ker] at hx ⊢
    show IsLocalRing.residue _ (tA x) = 0
    rw [IsLocalRing.residue_eq_zero_iff, max_iff]
    exact (hnormA x).2 hx
  have hmax : (RingHom.ker zZ).IsMaximal := by
    have hk : RingHom.ker zZ = RingHom.ker zF.toRingHom := by
      ext x
      simp only [RingHom.mem_ker]
      exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    rw [hk]
    haveI : Finite (A ⧸ RingHom.ker zF.toRingHom) :=
      Finite.of_injective _ (RingHom.kerLift_injective zF.toRingHom)
    haveI : (RingHom.ker zF.toRingHom).IsPrime := RingHom.ker_isPrime _
    exact Ideal.Quotient.maximal_of_isField _ (Finite.isField_of_domain _)
  obtain ⟨e, he⟩ := PadicSections.G.FunctionFieldLanglands.ArcFieldEquiv.exists_equiv t zZ hker hmax
  exact ⟨O F (FractionRing A), e, g, hCRd, fun x => ⟨hmemA x, he x⟩, hgO, by
    rw [hQ]; exact hgv⟩

end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
