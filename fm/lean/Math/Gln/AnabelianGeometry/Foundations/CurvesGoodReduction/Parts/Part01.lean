import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GaussRing.Scaling
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.TowerKummer.SmallFixedClasses
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.UltrametricInequality
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.Representation
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.ResidueAction.EmbeddingValuationRing
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.FunctionFields.ReductionDegreeZero
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.KummerTheory.PlacesCharZero
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace V

open B

def PartsDef38 : Prop :=
  ∀ (Ω : Type) [Field Ω] (O : ValuationSubring Ω) (F : Type) [Field F] [Algebra Ω F]
    (Fb : Type) [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb],
    ClosedRk1 Ω O → ∀ (G : GoodRed Ω O F Fb), G.NoDefect → ∀ (h : G.DegreeOnePlaceReductionUnique) (g : ℕ),
    G.genus = (g : ℤ) →
    ∃ (P0 : Fin g → HPlace Ω F) (hP0 : ∀ i, (P0 i).deg = 1) (t : Fin g → F),
      IsNonspecialResidueDiscBase G h g P0 hP0 t

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem TowResRd_val (V : HPlace k F) (hV : V.deg = 1) {a : F} (ha : a ∈ V.1) :
    ∃ c : k, IsValueAtPlace V a c := by
  unfold HPlace.deg at hV
  let one : V.ring := ⟨1, V.1.one_mem⟩
  have hne : (Submodule.Quotient.mk one : V.ring ⧸ (V.max).comap V.ring.subtype) ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero]
    intro h
    have h' : V.1.valuation (1 : F) < 1 := h
    simp at h'
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).1 hV
    (Submodule.Quotient.mk (⟨a, ha⟩ : V.ring))
  refine ⟨c, ?_⟩
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq] at hc
  have h2 : V.1.valuation (c • (1 : F) - a) < 1 := hc
  rw [Algebra.smul_def, mul_one] at h2
  unfold IsValueAtPlace
  rw [← Valuation.map_neg, neg_sub]
  exact h2

theorem TowResRd_divPow {a : F} {D : HDiv k F} (hD : IsDivOf k F a D) (n : ℕ) :
    IsDivOf k F (a ^ n) (n • D) := by
  intro V t ht
  rw [map_pow, hD V t ht, Finsupp.smul_apply, nsmul_eq_mul, ← zpow_natCast, ← zpow_mul]
  congr 1
  ring

theorem TowResRd_nsmulInj {n : ℕ} (hn : n ≠ 0) {X Y : HDiv k F} (h : n • X = n • Y) : X = Y := by
  ext V
  have := congrArg (fun Z : HDiv k F => Z V) h
  simp only [Finsupp.smul_apply, nsmul_eq_mul] at this
  exact (mul_right_injective₀ (by exact_mod_cast hn : (n : ℤ) ≠ 0)) this

end

theorem TowResRd_unit {L : Type} [Field L] [NumberField L] {q : ℕ} [Fact q.Prime]
    (j : AlgebraicClosure L →+* PadicAlgCl q) {O : ValuationSubring (AlgebraicClosure L)}
    (hO : IsClosureValuationRingOfEmbedding j O) {p : ℕ} (hp : p.Prime) (hqp : q ≠ p) :
    O.valuation (p : AlgebraicClosure L) = 1 := by
  have hn : ‖j (p : AlgebraicClosure L)‖ = 1 := by
    have e : (p : PadicAlgCl q) = ((p : ℚ_[q]) : PadicAlgCl q) :=
      (map_natCast (algebraMap ℚ_[q] (PadicAlgCl q)) p).symm
    rw [map_natCast, e, PadicAlgCl.norm_extends, Padic.norm_natCast_eq_one_iff]
    exact (Nat.coprime_primes (Fact.out : q.Prime) hp).2 hqp
  haveI : CharZero (AlgebraicClosure L) :=
    charZero_of_injective_algebraMap (algebraMap L (AlgebraicClosure L)).injective
  have hp0 : (p : AlgebraicClosure L) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have h1 : (p : AlgebraicClosure L) ∈ O := (hO _).2 hn.le
  have h2 : (p : AlgebraicClosure L)⁻¹ ∈ O := (hO _).2 (by rw [map_inv₀, norm_inv, hn, inv_one])
  have hv1 := (O.valuation_le_one_iff _).2 h1
  have hv2 := (O.valuation_le_one_iff _).2 h2
  rw [map_inv₀] at hv2
  have hne : O.valuation (p : AlgebraicClosure L) ≠ 0 := by simp [hp0]
  exact le_antisymm hv1 ((inv_le_one₀ (zero_lt_iff.2 hne)).1 hv2)

theorem TowResRd_red (hRP : Api_RedPlace5.{0}) (hU : Api_RedUnit5.{0}) (hPr : ReductionKeepsPrincipalRankOne.{0})
    (hDisc : ResidueDiscExpansionRankOne.{0}) (hRep : ReductionKernelRepresentationRankOne) (hLin : ReductionKernelLinearEstimateRankOne) (hDP : PrincipalDivisorDegreeZero₄.{0})
    (hCh : PartsDef38) (hZ : DiscParameterZeroUnique₂) : ReductionInjectivePicZeroTorsionKummer := by
  intro L FL F E _ _ _ _ _ _ _ _ _ hT p hp hp2 q hq j hqp O Fb _ _ G hG f D hfA hf1 hfD u hu hlt
  obtain ⟨hO, ⟨x0, hx0⟩, -, -⟩ := hG
  have hc := TowRedPtC_closed L q j O hO
  haveI : IsAlgClosed (IsLocalRing.ResidueField O) := hc.2.2.2.1
  haveI : CharZero (AlgebraicClosure L) :=
    charZero_of_injective_algebraMap (algebraMap L (AlgebraicClosure L)).injective
  have hperf : PerfectField (IsLocalRing.ResidueField O) := inferInstance
  have hperfE : PerfectField (AlgebraicClosure L) := inferInstance
  have hND := noDefect_of_by G hx0
  have hFF := G.fun_F
  have hFb := G.isFunField_reduction
  have hall : AllDegOne (AlgebraicClosure L) F := fun V => place_deg_eq_one_of_isAlgClosed₅ hFF V
  have h := hRP _ O F Fb hc hperf G hND
  have hd := RedDiv0_main _ O F Fb G h hall
  have hpr := hPr _ O F Fb hc hperf G hND h hall
  have hf0 : f ≠ 0 := by
    intro e
    rw [e, map_zero] at hf1
    exact zero_ne_one hf1
  have hprin : p • D ∈ Prin (AlgebraicClosure L) F := ⟨f, hf0, hfD⟩
  have hD0 : D ∈ DegreeZeroDivisors (AlgebraicClosure L) F := by
    have e := hDP _ F hFF _ hprin
    have e2 : HDiv.deg (p • D) = (p : ℤ) * HDiv.deg D := by
      have := map_nsmul (degHom (AlgebraicClosure L) F) p D
      rw [nsmul_eq_mul] at this
      exact this
    rw [e2] at e
    rw [DegreeZeroDivisors, AddMonoidHom.mem_ker]
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    exact (mul_eq_zero.1 e).resolve_left hp0
  have hres : G.red f = G.red u ^ p := by
    have hm : f - u ^ p ∈ G.A := G.A.sub_mem hfA (G.A.pow_mem hu p)
    have h0 := (G.res_eq_zero ⟨f - u ^ p, hm⟩).2 hlt
    have e : (⟨f - u ^ p, hm⟩ : G.A) = ⟨f, hfA⟩ - ⟨u, hu⟩ ^ p := rfl
    rw [e, map_sub, map_pow, sub_eq_zero] at h0
    rw [Defs_red_mem G hfA, Defs_red_mem G hu, h0]
  have hru : G.red u ≠ 0 := by
    intro e
    have e2 : G.res ⟨f, hfA⟩ = 0 := by
      rw [← Defs_red_mem G hfA, hres, e, zero_pow hp.ne_zero]
    have := (G.res_eq_zero ⟨f, hfA⟩).1 e2
    rw [show ((⟨f, hfA⟩ : G.A) : F) = f from rfl, hf1] at this
    exact lt_irrefl _ this
  have hredP : G.redDiv2 h D ∈ Prin (IsLocalRing.ResidueField O) Fb := by
    have h1 := hU _ O F Fb hc hperf G hND h f (p • D) hfA hf1 hfD (fun V _ => hall V)
    rw [map_nsmul, hres] at h1
    have hB := CBaseT_base _ Fb hFb
    obtain ⟨D', hD'⟩ := hB.2.2.1 (G.red u) hru
    have h2 := TowResRd_divPow hD' p
    have e := isDivOf_unique_of_uniformizers₂ hB.2.1 h1 h2
    rw [TowResRd_nsmulInj hp.ne_zero e]
    exact ⟨G.red u, hru, hD'⟩
  set c : PicardZero (AlgebraicClosure L) F := QuotientAddGroup.mk ⟨D, hD0⟩ with hcdef
  have hcred : G.pic0Red2 h hd hpr c = 0 := by
    rw [hcdef, GoodRed.pic0Red2, QuotientAddGroup.map_mk, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_addSubgroupOf]
    exact hredP
  have hpc : p • c = 0 := by
    rw [hcdef, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_addSubgroupOf]
    exact hprin
  have hB0 := CBaseT_base _ F hFF
  have hg0 : 0 ≤ G.genus := by
    have h1 := (G.genus_F.1 0).2
    rw [hB0.2.2.2.1] at h1
    have e0 : HDiv.deg (0 : HDiv (AlgebraicClosure L) F) = 0 := by simp [HDiv.deg]
    rw [e0] at h1
    push_cast at h1
    omega
  have hgen : G.genus = ((G.genus.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg hg0).symm
  obtain ⟨P0, hP0, t, hBase⟩ := hCh _ O F Fb hc G hND h G.genus.toNat hgen
  obtain ⟨hinj, hfr, hdisc, hunif, hval0, hgg⟩ := hBase
  obtain ⟨Q, ⟨hQ, hD, hcQ⟩, -⟩ := hRep _ O F Fb hperfE hperf hc G hND h G.genus.toNat P0 hP0 t
    hinj hfr hdisc hunif hval0 hgg hd hpr c hcred
  have hx : ∀ i, ∃ x : AlgebraicClosure L, IsValueAtPlace (Q i) (t i) x := fun i =>
    TowResRd_val (Q i) (hQ i).1 ((hdisc i).2.2 (Q i) (hQ i).2)
  choose x hxv using hx
  have hTors := reductionKernelNoTorsion_of_estimate (discCoordinateMem_of_discExpansion hDisc) hLin
  have hprQ : ((p : ℤ) • (∑ i, (Finsupp.single (Q i) (1 : ℤ) - Finsupp.single (P0 i) 1))) ∈
      Prin (AlgebraicClosure L) F := by
    have e : p • c = 0 := hpc
    rw [hcQ, DegreeZeroClass, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_addSubgroupOf] at e
    rw [natCast_zsmul]
    exact e
  have hx0 := hTors _ O F Fb hperfE hperf hc G hND h G.genus.toNat P0 hP0 t hinj hfr hdisc hunif
    hval0 Q x (p : ℤ) (fun i => ⟨(hQ i).1, (hQ i).2, hxv i⟩)
    (by rw [Int.cast_natCast]; exact TowResRd_unit j hO hp hqp) hprQ
  have hQP : Q = P0 := by
    funext i
    refine hZ _ O F Fb hc G hND h (P0 i) (hP0 i) (t i) (hdisc i) (hunif i) (hval0 i) (Q i)
      (hQ i).1 (hQ i).2 ?_
    have := hxv i
    rwa [hx0 i] at this
  have hc0 : c = 0 := by
    rw [hcQ]
    subst hQP
    have h00 : (∑ i, (Finsupp.single (Q i) (1 : ℤ) - Finsupp.single (Q i) 1)) = 0 := by simp
    show QuotientAddGroup.mk _ = 0
    rw [show (⟨_, hD⟩ : DegreeZeroDivisors (AlgebraicClosure L) F) = 0 from Subtype.ext h00]
    rfl
  rw [hcdef, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at hc0
  exact hc0

end V
end PadicSections
