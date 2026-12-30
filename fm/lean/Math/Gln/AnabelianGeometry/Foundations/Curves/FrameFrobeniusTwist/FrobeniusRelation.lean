import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrameFrobeniusTwist.LevelStatements
import Gln.AnabelianGeometry.Foundations.Curves.Models.DivisorStatements
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part05

noncomputable section

open Classical

namespace PadicSections.G.FrobeniusPullbackRelation

open PadicSections.G.Mv PadicSections.G.ThetaVarieties PadicSections.G.TwistedSubfield PadicSections.G.TwistFrame₂ PadicSections.G.KummerTwistStatements PadicSections.G.DivisorClassMap PadicSections.G.DivisorTransportEquiv

variable {K k : Type} [Field K] [Field k] [Algebra K k]

theorem mem_pow_iff {F : Type} [Field F] (A : ValuationSubring F) (y : F) {n : ℕ} (hn : n ≠ 0) :
    y ^ n ∈ A ↔ y ∈ A := by
  rw [← A.valuation_le_one_iff, ← A.valuation_le_one_iff, map_pow]
  exact pow_le_one_iff hn

theorem unif_val {F : Type} [Field F] [Algebra k F] {W : PadicSections.B.HPlace k F} {s u : F} (hs : PadicSections.B.IsUnif W s)
    (hu : PadicSections.B.IsUnif W u) : W.1.valuation u = W.1.valuation s :=
  le_antisymm (hs.2 u hu.1) (hu.2 s hs.1)

theorem pu_aZ_nsmul_dm_frobenius (𝒯 : T2 K k) (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    (Z : IntermediateField k 𝒯.T) (D : PadicSections.B.HDiv k Z) :
    ZarhinThetaJacobians.IsDivisorPullback₂ (aZ 𝒯 p Z) D (p • dm (eZ 𝒯 p Z) (frobeniusEquiv k p).symm (heZ 𝒯 p Z) D) := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  intro W V t u hWV ht hu
  have hV : V = (hq (eZ 𝒯 p Z) _ (heZ 𝒯 p Z)).symm W := by
    apply (hq (eZ 𝒯 p Z) _ (heZ 𝒯 p Z)).injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    rw [hq_val_eq_comap]
    ext x
    rw [← hWV, ValuationSubring.mem_comap, ValuationSubring.mem_comap]
    change (aZ 𝒯 p Z) ((eZ 𝒯 p Z).symm x) ∈ W.1 ↔ x ∈ W.1
    rw [twistedSubfield_inclusion_eq_pow, map_pow, RingEquiv.apply_symm_apply]
    exact mem_pow_iff W.1 x hp0
  subst hV
  have ht' := (unif_iff (eZ 𝒯 p Z) _ (heZ 𝒯 p Z) _ t).1 ht
  rw [Equiv.apply_symm_apply] at ht'
  rw [unif_val ht' hu, twistedSubfield_inclusion_eq_pow, map_pow, map_pow, Finsupp.smul_apply, divisorMap_apply, nsmul_eq_mul,
    ← zpow_natCast, ← zpow_mul]

theorem frobRel_of (hKth : Kth) (hKtb : Ktb) (hB2 : B2) (hMp0 : FunctionFieldMapProperties) : FrobRel := by
  intro p l _ _ K _ _ k _ _ _ hl hK 𝒯 h𝒯 Ω _ _ _ _ hU1 hU2 _ _ N hN 𝓕 h𝓕 Zm' hZm' J hJ hMp hTw hPu
    A D D' hKc hKc'
  have hp : p.Prime := Fact.out
  obtain ⟨⟨-, -, -, hT, -, -, -, -, -, -, -, -, -, -, hZm, hMor, -⟩, -, -⟩ := (frame_ok_iff_clauses p 𝓕).1 h𝓕
  have hMd0 : 𝓕.Zm.C.IsCurveModel := hZm.2.1.1
  have hMd0' : Zm'.C.IsCurveModel := hZm'.2.1.1
  obtain ⟨hfin, hund, -, -, -, -, hMor'⟩ := hMp0 p k k Ω hp hU2 𝓕.Zm.C Zm'.C hMd0 hMd0' J hMp
  have hPuJ := hPu D _ (pu_aZ_nsmul_dm_frobenius 𝒯 p 𝓕.Z D)
  have hKc1 : HasThetaPullbackDatum Zm'.C 𝓕.T (𝓕.π' ∘ und J) A
      (Zm'.md (p • dm (eZ 𝒯 p 𝓕.Z) (frobeniusEquiv k p).symm (heZ 𝒯 p 𝓕.Z) D)) :=
    hKth p k k Ω hp hU2 𝓕.Zm.C hMd0 _ 𝓕.T hT 𝓕.π' hMor Zm'.C J hMd0' hfin A _ _ _ hKc hPuJ
      (fun W V hWV => by
        show 𝓕.π' (und J W) = 𝓕.π' V
        congr 1; apply Subtype.ext; rw [hund]; exact hWV)
  have hMor1 := hMor' 𝓕.T 𝓕.π' hMor
  have hpr := ((hKtb p k k Ω hp hU2 Zm'.C hMd0' _ 𝓕.T hT _ hMor1 A _ hKc').2 _).1 hKc1
  have hpr2 : Zm'.md (D' - p • dm (eZ 𝒯 p 𝓕.Z) (frobeniusEquiv k p).symm (heZ 𝒯 p 𝓕.Z) D) ∈
      B.Prin Ω Zm'.C.F := by
    unfold CurveModelData.md; rw [Finsupp.mapDomain_sub]; exact hpr
  have hP := hB2 p k Ω hp hU2 (subfieldInTwist 𝒯 p 𝓕.Z) Zm' hZm' _ hpr2
  rw [picardMap_mk, ← QuotientAddGroup.mk_nsmul]
  exact (QuotientAddGroup.eq_iff_sub_mem).2 hP

end PadicSections.G.FrobeniusPullbackRelation
