import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.HypothesisReductions
import Gln.ArtinConjecture.GaloisFields.Families.InvariantForms.SimpleUnobstructed
import Gln.ArtinConjecture.GaloisFields.Families.EisensteinPoints.OccurringValuesIntegral
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BernsteinBlockIdempotentAction
open ArtinGalois.Fam
open DworkFamily.St (Ql)

theorem act_iff (hM : MuZero) (hF : FormDim) (h53 : SpecializedCohomologyLowDegrees) (hC : CmpHIn) (hL : FormPartLocalHeckeAction)
    {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} (C : Cx D c (RamifiedHeckeFunction D c W0)) (hOK : D.SatisfiesStandingConditions) (hS : C.Spec2 W0)
    {w : RamanujanSelberg.Pl D.K} (hw : D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w) {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (hh : RamifiedHeckeFunction D c W0) (k : ℕ) (hat : IsSupportedAtPlace₂ hh w)
    (hloc : ∀ φ : RamanujanSelberg.G D.K D.N → ℂ, RamanujanSelberg.IsCuspForm φ → ∀ σ, ArtinGalois.Aut.Loc w φ σ →
        (SameInertialClass w φ φ0 → ActsByH hh w σ ((B.p : Ql B.p) ^ k)) ∧ (¬ SameInertialClass w φ φ0 → ActsByH hh w σ 0))
    (n : ℕ) (χ : Arith D) (φ : RamanujanSelberg.G D.K D.N → ℂ) (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (y : bT D c →+* Ql B.p)
    (hμ : IsOfFinOrder χ.μ) (hform : IsForm n χ φ) (hsp : ArtinGalois.Aut.Sph φ) (hev : EvF n χ φ f)
    (hy : y = f.comp (prT D c n)) :
    (∃ x ∈ C.GeneralizedEigenvectorsAtPoint y D.β, C.hY y hh D.β *ᵥ x ∉ C.Bc y D.β) ↔ SameInertialClass w φ φ0 := by
  subst hy
  obtain ⟨hN, hNe⟩ := hOK
  have hm := hM B D χ hμ
  have hcu : RamanujanSelberg.IsCuspForm φ := hform.1
  have hLv : χ.Lev n := hform.2.1
  obtain ⟨πU, hπ, c0, h1⟩ := hC B D c W0 C hNe hN hS n χ f φ hμ hm hLv hcu hsp hev
  obtain ⟨c1, h2⟩ := hL B D c W0 hNe hN n χ f φ hμ hm hform hsp hev πU hπ
  obtain ⟨o, ψ, hψ, ι, hin, -, hker, hop⟩ := h1 (c0 + c1) (by omega)
  have hk := h2 (c0 + c1) (by omega) o ψ hψ w hw hh hat
  have h0 : (0 : Fin (rankAtPoint (f.comp (prT D c n)) fun m => C.rk m D.β) → Ql B.p) ∈ C.GeneralizedEigenvectorsAtPoint (f.comp (prT D c n)) D.β :=
    (ArtinGaloisProofs.f7_71.mem_genEigenspace_iff C n f _).1 (Submodule.zero_mem _)
  have hst : ∀ x ∈ C.GeneralizedEigenvectorsAtPoint (f.comp (prT D c n)) D.β,
      C.hY (f.comp (prT D c n)) hh D.β *ᵥ x ∈ C.GeneralizedEigenvectorsAtPoint (f.comp (prT D c n)) D.β := fun x hx =>
    (ArtinGaloisProofs.f7_71.mem_genEigenspace_iff C n f _).1 (ArtinGaloisProofs.f7_71.hY_mulVec_mem_GEs C n f hh ((ArtinGaloisProofs.f7_71.mem_genEigenspace_iff C n f _).2 hx))
  refine ⟨?_, fun hsame => ?_⟩
  · rintro ⟨x, hx, hxB⟩
    by_contra hne
    apply hxB
    have e := hk 0 (fun σ hσ => (hloc φ hcu σ hσ).2 hne) (ι x) (hin x hx)
    rw [zero_smul] at e
    have := (hker _ (hst x hx) 0 h0).1 (((hop hh x hx).trans e).trans (map_zero ι).symm)
    rw [← sub_zero (C.hY (f.comp (prT D c n)) hh D.β *ᵥ x)]
    exact this
  · obtain ⟨-, hdeg⟩ := (h53 B D c W0 C hNe hN hS n χ f φ hμ hm hLv hcu hsp hev).1 hform
    obtain ⟨d, hd0, hd⟩ := hF B D hNe hN n χ φ hform hsp
    have hpos : 0 < C.dimH2 (f.comp (prT D c n)) D.β := hd0.trans_eq (hdeg d hd).symm
    obtain ⟨x, hx, hxB⟩ : ∃ x ∈ C.GeneralizedEigenvectorsAtPoint (f.comp (prT D c n)) D.β, x ∉ C.Bc (f.comp (prT D c n)) D.β := by
      by_contra hc
      have hle : Submodule.span (Ql B.p) (C.GeneralizedEigenvectorsAtPoint (f.comp (prT D c n)) D.β) ≤ C.Bc (f.comp (prT D c n)) D.β :=
        Submodule.span_le.2 fun x hx => Classical.byContradiction fun hb => hc ⟨x, hx, hb⟩
      exact absurd hpos (not_lt.2 (Nat.sub_eq_zero_iff_le.2 (Submodule.finrank_mono hle)).le)
    refine ⟨x, hx, fun hb => hxB ?_⟩
    have e := hk _ (fun σ hσ => (hloc φ hcu σ hσ).1 hsame) (ι x) (hin x hx)
    have h3 : ι (C.hY (f.comp (prT D c n)) hh D.β *ᵥ x) = ι 0 :=
      (hker _ (hst x hx) 0 h0).2 (by rw [← sub_zero (C.hY (f.comp (prT D c n)) hh D.β *ᵥ x)] at hb; exact hb)
    rw [map_zero] at h3
    have hp : ((B.p : Ql B.p) ^ k) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (by have := B.h7; omega))
    have h4 : ι x = ι 0 := by
      rw [map_zero]
      exact (smul_eq_zero.1 ((e.symm.trans (hop hh x hx).symm).trans h3)).resolve_left hp
    rw [← sub_zero x]
    exact (hker x hx 0 h0).1 h4

end ArtinGaloisProofs.BernsteinBlockIdempotentAction
