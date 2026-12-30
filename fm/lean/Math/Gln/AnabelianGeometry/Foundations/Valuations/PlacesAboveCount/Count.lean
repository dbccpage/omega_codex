import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesAboveCount.CountLemmas
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.ValuationExtension

noncomputable section

namespace PadicSections
namespace G

theorem degreeLeCardPoints_of_conjugate_of_inertia (hC : ValuationSubringsConjugate) (hI : GeometricDecompositionIsInertia) : DegreeLeCardPoints := by
  intro p _ L₁ hle hpos hsep w hw hun
  let L' := IntermediateField.extendScalars hle
  rw [IntermediateField.relfinrank_eq_finrank_of_le hle] at hpos ⊢
  have : FiniteDimensional (HE.kz (F := ZMod p) p) L' := Module.finite_of_finrank_pos hpos
  have : Algebra.IsSeparable (HE.kz (F := ZMod p) p) L' := ⟨fun y => by
      have h1 : IsSeparable (RatFunc (ZMod p)) (y : HE.Cl (RatFunc (ZMod p))) := hsep y y.2
      have h2 : IsSeparable (HE.kz (F := ZMod p) p) (y : HE.Cl (RatFunc (ZMod p))) :=
        h1.tower_top (HE.kz (F := ZMod p) p)
      exact CompatibilityTheory.IsSeparable.of_algHom L'.val h2⟩
  rw [← Field.finSepDegree_eq_finrank_of_isSeparable,
    Field.finSepDegree_eq_of_isAlgClosed (HE.kz (F := ZMod p) p) L' (HE.Cl (RatFunc (ZMod p)))]
  obtain ⟨O, hO⟩ := ptAvgVal_ext (E := HE.Cl (RatFunc (ZMod p))) w
  have hO' : O.comap (HE.kz (F := ZMod p) p).val.toRingHom = w := hO
  choose G hGk hGσ using fun σ : L' →ₐ[HE.kz (F := ZMod p) p] HE.Cl (RatFunc (ZMod p)) =>
    exists_closure_aut_extending_embedding (HE.kz (F := ZMod p) p) L' σ
  let Wσ : (L' →ₐ[HE.kz (F := ZMod p) p] HE.Cl (RatFunc (ZMod p))) →
      ValuationSubring (HE.Cl (RatFunc (ZMod p))) := fun σ =>
    O.comap ((G σ : HE.Cl (RatFunc (ZMod p)) ≃ₐ[RatFunc (ZMod p)] HE.Cl (RatFunc (ZMod p))) :
      HE.Cl (RatFunc (ZMod p)) →+* HE.Cl (RatFunc (ZMod p)))
  have hWmem : ∀ σ x, x ∈ Wσ σ ↔ G σ x ∈ O := fun _ _ => Iff.rfl
  have hWw : ∀ σ, (Wσ σ).comap (HE.kz (F := ZMod p) p).val.toRingHom = w := by
    intro σ
    rw [← hO']
    ext x
    simp only [ValuationSubring.mem_comap, hWmem]
    exact iff_of_eq (congrArg (· ∈ O) (hGk σ x.1 x.2))
  have hmaps : ∀ σ ∈ (Set.univ : Set (L' →ₐ[HE.kz (F := ZMod p) p] HE.Cl (RatFunc (ZMod p)))),
      (Wσ σ).comap L₁.val.toRingHom ∈ {U : ValuationSubring L₁ | ∃ W : ValuationSubring (HE.Cl (RatFunc (ZMod p))),
        W.comap L₁.val.toRingHom = U ∧ W.comap (HE.kz (F := ZMod p) p).val.toRingHom = w} :=
    fun σ _ => ⟨Wσ σ, rfl, hWw σ⟩
  have hsymk : ∀ (g : HE.GK (RatFunc (ZMod p))), (∀ x ∈ HE.kz (F := ZMod p) p, g x = x) →
      ∀ x ∈ HE.kz (F := ZMod p) p, g.symm x = x := fun g hg x hx => by
    rw [AlgEquiv.symm_apply_eq]; exact (hg x hx).symm
  have hPsub : {U : ValuationSubring L₁ | ∃ W : ValuationSubring (HE.Cl (RatFunc (ZMod p))),
        W.comap L₁.val.toRingHom = U ∧ W.comap (HE.kz (F := ZMod p) p).val.toRingHom = w} ⊆
      Set.range (fun σ => (Wσ σ).comap L₁.val.toRingHom) := by
    rintro U ⟨W', hW'U, hW'w⟩
    obtain ⟨g, hgk, hg⟩ := hC (RatFunc (ZMod p)) (HE.kz (F := ZMod p) p) O W' (hO'.trans hW'w.symm)
    let σ : L' →ₐ[HE.kz (F := ZMod p) p] HE.Cl (RatFunc (ZMod p)) :=
      { toRingHom := ((g.symm : HE.Cl (RatFunc (ZMod p)) ≃+* HE.Cl (RatFunc (ZMod p))) :
          HE.Cl (RatFunc (ZMod p)) →+* HE.Cl (RatFunc (ZMod p))).comp
            (algebraMap L' (HE.Cl (RatFunc (ZMod p))))
        commutes' := fun r => hsymk g hgk r.1 r.2 }
    refine ⟨σ, ?_⟩
    rw [← hW'U, ← hg]
    ext x
    simp only [ValuationSubring.mem_comap, hWmem]
    have h1 := hGσ σ ⟨x.1, x.2⟩
    show (G σ) x.1 ∈ O ↔ g.symm x.1 ∈ O
    rw [show (G σ) x.1 = σ ⟨x.1, x.2⟩ from h1]
    rfl
  have hfinT : Finite (L' →ₐ[HE.kz (F := ZMod p) p] HE.Cl (RatFunc (ZMod p))) := by
    apply Nat.finite_of_card_ne_zero
    rw [← Field.finSepDegree_eq_of_isAlgClosed]
    exact NeZero.ne _
  have hPfin := (Set.finite_range (fun σ => (Wσ σ).comap L₁.val.toRingHom)).subset hPsub
  have hinj : Set.InjOn (fun σ => (Wσ σ).comap L₁.val.toRingHom) Set.univ := by
    intro σ1 _ σ2 _ heq
    obtain ⟨h, hhL, hh⟩ := hC (RatFunc (ZMod p)) L₁ (Wσ σ1) (Wσ σ2) heq
    have hmem : ∀ x, G σ1 (h.symm x) ∈ O ↔ G σ2 x ∈ O := fun x => by
      have := congrArg (fun V => x ∈ V) hh
      exact iff_of_eq this
    let m : HE.GK (RatFunc (ZMod p)) := (h.trans (G σ2)).trans (G σ1).symm
    have hm : ∀ x, m x = (G σ1).symm (G σ2 (h x)) := fun _ => rfl
    have hmk : ∀ x ∈ HE.kz (F := ZMod p) p, m x = x := by
      intro x hx
      rw [hm, hhL x (hle hx), hGk σ2 x hx, hsymk (G σ1) (hGk σ1) x hx]
    have hmact : HE.act m (Wσ σ1) = Wσ σ1 := by
      ext x
      show G σ1 (h.symm ((G σ2).symm (G σ1 x))) ∈ O ↔ G σ1 x ∈ O
      rw [hmem, AlgEquiv.apply_symm_apply]
    have hin := hI p (Wσ σ1) (by rw [hWw]; exact hw) m hmk hmact
    have hfix := hun (Wσ σ1) (hWw σ1) m hin
    apply AlgHom.ext
    intro y
    rw [← hGσ, ← hGσ]
    have h1 := hfix y y.2
    rw [hm, hhL y y.2, AlgEquiv.symm_apply_eq] at h1
    exact h1.symm
  rw [← Set.ncard_univ]
  exact Set.ncard_le_ncard_of_injOn _ hmaps hinj hPfin

end G
end PadicSections
