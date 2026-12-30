import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.ExtendAutomorphism

noncomputable section

namespace PadicSections.G.SeparableConjugatesFixed

open Polynomial IntermediateField

theorem conj_ne {K Ω : Type} [Field K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
    (L : IntermediateField K Ω) (a : Ω) (hs : IsSeparable L a) (ha : a ∉ L) :
    ∃ b : Ω, b ≠ a ∧ aeval b (minpoly L a) = 0 := by
  classical
  have hint : IsIntegral L a := hs.isIntegral
  have hdeg : 1 < (minpoly L a).natDegree := by
    have h0 : 0 < (minpoly L a).natDegree := minpoly.natDegree_pos hint
    by_contra h
    have h1 : (minpoly L a).natDegree = 1 := by omega
    obtain ⟨c, hc⟩ := minpoly.natDegree_eq_one_iff.1 h1
    exact ha (hc ▸ c.2)
  have hnd : ((minpoly L a).aroots Ω).Nodup := nodup_roots (Polynomial.Separable.map (show (minpoly L a).Separable from hs))
  have hcard : (((minpoly L a).aroots Ω).toFinset).card = (minpoly L a).natDegree := by
    rw [Multiset.toFinset_card_of_nodup hnd, IsAlgClosed.card_aroots_eq_natDegree]
  obtain ⟨b, hb, hba⟩ := Finset.exists_mem_ne (hcard ▸ hdeg) a
  refine ⟨b, hba, ?_⟩
  rw [Multiset.mem_toFinset, mem_aroots] at hb
  exact hb.2

theorem sep_fixed {K Ω : Type} [Field K] [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
    (L : IntermediateField K Ω) (a : Ω)
    (hfix : ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ L, σ c = c) → σ a = a) (hs : IsSeparable L a) : a ∈ L := by
  by_contra ha
  obtain ⟨b, hba, hb⟩ := conj_ne L a hs ha
  have halg : IsAlgebraic L a := hs.isIntegral.isAlgebraic
  have hmp : minpoly L a = minpoly L b := (minpoly.eq_of_root halg hb).symm
  let τ := minpoly.algEquiv halg hmp
  have hbint : IsIntegral L b := by
    refine ⟨minpoly L a, minpoly.monic hs.isIntegral, ?_⟩
    rw [← aeval_def]; exact hb
  have hAE : Algebra.IsAlgebraic L L⟮a⟯ := isAlgebraic_adjoin_simple hs.isIntegral
  have hAE' : Algebra.IsAlgebraic L L⟮b⟯ := isAlgebraic_adjoin_simple hbint
  have fa : FaithfulSMul L L⟮a⟯ := (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap L L⟮a⟯).injective
  have fb : FaithfulSMul L L⟮b⟯ := (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap L L⟮b⟯).injective
  obtain ⟨ι, v, hv⟩ := exists_isTranscendenceBasis' L Ω
  have hvE : IsTranscendenceBasis L⟮a⟯ v := (Algebra.IsAlgebraic.isTranscendenceBasis_iff L _).1 hv
  have hvE' : IsTranscendenceBasis L⟮b⟯ v := (Algebra.IsAlgebraic.isTranscendenceBasis_iff L _).1 hv
  obtain ⟨σ, hσ⟩ := PadicSections.G.AutomorphismExtension.ext_aut v hvE hvE' (MvPolynomial.mapEquiv ι τ.toRingEquiv)
  have hC : ∀ c : L⟮a⟯, σ (c : Ω) = ((τ c : L⟮b⟯) : Ω) := by
    intro c
    have := hσ (MvPolynomial.C c)
    simpa [MvPolynomial.mapEquiv_apply] using this
  have hL : ∀ c ∈ L, σ c = c := by
    intro c hc
    have := hC (algebraMap L L⟮a⟯ ⟨c, hc⟩)
    rw [τ.commutes] at this
    simpa using this
  let σK : Ω ≃ₐ[K] Ω := AlgEquiv.ofRingEquiv (f := σ) (fun x => by
    have := hL (algebraMap K Ω x) (IntermediateField.algebraMap_mem L x)
    simpa using this)
  have h1 := hfix σK hL
  have h2 : σ a = b := by
    have := hC (AdjoinSimple.gen L a)
    rw [minpoly.algEquiv_apply] at this
    simpa using this
  exact hba (h2.symm.trans h1)

end PadicSections.G.SeparableConjugatesFixed
