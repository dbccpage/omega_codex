import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConjugateCorrespondence.FiniteOverImage
import Gln.AnabelianGeometry.Foundations.Curves.ConjugateCorrespondence.SurjectiveExtension
import Gln.AnabelianGeometry.Foundations.Statements.ArtinSchreierPicard.Part02
noncomputable section
open Classical Polynomial IntermediateField
namespace PadicSections.G.CorrespondenceAutomorphismExtension
open PadicSections.B PadicSections.G.ArtinSchreierPicard PadicSections.G.CorrespondenceFiniteOverImage PadicSections.G.CorrespondenceSurjectiveExtension

variable {Ω F F' L : Type} [Field Ω] [Field F] [Field F'] [Field L] [Algebra Ω F] [Algebra Ω F'] [Algebra Ω L]

theorem ext_hom2 (S : Set F') (hS : IntermediateField.adjoin Ω S = ⊤) (f g : F' →+* L)
    (h1 : ∀ c, f (algebraMap Ω F' c) = g (algebraMap Ω F' c)) (h2 : ∀ x ∈ S, f x = g x) : f = g := by
  let E : IntermediateField Ω F' := { RingHom.eqLocusField f g with algebraMap_mem' := h1 }
  have hle : IntermediateField.adjoin Ω S ≤ E := IntermediateField.adjoin_le_iff.2 h2
  ext x
  have hx : x ∈ E := hle (hS ▸ IntermediateField.mem_top)
  exact hx

theorem hom_aeval {K : Type} [Field K] [Algebra K L] (ψ : L →+* L) (sK : K →+* K)
    (hψK : ∀ c, ψ (algebraMap K L c) = algebraMap K L (sK c)) (α : L) (hα : ψ α = α) (r : K[X]) :
    ψ (aeval α r) = aeval α (r.map sK) := by
  rw [aeval_def, hom_eval₂, hα, aeval_def, eval₂_map]
  congr 1
  ext c; exact hψK c

theorem ext_aut [CharZero Ω] (hF : IsFunField Ω F) (hF' : IsFunField Ω F') (hL : IsFunField Ω L) (p : F →ₐ[Ω] L)
    (q : F' →ₐ[Ω] L) : ∃ (J : Finset F) (J' : Finset F'), ∀ (g : Ω ≃+* Ω) (s : ConstantPreservingAut₃ Ω F) (s' : ConstantPreservingAut₃ Ω F'),
      OnK s g → OnK s' g → Fx J s → Fx J' s' →
        ∃ si : ConstantPreservingAut₃ Ω L, (∀ x, si.σ (p x) = p (s.σ x)) ∧ ∀ x, si.σ (q x) = q (s'.σ x) := by
  obtain ⟨halg, hfin⟩ := fin_over hF hL p
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap Ω L).injective
  have : CharZero p.fieldRange := RingHom.charZero (algebraMap p.fieldRange L)
  obtain ⟨α, hα⟩ := Field.exists_primitive_element p.fieldRange L
  let e : F ≃ₐ[Ω] p.fieldRange := AlgEquiv.ofInjectiveField p
  have he : ∀ x, algebraMap p.fieldRange L (e x) = p x := fun x => rfl
  obtain ⟨S', hS'⟩ := hF'.1
  have hrep : ∀ x' : F', ∃ r : (p.fieldRange)[X], aeval α r = q x' := by
    intro x'
    have hint : IsIntegral p.fieldRange α := .of_finite _ α
    have hm : q x' ∈ (p.fieldRange⟮α⟯).toSubalgebra := by rw [hα]; trivial
    rw [adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, Algebra.adjoin_singleton_eq_range_aeval] at hm
    obtain ⟨r, hr⟩ := hm
    exact ⟨r, hr⟩
  choose r hr using hrep
  let cf : (p.fieldRange)[X] → Finset F := fun P => P.support.image (fun n => e.symm (P.coeff n))
  refine ⟨cf (minpoly p.fieldRange α) ∪ S'.biUnion (fun x' => cf (r x')), S', ?_⟩
  intro g s s' hs hs' hJ hJ'
  let sK : p.fieldRange →+* p.fieldRange :=
    (e.toRingEquiv.toRingHom.comp s.σ.toRingHom).comp e.symm.toRingEquiv.toRingHom
  have hsK : ∀ x, sK (e x) = e (s.σ x) := fun x => by simp [sK]
  have fixc : ∀ P : (p.fieldRange)[X], (∀ n ∈ P.support,
      e.symm (P.coeff n) ∈ cf (minpoly p.fieldRange α) ∪ S'.biUnion (fun x' => cf (r x'))) →
      ∀ n, sK (P.coeff n) = P.coeff n := by
    intro P hP n
    by_cases hn : n ∈ P.support
    · have h1 := hJ _ (hP n hn)
      have h2 := hsK (e.symm (P.coeff n))
      rw [AlgEquiv.apply_symm_apply, h1, AlgEquiv.apply_symm_apply] at h2
      exact h2
    · rw [Polynomial.notMem_support_iff.1 hn, map_zero]
  have hfix_m := fixc (minpoly p.fieldRange α) (fun n hn =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ hn))
  obtain ⟨ψ, hψK, hψα⟩ := ext_core α hα sK hfix_m
  have hψp : ∀ x, ψ (p x) = p (s.σ x) := fun x => by rw [← he, hψK, hsK, he]
  have hsurj : Function.Surjective ψ := surj_of α hα ψ (fun c => ⟨e (s.σ.symm (e.symm c)), by
    rw [hψK, hsK, RingEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]⟩) hψα
  let σ : L ≃+* L := RingEquiv.ofBijective ψ ⟨ψ.injective, hsurj⟩
  have hσc : ∀ c : Ω, σ (algebraMap Ω L c) = algebraMap Ω L (g c) := fun c => by
    show ψ _ = _
    rw [← p.commutes, hψp, hs c, p.commutes]
  let si : ConstantPreservingAut₃ Ω L := ⟨σ, fun c => ⟨g c, hσc c⟩, fun c => ⟨g.symm c, by
    rw [RingEquiv.symm_apply_eq, hσc, RingEquiv.apply_symm_apply]⟩⟩
  refine ⟨si, hψp, fun x => ?_⟩
  have key := ext_hom2 (L := L) (S' : Set F') hS' (ψ.comp q.toRingHom) (q.toRingHom.comp s'.σ.toRingHom)
    (fun c => ?_) (fun x' hx' => ?_)
  · exact congrArg (fun f : F' →+* L => f x) key
  · show ψ (q (algebraMap Ω F' c)) = q (s'.σ (algebraMap Ω F' c))
    rw [q.commutes, hs' c, q.commutes]; exact hσc c
  · show ψ (q x') = q (s'.σ x')
    rw [hJ' x' hx', ← hr x', hom_aeval ψ sK hψK α hψα]
    congr 1
    ext n
    rw [coeff_map]
    exact congrArg Subtype.val (fixc (r x') (fun m hm => Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨x', hx', Finset.mem_image_of_mem _ hm⟩)) n)

end PadicSections.G.CorrespondenceAutomorphismExtension
