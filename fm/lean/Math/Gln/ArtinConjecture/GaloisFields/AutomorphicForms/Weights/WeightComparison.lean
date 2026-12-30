import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Weights.LongestElement
import Gln.ArtinConjecture.GaloisFields.RealGroups.InfinitesimalCharacterStep.ArchimedeanParameter
import Gln.ArtinConjecture.GaloisFields.RealGroups.InfinitesimalCharacterStep.StepFromParameters
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpanOfForm.CuspidalRepresentation
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Rationality.SatakeAndInfinity
set_option autoImplicit false
open NumberField Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeightsAbovePlaces
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.CuspidalOccurrence
open DworkFamily.St (Fld Qb Zb Ql)
variable {B : Base} {D : Datum B}

theorem restrict_padicEmbedding_conjugate (τ : D.K →+* ℂ) : rs D.hFK (pe (ComplexEmbedding.conjugate τ) : D.K →+* Ql B.p) = rs D.hFK (pe τ) := by
  refine RingHom.ext fun x => ?_
  show B.iC.symm (starRingEnd ℂ (τ _)) = B.iC.symm (τ _)
  congr 1
  have h : ComplexEmbedding.IsReal (τ.comp (IntermediateField.inclusion D.hFK).toRingHom) :=
    InfinitePlace.isReal_mk_iff.1 (IsTotallyReal.isReal _)
  exact RingHom.congr_fun h x

theorem above_or_above_conjugate (τ : D.K →+* ℂ) :
    D.Above (pe τ) (rs D.hFK (pe τ)) ∨ D.Above (pe (ComplexEmbedding.conjugate τ)) (rs D.hFK (pe τ)) := by
  rcases ArtinGaloisProofs.DescentRationality.above_or (D := D) τ with ⟨t, ht⟩ | ⟨t, ht⟩
  · exact .inl ⟨rfl, ht.2⟩
  · exact .inr ⟨restrict_padicEmbedding_conjugate τ, ht.2⟩

theorem not_above_and_above_conjugate (τ : D.K →+* ℂ) (t t' : D.F →+* Ql B.p) (h : D.Above (pe τ) t)
    (h' : D.Above (pe (ComplexEmbedding.conjugate τ)) t') : False := by
  let e0 := τ.comp (IntermediateField.inclusion D.hEK).toRingHom
  have hc : ComplexEmbedding.IsReal e0 := RingHom.ext fun x => by
    have := congrArg B.iC (RingHom.congr_fun (h'.2.trans h.2.symm) x)
    simp [rs, pe] at this
    simpa [e0] using this
  exact InfinitePlace.not_isReal_of_mk_isComplex (IsTotallyComplex.isComplex _) hc

theorem tc : IsTotallyComplex D.K := ⟨fun w => InfinitePlace.isComplex_iff.2 fun hr => by
  rcases above_or_above_conjugate (D := D) w.embedding with h | h
  · exact not_above_and_above_conjugate _ _ _ h (by rw [show ComplexEmbedding.conjugate w.embedding = w.embedding from hr]; exact h)
  · exact not_above_and_above_conjugate _ _ _ (by rw [show ComplexEmbedding.conjugate w.embedding = w.embedding from hr] at h; exact h) h⟩

theorem sph_cast {K : Fld} [NumberField K] {n m : ℕ} (h : n = m) {φ : RamanujanSelberg.G K n → ℂ} (hs : Sph φ) :
    Sph (h ▸ φ) := by
  subst h
  exact hs

theorem rho_rev (B : Base) (D : Datum B) (i : Fin D.N) : (AutomorphicRepresentationsGL.rhoB D.N i) = (B.b : ℂ) - (i.val : ℂ) := by
  have h0 : D.N = 2 * B.b + 1 := B.hp
  have : (D.N : ℂ) = 2 * B.b + 1 := by rw [h0]; push_cast; ring
  rw [AutomorphicRepresentationsGL.rhoB, this]; ring

theorem wt_cusp {lam : RegularWeightTuple D} {V : Type} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
    (wt : (D.K →+* ℂ) → Fin D.N → ℤ) (hS : SigOfV D lam σ) (hW : ArtinGalois.RCt.IsWt wt σ) (φ : RamanujanSelberg.G D.K D.N → ℂ)
    (Pi : AutomorphicRepresentationsGL.Cusp D.K (Fin D.N)) (hsph : Sph φ) (hwt : HasWt lam φ) (hPi : PiOf D φ Pi) : Pi.Wt wt := by
  haveI := tc (D := D)
  obtain ⟨l, el, rfl, hl⟩ := hW
  have ha := wt_eq σ hS el hl
  intro τ
  refine ⟨l.anti τ, ?_⟩
  rw [ha]
  have hN : 0 < D.N := by show 0 < B.p; exact B.fp.out.pos
  obtain ⟨e, hE⟩ := RamanujanSelberg.exists_adelicModelComparison D.K D.N
  have hφ : ∀ᶠ v in cofinite, RamanujanSelberg.Sat v φ (RamanujanSelberg.satR Pi v) := by
    filter_upwards [hsph] with v ⟨a, hv⟩
    rw [(hPi.2 v a hv).1]; exact hv
  have h1 := ArtinGaloisProofs.FormToCuspidalRepresentation.mem_cuspidal_of_mem_spanOfForm e hE hN Pi hPi.1 φ hφ
  let w := InfinitePlace.mk τ
  have hw : w.IsComplex := IsTotallyComplex.isComplex _
  let t := rs D.hFK (pe τ : D.K →+* Ql B.p)
  have pos : ∀ P, ArtinGalois.Aut.HasComplexLocalParameter w hw φ P → P = Pi.parC ⟨w, hw⟩ := fun P hP => ArtinGaloisProofs.StepInfinitesimalCharacter.eq_parC_of_parC e hE h1 w hw P hP
  by_cases hA : D.Above (pe τ) t
  · have hm : ∀ a, mW lam τ a = lam.l t a.rev := fun a => by simp only [mW]; rw [if_pos hA]
    have goal : ∀ S : Multiset ℂ, S = Finset.univ.val.map (fun i => ((lam.a t i : ℤ) : ℂ)) →
        S = Finset.univ.val.map fun i => -((mW lam τ i : ℂ) + AutomorphicRepresentationsGL.rhoB D.N i) := fun S hS => by
      rw [hS]
      conv_lhs => rw [← Multiset.map_univ_val_equiv Fin.revPerm, Multiset.map_map]
      refine Multiset.map_congr rfl fun i _ => ?_
      have : (i.rev.val : ℤ) = 2 * B.b - i.val := by
        have := Fin.val_rev i; have : D.N = 2 * B.b + 1 := B.hp; have := i.isLt; omega
      simp only [Function.comp_apply, Fin.revPerm_apply, hm, rho_rev, RegularWeightTuple.a, this]
      push_cast; ring
    refine goal _ ?_
    by_cases hτ : τ = w.embedding
    · rw [ArtinGaloisProofs.StepInfinitesimalCharacter.inf_emb Pi w hw τ rfl hτ, ← pos _ ((hwt w hw t).1 (hτ ▸ hA))]
      simp only [parOf, AutomorphicRepresentationsGL.pz, Multiset.map_map]
      exact Multiset.map_congr rfl fun i _ => by simp only [Function.comp_apply]; push_cast; ring
    · have hc : τ = ComplexEmbedding.conjugate w.embedding := by
        rcases InfinitePlace.mk_eq_iff.1 (InfinitePlace.mk_embedding w) with h | h
        · exact absurd h.symm hτ
        · exact h.symm
      rw [ArtinGaloisProofs.StepInfinitesimalCharacter.inf_conj Pi w hw τ rfl hτ, ← pos _ ((hwt w hw t).2 (hc ▸ hA))]
      simp only [parOf, AutomorphicRepresentationsGL.antiholomorphicExponents, Multiset.map_map]
      exact Multiset.map_congr rfl fun i _ => by simp only [Function.comp_apply]; push_cast; ring
  · have hB : D.Above (pe (ComplexEmbedding.conjugate τ)) t := (above_or_above_conjugate τ).resolve_left hA
    have hm : ∀ a, mW lam τ a = -lam.l t a := fun a => by simp only [mW]; rw [if_neg hA]
    have goal : ∀ S : Multiset ℂ, S = Finset.univ.val.map (fun i => -((lam.a t i : ℤ) : ℂ)) →
        S = Finset.univ.val.map fun i => -((mW lam τ i : ℂ) + AutomorphicRepresentationsGL.rhoB D.N i) := fun S hS => by
      rw [hS]
      refine Multiset.map_congr rfl fun i _ => ?_
      simp only [hm, rho_rev, RegularWeightTuple.a]
      push_cast; ring
    refine goal _ ?_
    by_cases hτ : τ = w.embedding
    · rw [ArtinGaloisProofs.StepInfinitesimalCharacter.inf_emb Pi w hw τ rfl hτ, ← pos _ ((hwt w hw t).2 (hτ ▸ hB))]
      simp only [parOf, AutomorphicRepresentationsGL.pz, Multiset.map_map]
      exact Multiset.map_congr rfl fun i _ => by simp only [Function.comp_apply]; push_cast; ring
    · have hc : ComplexEmbedding.conjugate τ = w.embedding := by
        rcases InfinitePlace.mk_eq_iff.1 (InfinitePlace.mk_embedding w) with h | h
        · exact absurd h.symm hτ
        · rw [← h]; exact star_star w.embedding
      rw [ArtinGaloisProofs.StepInfinitesimalCharacter.inf_conj Pi w hw τ rfl hτ, ← pos _ ((hwt w hw t).1 (hc ▸ hB))]
      simp only [parOf, AutomorphicRepresentationsGL.antiholomorphicExponents, Multiset.map_map]
      exact Multiset.map_congr rfl fun i _ => by simp only [Function.comp_apply]; push_cast; ring

end ArtinGaloisProofs.WeightsAbovePlaces

theorem ArtinGalois.CuspidalOccurrence.cuspFormWeightCompatibility_holds : ArtinGalois.CuspidalOccurrence.CuspFormWeightCompatibility := by
  unfold ArtinGalois.CuspidalOccurrence.CuspFormWeightCompatibility
  intro B D lam V _ _ σ wt hS hW f hn Pi hsph hwt hPi
  refine ArtinGaloisProofs.WeightsAbovePlaces.wt_cusp σ wt hS hW _ Pi ?_ hwt hPi
  exact ArtinGaloisProofs.WeightsAbovePlaces.sph_cast hn hsph
