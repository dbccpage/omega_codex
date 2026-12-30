import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.AnalyticRingDefs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ArcExistence.NewtonMethod
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ArcExistence.LeadingForm
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical PowerSeries
open ArtinSoluble ArtinSoluble.CA ArtinAllFields ArtinAllFields.EF
namespace ArtinAllFieldsProofs.ArcExistence
variable {L U : Type} [CommRing L] [CommRing U]

theorem exists_lift (f : L →+* U) {𝔠 : Ideal L} {I 𝔭 : Ideal U} [𝔭.IsPrime] [IsCNL (L ⧸ 𝔠)] (mem : I ≤ 𝔭) (le : 𝔠 ≤ I.comap f)
    (jac : Jacobian (Ideal.quotientMap I f le) (𝔭.map (Ideal.Quotient.mk I))) :
    ∃ v ∉ 𝔭, ∀ {B : Type} [CommRing B] [IsCNL B] [IsDomain B] (z : U →+* B), Function.Surjective z → I ≤ RingHom.ker z → z v ≠ 0 →
      ∀ β : L →+* B⟦X⟧, 𝔠 ≤ RingHom.ker β → (∀ l, PowerSeries.constantCoeff (β l) = z (f l)) →
      ∃ δ : B, δ ≠ 0 ∧ ∃ α : U →+* B⟦X⟧, I ≤ RingHom.ker α ∧ (∀ r, PowerSeries.constantCoeff (α r) = z r) ∧
        ∀ l, α (f l) = PowerSeries.rescale δ (β l) := by
  obtain ⟨a, c, π, e, d, hπ, hC, he, hk, hdet⟩ := jac
  have memiff (x : U) : Ideal.Quotient.mk I x ∈ 𝔭.map (Ideal.Quotient.mk I) ↔ x ∈ 𝔭 := by
    rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker, sup_eq_left.2 mem]
  have pr : (𝔭.map (Ideal.Quotient.mk I)).IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
  have pr' : ((𝔭.map (Ideal.Quotient.mk I)).comap π).IsPrime := Ideal.IsPrime.comap π
  have : IsNoetherianRing (MvPowerSeries (Fin a) (L ⧸ 𝔠) ⧸ Ideal.span (Set.range e)) := inferInstance
  obtain ⟨uk, huk, hclear⟩ := exists_clear (I := Ideal.span (Set.range e)) (𝔭 := (𝔭.map (Ideal.Quotient.mk I)).comap π)
  obtain ⟨v₁, hv₁⟩ := Ideal.Quotient.mk_surjective (π (Matrix.of fun i k => d k (e i)).det)
  obtain ⟨v₂, hv₂⟩ := Ideal.Quotient.mk_surjective (π uk)
  have h₁ : v₁ ∉ 𝔭 := fun h => by
    apply hdet
    have := (memiff v₁).2 h
    rw [hv₁] at this
    rw [← Matrix.det_transpose]; exact this
  have h₂ : v₂ ∉ 𝔭 := fun h => by
    apply huk
    have := (memiff v₂).2 h
    rw [hv₂] at this
    exact this
  refine ⟨v₁ * v₂, fun h => (‹𝔭.IsPrime›.mem_or_mem h).elim h₁ h₂, fun {B} _ _ _ z hz hI hv β hβ hcc => ?_⟩
  rw [map_mul, mul_ne_zero_iff] at hv
  let zI : U ⧸ I →+* B := Ideal.Quotient.lift I z hI
  let zB := zI.comp π
  have hzB : Function.Surjective zB := (Ideal.Quotient.lift_surjective_of_surjective I hI hz).comp hπ
  let βb : L ⧸ 𝔠 →+* B⟦X⟧ := Ideal.Quotient.lift 𝔠 β hβ
  have zC (l) : zB (MvPowerSeries.C (Ideal.Quotient.mk 𝔠 l)) = z (f l) := by
    have := RingHom.congr_fun hC (Ideal.Quotient.mk 𝔠 l)
    simp only [RingHom.comp_apply] at this
    simp [zB, zI, this]; rfl
  obtain ⟨ψ, hψe, hψC, hψ0⟩ := exists_arc_rescale_of_newton e d zB hzB (δ := zB (Matrix.of fun i k => d i (e k)).det) rfl (fun k => by simp [zB, he])
    βb (fun l => by
      obtain ⟨l, rfl⟩ := Ideal.Quotient.mk_surjective l
      rw [zC]; exact hcc l)
  have hδ : zB (Matrix.of fun i k => d i (e k)).det ≠ 0 := by
    rw [← Matrix.det_transpose]
    show zI (π (Matrix.of fun i k => d k (e i)).det) ≠ 0
    rw [← hv₁]; exact hv.1
  have := isCompleteNoetherianLocal_powerSeries B
  have hker : RingHom.ker π ≤ RingHom.ker ψ := fun r hr => by
    have h := hclear r (hk hr)
    have h0 : ψ (uk * r) = 0 := by
      have : Ideal.span (Set.range e) ≤ RingHom.ker ψ := Ideal.span_le.2 (Set.range_subset_iff.2 hψe)
      exact this h
    rw [map_mul, mul_eq_zero] at h0
    refine h0.resolve_left fun h' => hv.2 ?_
    have := hψ0 uk
    rw [h', map_zero] at this
    have e2 : zB uk = z v₂ := by show zI (π uk) = z v₂; rw [← hv₂]; rfl
    rw [← e2, ← this]
  let αI : U ⧸ I →+* B⟦X⟧ := RingHom.liftOfSurjective π hπ ⟨ψ, hker⟩
  have hαI (r) : αI (π r) = ψ r := RingHom.liftOfRightInverse_comp_apply _ _ _ _ r
  refine ⟨_, pow_ne_zero 2 hδ, αI.comp (Ideal.Quotient.mk I), fun r hr => ?_, fun r => ?_, fun l => ?_⟩
  · rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 hr, map_zero]
  · obtain ⟨s, hs⟩ := hπ (Ideal.Quotient.mk I r)
    rw [RingHom.comp_apply, ← hs, hαI, hψ0]
    show zI (π s) = z r
    rw [hs]; rfl
  · have := RingHom.congr_fun hC (Ideal.Quotient.mk 𝔠 l)
    simp only [RingHom.comp_apply, Ideal.quotientMap_mk] at this
    rw [RingHom.comp_apply, ← this, hαI, hψC]; rfl

end ArtinAllFieldsProofs.ArcExistence
