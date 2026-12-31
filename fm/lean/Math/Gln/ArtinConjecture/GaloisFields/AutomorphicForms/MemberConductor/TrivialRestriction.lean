import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.MemberConductor.LocalBound
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ExactBaseChange.UnitaryIsobaricSum
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.memCondJ
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (lf WD)

theorem isLocalParameter_transfer (hllc : LocalCorrespondence.LLC) {a ε r a' ε' r'} (h : LocalCorrespondence.IsLocalLanglandsData a ε r) (h' : LocalCorrespondence.IsLocalLanglandsData a' ε' r')
    {F : Type} [Field F] [NumberField F] {n : ℕ} {v : RamanujanSelberg.Pl F} {φ : RamanujanSelberg.G F n → ℂ} {V : WD (lf v) n}
    (hV : HasFiniteLocalParameter r v φ V) : HasFiniteLocalParameter r' v φ V := by
  obtain ⟨σ, hl, hi⟩ := hV
  exact ⟨σ, hl, ArtinGaloisProofs.EpsilonGammaBounds.iso_trans (hllc.2.2.2.2.2.1 a' ε' r' a ε r h' h (lf v) n σ) hi⟩

section place
variable {K K'' : Type} [Field K] [NumberField K] [Field K''] [NumberField K''] [Algebra K K'']

theorem exists_above (u : RamanujanSelberg.Pl K) : ∃ u'' : RamanujanSelberg.Pl K'', u''.under (𝓞 K) = u := by
  obtain ⟨Q, hQm, hQ⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K'') u.asIdeal
  have hne : Q ≠ ⊥ := by
    rintro rfl
    apply u.ne_bot
    rw [hQ.over]
    simp
  refine ⟨⟨Q, hQm.isPrime, hne⟩, ?_⟩
  ext1
  exact hQ.over.symm

theorem ram_pos (u'' : RamanujanSelberg.Pl K'') : 0 < u''.asIdeal.ramificationIdx (𝓞 K) := Ideal.ramificationIdx_pos u''.asIdeal (𝓞 K)

theorem fin_above (P : Finset (RamanujanSelberg.Pl K)) : {u'' : RamanujanSelberg.Pl K'' | u''.under (𝓞 K) ∈ P}.Finite := by
  have : {u'' : RamanujanSelberg.Pl K'' | u''.under (𝓞 K) ∈ P} = ⋃ v ∈ P, {u'' : RamanujanSelberg.Pl K'' | u''.under (𝓞 K) = v} := by
    ext u''; simp
  rw [this]
  exact Set.Finite.biUnion P.finite_toSet fun v _ => RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := K'') v
end place

section self
attribute [-instance] Algebra.id
variable {K : Type} [Field K] [NumberField K] [i : Algebra K K]

theorem under_self (h : ∀ x : K, algebraMap K K x = x) (w : RamanujanSelberg.Pl K) : w.under (𝓞 K) = w := by
  ext1
  ext x
  show algebraMap (𝓞 K) (𝓞 K) x ∈ w.asIdeal ↔ x ∈ w.asIdeal
  have : algebraMap (𝓞 K) (𝓞 K) x = x := RingOfIntegers.ext (h _)
  rw [this]

theorem inertia_self (h : ∀ x : K, algebraMap K K x = x) (w : RamanujanSelberg.Pl K) :
    w.asIdeal.inertiaDeg (𝓞 K) = 1 := by
  have hT : @IsScalarTower K K K i.toSMul i.toSMul i.toSMul :=
    @IsScalarTower.of_algebraMap_eq K K K _ _ _ i i i fun x => by rw [h, h]
  have e := @inertia_tower K K K _ _ _ _ _ _ i i i hT w
  rw [under_self h] at e
  have hp : 0 < w.asIdeal.inertiaDeg (𝓞 K) := Ideal.inertiaDeg_pos w.asIdeal (𝓞 K)
  nlinarith

theorem res_self (h : ∀ x : K, algebraMap K K x = x) (a : Dat K) : res K a = a := by
  funext w m
  simp only [res, under_self h, inertia_self h, one_mul]
end self
end ArtinGaloisProofs.memCondJ
