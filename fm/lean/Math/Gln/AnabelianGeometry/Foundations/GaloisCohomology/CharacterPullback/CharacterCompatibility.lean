import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.CharacterPullback.AutomorphismLift
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.CharacterPullback.KernelSubgroup
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.CharacterPullback.InertiaFixesRoot

noncomputable section

namespace PadicSections
namespace G
namespace LFunctionModPrime

open HE KummerReductionSourceData

section

variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] {c : F} {K' : Type} [Field K']
  {K'' : IntermediateField K' (Cl K')}
  (th : GK K' →* (MaximalSolvablePrimeToPExtension₂ p c ≃ₐ[RatFunc F] MaximalSolvablePrimeToPExtension₂ p c)) (j : Cl (RatFunc F) → Cl K')

theorem galois_apply_mem_kSet {K : Type} [Field K] (g : GK K) {x : Cl K} (hx : x ∈ kSet (K := K) p) :
    g x ∈ kSet (K := K) p := by
  obtain ⟨m, hm, hxm⟩ := hx
  exact ⟨m, hm, by rw [← map_pow, hxm]⟩

theorem pullbackConstIso_const (hj : ConstIso p j)
    (hjth : ∀ g (x : MaximalSolvablePrimeToPExtension₂ p c), (x : Cl (RatFunc F)) ∈ kSet (K := RatFunc F) p → j (th g x) = g (j x))
    (g : Cl K' ≃ₐ[K''] Cl K') :
    (∀ x ∈ kO (Cl K') p, g x = x) ↔
      ∀ x ∈ kO (Cl (RatFunc F)) p, LiftNormalToClosure (th (RestrictScalarsGaloisHom₂ K'' g)) x = x := by
  constructor
  · intro hg x hx
    have hxM : x ∈ MaximalSolvablePrimeToPExtension₂ p c := characterPullback_forall_mem_kSet c x hx
    have e1 := liftNormalToClosure_apply (th (RestrictScalarsGaloisHom₂ K'' g)) ⟨x, hxM⟩
    have ht : LiftNormalToClosure (th (RestrictScalarsGaloisHom₂ K'' g)) x ∈ kSet (K := RatFunc F) p :=
      galois_apply_mem_kSet _ hx
    refine hj.1.2.1 ht hx ?_
    rw [show x = ((⟨x, hxM⟩ : MaximalSolvablePrimeToPExtension₂ p c) : Cl (RatFunc F)) from rfl, e1,
      hjth _ ⟨x, hxM⟩ hx, restrictScalarsGaloisHom₂_apply]
    exact hg _ (hj.1.1 hx)
  · intro hg x hx
    obtain ⟨x', hx', rfl⟩ := hj.1.2.2 hx
    have hxM : x' ∈ MaximalSolvablePrimeToPExtension₂ p c := characterPullback_forall_mem_kSet c x' hx'
    have e1 := liftNormalToClosure_apply (th (RestrictScalarsGaloisHom₂ K'' g)) ⟨x', hxM⟩
    have := hjth (RestrictScalarsGaloisHom₂ K'' g) ⟨x', hxM⟩ hx'
    rw [restrictScalarsGaloisHom₂_apply] at this
    rw [← this]
    show j ((th (RestrictScalarsGaloisHom₂ K'' g) ⟨x', hxM⟩ : MaximalSolvablePrimeToPExtension₂ p c) : Cl (RatFunc F)) = j x'
    rw [← e1]
    exact congrArg j (hg x' hx')

theorem pullback_fixes_generator_and_constants (hj : ConstIso p j)
    (hjth : ∀ g (x : MaximalSolvablePrimeToPExtension₂ p c), (x : Cl (RatFunc F)) ∈ kSet (K := RatFunc F) p → j (th g x) = g (j x))
    (yF : MaximalSolvablePrimeToPExtension₂ p c) (yU : Cl K') {N : ℕ} (hNp : ¬ p ∣ N) (hyF0 : (yF : Cl (RatFunc F)) ≠ 0)
    {b : RatFunc F} (hyFN : (yF : Cl (RatFunc F)) ^ N = algebraMap (RatFunc F) (Cl (RatFunc F)) b)
    (hyU0 : yU ≠ 0)
    (hrel : ∀ g ∈ K''.fixingSubgroup, j ((th g yF : Cl (RatFunc F)) / yF) = g yU / yU)
    (g : Cl K' ≃ₐ[K''] Cl K') :
    FixesGeneratorAndConstants p yU g ↔ FixesGeneratorAndConstants p (yF : Cl (RatFunc F)) (LiftNormalToClosure (th (RestrictScalarsGaloisHom₂ K'' g))) := by
  have hp : p.Prime := Fact.out
  have hc := pullbackConstIso_const th j hj hjth g
  have hr := hrel _ (restrictScalarsGaloisHom₂_mem K'' g)
  rw [restrictScalarsGaloisHom₂_apply] at hr
  have e1 := liftNormalToClosure_apply (th (RestrictScalarsGaloisHom₂ K'' g)) yF
  have hρ : ((th (RestrictScalarsGaloisHom₂ K'' g) yF : MaximalSolvablePrimeToPExtension₂ p c) : Cl (RatFunc F)) / yF ∈ kSet (K := RatFunc F) p := by
    rw [← e1]; exact (apply_div_root_mem_kSet hp hNp hyF0 hyFN _).1
  have h1 : (1 : Cl (RatFunc F)) ∈ kSet (K := RatFunc F) p := ConstantsRootsOfUnity.kSet_one p
  constructor
  · rintro ⟨hy, hk⟩
    refine ⟨?_, hc.1 hk⟩
    rw [e1]
    have : j (((th (RestrictScalarsGaloisHom₂ K'' g) yF : MaximalSolvablePrimeToPExtension₂ p c) : Cl (RatFunc F)) / yF) = j 1 := by
      rw [hr, hy, div_self hyU0, hj.2.1]
    exact (div_eq_one_iff_eq hyF0).1 (hj.1.2.1 hρ h1 this)
  · rintro ⟨hy, hk⟩
    refine ⟨?_, hc.2 hk⟩
    rw [e1] at hy
    rw [hy, div_self hyF0, hj.2.1] at hr
    exact (div_eq_one_iff_eq hyU0).1 hr.symm

theorem chi_liftNormalToClosure_eq {kk : Type} [Field kk] (om : TeichmullerMapData kk p) {Q l : ℕ}
    (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) →+* ZMod l) (epU : Cl K' → AlgebraicClosure kk)
    (yF : MaximalSolvablePrimeToPExtension₂ p c) (yU : Cl K')
    (hrel : ∀ g ∈ K''.fixingSubgroup, j ((th g yF : Cl (RatFunc F)) / yF) = g yU / yU)
    (g : Cl K' ≃ₐ[K''] Cl K') :
    chi om io (fun x => epU (j x)) (yF : Cl (RatFunc F)) (LiftNormalToClosure (th (RestrictScalarsGaloisHom₂ K'' g))) =
      chi om io epU yU g := by
  unfold chi
  show ioT io (om.om (epU (j ((LiftNormalToClosure (th (RestrictScalarsGaloisHom₂ K'' g)) (yF : Cl (RatFunc F))) /
    (yF : Cl (RatFunc F)))))) = ioT io (om.om (epU (g yU / yU)))
  rw [liftNormalToClosure_apply, hrel _ (restrictScalarsGaloisHom₂_mem K'' g), restrictScalarsGaloisHom₂_apply]

end

end LFunctionModPrime
end G
end PadicSections
