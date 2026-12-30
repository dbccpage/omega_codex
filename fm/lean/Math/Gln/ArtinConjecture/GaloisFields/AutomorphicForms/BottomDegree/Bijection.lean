import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.BottomDegree.Restriction
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.BottomDegreeCharacterisation
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs

theorem galoisRestrictionToField_eq {B : Base} (D : Datum B) (g : DworkFamily.St.AbsGaloisRat) (gK : D.K →+* D.K)
    (h : ∀ x : D.K, ((gK x : D.K) : DworkFamily.St.Qb) = g (x : DworkFamily.St.Qb)) : galoisRestrictionToField D g = gK := by
  have hs : ∀ x : D.K, ((galoisRestrictionToField D g x : D.K) : DworkFamily.St.Qb) = g (x : DworkFamily.St.Qb) :=
    Classical.epsilon_spec (p := fun gK : D.K →+* D.K => ∀ x : D.K, ((gK x : D.K) : DworkFamily.St.Qb) = g (x : DworkFamily.St.Qb)) ⟨gK, h⟩
  exact RingHom.ext fun x => Subtype.ext ((hs x).trans (h x).symm)

theorem join (hI : CochainMapInjective) (hS : CochainMapSurjective) (hG : CochainsGaloisStable) (hH : CochainHeckeStability) (hR : ResGam') : CBm := by
  intro hP B D hGal j wt V _ _ σ ρi hwt hext U Uw S f A hn hL hSph hReg hInv hSat hGE
  have inj0 : ∀ x ∈ Coch D j ρi U (hn ▸ f.φ) D.β, r0 D j (V := V) x = 0 → x = 0 := fun x hx h0 =>
    hI hP D j wt σ ρi hwt hext U Uw S f A hn hL hSph hReg hSat hGE 0 (Nat.zero_le 1) x hx (fun t => by
      rw [Subsingleton.elim t Fin.elim0, ← r0_apply]; exact h0)
  have inj1 : ∀ x ∈ Coch D j ρi U (hn ▸ f.φ) (D.β + 1), r1 D j (V := V) x = 0 → x = 0 := fun x hx h0 =>
    hI hP D j wt σ ρi hwt hext U Uw S f A hn hL hSph hReg hSat hGE 1 le_rfl x hx (fun t => by
      have ht : t = fun _ => t 0 := funext fun m => by rw [Fin.fin_one_eq_zero m]
      rw [ht, ← r1_apply, h0, LinearMap.zero_apply])
  have surj : ∀ x ∈ Coch D j ρi U (hn ▸ f.φ) (D.β + 1), ∀ t, ∃ y ∈ Coch D j ρi U (hn ▸ f.φ) D.β,
      r0 D j (V := V) y = r1 D j (V := V) x t := fun x hx t => by
    obtain ⟨y, hy, he⟩ := hS hP D j wt σ ρi hwt hext U Uw S f A hn hL hSph hReg hSat hGE x hx t
    exact ⟨y, hy, by rw [r0_apply, r1_apply]; exact he⟩
  obtain ⟨κ, hκ⟩ := exists_kappa _ _ (r0 D j (V := V)) (r1 D j (V := V)) inj0 surj
  refine ⟨κ, spec_injOn _ _ _ _ inj1 κ hκ, fun ω hω => spec_range _ _ _ _ (hκ ω hω), ?_, ?_⟩
  · intro t T1 T0' h1 h0' ω hω
    have hT1 := hH hP D hGal j wt σ ρi hwt hext U Uw S f A hn hL hSph hReg hInv hSat hGE t _ ω (T1 ω) hω (h1 ω hω)
    refine spec_uniq _ (r0 D j (V := V)) inj0 _ _ _ (hκ _ hT1) (spec_lTensor _ (r0 D j (V := V)) _ _ _ T0'
      (fun z hz s hzs => ⟨hH hP D hGal j wt σ ρi hwt hext U Uw S f A hn hL hSph hReg hInv hSat hGE t _ z (T0' z) hz
        (h0' z hz), ?_⟩) (hκ ω hω))
    have e := hzs
    simp only [r0_apply, r1_apply, res] at e ⊢
    funext x
    rw [h0' z hz, h1 ω hω, e]
  · intro g α Ah J ψ hdat gK a hA ω hω
    have hCG := hG D j wt σ ρi hwt hext U Uw S f hn hL hSph hInv g α Ah J ψ hdat gK a hA
    obtain ⟨ε, hε⟩ := hR D hGal j U σ g α Ah J ψ hdat gK a hA
    have hGω := (hCG (D.β + 1)).1 ω hω
    have hrho : torusDualRightAction D g = Module.Dual.transpose (R := ℂ) (GaloisActionOnTorusAlgebra D gK) := by
      unfold torusDualRightAction; rw [galoisRestrictionToField_eq D g gK hA.1]
    rw [hrho]
    refine spec_uniq _ (r0 D j (V := V)) inj0 _ _ _ (hκ _ hGω) (spec_map _ (r0 D j (V := V)) _ _ _ (GaloisActionOnTorusAlgebra D gK) _
      (fun z hz s hzs => ⟨(hCG D.β).1 z hz, ?_⟩) (hκ ω hω))
    have e0 := hε 0 z Fin.elim0
    have e1 := hε 1 ω (fun _ => s)
    have key : res D j 0 z (fun m => GaloisActionOnTorusAlgebra D gK ((Fin.elim0 : Fin 0 → T0 D) m)) =
        res D j 1 ω (fun m => GaloisActionOnTorusAlgebra D gK ((fun _ => s : Fin 1 → T0 D) m)) := by
      rw [Subsingleton.elim (fun m => GaloisActionOnTorusAlgebra D gK ((Fin.elim0 : Fin 0 → T0 D) m)) Fin.elim0]
      rw [r0_apply, r1_apply] at hzs; exact hzs
    rw [r0_apply, r1_apply]
    exact e0.trans ((congrArg (fun F => ε • fun x => J (F (AhA D g a x))) key).trans e1.symm)

end ArtinGaloisProofs.BottomDegreeCharacterisation
