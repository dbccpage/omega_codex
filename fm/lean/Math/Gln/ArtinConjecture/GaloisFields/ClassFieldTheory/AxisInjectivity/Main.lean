import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AxisInjectivity.Statements
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AxisInjectivity.GaloisMembership
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical Pointwise
noncomputable section
open ArtinGalois.Fam
open DworkFamily.St (Qb Zb Ql AbsGaloisRat Gal Ine Fld)
open LocalCorrespondence (lf)

theorem ArtinGalois.Fam.LocalUnitInjectivity.n_join_holds : ArtinGalois.Fam.LocalUnitInjectivity.N_join := by
  unfold ArtinGalois.Fam.LocalUnitInjectivity.N_join
  intro hL hG hLLC hHk3 hSMO _hWd B D A ar ε r hL' x y hRel s hs hprod v0
  by_contra hfin
  obtain ⟨l, hlc, hlx⟩ := hL B.p D.F v0.1 (ArtinGaloisProofs.LocalUnitInjectivity.p_mem A v0) (x v0) hfin
  obtain ⟨lam, n, hn, hhom, hcont, hanti, hram, h0, h1⟩ := hG B D A hLLC hHk3 hSMO ar ε r hL' v0 l hlc
  obtain ⟨ℓ, hℓ, -⟩ := A.isW.univ lam hhom hcont hanti hram
  simp only [ArtinGalois.Fam.AxisClassFieldTheory.Rel] at hRel
  choose i σ P u g hO hS hG' hI hx hy using hRel
  have hgal : ∀ v, g v ∈ Gal (D.kF ⊔ A.M) := fun v => ArtinGaloisProofs.LocalUnitInjectivity.rel_gal A (hO v) (hS v) (hI v)
  have hsum : ∑ v ∈ s, A.a (g v) = 0 := by
    have e : ∏ v ∈ s, y v = Multiplicative.ofAdd (∑ v ∈ s, A.a (g v)) := by
      simp only [hy, F0.xi, ofAdd_sum]
    rw [e] at hprod
    exact hprod
  have hlsum : ∑ v ∈ s, lam (g v) = 0 := by
    rw [Finset.sum_congr rfl fun v _ => hℓ _ (hgal v), ← map_sum, hsum, map_zero]
  rw [Finset.sum_eq_single_of_mem v0 (hs v0)
    (fun v _ hv => h1 v hv _ _ _ _ _ _ (hO v) (hS v) (hG' v) (hI v) (hx v))] at hlsum
  rw [h0 _ _ _ _ _ _ (hO v0) (hS v0) (hG' v0) (hI v0) (hx v0)] at hlsum
  have ht : Multiplicative.toAdd (l (x v0)) = 0 := by
    rcases smul_eq_zero.1 hlsum with h | h
    · omega
    · exact h
  exact hlx (by simpa using congrArg Multiplicative.ofAdd ht)
