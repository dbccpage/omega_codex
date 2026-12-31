import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ExactBaseChange.SphericalReplacement
import Gln.ArtinConjecture.GaloisFields.Statements.BrauerInduction.Families
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.QuadraticDescent.UnramifiedParameters
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicBaseChange.FrobeniusEigenvalues
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.BaseChangeExactness
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open LocalCorrespondence (lf WD)

section loc2
variable {x y : LocalCorrespondence.LF} {n : ℕ}

theorem cast_unr {n n' : ℕ} (h : n = n') (V : WD x n) (hV : (h ▸ V : WD x n').Unr) : V.Unr := by
  subst h; exact hV

theorem cast_roots {n n' : ℕ} (h : n = n') (V : WD x n) (Φ : x.W) :
    ((h ▸ V : WD x n').ρ Φ).charpoly.roots = (V.ρ Φ).charpoly.roots := by
  subst h; rfl

theorem unr_res (hLLC : LocalCorrespondence.LLC) (e : LocalCorrespondence.Ext x y) {V : WD x n} {U : WD y n} (h : WD.IsRes e V U) (hV : V.Unr) :
    U.Unr := by
  obtain ⟨X, hN, hρ⟩ := h
  rw [ArtinGaloisProofs.CyclicAdmissibilityWeights.unr_iff] at hV ⊢
  obtain ⟨Φ, hΦ⟩ := (hLLC.2.1.1 y).2.2
  obtain ⟨w0, hi0, -⟩ := hLLC.2.1.2.1 x y e Φ
  refine ⟨?_, fun w' hw' => ?_⟩
  · rw [hV.1, Matrix.mul_zero] at hN
    calc U.N = U.N * X.val * (X⁻¹ : GL (Fin n) ℂ).val := by
          rw [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
      _ = 0 := by rw [hN, Matrix.zero_mul]
  · obtain ⟨w, hw, -⟩ := hLLC.2.1.2.1 x y e w'
    have hd := ArtinGaloisProofs.QuadraticDescentOffP.deg_lin hLLC e hΦ hi0 w' w hw
    rw [hw', neg_zero, zero_mul] at hd
    have h1 := hρ w' w hw
    rw [hV.2 w hd, Matrix.mul_one] at h1
    calc U.ρ w' = U.ρ w' * X.val * (X⁻¹ : GL (Fin n) ℂ).val := by
          rw [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
      _ = 1 := by rw [h1, ← Units.val_mul, mul_inv_cancel, Units.val_one]

end loc2

section fam2
variable {F : Type} [Field F] [NumberField F] {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec}

theorem roots_of_sat (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hNP : ArtinGalois.BaseChangeIntermediate.NearPar) (S : RamanujanSelberg.RealIsobaricSum F) (hU : S.Unitary) (ψ : Fam F)
    (hψ : OfSum r S ψ) (v : RamanujanSelberg.Pl F) (c : Multiset ℂ) (hc : S.HasIsobaricSatakeParameters v c) (Φ : (lf v).W) (hΦ : LocalCorrespondence.LF.deg Φ = -1) :
    (ψ.fin v).Unr ∧ ((ψ.fin v).ρ Φ).charpoly.roots = c := by
  obtain ⟨θ, hθ, hsum, -, -⟩ := hψ
  obtain ⟨b, hb, rfl⟩ := hc
  have hs0 : (fun i => ((S.x i : ℝ) : ℂ)) = 0 := funext fun i => by simp [hU i]
  have h0 := hsum v
  rw [hs0] at h0
  have hi : ∀ i, ((θ i).fin v).Unr ∧ ∀ Φ, LocalCorrespondence.LF.deg Φ = -1 → (((θ i).fin v).ρ Φ).charpoly.roots = b i :=
    fun i => (hNP a ε r hL F (S.f i) (θ i) (hθ i)).2.1 v (b i) (hb i)
  have hunr : (ψ.fin v).Unr := ArtinGaloisProofs.e_comp.sum_unr h0 fun i => (hi i).1
  refine ⟨hunr, ?_⟩
  rw [ArtinGaloisProofs.CyclicAdmissibilityWeights.roots_sum _ _ h0 (fun i => (hi i).1) Φ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(hi i).2 Φ hΦ, hU i]
  simp

end fam2

end ArtinGaloisProofs.BaseChangeExactness
