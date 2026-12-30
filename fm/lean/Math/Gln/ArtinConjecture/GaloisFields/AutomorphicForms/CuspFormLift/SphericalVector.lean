import Gln.ArtinConjecture.GaloisFields.Statements.PairingFiniteness.LiftPieces
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspFormLift.ElementarySymmetric
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilGroupEmbedding
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.PolynomialRoots
import Gln.Functoriality.SmallRank.PadicGroups.JacquetExponents.Converse
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.AlmostSquareIntegrable
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.FiniteVectors
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.UnipotentRadical
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
import Gln.Functoriality.SmallRank.Assembly.CuspForms.FunctionsAndRepresentations
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.CompactAveraging
import Gln.Functoriality.SmallRank.RealGroups.Capelli.SmoothFamilies
import Gln.Functoriality.SmallRank.RealGroups.Capelli.KFiniteVectors
import Gln.Functoriality.SmallRank.RealGroups.Capelli.AdjointVector
import Gln.Functoriality.SmallRank.RealGroups.Capelli.Determinant
import Gln.Functoriality.SmallRank.RealGroups.Capelli.Eigenfunctional
import Gln.Functoriality.SmallRank.RealGroups.Capelli.IntegrationByParts
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Automorphy.Uniqueness
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConductorOnSupport.Reduction
set_option autoImplicit false
open NumberField Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ConductorFixedVector
open DworkFamily.St

theorem fix_open {k : Fld} [NumberField k] {N : ℕ} (Sg : Finset (RamanujanSelberg.Pl k)) (F : RamanujanSelberg.G k N → ℂ)
    (hA : ArtinGalois.AutomorphicHeckeAnalysis.Sp.Adm Sg F) (w : RamanujanSelberg.Pl k) :
    IsOpen {x : GL (Fin N) (w.adicCompletion k) | ∀ g, F (g * RamanujanSelberg.finitePlaceEmbedding w x) = F g} := by
  by_cases hw : w ∈ Sg
  · exact hA.2.2.1 w hw
  let H : Subgroup (GL (Fin N) (w.adicCompletion k)) :=
    { carrier := {x | ∀ g, F (g * RamanujanSelberg.finitePlaceEmbedding w x) = F g}
      one_mem' := fun g => by simp
      mul_mem' := fun {a b} ha hb g => by
        show F (g * RamanujanSelberg.finitePlaceEmbedding w (a * b)) = F g
        rw [map_mul, ← mul_assoc, hb, ha]
      inv_mem' := fun {a} ha g => by
        show F (g * RamanujanSelberg.finitePlaceEmbedding w a⁻¹) = F g
        rw [← ha (g * RamanujanSelberg.finitePlaceEmbedding w a⁻¹), mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] }
  have hle : RamanujanSelberg.KO w N ≤ H := fun x hx g => hA.2.1 w hw x hx g
  exact Subgroup.isOpen_mono hle (RamanujanSelberg.hkL k N w).2.1

theorem fin_vec {k : Fld} [NumberField k] {N : ℕ} (Sg : Finset (RamanujanSelberg.Pl k)) (F : RamanujanSelberg.G k N → ℂ) (hN : 0 < N)
    (hA : ArtinGalois.AutomorphicHeckeAnalysis.Sp.Adm Sg F) (hF : RamanujanSelberg.IsCuspForm F) (π : AutomorphicRepresentationsGL.Cusp k (Fin N)) (hP : ArtinGalois.AutomorphicHeckeAnalysis.PairingFormFiniteness.PairsW F π)
    (w : RamanujanSelberg.Pl k) : ∃ y : (π.loc w).Y, y ≠ 0 ∧
      ∀ x : GL (Fin N) (w.adicCompletion k), (∀ g, F (g * RamanujanSelberg.finitePlaceEmbedding w x) = F g) → (π.loc w).π x y = y := by
  obtain ⟨e, μ, D, hE, hPr, ψ0, hψ0, hne⟩ := hP
  have hCb : RamanujanSelberg.Cb (fun x => F (e.symm x)) := RamanujanSelberg.isoC RamanujanSelberg.isoB k N e _ hE (by simpa using hF)
  obtain ⟨B, hS, hB⟩ := RamanujanSelberg.spec2 k N _ π μ D hN hCb hPr
  have hsym : ∀ (g : RamanujanSelberg.GK k N) x, e.symm (g * AutomorphicRepresentationsGL.finitePlaceEmbeddingGL w x) = e.symm g * RamanujanSelberg.finitePlaceEmbedding w x := fun g x => by
    rw [← (RamanujanSelberg.isoB k N e hE).2.1 w x, map_mul, e.symm_apply_apply]
  have hST : {x | SymplecticTransfer.rt (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL w x) (fun x => F (e.symm x)) = fun x => F (e.symm x)} =
      {x : GL (Fin N) (w.adicCompletion k) | ∀ g, F (g * RamanujanSelberg.finitePlaceEmbedding w x) = F g} := by
    ext x
    constructor
    · intro h g
      have := congrFun h (e g)
      simp only [SymplecticTransfer.rt] at this
      rwa [hsym, e.symm_apply_apply] at this
    · intro h; funext g
      simp only [SymplecticTransfer.rt]
      rw [hsym]; exact h _
  have hop := fix_open Sg F hA w
  rw [← hST] at hop
  obtain ⟨y, hy0, hy⟩ := RamanujanSelberg.finV k N _ π B w hS ⟨ψ0, hψ0, by rw [hB ψ0 hψ0.1]; exact hne⟩ hop
  refine ⟨y, hy0, fun x hx => ?_⟩
  have hx' : SymplecticTransfer.rt (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL w x) (fun x => F (e.symm x)) = fun x => F (e.symm x) := by
    have : x ∈ {x : GL (Fin N) (w.adicCompletion k) | ∀ g, F (g * RamanujanSelberg.finitePlaceEmbedding w x) = F g} := hx
    rw [← hST] at this; exact this
  have h2 := hy (Fin 2) ![1, -1] ![x, 1] (by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, neg_smul, map_one]
    rw [hx']
    simp)
  rw [Fin.sum_univ_two] at h2
  simp at h2
  exact add_neg_eq_zero.1 h2

theorem sph_off {k : Fld} [NumberField k] {N : ℕ} (Sg : Finset (RamanujanSelberg.Pl k)) (F : RamanujanSelberg.G k N → ℂ) (hN : 0 < N)
    (hA : ArtinGalois.AutomorphicHeckeAnalysis.Sp.Adm Sg F) (hF : RamanujanSelberg.IsCuspForm F) (π : AutomorphicRepresentationsGL.Cusp k (Fin N)) (hP : ArtinGalois.AutomorphicHeckeAnalysis.PairingFormFiniteness.PairsW F π) :
    ∀ w ∉ Sg, (π.loc w).Sph := by
  intro w hw
  obtain ⟨y, hy0, hy⟩ := fin_vec Sg F hN hA hF π hP w
  exact ⟨y, hy0, fun x hx => hy x (fun g => hA.2.1 w hw x (by rw [(RamanujanSelberg.hkL k N w).1]; exact hx) g)⟩

theorem sat_eq {k : Fld} [NumberField k] {N : ℕ} (π' : AutomorphicRepresentationsGL.Cusp k (Fin N)) (e : RamanujanSelberg.G k N ≃ₜ* RamanujanSelberg.GK k N)
    (hE : RamanujanSelberg.IsAdelicModelComparison e) (ψ : RamanujanSelberg.GK k N → ℂ) (hψ : ψ ∈ π'.fin) (hne : (fun g => ψ (e g)) ≠ 0)
    (u : RamanujanSelberg.Pl k) (hu : (π'.loc u).Sph) (a : Multiset ℂ) (ha : RamanujanSelberg.Sat u (fun g => ψ (e g)) a) :
    RamanujanSelberg.satR π' u = a := by
  obtain ⟨α, hα⟩ := ((RamanujanSelberg.satakeLocalComponentProperties_holds k N π' u).2.2.1).1 hu
  rw [(RamanujanSelberg.satakeLocalComponentProperties_holds k N π' u).2.2.2 α hα]
  have he : ∀ g x, e (g * RamanujanSelberg.finitePlaceEmbedding u x) = e g * AutomorphicRepresentationsGL.finitePlaceEmbeddingGL u x := fun g x => by
    rw [map_mul, ((RamanujanSelberg.isoB k N e hE).2.1 u x)]
  have hfix : ∀ x ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin N), SymplecticTransfer.rt (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL u x) ψ = ψ := fun x hx => by
    funext y
    obtain ⟨g, rfl⟩ := e.surjective y
    simp only [SymplecticTransfer.rt]
    rw [← he]; exact ha.2.1 x (by rw [(RamanujanSelberg.hkL k N u).1]; exact hx) g
  obtain ⟨ϖ, hϖ⟩ := (RamanujanSelberg.hkL k N u).2.2.1
  obtain ⟨g0, hg0⟩ : ∃ g, ψ (e g) ≠ 0 := by
    by_contra c; push Not at c; exact hne (funext c)
  refine multiset_eq_of_esymm_eq₇ _ _ N (by simp [AutomorphicRepresentationsGL.ms]) ha.1 fun i hi => ?_
  have h1 := RamanujanSelberg.upH RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds k N π' u α hα ψ hψ hfix ϖ hϖ i hi (e g0)
  have h2 := ha.2.2 ϖ hϖ i hi g0
  unfold RamanujanSelberg.hecke at h2
  simp only [he] at h2
  rw [h1] at h2
  have hq : (0 : ℝ) < RamanujanSelberg.q u := by
    unfold RamanujanSelberg.q
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 u.ne_bot)
  have hc : ((Real.sqrt (RamanujanSelberg.q u) : ℝ) : ℂ) ^ (i * (N - i)) ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hq).ne')
  exact mul_left_cancel₀ hc (mul_right_cancel₀ hg0 h2)

end ArtinGaloisProofs.ConductorFixedVector
