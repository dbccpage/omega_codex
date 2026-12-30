import Gln.ArtinConjecture.GaloisFields.Statements.SpectralMembers.SplitPeriodLinearity
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalComponents.EigenPartStabilisers
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralKernel.HeckeWordsLinear
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SatakeSeparation

theorem sat_comb {k : Type} [Field k] [NumberField k] {N : ℕ} (v : RamanujanSelberg.Pl k) {ι : Type} (s : Finset ι)
    (c : ι → ℂ) (f : ι → RamanujanSelberg.G k N → ℂ) (a : Multiset ℂ) (ha : a.card = N)
    (hf : ∀ i ∈ s, RamanujanSelberg.Sat v (f i) a) : RamanujanSelberg.Sat v (fun x => ∑ i ∈ s, c i * f i x) a := by
  refine ⟨ha, fun y hy g => ?_, fun ϖ hϖ m hm g => ?_⟩
  · dsimp only
    exact Finset.sum_congr rfl fun i hi => by rw [(hf i hi).2.1 y hy g]
  · rw [ArtinGaloisProofs.SpectralMeasureMeasurability.hecke_lin]
    dsimp only
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(hf i hi).2.2 ϖ hϖ m hm g]
    ring

theorem sat_zero {k : Type} [Field k] [NumberField k] {N : ℕ} (v : RamanujanSelberg.Pl k) (a : Multiset ℂ) (ha : a.card = N) :
    RamanujanSelberg.Sat v (fun _ : RamanujanSelberg.G k N => (0 : ℂ)) a := by
  refine ⟨ha, fun _ _ _ => rfl, fun ϖ hϖ m hm g => ?_⟩
  simp [RamanujanSelberg.hecke]

end ArtinGaloisProofs.SatakeSeparation

open ArtinGalois.AutomorphicHeckeAnalysis.Sp in
theorem ArtinGalois.AutomorphicHeckeAnalysis.ThetaLocalDistinguished.sep_holds : ArtinGalois.AutomorphicHeckeAnalysis.ThetaLocalDistinguished.Sep := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.ThetaLocalDistinguished.Sep
  intro k _ N Sg F J φ a hE u hu l hl j x
  let G : Fin J → RamanujanSelberg.G k N → ℂ := fun j y =>
    ∑ i : Fin l.length, l[i.1].1 * φ j (y * RamanujanSelberg.finitePlaceEmbedding u l[i.1].2)
  have hG : ∀ j y, G j y = (l.map fun p => p.1 * φ j (y * RamanujanSelberg.finitePlaceEmbedding u p.2)).sum := fun j y =>
    Fin.sum_univ_fun_getElem l (fun p => p.1 * φ j (y * RamanujanSelberg.finitePlaceEmbedding u p.2))
  have hsat : ∀ j, ∀ w ∉ Sg, RamanujanSelberg.Sat w (G j) (a j w) := by
    intro j w hw
    have hne : w ≠ u := fun e => hw (e ▸ hu)
    have h1 : ∀ i : Fin l.length, RamanujanSelberg.Sat w (fun y => φ j (y * RamanujanSelberg.finitePlaceEmbedding u l[i.1].2)) (a j w) := fun i =>
      ArtinGaloisProofs.SatakeRightTranslation.satake_rightTranslate_other_place hne (φ j) (a j w) l[i.1].2 (hE.2.2.1 j w hw)
    exact ArtinGaloisProofs.SatakeSeparation.sat_comb w Finset.univ (fun i : Fin l.length => l[i.1].1)
      (fun i y => φ j (y * RamanujanSelberg.finitePlaceEmbedding u l[i.1].2)) (a j w) (hE.2.2.1 j w hw).1 fun i _ => h1 i
  have hsum : ∀ z, ∑ j, G j z = ∑ j, (fun (_ : Fin J) (_ : RamanujanSelberg.G k N) => (0 : ℂ)) j z := by
    intro z
    simp only [Finset.sum_const_zero]
    have e : ∑ j, G j z = ∑ i : Fin l.length, l[i.1].1 * F (z * RamanujanSelberg.finitePlaceEmbedding u l[i.1].2) := by
      simp only [G, hE.1, Finset.mul_sum]
      exact Finset.sum_comm
    rw [e, Fin.sum_univ_fun_getElem l (fun p => p.1 * F (z * RamanujanSelberg.finitePlaceEmbedding u p.2))]
    exact hl z
  have := ArtinGaloisProofs.SpectralFamilyMembership.eig_uniq Sg (fun _ _ => (0 : ℂ)) G a
    (fun j w hw => ArtinGaloisProofs.SatakeSeparation.sat_zero w _ (hE.2.2.1 j w hw).1) hsat hE.2.2.2 hsum j
  rw [← hG]
  exact congrFun this x
