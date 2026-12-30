import Gln.ArtinConjecture.GaloisFields.Families.HidaSeparation.PolynomialLimit
import Gln.ArtinConjecture.GaloisFields.Families.HidaSeparation.CharacterContinuity
import Gln.ArtinConjecture.GaloisFields.Families.HidaSeparation.RootLimits
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGaloisProofs.PointSeparation
open ArtinGalois.Fam ArtinGalois.Fam.HidaExistenceSeparation ArtinGalois.Fam.PointSeparation
open DworkFamily.St (Ql)
set_option maxHeartbeats 800000

lemma ev_const : ∀ (d : ℕ) {f : ℕ → ℕ}, (∀ᶠ n in NatHyperfilter₂, f n ≤ d) → ∃ m, ∀ᶠ n in NatHyperfilter₂, f n = m
  | 0, f, h => ⟨0, h.mono fun n hn => by omega⟩
  | d + 1, f, h => by
    by_cases hd : ∀ᶠ n in NatHyperfilter₂, f n = d + 1
    · exact ⟨_, hd⟩
    · have h' : ∀ᶠ n in NatHyperfilter₂, ¬ f n = d + 1 := Ultrafilter.eventually_not.2 hd
      exact ev_const d ((h.and h').mono fun n hn => by omega)

theorem join (hL : MonicPolynomialLimit) (hC : QCont) (hR : QRoots) : ArtinGalois.Fam.PointSeparation.N_join := by
  unfold ArtinGalois.Fam.PointSeparation.N_join
  intro hS
  unfold ArtinGalois.Fam.HidaExistenceSeparation.SeparatingElementExists₄
  intro _ hH h13 h13o hPD B D c 𝔊 φ0 𝓕 b Z hZ Zn hC1 χ y Fs hA hCap
  obtain ⟨s, r, hr, hev, huniq, hsep⟩ := hS hH h13 h13o hPD B D c 𝔊 φ0 𝓕 b Z hZ Zn hC1 χ y Fs hA hCap
  obtain ⟨d, hd⟩ := hC1
  obtain ⟨m, hm⟩ := ev_const d (f := fun n => Module.finrank (WeightIwasawaAlgebra D b.c') (Zn n).Z) (hd.mono fun n hn => hn.2)
  have hmon : ∀ n, (minpoly (WeightIwasawaAlgebra D b.c') ((Zn n).ρ (prT D c n s))).Monic := fun n => by
    have := (Zn n).fin
    exact minpoly.monic (Algebra.IsIntegral.isIntegral _)
  obtain ⟨P, hPm, hPd, hPl⟩ := hL hH.2.2.1 B D c b (fun n => minpoly (WeightIwasawaAlgebra D b.c') ((Zn n).ρ (prT D c n s))) m
    ((hev.and hm).mono fun n hn => ⟨hmon n, hn.1.1.trans hn.2⟩)
  refine ⟨s, P, hPm, ?_, hPl, (hev.and hm).mono fun n hn => ⟨hn.1.1, hPd.trans hn.2.symm⟩, hsep⟩
  rw [Polynomial.hom_eval₂, ← Polynomial.eval_map, ← Polynomial.derivative_map]
  refine hR B.p (fun n => (minpoly (WeightIwasawaAlgebra D b.c') ((Zn n).ρ (prT D c n s))).map (y.comp Z.bB)) (P.map (y.comp Z.bB)) r _
    (hPm.map _) ?_ ?_ hr huniq
  · filter_upwards [hev, hm] with n hn hmn
    refine ⟨(hmon n).map _, ?_, hn.2⟩
    rw [(hmon n).natDegree_map, hPm.natDegree_map, hPd, hn.1, hmn]
  · intro i
    simpa only [Polynomial.coeff_map, RingHom.comp_apply] using
      hC hH B D c 𝔊 φ0 𝓕 b Z hZ χ y Fs hA _ _ (hPl i)

theorem n_join : ArtinGalois.Fam.PointSeparation.N_join := join polynomial_limit_holds character_continuity_holds roots_holds

end ArtinGaloisProofs.PointSeparation
