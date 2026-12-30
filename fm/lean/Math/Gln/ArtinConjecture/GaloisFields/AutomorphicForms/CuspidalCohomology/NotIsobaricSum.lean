import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspidalCohomology.GeneralisedEigenspaces
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricEigensystems.RegularAlgebraicForm
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.NewtonUniqueness
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical
open NumberField Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.c1
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut

theorem lsum {α M : Type} [AddCommMonoid M] (l : List α) (f : α → M) :
    ∑ i : Fin l.length, f (l.get i) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons, List.sum_cons, ← ih]; exact Fin.sum_univ_succ _

theorem no_iso (hL1b : ArtinGalois.CuspidalCohomologyInputs.L1b) {B : Base} (D : Datum B) (f : RamanujanSelberg.Form D.K) (hn : f.n = D.N) (hsph : Sph f.φ)
    (S0 : Finset (RamanujanSelberg.Pl D.K)) (A : RamanujanSelberg.Pl D.K → Multiset ℂ) (hsat : ∀ w ∉ S0, RamanujanSelberg.Sat w f.φ (A w))
    (c : RamanujanSelberg.Pl D.K → ℕ → ℂ) (hc : ∀ v ∉ S0, ∀ k ∈ Finset.Icc 1 D.N, c v k = ev D v k (A v)) :
    ¬ ArtinGalois.RCt.IsIsobaricSystem D.N 2 S0 c := by
  rintro ⟨Bi, hcard, hrk, -, hB⟩
  have hA : ∀ v ∉ S0, AutomorphicTensorProduct.satI Bi v = A v := fun v hv => by
    obtain ⟨hs, hev⟩ := hB v hv
    refine ArtinGaloisProofs.l1a.eq_esymm ((ArtinGaloisProofs.l1a.card_satake_eq_rank Bi hs).trans hrk) ((hsat v hv).1.trans hn) fun k hk => ?_
    have h1 := hev k hk
    rw [hc v hv k hk, ArtinGaloisProofs.l1a.ev_eq] at h1
    unfold ArtinGalois.CohomologicalHeckeSystems.ev at h1
    exact (mul_left_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (SymplecticTransfer.residueCard_pos₃ v)))) h1).symm
  choose u x hu hae using fun π : AutomorphicTensorProduct.CF D.K => ArtinGaloisProofs.l1c.unit_sat π
  choose F hF1 hF2 _ using fun π : AutomorphicTensorProduct.CF D.K => RamanujanSelberg.up D.K ⟨(u π).1, (u π).2, hu π⟩
  have hSF : ∀ π, Sph (F π).φ := fun π => by
    filter_upwards [hae π] with v hv
    exact ⟨_, hF2 π v hv.1⟩
  let L := Bi.toList
  let Sb : RamanujanSelberg.RealIsobaricSum D.K := ⟨L.length, fun i => F (L.get i), fun i => x (L.get i)⟩
  refine hL1b D.K f Sb hsph (fun j => hSF _) (by simpa [Sb, L] using hcard) ?_
  have h1 : ∀ᶠ v in cofinite, v ∉ S0 := S0.finite_toSet.eventually_cofinite_notMem
  have h2 : ∀ᶠ v in cofinite, ∀ i : Fin L.length, ((u (L.get i)).f.loc v).Sph ∧
      AutomorphicTensorProduct.sat ((L.get i).f.loc v) = Multiset.map (fun a => a * ((SymplecticTransfer.qv v ^ (-x (L.get i)) : ℝ) : ℂ)) (AutomorphicTensorProduct.sat ((u (L.get i)).f.loc v)) :=
    Filter.eventually_all.2 fun i => hae (L.get i)
  filter_upwards [h1, h2] with v hv hv2 a ha
  have e : a = A v := (ArtinGaloisProofs.WeakTransferDataEquality.sat_eq f ha).symm.trans (ArtinGaloisProofs.WeakTransferDataEquality.sat_eq f (hsat v hv))
  subst e
  refine ⟨fun i => AutomorphicTensorProduct.sat ((u (L.get i)).f.loc v), fun i => hF2 _ v (hv2 i).1, ?_⟩
  rw [← hA v hv]
  calc AutomorphicTensorProduct.satI Bi v = (Bi.map fun π => AutomorphicTensorProduct.sat (π.f.loc v)).sum := rfl
    _ = (L.map fun π => AutomorphicTensorProduct.sat (π.f.loc v)).sum := by
        conv_lhs => rw [← Multiset.coe_toList Bi]
        rw [Multiset.map_coe, Multiset.sum_coe]
    _ = ∑ i : Fin L.length, AutomorphicTensorProduct.sat ((L.get i).f.loc v) := (lsum L _).symm
    _ = _ := Finset.sum_congr rfl fun i _ => (hv2 i).2
end ArtinGaloisProofs.c1
