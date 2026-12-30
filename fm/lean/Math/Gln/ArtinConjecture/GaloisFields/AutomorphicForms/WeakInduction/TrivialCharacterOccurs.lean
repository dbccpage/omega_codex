import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakInduction.SplitPrimesCharacter
import Gln.ArtinConjecture.GaloisFields.Assembly.BaseChange.SolvableCase
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeakInductionTransitivity
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate
open LocalCorrespondence (lf WD)
open DworkFamily.St (Fld)

variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (H : ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.CorrespondenceInputs a ε r)
include H

theorem near_iff_of_near {f g h : RamanujanSelberg.Form ℚ} (hfg : ArtinGalois.Pair.Near f g) : ArtinGalois.Pair.Near f h ↔ ArtinGalois.Pair.Near g h :=
  ⟨fun e => ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.ae_trans (ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.ae_symm hfg) e, fun e => ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.ae_trans hfg e⟩

theorem triv_exists {k' : Fld} [NumberField k'] (d : ℕ) (hd : 0 < d) (α : Fin d → RamanujanSelberg.Form ℚ) (u : RamanujanSelberg.Form k')
    (hα : ∀ j, ArtinGalois.InducedDatumApproximation.FinChar (α j) ∧ EqAtAlmostAllPlaces (res k' (cuspFormDatum (α j))) 1) (hu1 : EqAtAlmostAllPlaces (cuspFormDatum u) 1)
    (hsum : EqAtAlmostAllPlaces (fun v m => ∑ j, cuspFormDatum (α j) v m) (ind ℚ (cuspFormDatum u))) : ∃ j, EqAtAlmostAllPlaces (cuspFormDatum (α j)) 1 := by
  let f := α ⟨0, hd⟩
  have hf := (hα ⟨0, hd⟩).1
  have := fun k => (H.base.tw ℚ).1 f (α k) hf.2.1 (hα k).1.2.1 (hα k).1.1
  choose t ht using this
  have hdat : EqAtAlmostAllPlaces (fun v m => ∑ k, cuspFormDatum (t k) v m) (fun v m => ∑ k, cuspFormDatum (α k) v m) := by
    have hp := (H.base.adj ℚ k').2.2.2.1
    have h1 := eventually_all.2 fun k => (ht k).2.2
    have h2 : EqAtAlmostAllPlaces (ind ℚ (cuspFormDatum u * res k' (cuspFormDatum f))) (ind ℚ (cuspFormDatum u)) := by
      refine ArtinGaloisProofs.SolvableBaseChangeClauses.ae_ind ?_
      filter_upwards [(hα ⟨0, hd⟩).2] with w hw m hm
      have := hw m hm
      simp only [Pi.one_apply] at this
      change cuspFormDatum u w m * res k' (cuspFormDatum (α ⟨0, hd⟩)) w m = cuspFormDatum u w m
      rw [this, mul_one]
    filter_upwards [h1, hsum, h2] with v e1 e2 e3 m hm
    rw [Finset.sum_congr rfl fun k _ => e1 k m hm]
    simp only [Pi.mul_apply]
    rw [← Finset.mul_sum, e2 m hm, mul_comm, ← hp _ _ v m hm, e3 m hm, ← e2 m hm]
  have stab : ∀ g : RamanujanSelberg.Form ℚ, Sph g.φ → ∀ k, ArtinGalois.Pair.Near g (t k) → ∃ k', ArtinGalois.Pair.Near g (α k') := by
    intro g hg k hk
    have e := ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.sum_eq_of_ae_eq_of_near_invariant H.base.smo t α (fun k => (ht k).1) (fun k => (hα k).1.2.1) hdat
      (fun x => if ArtinGalois.Pair.Near x g then (1 : ℂ) else 0) (fun a b _ _ hab => by
        simp only [near_iff_of_near H hab])
    simp only [Finset.sum_boole, Nat.cast_inj] at e
    have hk' : k ∈ Finset.univ.filter (fun i => ArtinGalois.Pair.Near (t i) g) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.ae_symm hk⟩
    have hpos : 0 < (Finset.univ.filter (fun i => ArtinGalois.Pair.Near (α i) g)).card := by
      rw [← e]; exact Finset.card_pos.2 ⟨k, hk'⟩
    obtain ⟨k', hk''⟩ := Finset.card_pos.1 hpos
    exact ⟨k', ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.ae_symm (Finset.mem_filter.1 hk'').2⟩
  have pw : ∀ n : ℕ, ∃ g : RamanujanSelberg.Form ℚ, Sph g.φ ∧ EqAtAlmostAllPlaces (cuspFormDatum g) (cuspFormDatum f ^ (n + 1)) ∧ ∃ k, ArtinGalois.Pair.Near g (α k) := by
    intro n
    induction n with
    | zero => exact ⟨f, hf.2.1, Eventually.of_forall fun _ _ _ => by simp, ⟨0, hd⟩,
        Eventually.of_forall fun _ _ _ => rfl⟩
    | succ n ih =>
      obtain ⟨g, hg, hgd, k, hk⟩ := ih
      obtain ⟨g', hg', -, hg'd⟩ := (H.base.tw ℚ).1 g f hg hf.2.1 hf.1
      refine ⟨g', hg', ?_, stab g' hg' k ?_⟩
      · filter_upwards [hg'd, hgd] with v e1 e2 m hm
        rw [e1 m hm]
        simp only [Pi.mul_apply, Pi.pow_apply] at e2 ⊢
        rw [e2 m hm]
        ring
      · filter_upwards [hg'd, hk, (ht k).2.2] with v e1 e2 e3 m hm
        rw [e1 m hm, e3 m hm]
        simp only [Pi.mul_apply]
        rw [e2 m hm, mul_comm]
  obtain ⟨M, hM, hMd⟩ := hf.2.2
  obtain ⟨g, -, hgd, k, hk⟩ := pw (M - 1)
  rw [Nat.sub_add_cancel hM] at hgd
  exact ⟨k, ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.ae_trans (ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.ae_symm hk) (ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.ae_trans hgd hMd)⟩

end ArtinGaloisProofs.WeakInductionTransitivity
