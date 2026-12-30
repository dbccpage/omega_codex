import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralKernel.ProductSubgroups
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open NumberField Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SpectralMeasureLocalStep

def supp {ι G : Type} [Group G] [DecidableEq G] (S : Finset ι) (T : ι → Finset G) : Finset G :=
  S.biUnion (fun i => (T i).image (·⁻¹))
def coef {ι G : Type} [Group G] [DecidableEq G] (S : Finset ι) (c : ι → ℂ) (T : ι → Finset G) (g : G) : ℂ :=
  ∑ i ∈ S, c i * ∑ t ∈ T i, if t⁻¹ = g then (1 : ℂ) else 0

theorem reidx {ι G M : Type} [AddCommMonoid M] [Module ℂ M] [Group G] [DecidableEq G] (S : Finset ι) (c : ι → ℂ)
    (T : ι → Finset G) (H : G → M) :
    ∑ g ∈ supp S T, coef S c T g • H g = ∑ i ∈ S, c i • ∑ t ∈ T i, H t⁻¹ := by
  simp only [supp, coef, Finset.sum_smul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Finset.sum_eq_single t⁻¹ (fun b _ hb => by rw [if_neg (fun e => hb e.symm), mul_zero, zero_smul])
    (fun h => absurd (Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_image_of_mem _ ht⟩) h), if_pos rfl, mul_one]

variable {k : Type} [Field k] [NumberField k] {r : ℕ} {T : Finset (RamanujanSelberg.Pl k)} {w : T}
  {Ks : ∀ v : T, Subgroup (GL (Fin r) (v.1.adicCompletion k))}

theorem mul_mulSingle_mem_placeProductSubgroup_iff {A : Subgroup (GL (Fin r) (w.1.adicCompletion k))} (X : ArtinGalois.AdelicMeasuresSpectralDensities.GT T r)
    (u : GL (Fin r) (w.1.adicCompletion k)) :
    X * Pi.mulSingle w u ∈ PiS w Ks A ↔ X w * u ∈ A ∧ ∀ v, v ≠ w → X v ∈ Ks v := by
  rw [mem_placeProductSubgroup_iff]
  refine and_congr (by simp [Pi.mul_apply]) (forall_congr' fun v => imp_congr_right fun h => ?_)
  simp [Pi.mul_apply, Pi.mulSingle_eq_of_ne h]

theorem mulSingle_mul_mem_placeProductSubgroup_iff {A : Subgroup (GL (Fin r) (w.1.adicCompletion k))} (X : ArtinGalois.AdelicMeasuresSpectralDensities.GT T r)
    (u : GL (Fin r) (w.1.adicCompletion k)) :
    Pi.mulSingle w u * X ∈ PiS w Ks A ↔ u * X w ∈ A ∧ ∀ v, v ≠ w → X v ∈ Ks v := by
  rw [mem_placeProductSubgroup_iff]
  refine and_congr (by simp [Pi.mul_apply]) (forall_congr' fun v => imp_congr_right fun h => ?_)
  simp [Pi.mul_apply, Pi.mulSingle_eq_of_ne h]

theorem core_GT {ψ : AddChar (LocalCorrespondence.lf w.1).K Circle} {σ σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf w.1) r}
    {B : σ.V →ₗ[ℂ] σ'.V →ₗ[ℂ] ℂ} (hB0 : B ≠ 0) (hB : ∀ g a b, B (σ.π g a) (σ'.π g b) = B a b)
    (hK : ∀ v, IsOpen (Ks v : Set (GL (Fin r) (v.1.adicCompletion k))))
    (hKc : ∀ v, IsCompact (Ks v : Set (GL (Fin r) (v.1.adicCompletion k))))
    {K : (ArtinGalois.AdelicMeasuresSpectralDensities.GT T r → ℂ) →ₗ[ℂ] ℂ} (hOK : ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.HasLocalWhittakerProperties T w ψ σ' K)
    (Y : ArtinGalois.AdelicMeasuresSpectralDensities.GT T r) {ι : Type} (S : Finset ι) (c : ι → ℂ) (g : ι → (LocalCorrespondence.lf w.1).G r)
    (hc : ∀ a ∈ SymplecticTransfer.LB.fx σ.π (Ks w), ∑ i ∈ S, c i • σ.π (g i) a = 0) :
    ∑ i ∈ S, c i * K (ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.leftCosetIndicator (PiS w Ks (Ks w)) (Y * Pi.mulSingle w (g i))) = 0 := by
  obtain ⟨V2, ho2, hc2, -, hconj⟩ := CyclicBaseChange.E.FreeActionSection.conj_small (G := (LocalCorrespondence.lf w.1).G r)
    (fun U hU => small_sub (x := LocalCorrespondence.lf w.1) (n := r) U hU) (hK w)
    (Ω := ((S.image g : Finset _) : Set ((LocalCorrespondence.lf w.1).G r))) (S.image g).finite_toSet.isCompact
  have hrep : ∀ i, ∃ Ti : Finset ((LocalCorrespondence.lf w.1).G r), i ∈ S → (∀ t ∈ Ti, (g i)⁻¹ * t ∈ Ks w) ∧
      (∀ y, (g i)⁻¹ * y ∈ Ks w → ∃ t ∈ Ti, y * t⁻¹ ∈ V2) ∧ (∀ t ∈ Ti, ∀ t' ∈ Ti, t * t'⁻¹ ∈ V2 → t = t') := by
    intro i
    by_cases hi : i ∈ S
    · have hcp : IsCompact {s : (LocalCorrespondence.lf w.1).G r | (g i)⁻¹ * s ∈ Ks w} := by
        have e : {s : (LocalCorrespondence.lf w.1).G r | (g i)⁻¹ * s ∈ Ks w} = (fun s => g i * s) '' (Ks w : Set _) := by
          ext s; constructor
          · intro h; exact ⟨(g i)⁻¹ * s, h, by group⟩
          · rintro ⟨u, hu, rfl⟩; simpa using hu
        rw [e]; exact (hKc w).image (continuous_const_mul (g i))
      obtain ⟨Ti, h1, h2, h3⟩ := exists_rightCoset_representatives ho2 hcp (fun v hv s hs => by
        show (g i)⁻¹ * (v * s) ∈ Ks w
        rw [show (g i)⁻¹ * (v * s) = ((g i)⁻¹ * v * g i) * ((g i)⁻¹ * s) by group]
        exact (Ks w).mul_mem (hconj _ (Finset.mem_image_of_mem g hi) v hv) hs)
      exact ⟨Ti, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨∅, fun h => absurd h hi⟩
  choose Tr hTr using hrep
  have hinv : ∀ z, ∀ u ∈ V2, ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.leftCosetIndicator (PiS w Ks V2) Y (z * Pi.mulSingle w u) =
      ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.leftCosetIndicator (PiS w Ks V2) Y z := fun z u hu => by
    simp only [ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.leftCosetIndicator]
    rw [← mul_assoc]
    refine if_congr ?_ rfl rfl
    rw [mul_mulSingle_mem_placeProductSubgroup_iff, mem_placeProductSubgroup_iff, Subgroup.mul_mem_cancel_right _ hu]
  have hcomb : ∀ y : σ'.V, (∀ u ∈ V2, σ'.π u y = y) → ∑ g' ∈ supp S Tr, coef S c Tr g' • σ'.π g' y = 0 :=
      fun y hy => by
    refine (reidx S c Tr (fun g' => σ'.π g' y)).trans ?_
    exact core_rep hB0 hB (hK w) (hKc w) ho2 hc2 S c g Tr (fun i hi => (hTr i hi).1)
      (fun i hi => (hTr i hi).2.1) (fun i hi => (hTr i hi).2.2)
      (fun i hi v hv => hconj _ (Finset.mem_image_of_mem g hi) v hv) hc y hy
  have key := hOK.2 V2 (ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.leftCosetIndicator (PiS w Ks V2) Y) (supp S Tr) (coef S c Tr) ho2 hc2 (isLocallyConstant_leftCosetIndicator (isOpen_placeProductSubgroup hK ho2) Y)
    (hasCompactSupport_leftCosetIndicator (isCompact_placeProductSubgroup hK hKc ho2 hc2) Y) hinv hcomb
  have hfun : (fun z => ∑ g' ∈ supp S Tr, coef S c Tr g' * ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.leftCosetIndicator (PiS w Ks V2) Y (z * Pi.mulSingle w g')) =
      ∑ i ∈ S, c i • ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.leftCosetIndicator (PiS w Ks (Ks w)) (Y * Pi.mulSingle w (g i)) := by
    funext z
    rw [Finset.sum_apply]
    have e := reidx S c Tr (fun g' => ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.leftCosetIndicator (PiS w Ks V2) Y (z * Pi.mulSingle w g'))
    simp only [smul_eq_mul] at e
    refine e.trans ?_
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Pi.smul_apply, smul_eq_mul]
    congr 1
    simp only [ArtinGalois.AutomorphicHeckeAnalysis.SpectralMeasureDensities.leftCosetIndicator]
    have e1 : ∀ t, Y⁻¹ * (z * Pi.mulSingle w t⁻¹) = (Y⁻¹ * z) * Pi.mulSingle w t⁻¹ := fun t => by rw [mul_assoc]
    have e2 : (Y * Pi.mulSingle w (g i))⁻¹ * z = Pi.mulSingle w (g i)⁻¹ * (Y⁻¹ * z) := by
      rw [mul_inv_rev, mul_assoc, Pi.mulSingle_inv]
    simp only [e1, e2, mul_mulSingle_mem_placeProductSubgroup_iff, mulSingle_mul_mem_placeProductSubgroup_iff]
    by_cases hR : ∀ v, v ≠ w → (Y⁻¹ * z) v ∈ Ks v
    · simp only [iff_true_intro hR, and_true]
      have := sum_rightCosetClass (Ω := {s | (g i)⁻¹ * s ∈ Ks w}) (hTr i hi).1 (hTr i hi).2.1 (hTr i hi).2.2
        (fun v hv s hs => by
          show (g i)⁻¹ * (v * s) ∈ Ks w
          rw [show (g i)⁻¹ * (v * s) = ((g i)⁻¹ * v * g i) * ((g i)⁻¹ * s) by group]
          exact (Ks w).mul_mem (hconj _ (Finset.mem_image_of_mem g hi) v hv) hs)
        (fun _ => (1 : ℂ)) (fun _ _ _ => rfl) ((Y⁻¹ * z) w)
      simp only [Set.mem_ofPred_eq] at this
      rw [← this]
    · simp only [iff_false_intro hR, and_false, if_false, Finset.sum_const_zero]
  rw [hfun, map_sum] at key
  simpa [map_smul, smul_eq_mul] using key

end ArtinGaloisProofs.SpectralMeasureLocalStep
