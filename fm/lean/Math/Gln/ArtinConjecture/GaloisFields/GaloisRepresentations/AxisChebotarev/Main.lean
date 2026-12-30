import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AxisChebotarev.Statements
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AxisChebotarev.ChebotarevAtLevel
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical Pointwise
noncomputable section
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal Ine IsFrob)
open ArtinGalois.Fam

theorem ArtinGalois.Fam.F10_gal.chebotarevAtLevel_holds : ArtinGalois.Fam.F10_gal.ChebotarevAtLevel₂ := ArtinGaloisProofs.F10_gal.chebotarevAtLevel

namespace ArtinGaloisProofs.F10_gal

theorem gal_le {k l : Fld} (h : k ≤ l) {g : AbsGaloisRat} (hg : g ∈ Gal l) : g ∈ Gal k :=
  IntermediateField.fixingSubgroup_le h hg

theorem rn_finite {B : Base} (D : Datum B) (n : ℕ) : (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n : Set (RamanujanSelberg.Pl D.F)).Finite := by
  refine D.S0.finite_toSet.union ?_
  unfold Datum.AuxiliaryPlaceSet₂
  split_ifs
  · exact Set.finite_empty
  · exact Set.finite_range _

theorem join : ArtinGalois.Fam.F10_gal.N_join := by
  intro hT hC
  unfold AxisGaloisImplication
  intro _ hI hO hS h0 h2
  intro B D A c hc L1 L2 l hl hL hev s
  obtain ⟨g, τ, hg, hlim, hτ⟩ := hC hI hO hS h0 h2 B D A c hc L1 L2 l hl hL hev s
  obtain ⟨V, hVo, hV⟩ := hT B D A c hc
  have key : ∀ n, ∃ (w : RamanujanSelberg.Pl D.K) (P : Ideal Zb) (f g' : AbsGaloisRat), Lies P w ∧ IsFrob D.K P f ∧ g' ∈ Gal D.K ∧
      g'⁻¹ * f ∈ V n ∧ ((D.K ≤ L1 n ∧ ArtinGalois.Data.CycExt l (L1 n) (L2 n) ∧ g n ∈ Gal (L1 n) ∧ g n ∉ Gal (L2 n)) →
        g' = g n ∧ ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w ∧ (B.p : Zb) ∉ P ∧ f ∈ Gal (L1 n) ∧ f ∉ Gal (L2 n) ∧
          Ine P ≤ Gal (L2 n)) := by
    intro n
    have hKo : IsOpen (Gal D.K : Set AbsGaloisRat) := IntermediateField.fixingSubgroup_isOpen _
    by_cases h : D.K ≤ L1 n ∧ ArtinGalois.Data.CycExt l (L1 n) (L2 n) ∧ g n ∈ Gal (L1 n) ∧ g n ∉ Gal (L2 n)
    · obtain ⟨hKL, hcyc, hg1, hg2⟩ := h
      haveI : FiniteDimensional ℚ (L2 n) := hcyc.2.1
      have h2o : IsOpen (Gal (L2 n) : Set AbsGaloisRat) := IntermediateField.fixingSubgroup_isOpen _
      have hUo : IsOpen ((V n ⊓ Gal (L2 n) ⊓ Gal D.K : Subgroup AbsGaloisRat) : Set AbsGaloisRat) := by
        simp only [Subgroup.coe_inf]
        exact ((hVo n).inter h2o).inter hKo
      obtain ⟨w, P, f, hZ, hLi, hF, hp, hIne, hgf⟩ := ArtinGaloisProofs.F10_gal.chebotarevAtLevel B D _ hUo inf_le_right (g n)
        (gal_le hKL hg1) _ (rn_finite D n)
      have hgf' := Subgroup.mem_inf.1 hgf
      have hgf'' := Subgroup.mem_inf.1 hgf'.1
      have hf1 : f ∈ Gal (L1 n) := by
        have := mul_mem hg1 (gal_le hcyc.1 hgf''.2)
        simpa using this
      refine ⟨w, P, f, g n, hLi, hF, gal_le hKL hg1, hgf''.1, fun _ => ⟨rfl, hZ, hp, hf1, fun hf2 => hg2 ?_, ?_⟩⟩
      · have := mul_mem hf2 (inv_mem hgf''.2)
        simpa using this
      · exact fun x hx => (Subgroup.mem_inf.1 (Subgroup.mem_inf.1 (hIne hx)).1).2
    · have hUo : IsOpen ((V n ⊓ Gal D.K : Subgroup AbsGaloisRat) : Set AbsGaloisRat) := by
        simp only [Subgroup.coe_inf]
        exact (hVo n).inter hKo
      obtain ⟨w, P, f, -, hLi, hF, -, -, hgf⟩ := ArtinGaloisProofs.F10_gal.chebotarevAtLevel B D _ hUo inf_le_right 1 (one_mem _) ∅
        Set.finite_empty
      exact ⟨w, P, f, 1, hLi, hF, one_mem _, (Subgroup.mem_inf.1 hgf).1, fun h' => absurd h' h⟩
  choose w P f g' hLi hF hg'K hg'V hgood using key
  have hE : ∀ᶠ n in NatHyperfilter₂, D.K ≤ L1 n ∧ ArtinGalois.Data.CycExt l (L1 n) (L2 n) ∧ g n ∈ Gal (L1 n) ∧ g n ∉ Gal (L2 n) :=
    (hev.and hg).mono fun n h => ⟨h.1.1, h.1.2.1, h.2.1, h.2.2⟩
  have hlim' : IsIwasawaUltralimit B.p (fun n => (A.InducedAxisMatrix c (g' n)⁻¹).trace) τ := by
    intro U k
    filter_upwards [hlim U k, hE] with n h1 h2
    rw [(hgood n h2).1]
    exact h1
  refine ⟨w, P, f, τ, ?_, fun n => ⟨hLi n, hF n⟩, ?_, hV g' f τ hg'K hg'V hlim', hτ⟩
  · exact hE.mono fun n h => (hgood n h).2.1
  · exact hE.mono fun n h => ⟨(hgood n h).2.2.1, (hgood n h).2.2.2.1, (hgood n h).2.2.2.2.1, (hgood n h).2.2.2.2.2⟩

end ArtinGaloisProofs.F10_gal

theorem ArtinGalois.Fam.F10_gal.n_join_holds : ArtinGalois.Fam.F10_gal.N_join := ArtinGaloisProofs.F10_gal.join
