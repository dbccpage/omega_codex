import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.HypothesisReductions
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.HeckeModuleForm
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyComplexes.GaloisStableLevels
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.OpenCompact
import Gln.ArtinConjecture.GaloisFields.Families.InvariantForms.GoodPointsCuspidal
import Gln.ArtinConjecture.GaloisFields.Families.InvariantForms.WeilDeligneDuals
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeilDeligneToral
open ArtinGalois.Fam
open DworkFamily.St (Ql)
open LocalCorrespondence (WD lf)

variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ}

theorem sph_form {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ} (h : IsForm n χ φ) : ArtinGalois.Aut.Sph φ := by
  obtain ⟨-, -, -, -, ⟨ψ, hψ, hne, -⟩, -, -⟩ := h
  by_contra hn
  apply hne
  have he : ArtinGalois.Aut.SatakeSpan φ = ⊥ := by
    rw [ArtinGalois.Aut.SatakeSpan, Submodule.span_eq_bot]
    rintro x ⟨hs, -⟩
    exact absurd hs hn
  rw [he] at hψ
  exact (Submodule.mem_bot ℂ).1 hψ

theorem toral_out (hU : UnrPar) {χ : Arith D} {φ : RamanujanSelberg.G D.K D.N → ℂ} (h : IsForm n χ φ) (w : RamanujanSelberg.Pl D.K)
    (hw : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w) : Toral w φ := by
  obtain ⟨hc, -, -, hun, -, hord, hblk⟩ := h
  intro ar ε r hL V hV
  by_cases h1 : D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w
  · obtain ⟨v, hv, hov⟩ := h1
    by_cases hP : v ∈ D.P
    · by_cases hA : D.AbP w
      · obtain ⟨U, hUs, -⟩ := hord ⟨v, hP⟩ w hov ar ε r hL V V hV (fun _ => rfl) (fun k => absurd hA k)
        exact ⟨U, hUs⟩
      · obtain ⟨U, hUs, -⟩ := hord ⟨v, hP⟩ w hov ar ε r hL V (dual V) hV (fun k => absurd k hA) (fun _ => dual_is V)
        exact ⟨_, sum_of_dual (dual_is V) hUs⟩
    · rcases hv with hv | hv
      · exact absurd ⟨v, ⟨hv, hP⟩, hov⟩ hw
      · have hn : n ≠ 0 := fun e => by simp [Datum.AuxiliaryPlaceSet₂, e] at hv
        simp only [Datum.AuxiliaryPlaceSet₂, hn, if_false, Set.mem_range] at hv
        obtain ⟨i, rfl⟩ := hv
        by_cases hA : PlaceLiesAbove w (D.qt i n)
        · obtain ⟨U, hUs, -⟩ := hblk i w hn hov ar ε r hL V V hV (fun _ => rfl) (fun k => absurd hA k)
          exact ⟨U, hUs⟩
        · obtain ⟨U, hUs, -⟩ := hblk i w hn hov ar ε r hL V (dual V) hV (fun k => absurd k hA) (fun _ => dual_is V)
          exact ⟨_, sum_of_dual (dual_is V) hUs⟩
  · obtain ⟨σ, hσ, hiso⟩ := hV
    obtain ⟨U, hUs, -⟩ := hU _ _ φ w hc (hun w h1) ar ε r hL σ hσ
    exact ⟨U, sum_iso hUs hiso⟩

theorem dim_in (hG : ArtinGalois.CuspidalCohomologyInputs.GenIn) (hU : UnrPar) (hT : TorDim) {φ φ0 : RamanujanSelberg.G D.K D.N → ℂ} (hc : RamanujanSelberg.IsCuspForm φ)
    (hc0 : RamanujanSelberg.IsCuspForm φ0) (w : RamanujanSelberg.Pl D.K) (_hto : Toral w φ0) (hsm : ¬ UnrAt w φ0 → SmallU w φ0)
    (hic : SameInertialClass w φ φ0) {ar : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData ar ε r)
    {σ σ0 : LocalCorrespondence.Irr (lf w) D.N} (hσ : ArtinGalois.Aut.Loc w φ σ) (hσ0 : ArtinGalois.Aut.Loc w φ0 σ0) :
    Module.finrank ℂ (FixedVectorsOfSet σ (Ucg (D := D) w)) ≤ Module.finrank ℂ (FixedVectorsOfSet σ0 (Ucg (D := D) w)) ∧
      (0 < Module.finrank ℂ (FixedVectorsOfSet σ (Ucg (D := D) w)) →
        Module.finrank ℂ (FixedVectorsOfSet σ (Ucg (D := D) w)) = Module.finrank ℂ (FixedVectorsOfSet σ0 (Ucg (D := D) w)) →
        ∃ U : Fin D.N → WD (lf w) 1, WD.IsSum U 0 (r _ D.N σ)) := by
  have hV : ArtinGalois.Aut.HasFiniteLocalParameter r w φ (r _ D.N σ) := ⟨σ, hσ, iso_refl _⟩
  have hV0 : ArtinGalois.Aut.HasFiniteLocalParameter r w φ0 (r _ D.N σ0) := ⟨σ0, hσ0, iso_refl _⟩
  let I : Set (lf w).K := (fun a => baseToCompletion w ((a : 𝓞 D.F) : D.F)) '' (D.nn : Set (𝓞 D.F))
  have hI : ∀ b ∈ I, Valued.v b ≤ 1 := by
    rintro _ ⟨a, -, rfl⟩
    exact HeightOneSpectrum.coe_algebraMap_mem (R := 𝓞 D.K) D.K w
      (RingOfIntegers.mapRingHom (IntermediateField.inclusion D.hFK).toRingHom a)
  have hS : Ucg (D := D) w = PrincipalCongruenceSet₂ (x := lf w) D.N I := by
    ext k
    simp only [Ucg, PrincipalCongruenceSet₂, I, Set.mem_ofPred_eq, Set.exists_mem_image, SetLike.mem_coe]
  obtain ⟨U0, hs0, htr⟩ : ∃ U0 : Fin D.N → WD (lf w) 1, WD.IsSum U0 0 (r _ D.N σ0) ∧
      ∀ (i : Fin D.N) (u : (lf w).Kˣ) (z : ℂ), Valued.v (u : (lf w).K) = 1 →
        (∃ b ∈ I, Valued.v ((u : (lf w).K) - 1) ≤ Valued.v b) →
        (∀ g : (lf w).W, ar (lf w) g = u → (U0 i).ρ g 0 0 = z) → z = 1 := by
    by_cases hu : UnrAt w φ0
    · obtain ⟨a, ψ, hψ, hne, ha⟩ := hu
      obtain ⟨U0, hs0, hun⟩ := hU _ _ φ0 w hc0 ⟨hσ0.1, ψ, hψ, hne, a, ha⟩ ar ε r hL σ0 hσ0
      refine ⟨U0, hs0, fun i u z hv _ hz => ?_⟩
      obtain ⟨g, hg⟩ := (hL.1 (lf w)).1 u
      rw [← hz g hg]
      exact (ArtinGaloisProofs.f42.unr_iff.1 (hun i)).2 g (ArtinGaloisProofs.f42.deg_zero_v hL.1 (by rw [hg]; exact hv))
    · obtain ⟨U0, hs0, htr⟩ := hsm hu ar ε r hL _ hV0
      refine ⟨U0, hs0, fun i u z hv ⟨b, hb, hvb⟩ hz => ?_⟩
      obtain ⟨a, ha, rfl⟩ := hb
      exact htr i u z hv ⟨a, ha, hvb⟩ hz
  rw [hS]
  exact hT (lf w) D.N ar ε r hL σ σ0 (hG _ _ φ w σ hc hσ) (hG _ _ φ0 w σ0 hc0 hσ0) U0 hs0 (hic ar ε r hL _ _ hV hV0) I hI htr

theorem eq_of_prod_eq {ι : Type} (s : Finset ι) (f g : ι → ℕ) (hp : 0 < ∏ i ∈ s, f i) (hle : ∀ i ∈ s, f i ≤ g i)
    (he : ∏ i ∈ s, f i = ∏ i ∈ s, g i) {i : ι} (hi : i ∈ s) : 0 < f i ∧ f i = g i := by
  have hf : ∀ j ∈ s, 0 < f j := fun j hj => Nat.pos_of_ne_zero fun e => hp.ne' (Finset.prod_eq_zero hj e)
  refine ⟨hf i hi, (hle i hi).antisymm (not_lt.1 fun hlt => ?_)⟩
  exact absurd he (Finset.prod_lt_prod₀ hf hle ⟨i, hi, hlt⟩).ne

theorem toral_of (h53 : SpecializedCohomologyLowDegrees) (hG : ArtinGalois.CuspidalCohomologyInputs.GenIn) (hd : FormDim) (hU : UnrPar) (hT : TorDim) : H0_toral := by
  intro B D c W0 C hOK hC n χ χ0 φ φ0 f f0 hμ hμ0 hF hF0 hE hE0 hto hsm hic heq w
  by_cases hw : D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) w
  swap
  · exact toral_out hU hF w hw
  intro ar ε r hL V hV
  obtain ⟨σ', hσ', hiso⟩ := hV
  have hN : D.Neat := hOK.2
  have hS : D.LevelSupportedAwayFromP := hOK.1
  have hs := sph_form hF
  have hs0 := sph_form hF0
  obtain ⟨dd, hdd, hdim⟩ := hd B D hN hS n χ φ hF hs
  obtain ⟨d0, hd0, hdim0⟩ := hd B D hN hS n χ0 φ0 hF0 hs0
  obtain ⟨σ, hσ, hdσ⟩ := hdim
  obtain ⟨σ0, hσ0, hdσ0⟩ := hdim0
  let s : ∀ u : RamanujanSelberg.Pl D.K, LocalCorrespondence.Irr (lf u) D.N := Function.update σ w σ'
  have hs' : ∀ u, ArtinGalois.Aut.Loc u φ (s u) := by
    intro u
    by_cases e : u = w
    · subst e; simpa [s] using hσ'
    · simpa [s, e] using hσ u
  have k1 := ((h53 B D c W0 C hN hS hC n χ f φ hμ (ArtinGaloisProofs.f7_71.m_zero χ hμ) hF.2.1 hF.1 hs hE).1 hF).2
  have k0 := ((h53 B D c W0 C hN hS hC n χ0 f0 φ0 hμ0 (ArtinGaloisProofs.f7_71.m_zero χ0 hμ0) hF0.2.1 hF0.1 hs0 hE0).1 hF0).2
  have e1 := (k1 _ ⟨s, hs', rfl⟩).symm.trans (k1 dd ⟨σ, hσ, hdσ⟩)
  have e0 := k0 d0 ⟨σ0, hσ0, hdσ0⟩
  have e2 : C.dimH2 (f.comp (evN n)) D.β = C.dimH2 (f0.comp (evN n)) D.β := heq
  rw [k1 dd ⟨σ, hσ, hdσ⟩, e0] at e2
  have hfin : {u : RamanujanSelberg.Pl D.K | D.LiesAbovePlaceSet₂ (↑D.S0 \ D.P) u}.Finite :=
    ArtinGaloisProofs.LevelSubgroupCompactOpen.In_finite (D.S0.finite_toSet.subset Set.sdiff_subset)
  let a : RamanujanSelberg.Pl D.K → ℕ := fun u => Module.finrank ℂ (FixedVectorsOfSet (s u) (Ucg (D := D) u))
  let b : RamanujanSelberg.Pl D.K → ℕ := fun u => Module.finrank ℂ (FixedVectorsOfSet (σ0 u) (Ucg (D := D) u))
  have pa : ∏ u ∈ hfin.toFinset, a u = dd := by
    rw [← e1]
    exact (finprod_mem_eq_finite_toFinset_prod a hfin).symm
  have pb : ∏ u ∈ hfin.toFinset, b u = d0 := by
    rw [hdσ0]
    exact (finprod_mem_eq_finite_toFinset_prod b hfin).symm
  have hle : ∀ u ∈ hfin.toFinset, a u ≤ b u := fun u hu =>
    (dim_in hG hU hT hF.1 hF0.1 u (hto u) (hsm u (hfin.mem_toFinset.1 hu)) (hic u (hfin.mem_toFinset.1 hu))
      hL (hs' u) (hσ0 u)).1
  obtain ⟨hp, he⟩ := eq_of_prod_eq hfin.toFinset a b (pa.symm ▸ hdd) hle (by rw [pa, pb, e2]) (hfin.mem_toFinset.2 hw)
  obtain ⟨U, hUs⟩ := (dim_in hG hU hT hF.1 hF0.1 w (hto w) (hsm w hw) (hic w hw) hL (hs' w) (hσ0 w)).2 hp he
  rw [show s w = σ' from Function.update_self w σ' σ] at hUs
  exact ⟨U, sum_iso hUs hiso⟩

end ArtinGaloisProofs.WeilDeligneToral
