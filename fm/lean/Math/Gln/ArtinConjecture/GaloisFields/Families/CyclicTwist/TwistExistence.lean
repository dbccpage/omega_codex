import Gln.ArtinConjecture.GaloisFields.Families.CyclicTwist.SatakePlacesAboveP
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicTowerBaseChange.TwistInvariantSatake
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.QuadraticDescent.InertiaLift
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter Polynomial
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.TwistSatakeParameters₂
open DworkFamily.St (Fld Gal AbsGaloisRat Qb Zb IsFrob DecompositionGroupAt Ine)
open ArtinGalois.Fam
open LocalCorrespondence (lf)

theorem core [CanP] {B : Base} {D : Datum B} (A : F0 D) (hIns : AutomorphicInputs) {K1 K2 : Fld} [NumberField K1]
    [NumberField K2] (h1 : D.kF ≤ K1) (h12 : K1 ≤ K2) (h2 : K2 ≤ D.K) (η : Gal K1 →* ℂˣ)
    (hηo : IsOpen (η.ker : Set (Gal K1))) (hη2 : ∀ g : Gal K1, g.1 ∈ Gal K2 → η g = 1) (n : ℕ)
    (φ : RamanujanSelberg.G K1 B.p → ℂ) (hCu : IsAlmostSphericalCuspForm φ) (hOff : ArtinGalois.Fam.TwistedLimitPoints.Off (D.sub K1 h1 (h12.trans h2)) n φ) :
    ∃ φ', ArtinGalois.Fam.TwistedLimitPoints.IsTwist (D.sub K1 h1 (h12.trans h2)) n η φ φ' := by
  have hp : 0 < B.p := B.fp.out.pos
  have hGF : Gal K1 ≤ Gal D.F :=
    IntermediateField.fixingSubgroup_antitone ((le_sup_right : D.F ≤ B.E ⊔ D.F).trans h1)
  have hKK2 : Gal D.K ≤ Gal K2 := IntermediateField.fixingSubgroup_antitone h2
  have hKt : Gal (D.K ⊔ A.Mt) ≤ Gal D.K := IntermediateField.fixingSubgroup_antitone le_sup_left
  have hine : ∀ P : Ideal Zb, P.IsMaximal → ∀ g : Gal K1, g.1 ∈ Ine P → η g = 1 := fun P hP g hg =>
    hη2 g (hKK2 (hKt (A.unr P hP ⟨hg, hGF g.2⟩)))
  obtain ⟨φ', hCu', hTw⟩ := (hIns.tw K1 B.p φ hCu).1 η hηo
  obtain ⟨hPE, hloc⟩ := (hIns.tw K1 B.p φ hCu).2.2.2.1 η φ' hηo hCu' hTw
  have hsm := hIns.smo K1 B.p φ hp hCu
  have hsm' := hIns.smo K1 B.p φ' hp hCu'
  refine ⟨φ', hCu', hPE, ?_, ?_⟩
  · intro w hw ar ε r hL V
    have hdec : ∃ P : Ideal Zb, P.IsMaximal ∧ P.under (𝓞 K1) = w.asIdeal ∧ DecompositionGroupAt P ⊓ Gal D.F ≤ Gal D.K := by
      obtain ⟨v, hv, P, hPm, hPw, hPv⟩ := hw
      refine ⟨P, hPm, hPw, ?_⟩
      rcases hv with hvP | hvR
      · have h0 := P_over_p D hvP
        rw [← hPv] at h0
        have hpP : (B.p : Zb) ∈ P := by simpa [Ideal.under] using h0
        exact (A.spl P ⟨hPm, hpP⟩).trans hKt
      · unfold Datum.AuxiliaryPlaceSet₂ at hvR
        split_ifs at hvR with hn
        · exact absurd hvR (Set.notMem_empty _)
        · obtain ⟨j, rfl⟩ := hvR
          exact D.q_splitsCompletely j n P hPm hPv
    obtain ⟨P, hPm, hPu, hPd⟩ := hdec
    obtain ⟨i, hi, hiP⟩ := ArtinGaloisProofs.F10_two.exists_emb hPm hPu
    obtain ⟨⟨V0, hV0⟩, huniq, -⟩ := hsm.1 ar ε r hL w
    obtain ⟨-, huniq', -⟩ := hsm'.1 ar ε r hL w
    obtain ⟨V0', hV0', hN, hρ⟩ := hloc ar ε r hL w V0 hV0
    have hρ' : ∀ u, V0'.ρ u = V0.ρ u := fun u => by
      obtain ⟨g, hg, hgK⟩ := ArtinGaloisProofs.e_loc3.img_ex hi u
      have h1' : η ⟨g, hgK⟩ = 1 := hη2 _ (hKK2 (hPd ⟨dec_of_img hiP hg, hGF hgK⟩))
      rw [hρ i u ⟨g, hgK⟩ hi hg, h1']
      simp
    constructor
    · intro h
      exact localParameter_of_iso hV0 (iso_trans (iso_one V0 V0' hN hρ') (huniq' V0' V hV0' h))
    · intro h
      exact localParameter_of_iso hV0' (iso_trans (iso_one V0' V0 hN.symm fun u => (hρ' u).symm) (huniq V0 V hV0 h))
  · intro w hw P f hP hf a'
    obtain ⟨ar, ε, r, hL⟩ := hIns.llc.2.2.1
    obtain ⟨⟨V0, hV0⟩, -, hsat⟩ := hsm.1 ar ε r hL w
    obtain ⟨-, -, hsat'⟩ := hsm'.1 ar ε r hL w
    obtain ⟨V0', hV0', hN, hρ⟩ := hloc ar ε r hL w V0 hV0
    have hfr : ∀ Φ : (lf w).W, LocalCorrespondence.LF.deg Φ = -1 → V0'.ρ Φ = (((η f)⁻¹ : ℂˣ) : ℂ) • V0.ρ Φ := by
      intro Φ hΦ
      obtain ⟨i, g, hi, hg, hgf⟩ := ArtinGaloisProofs.F8T_tower.frob_img hP hf hΦ
      have e : η g = (η f)⁻¹ := by
        rw [eq_inv_iff_mul_eq_one, ← map_mul]
        exact hine P hP.1 (g * f) hgf
      rw [hρ i Φ g hi hg, e]
    obtain ⟨Φ, hΦ⟩ := ArtinGaloisProofs.F8T_tower.exists_frob hL.1 (lf w)
    constructor
    · intro ha'
      obtain ⟨a, ha⟩ := hOff w hw
      refine ⟨a, ha, ?_⟩
      have h1' := ((hsat V0 a hV0).1 ha).2 Φ hΦ
      have h2' := ((hsat' V0' a' hV0').1 ha').2 Φ hΦ
      rw [hfr Φ hΦ, ArtinGaloisProofs.F8T_tower.roots_smul _ (Units.ne_zero _), h1'] at h2'
      exact h2'.symm
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨hU, h1'⟩ := (hsat V0 a hV0).1 ha
      have h0 : ∀ u : (lf w).W, LocalCorrespondence.LF.deg u = 0 → V0'.ρ u = V0.ρ u := fun u hu => by
        obtain ⟨i, hi⟩ := ArtinGaloisProofs.e_loc3.over_ex w
        obtain ⟨g', hg', hgK⟩ := ArtinGaloisProofs.e_loc3.img_ex hi u
        obtain ⟨Q, hQ, -, hgQ⟩ := ArtinGaloisProofs.QuadraticDescentOffP.exists_mem_inertia_of_deg_eq_zero hi hu hg' hgK
        rw [hρ i u ⟨g', hgK⟩ hi hg', hine Q hQ ⟨g', hgK⟩ hgQ.1]
        simp
      refine (hsat' V0' _ hV0').2 ⟨⟨hN.trans hU.1, ?_⟩, fun Φ' hΦ' => ?_⟩
      · rw [← hU.2]
        unfold LocalCorrespondence.WD.inv
        refine iInf_congr fun u => iInf_congr fun hu => ?_
        rw [h0 u hu]
      · rw [hfr Φ' hΦ', ArtinGaloisProofs.F8T_tower.roots_smul _ (Units.ne_zero _), h1' Φ' hΦ']

end ArtinGaloisProofs.TwistSatakeParameters₂
