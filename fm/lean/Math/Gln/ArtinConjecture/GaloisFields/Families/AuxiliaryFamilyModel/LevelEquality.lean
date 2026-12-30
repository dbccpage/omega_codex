import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.Places
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyModels.ModelFromHalves
set_option autoImplicit false
open ArtinSoluble Filter
open ArtinGalois.Fam (Off Datum)
noncomputable section
namespace ArtinGaloisProofs.LevelPrimeEquality

variable {B : ArtinGalois.Fam.Base} {Δ : ArtinSoluble.Main.Data B} {c : ArtinGalois.Fam.Coef B}

theorem ofSeq_notMem_badPlaces_iff (G : ArtinSoluble.Main.Ground Δ c) {S : ArtinSoluble.R.Setting B.p} (hS : G.Fits S) (v : ℕ → QPlace) :
    Place.ofSeq B.p v ∉ S.pR ↔ Off G.D fun n => ArtinSoluble.Main.LayerFamilies.pl G.D.K (v n) := by
  have hpos : ∀ᶠ n : ℕ in NatHyperfilter, n ≠ 0 :=
    Filter.hyperfilter_le_cofinite (Set.finite_singleton 0).compl_mem_cofinite
  unfold Off
  rw [Ultrafilter.eventually_not, not_iff_not]
  simp only [ArtinSoluble.Main.LayerFamilies.in_place_iff_place_mem]
  constructor
  · rintro (h | h)
    · have h' : (Place.ofSeq B.p v).char = _ := h
      rw [Place.char_ofSeq] at h'
      filter_upwards [Germ.coe_eq.1 h'] with n hn
      refine Or.inl (Finset.mem_coe.2 ((ArtinSoluble.Main.LayerFamilies.s0p G).2 ?_))
      have hm := QPlace.char_mem (v n)
      rwa [hn] at hm
    · obtain ⟨i, hi⟩ := (hS.R v).1 h
      filter_upwards [hi, hpos] with n hn hn0
      right
      rw [Datum.AuxiliaryPlaceSet₂, if_neg hn0]
      exact ⟨i, IsDedekindDomain.HeightOneSpectrum.ext hn.2.symm⟩
  · intro h
    have h2 : ∀ᶠ n in NatHyperfilter, ArtinSoluble.Main.LayerFamilies.pl G.D.F (v n) ∈ G.D.S0 ∨ ∃ i, G.D.q i n = ArtinSoluble.Main.LayerFamilies.pl G.D.F (v n) := by
      filter_upwards [h, hpos] with n h hn
      rcases h with h | h
      · exact .inl h
      · rw [Datum.AuxiliaryPlaceSet₂, if_neg hn] at h
        exact .inr h
    rcases Ultrafilter.eventually_or.1 h2 with h | h
    · left
      show (Place.ofSeq B.p v).char = _
      rw [Place.char_ofSeq]
      exact Germ.coe_eq.2 (h.mono fun n hn => QPlace.char_eq_of_mem Fact.out ((ArtinSoluble.Main.LayerFamilies.s0p G).1 hn))
    · obtain ⟨i, hi⟩ := Ultrafilter.eventually_exists_iff.1 h
      right
      exact (hS.R v).2 ⟨i, hi.mono fun n e => e ▸ ⟨(v n).isMaximal, rfl⟩⟩

theorem level_eq (G : ArtinSoluble.Main.Ground Δ c) {S : ArtinSoluble.R.Setting B.p} (hS : G.Fits S) {Bz : ArtinSoluble.Z.Base B.p}
    {X : ArtinSoluble.Z.Family Bz S.K G.fam.HeckeRingScalarExtension} (hX : X.IsClassicalPointFamily G.fam) : X.S₀ = S.pR := by
  ext w
  obtain ⟨v, g, a, b⟩ := ArtinSoluble.Z.exists_ofSeq_mem_prime S.K w
  have hw : w = g⁻¹ • Place.ofSeq B.p v := eq_inv_smul_iff.2 b
  have hg : g⁻¹ ∈ S.K := inv_mem a
  subst hw
  have e1 : g⁻¹ • Place.ofSeq B.p v ∈ X.S₀ ↔ Place.ofSeq B.p v ∈ X.S₀ :=
    ⟨fun k => inv_smul_smul g⁻¹ (Place.ofSeq B.p v) ▸ X.level.stable _ (inv_mem hg) _ k,
      X.level.stable _ hg _⟩
  rw [e1, S.isGoodModulus_basePlaces.stable.smul_mem_iff hg, ← not_iff_not,
    (hX.level v (fun n => ArtinSoluble.Main.LayerFamilies.pl _ (v n)) fun _ => rfl).1, ofSeq_notMem_badPlaces_iff G hS v]


end ArtinGaloisProofs.LevelPrimeEquality
