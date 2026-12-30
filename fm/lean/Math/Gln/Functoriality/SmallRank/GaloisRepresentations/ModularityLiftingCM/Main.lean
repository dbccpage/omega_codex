import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualHypotheses.SimultaneousAvoidance
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityLiftingCM.BigImageIrreducible
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityLiftingCM.PotentialModularityDescent
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke)
open PolarisedDeformation (pt Sph HasIwahoriFixedVector UnramifiedWithFrobeniusCharpoly Lrg kp Spl)
open TotallyRealModularity (hp2 pl SphericalWithParameterAt hs)
noncomputable section
namespace ModularityOverCMFields
namespace PotentialModularityOverBase
def PotentialModularityLiftingCM (b : Prop) : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (k : Fld) [NumberField k] [IsCMField k] (ι : Ql l ≃+* ℂ)
  (R : Rep 2 (Ol l)) (q : ℕ) (π' : Cusp k (Fin 2)) (T₀ : Finset ℕ) (s : TotallyRealModularity.Pl k → Multiset ℂ), C < l → EllipticTateModule.SplC l k →
  U.HypQ b k ι R q → L.KnownFormCongruenceHypotheses ι R π' → l ∈ T₀ → q ∉ T₀ →
  (∀ P hP, Off T₀ P → Unram k P R ∧ Sph π' P ∧ UnramifiedWithFrobeniusCharpoly ι k P R (hs (GaloisComparison.qq k P) (s (pl k P hP))) ∧
    ∀ φ, IsFrob k P φ → ∃ H : (Ol l)[X], (H.map (algebraMap (Ol l) (Ql l))).map ι.toRingHom = hp2 π' P hP ∧
      H.map (residue (Ol l)) = (red R φ⁻¹).val.charpoly) →
  PotentialModularitySplitPlaces₂ k (fun v => ∀ P hP, pl k P hP = v → Off T₀ P) s

open BigImageIrreducibility in
theorem potential_modularity_lifting_cm_reduction (b : Prop) : U.SplitLiftingStep b → WeightZeroTempered → L.QuasiUnipotentInertia → L.SplitCMExtensionExists → L.GenOf → L.BcL → Z.LocalParameterDetOne₂ → PotentialModularityLiftingCM b := by
  rintro ⟨C, hL⟩ hT hQU hFl hG hBc hLA
  refine ⟨C, fun l _ k _ _ ι R q π' T₀ s hC hsl hR hF hlT hqT hg Z hZ => ?_⟩
  obtain ⟨P₀, m₀, o₀, pure⟩ := ex_pure hR T₀
  obtain ⟨p₀, pp₀, hp₀⟩ := exPrime m₀
  have hz : ∀ P ∈ Z, P.IsMaximal ∧ Off T₀ P := fun P m => let ⟨hP, h⟩ := hZ P m; ⟨hP, h P hP rfl⟩
  choose! pz hpz using fun P (m : P ∈ Z) => exPrime (hz P m).1
  set T₁ := insert p₀ (Z.image pz) with hT₁
  have T₁T₀ : ∀ p ∈ T₁, p ∉ T₀ := by
    intro p hp
    rcases Finset.mem_insert.1 hp with h | h
    · rw [h]; exact fun h' => o₀ p₀ h' pp₀ hp₀
    · obtain ⟨P, m, rfl⟩ := Finset.mem_image.1 h
      exact fun h' => (hz P m).2 _ h' (hpz P m).1 (hpz P m).2
  have hkp : kp k ≤ k := inf_le_left
  have fkp : FiniteDimensional ℚ (kp k) :=
    Module.Finite.of_injective (IntermediateField.inclusion hkp).toLinearMap (IntermediateField.inclusion hkp).injective
  obtain ⟨Z₁, z1, -, z3⟩ := AutomorphyLiftingStatement.reps fkp (fun P => P.IsMaximal ∧ ¬ Off T₁ P) T₁ (fun P h => h)
  obtain ⟨X, fX, gX, redX⟩ := exists_galois_field_reduction_trivial hR.rep
  have hY : ∀ g ∈ Gal (X ⊔ cyc l), red R g = 1 ∧ g ∈ Gal (cyc l) := fun g h => by
    rw [Gal_sup] at h; exact ⟨redX g h.1, h.2⟩
  obtain ⟨NQ, fNQ, gNQ, hNQ⟩ := hQU l k R (T₀.erase l) inferInstance hR.rep (by simp)
  obtain ⟨-, NA, fNA, gNA, kNA⟩ := hLA k π' hF.1.2.2
  obtain ⟨n, hn1, hn⟩ := Nat.exists_infinite_primes (T₀.sup id + l + 51)
  have nS : n ∉ T₀.erase l := fun h => by
    have h2 : id n ≤ T₀.sup id := Finset.le_sup (Finset.mem_of_mem_erase h)
    simp only [id] at h2
    omega
  obtain ⟨F, S', hkF, ⟨nF, cmF⟩, bF, lF, qF, SS', lS', qS', lvF, hU, dF, hZF⟩ :=
    hFl C l k (T₀.erase l) Z₁ X (NQ ⊔ NA) (X ⊔ cyc l) q n fX gX (AutomorphyLiftingStatement.fd_sup fNQ fNA) (go_sup gNQ gNA)
      (AutomorphyLiftingStatement.fd_sup fX (fd_cyc (Nat.Prime.pos Fact.out))) (go_sup gX (PolarisedDeformation.mm1.galOver_cyc l)) hC hsl hR.gq.1
      hR.gq.2.2.1 hn (by omega) (by omega) (by simp) nS (fun h => hqT (Finset.mem_of_mem_erase h))
      (fun P m => have o := off_of T₁T₀ (z1 P m).1 (z1 P m).2
        ⟨(z1 P m).1, off_mono (Finset.erase_subset l T₀) o, o l hlT Fact.out⟩)
  have zP : ∀ P, P.IsMaximal → ¬ Off T₁ P → Off S' P ∧ loc k P ≤ Gal F ∧ Spl F P := by
    intro P hP no
    obtain ⟨P', m', g, hgk, e⟩ := z3 P ⟨hP, no⟩
    obtain ⟨o', hz'⟩ := hZF P' m'
    obtain ⟨hl', hs'⟩ := hz' g hgk
    subst e
    exact ⟨fun p hp pp => TotallyRealModularity.ModularityQuadraticParameters.nat_smul hgk (o' p hp pp), hl', hs'⟩
  have goodS : ∀ P (hP : P.IsMaximal), Off S' P → (l : Zb) ∉ P → Off T₀ P :=
    fun P _ o hl => off_erase (off_mono SS' o) hl
  have img := LiftingHypothesesRestriction.img_of hkF hR.rep.1 hR.img hY dF
  have tg := U.tgQ hG l k F X (NQ ⊔ NA) ι R q S' hkF inferInstance hR lS'
    (fun P hP o hl => (hg P hP (goodS P hP o hl)).1) redX img lF.2 qF
    (fun P hP _ hl g hgm => by
      rw [Gal_sup] at hgm
      by_cases o : Off (T₀.erase l) P
      · rw [(hg P hP (off_erase o hl)).1 g hgm.1]; simp
      · exact hNQ P hP o hl g ⟨hgm.1, hgm.2.1⟩) hU
  have irr : Irr (Gal F) (red R) := irreducible_of_big_image img
  obtain ⟨π₂, B, hB, lev₂, cg₂⟩ := hBc l k F (NQ ⊔ NA) ι R π' S' T₁ hkF hF
    (fun P hP τ hτ hN => kNA P hP τ hτ (by rw [Gal_sup] at hN; exact hN.2)) hR.rep irr
    (fun P hP o => by
      by_cases hl : (l : Zb) ∈ P
      · exact hF.2.1 P hP hl
      · exact (hg P hP (goodS P hP o hl)).2.1) (fun P hP no => (hU P hP no).2)
    (fun P hP no => ⟨(zP P hP no).1, (zP P hP no).2.1, (hg P hP (off_of T₁T₀ hP no)).2.2.2⟩)
  have n₀ : ¬ Off T₁ P₀ := fun o => o p₀ (Finset.mem_insert_self _ _) pp₀ hp₀
  obtain ⟨π, lev, fr⟩ := hL l F ι B _ π₂ R bF lF lvF tg lev₂ cg₂ (hT F π₂ lev₂.1)
    fun hb => ⟨P₀, m₀, ⟨off_one m₀ pp₀ hp₀ fun h => hB p₀ h (Finset.mem_insert_self _ _), fun h => h.2 (zP P₀ m₀ n₀).1,
      o₀ l hlT Fact.out, (zP P₀ m₀ n₀).2.2⟩, fun φ hφ => by
        obtain ⟨t, e, b'⟩ := pure hb φ (frob_down m₀ hkF (zP P₀ m₀ n₀).2.1 hφ)
        exact ⟨t, e, by rw [residueCard_eq_of_local_le m₀ hkF (zP P₀ m₀ n₀).2.1]; exact b'⟩⟩
  have key : ∀ P hP, Off B P → Off T₀ P → Off S' P → Spl F P → loc k P ≤ Gal F → SphericalWithParameterAt k s π P hP :=
    fun P hP oB oT oS sp hloc => matches_of_frobenius_hecke_poly hP hkF hloc (lev.2.1 P hP fun h => h.2 oS)
      (fr P hP ⟨oB, fun h => h.2 oS, oT l hlT Fact.out, sp⟩) (hg P hP oT).2.2.1
  refine ⟨F, nF, cmF, π, B ∪ T₀ ∪ S', hkF, lev.1, fun P hP o hD => ?_, fun P m g hgk => ?_⟩
  · obtain ⟨o1, o3⟩ := TotallyRealModularity.ModularityQuadraticParameters.off_union o
    obtain ⟨o1, o2⟩ := TotallyRealModularity.ModularityQuadraticParameters.off_union o1
    exact key P hP o1 o2 o3 (fun x hx => hD hx.1) (inf_le_left.trans hD)
  · have hm := isMaximal_galois_smul₃ g (hz P m).1
    have mT : pz P ∈ T₁ := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ m)
    have no : ¬ Off T₁ (g • P) := fun o => o (pz P) mT (hpz P m).1 (natCast_mem_galois_smul hgk (hpz P m).2)
    obtain ⟨oS, hloc, sp⟩ := zP _ hm no
    exact ⟨hloc, fun hP => key _ hP (off_one hm (hpz P m).1 (natCast_mem_galois_smul hgk (hpz P m).2) fun h => hB _ h mT)
      (off_of T₁T₀ hm no) oS sp hloc⟩
end PotentialModularityOverBase

namespace U
theorem modularity_lifting_cm_reduction : ModularityLiftingOverBaseImplication := by
  intro b hLs hT hQU hFl hG hBc hLA gq pm eg ii
  obtain ⟨C, hC⟩ := PotentialModularityOverBase.potential_modularity_lifting_cm_reduction b hLs hT hQU hFl hG hBc hLA
  refine ⟨max C 5, ?_⟩
  intro l _ k _ _ ι R q π' hl hq hR₀ hF
  obtain ⟨B₁, hB₁⟩ := hR₀.unr
  obtain ⟨B₂, hB₂⟩ := hF.2.2
  obtain ⟨N, fN, kN⟩ := GaloisComparison.loc_ker hR₀.rep
  obtain ⟨q', hq', gq'⟩ := gq l k (red R) q (insert l (B₁ ∪ B₂)) inferInstance hR₀.rep.1.red
    ⟨N, fN, fun g hg => kN g hg.1 hg.2⟩ hR₀.gq
  have hR : HypQ b k ι R q' := ⟨hR₀.rep, hR₀.unr, hR₀.det, hR₀.box, hR₀.img, gq', hR₀.pure⟩
  have off : ∀ {P : Ideal Zb}, Off (insert l (B₁ ∪ B₂)) P → Off B₁ P ∧ Off B₂ P := fun o =>
    TotallyRealModularity.ModularityQuadraticParameters.off_union (TotallyRealModularity.ModularityQuadraticParameters.not_mem_and_off_of_off_insert Fact.out o).2
  have fr : ∀ P hP, Off (insert l (B₁ ∪ B₂)) P →
      UnramifiedWithFrobeniusCharpoly ι k P R (TotallyRealModularity.hs (GaloisComparison.qq k P) (TotallyRealModularity.TwoFieldGluing.sR ι k R (pl k P hP))) := fun P hP o =>
    TotallyRealModularity.TwoFieldGluing.fr_sR hR.rep.1 hP (hB₁ P hP (off o).1)
  have pmd := hC l k ι R q' π' _ (TotallyRealModularity.TwoFieldGluing.sR ι k R) (lt_of_le_of_lt (le_max_left _ _) hl) hq hR hF
    (Finset.mem_insert_self l (B₁ ∪ B₂)) hq' fun P hP o =>
      ⟨(fr P hP o).1, (hB₂ P hP (off o).2).1, fr P hP o, (hB₂ P hP (off o).2).2⟩
  have irr : Irr (Gal k) (red R) := TotallyRealModularity.ModularityQuadraticParameters.irr_mono inf_le_left
    (ii l k (red R) (lt_of_le_of_lt (le_max_right _ _) hl) hR.rep.1.red
      (fun g hg => LiftingChainCMField.det_one hg.2 (hR.det g hg.1)) (Or.inl hR.img))
  have ev := ModularityLiftingAssembly.eventually_cofinite_good_place (k := k) (insert l (B₁ ∪ B₂))
  have h1 := pm k (ModularityLiftingAssembly.gd k _) (TotallyRealModularity.TwoFieldGluing.sR ι k R) ev l ι R ⟨hR.rep, irr, _, fr⟩ pmd
  obtain ⟨π, w, hM⟩ := eg k (ModularityLiftingAssembly.gd k _) (TotallyRealModularity.TwoFieldGluing.sR ι k R) ev
    (ev.mono fun v g => ModularityLiftingAssembly.prod_sR (Finset.mem_insert_self l _) hR.det fr g) h1
  refine ⟨π, w, insert l (B₁ ∪ B₂), fun P hP o => ?_⟩
  obtain ⟨hS, e⟩ := hM P hP fun P' hP' e => ModularityLiftingAssembly.off_of_place_eq e.symm o
  refine ⟨hS, ?_⟩
  have h2 : hp2 π P hP = TotallyRealModularity.hs (GaloisComparison.qq k P) (TotallyRealModularity.TwoFieldGluing.sR ι k R (pl k P hP)) := by rw [← e]; rfl
  rw [h2]
  exact fr P hP o

theorem liftOf : LiftOf := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨C, h⟩
    exact ⟨C, fun l _ F _ ι B U π' R a c d e f g t p => h l F ι B U π' R a c d e f g t (p trivial)⟩
  · rintro ⟨C, h⟩
    exact ⟨C, fun l _ F _ ι B U π' R a c d e f g _ _ => h l F ι B U π' R a c d e f g⟩
  · rintro ⟨C, h⟩
    exact ⟨C, fun l _ F _ ι B U π' R a c d e f g t p => h l F ι B U π' R a c d e f g t (p trivial)⟩
  · rintro ⟨C, h⟩
    exact ⟨C, fun l _ F _ ι B U π' R a c d e f g _ _ => h l F ι B U π' R a c d e f g⟩
end U
end ModularityOverCMFields
