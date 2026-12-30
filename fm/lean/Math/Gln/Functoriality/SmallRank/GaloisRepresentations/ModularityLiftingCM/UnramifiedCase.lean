import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualHypotheses.SimultaneousAvoidance
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityLiftingCM.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCM.FieldsAndFrobenius
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCM.SplitPrimes
import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualHypotheses.DeterminantHodgeTateWeights
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke)
open PolarisedDeformation (pt Sph HasIwahoriFixedVector UnramifiedWithFrobeniusCharpoly Lrg kp Spl)
open TotallyRealModularity (hp2 pl SphericalWithParameterAt hs)
noncomputable section
namespace ModularityOverCMFields
namespace UnramifiedModularityLifting
def PotentialModularityLiftingUnram (b : Prop) : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (k : Fld) [NumberField k] [IsCMField k] (ι : Ql l ≃+* ℂ)
  (R : Rep 2 (Ol l)) (q : ℕ) (π' : Cusp k (Fin 2)) (T₀ : Finset ℕ) (s : TotallyRealModularity.Pl k → Multiset ℂ), C < l → UnramIn l k →
  U.HypQ b k ι R q → L.KnownFormCongruenceHypotheses ι R π' → l ∈ T₀ → q ∉ T₀ →
  (∀ P hP, Off T₀ P → Unram k P R ∧ Sph π' P ∧ UnramifiedWithFrobeniusCharpoly ι k P R (hs (GaloisComparison.qq k P) (s (pl k P hP))) ∧
    ∀ φ, IsFrob k P φ → ∃ H : (Ol l)[X], (H.map (algebraMap (Ol l) (Ql l))).map ι.toRingHom = hp2 π' P hP ∧
      H.map (residue (Ol l)) = (red R φ⁻¹).val.charpoly) →
  PotentialModularitySplitPlaces₂ k (fun v => ∀ P hP, pl k P hP = v → Off T₀ P) s

open BigImageIrreducibility PotentialModularityOverBase in
theorem potential_modularity_lifting_unram_reduction (b : Prop) : U.UnramifiedLiftingStep₂ b → WeightZeroTempered → L.QuasiUnipotentInertia → U.EqualResidueDegreeFieldExists → L.GenOf → L.BcL → Z.LocalParameterDetOne₂ → PotentialModularityLiftingUnram b := by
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
      hR.gq.2.2.1 hn (by omega) (by omega) (by simp) nS (fun h => hqT (Finset.mem_of_mem_erase h)) hR.gq.2.1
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
  have tg := U.tgB hG l k F X (NQ ⊔ NA) ι R q S' hkF hR lS'
    (fun P hP o hl => (hg P hP (goodS P hP o hl)).1) redX img
    (fun P hP hlP => PotentialModularityFields.box_up inferInstance hkF (hR.box P hP hlP)) qF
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
end UnramifiedModularityLifting

namespace U
theorem modularity_lifting_unram_reduction : ModularityLiftingUnramImplication := by
  intro b hLs hT hQU hFl hG hBc hLA gq pm eg ii
  obtain ⟨C, hC⟩ := UnramifiedModularityLifting.potential_modularity_lifting_unram_reduction b hLs hT hQU hFl hG hBc hLA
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

open SplitPrimesLargeImage ModularityOverCMFields.BigImageIrreducibility in
theorem congruenceCMFieldUnramImplication_holds : CongruenceCMFieldUnramImplication := by
  rintro ⟨C₁, hA⟩ hW hFl - hQ ⟨C₂, hRs⟩ hLA hKp -
  refine ⟨max (max C₁ C₂) 5, fun l _ k K₁ K₂ _ _ ι R r q ρ hC sl hq res dual two sq mt => ?_⟩
  have c1 : C₁ < l := by omega
  have c2 : C₂ < l := by omega
  have c5 : 5 ≤ l := by omega
  obtain ⟨⟨nK₁, cK₁⟩, ⟨nK₂, cK₂⟩⟩ := two.cm
  obtain ⟨w0, sphl, B₀, hB₀⟩ := mt
  obtain ⟨B₁, hB₁⟩ := hq.unr
  have kK₁ := two.g₁.1
  have kK₂ := two.g₂.1
  have gk₁ : Gal K₁ ≤ Gal k := Gal_anti kK₁
  obtain ⟨X₀, fX₀, -, redX₀⟩ := exists_galois_field_reduction_trivial hq.rep
  have gq₁ : L.IsDecomposedGenericPrime K₁ (red R) q := by
    obtain ⟨a, b, -, d, e⟩ := hq.gq
    exact ⟨a, b, sq, d, fun Q Q' φ φ' h1 h2 h3 h4 h5 h6 => ⟨fun g hg => (e Q Q' φ φ' h1 h2 h3 h4 h5 h6).1 g
      ⟨hg.1, gk₁ hg.2⟩, (e Q Q' φ φ' h1 h2 h3 h4 h5 h6).2⟩⟩
  obtain ⟨q', q'T, gq'⟩ := hQ l K₁ (red R) q (B₀ ∪ B₁) inferInstance
    (fun a ha b hb => LiftingHypothesesRestriction.red_mul hq.rep.1 (gk₁ ha) (gk₁ hb)) ⟨X₀, fX₀, fun g hg => redX₀ g hg.2⟩ gq₁
  have sk : EllipticTateModule.SplC q' k := fun Q h1 h2 => (gq'.2.2.1 Q h1 h2).trans gk₁
  obtain ⟨Y, fY, leY, nY, -⟩ := exists_normal' (N := K₁ ⊔ K₂) (AutomorphyLiftingStatement.fd_sup inferInstance inferInstance)
  obtain ⟨-, NA, fNA, gNA, kNA⟩ := hLA k ρ w0.2.2
  obtain ⟨n, hn1, hn⟩ := Nat.exists_infinite_primes ((B₀ ∪ B₁).sup id + l + 51)
  have nS : n ∉ (B₀ ∪ B₁).erase l := fun h => by
    have h2 : id n ≤ (B₀ ∪ B₁).sup id := Finset.le_sup (Finset.mem_of_mem_erase h)
    simp only [id] at h2
    omega
  refine ⟨w0, sphl, insert l (B₀ ∪ B₁), fun P hP o => ?_⟩
  have lP : (l : Zb) ∉ P := o l (Finset.mem_insert_self _ _) Fact.out
  have oT : Off (B₀ ∪ B₁) P := off_mono (Finset.subset_insert _ _) o
  refine ⟨(hB₀ P hP (off_mono Finset.subset_union_left oT)).1, fun φ hφ => ?_⟩
  obtain ⟨F, S', hkF, ⟨nF, cmF⟩, bF, lF, qF, SS', lS', qS', lvF, hU, dF, hZF⟩ :=
    hFl (max (max C₁ C₂) 5) l k ((B₀ ∪ B₁).erase l) {P} NA NA Y q' n fNA gNA fNA gNA fY
      ⟨bot_le, fun g _ h hh => nY g h hh⟩ hC sl gq'.1 sk hn (by omega) (by omega) (by simp) nS
      (fun h => q'T (Finset.mem_of_mem_erase h)) gq'.2.1
      (fun Q m => by
        rw [Finset.mem_singleton.1 m]
        exact ⟨hP, off_mono (Finset.erase_subset _ _) oT, lP⟩)
  obtain ⟨oS, hz⟩ := hZF P (Finset.mem_singleton_self _)
  have hz1 := hz 1 (one_mem _)
  rw [one_smul] at hz1
  obtain ⟨hloc, spP⟩ := hz1
  have gF : Gal F ≤ Gal k := Gal_anti hkF
  have fF : FiniteDimensional ℚ F := inferInstance
  have fN₁ : FiniteDimensional ℚ (F ⊔ K₁ : Fld) := AutomorphyLiftingStatement.fd_sup fF inferInstance
  have fN₂ : FiniteDimensional ℚ (F ⊔ K₂ : Fld) := AutomorphyLiftingStatement.fd_sup fF inferInstance
  have uM : UnramIn l ((F ⊔ K₁) ⊔ (F ⊔ K₂)) := fun Q h1 h2 g hg => by
    rw [Gal_sup, Gal_sup, Gal_sup]
    have a := lF.unr Q h1 h2 hg
    exact ⟨⟨a, two.ur.1 Q h1 h2 hg⟩, ⟨a, two.ur.2 Q h1 h2 hg⟩⟩
  obtain ⟨L', fL', leL, nL, uL⟩ := exists_normal' (AutomorphyLiftingStatement.fd_sup fN₁ fN₂)
  have leF₁ : F ≤ (F ⊔ K₁) ⊔ (F ⊔ K₂) := le_sup_left.trans le_sup_left
  obtain ⟨resL, -, -⟩ := hKp l k L' r c5 fL' ⟨hkF.trans (leF₁.trans leL), fun g _ h hh => nL g h hh⟩ (uL l uM) res
  have im : ∀ {E : Fld}, E ≤ (F ⊔ K₁) ⊔ (F ⊔ K₂) → k ≤ E → ImA E (red R) :=
    fun a b => img_mid res dual resL (Gal_anti (a.trans leL)) (Gal_anti b)
  have noff : ∀ Q : Ideal Zb, Q.IsMaximal → Q ∉ {P : Ideal Zb | P.IsMaximal ∧ ¬ Off S' P} → Off S' Q :=
    fun Q h u => by_contra fun n => u ⟨h, n⟩
  have offT : ∀ Q : Ideal Zb, Off S' Q → (l : Zb) ∉ Q → Off (B₀ ∪ B₁) Q :=
    fun Q a b => off_erase (off_mono SS' a) b
  obtain ⟨π', lev, ex⟩ := hW l k F K₁ NA ι R ρ S' hkF inferInstance kK₁ w0 kNA hq.rep
    (irreducible_of_big_image (im le_sup_left (hkF.trans le_sup_left)))
    ⟨B₀, fun Q hQ a d => (hB₀ Q hQ a).2 (Or.inl d)⟩
    (fun Q hQ a => by
      by_cases h : (l : Zb) ∈ Q
      · exact sphl Q hQ h
      · exact (hB₀ Q hQ (off_mono Finset.subset_union_left (offT Q a h))).1)
    (fun Q hQ a => (hU Q hQ a).2)
  have cgd : ∀ Q hQ, Cmp l F ∅ {P : Ideal Zb | P.IsMaximal ∧ ¬ Off S' P} Q → Dec Q ≤ Gal F →
      (Dec Q ≤ Gal K₁ ∨ Dec Q ≤ Gal K₂) → ∀ φ, IsFrob F Q φ → ∃ H : (Ol l)[X],
      (H.map (algebraMap (Ol l) (Ql l))).map ι.toRingHom = hp2 π' Q hQ ∧
        H.map (residue (Ol l)) = (red R φ⁻¹).val.charpoly := fun Q hQ c dF d φ hφ => by
    have oQ := noff Q hQ c.2.1
    have lc : AutomorphyLiftingStatement.loc k Q ≤ Gal F := inf_le_left.trans dF
    rw [ex Q hQ oQ lc]
    have fh := (hB₀ Q hQ (off_mono Finset.subset_union_left (offT Q oQ c.2.2.1))).2 d
    exact poly_of (fh.2 φ (frob_down hQ hkF lc hφ))
  have gw : IsGenericWithConjugatesIn F (F ⊔ K₁) (red R) := isGenericWithConjugatesIn_of_split gq' fun Q h1 h2 g hg => by
    rw [Gal_sup]; exact ⟨qF Q h1 h2 hg, gq'.2.2.1 Q h1 h2 hg⟩
  have t : Tg₀ F {P : Ideal Zb | P.IsMaximal ∧ ¬ Off S' P} R :=
    { rep := ⟨fun a ha b hb => hq.rep.1 a (gF ha) b (gF hb), hq.rep.2.mono gF⟩
      det := fun g h => hq.det g (gF h)
      unr := fun Q hQ u h g hg => hB₁ Q hQ (off_mono Finset.subset_union_right (offT Q (noff Q hQ u) h)) g ⟨hg.1, gF hg.2⟩
      box := fun Q hQ h => PotentialModularityFields.box_up fF hkF (hq.box Q hQ h)
      img := Or.inl (im leF₁ hkF)
      gen := by
        obtain ⟨σ, a, b, c⟩ := gw
        exact ⟨σ, fun x => Gal_anti le_sup_left (a x), b, c⟩ }
  have cg := hA l F (F ⊔ K₁) (F ⊔ K₂) ι ∅ _ π' (red R) bF ⟨c1, lF.unr, lF.spl, lF.deg, lF.two⟩ lvF
    (fun a ha b hb => LiftingHypothesesRestriction.red_mul hq.rep.1 (gF ha) (gF hb)) ⟨X₀, fX₀, fun g _ hg => redX₀ g hg⟩
    (fun g h => ResidualHypothesesTransfer.residualCyclotomic_mul_det_eq_one₂ (hq.det g (gF h)))
    (fun E fE ov => hRs l F E _ R bF ⟨c2, lF.unr, lF.spl, lF.deg, lF.two⟩ t ov)
    ⟨fN₁, le_sup_left, gal_N hkF two.g₁⟩ ⟨fN₂, le_sup_left, gal_N hkF two.g₂⟩
    (prod_of two.dj dF (le_sup_left.trans leY) (le_sup_right.trans leY) hkF kK₂)
    (im le_rfl (hkF.trans leF₁)) gw lev
    (fun Q hQ c d => cgd Q hQ c (d.trans (Gal_anti le_sup_left)) (Or.inl (d.trans (Gal_anti le_sup_right))))
    (fun Q hQ c d => cgd Q hQ c (d.trans (Gal_anti le_sup_left)) (Or.inr (d.trans (Gal_anti le_sup_right))))
  have hq' : GaloisComparison.qq F P = GaloisComparison.qq k P := residueCard_eq_of_local_le hP hkF hloc
  have hF : IsFrob F P φ := ⟨hloc ⟨frob_Dec hφ, hφ.1⟩, fun x => by
    have := hφ.2 x
    rw [show Nat.card (𝓞 F ⧸ P.under (𝓞 F)) = Nat.card (𝓞 k ⧸ P.under (𝓞 k)) from hq']
    exact this⟩
  obtain ⟨H, e1, e2⟩ := cg P hP ⟨fun _ h => absurd h (Finset.notMem_empty _), fun h => h.2 oS, lP, spP⟩ φ hF
  exact ⟨H, by rw [e1, ex P hP oS hloc], e2⟩
end U
end ModularityOverCMFields
