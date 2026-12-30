import Gln.Functoriality.SmallRank.GaloisRepresentations.ResidualHypotheses.SimultaneousAvoidance
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCM.PotentialModularity
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCM.ChebotarevPlaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCM.GaloisClosure
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCM.CompositeIrreducibility
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp Hecke)
open PolarisedDeformation (pt Sph HasIwahoriFixedVector UnramifiedWithFrobeniusCharpoly Lrg kp Spl)
open AutomorphicTensorProduct (Isob cf satI WBC)
open TotallyRealModularity (hp2 pl hs sI)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
noncomputable section
namespace ModularityOverCMFields
open BigImageIrreducibility LiftingHypothesesRestriction PotentialModularityFields in
theorem U.potential_modularity_unram_reduction (w0 : WeightZeroOrTowerImplication) (ch : TotallyRealModularity.ChebotarevDegreeOne₂) : U.PotentialModularityUnramImplication := by
  rintro b ⟨CL, hL⟩ ⟨CC, hCur⟩ hFl mf hT hQU hGO hBc hLA kp2 ⟨CB, hBF⟩ -
  refine ⟨CL + CC + CB + 5, fun l _ k X _ _ ι R r q₀ hC hsl hR hQ fX gX => ?_⟩
  have res := hQ.res
  have hd := hQ.dual
  have fk : FiniteDimensional ℚ k := inferInstance
  obtain ⟨-, Nr, fNr, kNr⟩ := id res.fz
  have flat : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → TotallyRealModularity.IsFlatOnInertia P r := fun P hP hl => by
    obtain ⟨i, Y, hY⟩ := id hd
    exact hBF l k P R r (by omega) fk hP hl (hsl P hP hl)
      ⟨fun a ha b hb => hR.rep.1 a ha.2 b hb.2, hR.rep.2.mono inf_le_right⟩
      ⟨fun a ha b hb => res.fz.1 a ha.2 b hb.2, Nr, fNr, fun g hg => kNr g ⟨hg.1.2, hg.2⟩⟩
      (fun g hg => hR.det g hg.2) (fun g hg => res.det g hg.2) ⟨i, Y, fun g hg => hY g hg.2⟩ (hR.box P hP hl)
  obtain ⟨Xr, fXr, gXr, redXr⟩ := exists_galois_field_reduction_trivial hR.rep
  obtain ⟨Kn, fKn, kKn, nKn, -⟩ := AutomorphyLiftingStatement.exists_normal' fk
  have gKn : GalOver ⊥ Kn := ⟨bot_le, fun g _ h hh => nKn g h hh⟩
  have fX' : FiniteDimensional ℚ ↥((X ⊔ Xr) ⊔ (Kn ⊔ cyc l)) :=
    AutomorphyLiftingStatement.fd_sup (AutomorphyLiftingStatement.fd_sup fX fXr) (AutomorphyLiftingStatement.fd_sup fKn (fd_cyc (Nat.Prime.pos Fact.out)))
  have gX' : GalOver ⊥ ((X ⊔ Xr) ⊔ (Kn ⊔ cyc l)) := go_sup (go_sup gX gXr) (go_sup gKn (PolarisedDeformation.mm1.galOver_cyc l))
  generalize hX' : (X ⊔ Xr) ⊔ (Kn ⊔ cyc l) = X' at fX' gX'
  have XX' : X ≤ X' := hX' ▸ le_sup_left.trans le_sup_left
  have XrX' : Xr ≤ X' := hX' ▸ le_sup_right.trans le_sup_left
  have kX' : k ≤ X' := hX' ▸ kKn.trans (le_sup_left.trans le_sup_right)
  have cX' : cyc l ≤ X' := hX' ▸ le_sup_right.trans le_sup_right
  have redX : ∀ g ∈ Gal X', red R g = 1 := fun g hg => redXr g (Gal_anti XrX' hg)
  have q₀p := hR.gq.1
  obtain ⟨Q₀, m₀, pQ₀⟩ := EllipticTateModule.CMCurveGaloisSide.ex_P q₀p
  have := m₀
  obtain ⟨σ, fσ⟩ := WeilDeligneTheory.ex_frob ⊥ Q₀
  have reg : U.RegAt k r σ := fun x => by
    have f := frob_conj q₀p m₀ pQ₀ fσ x
    have m := ModularityOverCMFields.FrobeniusPolynomialPairs.max_x m₀ x
    have p := ModularityOverCMFields.FrobeniusPolynomialPairs.mem_x pQ₀ x
    have := m
    exact ⟨hR.gq.2.2.1 _ m p (WeilDeligneTheory.frob_loc f).1, hQ.reg _ _ m p f⟩
  obtain ⟨BR, hBR⟩ := hR.unr
  obtain ⟨F₀, A, Z, q, kF₀, ⟨nF₀, cmF₀⟩, oA, tA, uF₀, lF₀, dF₀, far, -, qp, bq, sq, ⟨Q, φ₀, mQ, qQ, fφ₀, hσφ⟩, gq⟩ :=
    hCur l k X' r σ (BR.sup id + l) (by omega) ⟨inferInstance, inferInstance⟩ hsl res flat fX' gX' reg
  have gk₀ := Gal_anti kF₀
  have imF₀ := largeImage_of_unramified_extension (l := l) (by omega) kF₀ inferInstance uF₀ kp2 res hd hR.img
  have repF₀ : IsRep (Gal F₀) R := ⟨fun a ha b hb => hR.rep.1 a (gk₀ ha) b (gk₀ hb), hR.rep.2.mono gk₀⟩
  have hdF₀ : TotallyRealModularity.DualRed (Gal F₀) R r := by
    obtain ⟨i, Y, hY⟩ := id hd
    exact ⟨i, Y, fun g hg => hY g (gk₀ hg)⟩
  obtain ⟨π₀, wπ, hπ⟩ := exists_form_of_dual_reduction mf w0 oA ι repF₀ (irreducible_of_big_image imF₀) tA hdF₀
  obtain ⟨B₂, hB₂⟩ := (EllipticTateModule.L.goodReductionBasics₂ F₀ A oA).1
  have ql : q ≠ l := by omega
  have unq : ∀ P : Ideal Zb, P.IsMaximal → (q : Zb) ∈ P → Unram k P R := fun P hP qP => hBR P hP fun p hp pp pP => by
    have e := prime_eq hP pp qp pP qP
    have : id p ≤ BR.sup id := Finset.le_sup hp
    simp only [id] at this
    omega
  obtain ⟨S, hSd⟩ : ∃ S, S = ((B₂ ∪ BR).erase l).erase q := ⟨_, rfl⟩
  have lS : l ∉ S := by simp [hSd]
  have qS : q ∉ S := by simp [hSd]
  have okP : ∀ (P : Ideal Zb), P.IsMaximal → Off S P → (l : Zb) ∉ P → (∃ a, EllipticTateModule.GoodAt F₀ A P a) ∧ Unram k P R := by
    intro P hP o lP
    by_cases qP : (q : Zb) ∈ P
    · exact ⟨gq P hP qP, unq P hP qP⟩
    · obtain ⟨o1, o2⟩ := TotallyRealModularity.ModularityQuadraticParameters.off_union (off_erase (off_erase (hSd ▸ o) qP) lP)
      exact ⟨hB₂ P hP o1, hBR P hP o2⟩
  obtain ⟨NQ, fNQ, gNQ, hNQ⟩ := hQU l k R (BR.erase l) inferInstance hR.rep (by simp)
  obtain ⟨-, NA, fNA, gNA, kNA⟩ := hLA F₀ π₀ wπ.2.2
  have hkp : kp k ≤ F₀ := inf_le_left.trans kF₀
  obtain ⟨Z₂, z1, far₂⟩ := farZ ch far inferInstance hkp fX' gX' (insert l S)
  choose! pz hpz using fun P (m : P ∈ Z₂) => exPrime (z1 P m).1
  obtain ⟨T₀, hT₀, pure₀⟩ : ∃ T₀ : Finset ℕ, (∀ p ∈ T₀, p ∉ insert l S) ∧ (b → ∃ (P₀ : Ideal Zb) (p₀ : ℕ), p₀ ∈ T₀ ∧ p₀.Prime ∧
      (p₀ : Zb) ∈ P₀ ∧ P₀.IsMaximal ∧ ∀ φ, IsFrob k P₀ φ → ∃ t : ℝ, ι (gen R φ⁻¹).val.trace = t ∧
        t ^ 2 ≤ 4 * (GaloisComparison.qq k P₀ : ℝ)) := by
    by_cases hb : b
    · obtain ⟨P₀, m, o, pu⟩ := hR.pure hb (insert l S)
      obtain ⟨p₀, pp, hp⟩ := exPrime m
      refine ⟨{p₀}, fun p h h' => ?_, fun _ => ⟨P₀, p₀, by simp, pp, hp, m, pu⟩⟩
      rw [Finset.mem_singleton.1 h] at h'
      exact o p₀ h' pp hp
    · exact ⟨∅, by simp, fun h => (hb h).elim⟩
  obtain ⟨T₁, hT₁⟩ : ∃ T₁, T₁ = T₀ ∪ Z₂.image pz := ⟨_, rfl⟩
  have T₁S : ∀ p ∈ T₁, p ∉ insert l S := fun p hp => by
    rcases Finset.mem_union.1 (hT₁ ▸ hp) with h | h
    · exact hT₀ p h
    · obtain ⟨P, m, rfl⟩ := Finset.mem_image.1 h
      exact fun h' => (z1 P m).2 _ h' (hpz P m).1 (hpz P m).2
  have hkF₀ : kp F₀ ≤ F₀ := inf_le_left
  have fkp : FiniteDimensional ℚ (kp F₀) :=
    Module.Finite.of_injective (IntermediateField.inclusion hkF₀).toLinearMap (IntermediateField.inclusion hkF₀).injective
  obtain ⟨Z₁, y1, -, y3⟩ := AutomorphyLiftingStatement.reps fkp (fun P => P.IsMaximal ∧ ¬ Off T₁ P) T₁ (fun P h => h)
  obtain ⟨n, hn1, hn⟩ := Nat.exists_infinite_primes (S.sup id + l + 51)
  have nS : n ∉ S := fun h => by
    have h2 : id n ≤ S.sup id := Finset.le_sup h
    simp only [id] at h2
    omega
  obtain ⟨F, S', hF₀F, ⟨nF, cmF⟩, bF, lF, qF, SS', lS', qS', lvF, hU, -, hZF⟩ :=
    hFl CL l F₀ S Z₁ X' (NQ ⊔ NA) X' q n fX' gX' (AutomorphyLiftingStatement.fd_sup fNQ fNA) (go_sup gNQ gNA) fX' gX' (by omega) uF₀
      qp sq hn (by omega) (by omega) lS nS qS ql
      (fun P m => have o := off_of T₁S (y1 P m).1 (y1 P m).2
        ⟨(y1 P m).1, off_mono (Finset.subset_insert l S) o, o l (Finset.mem_insert_self _ _) Fact.out⟩)
  have zP : ∀ P, P.IsMaximal → ¬ Off T₁ P → Off S' P ∧ loc F₀ P ≤ Gal F ∧ Spl F P := by
    intro P hP no
    obtain ⟨P', m', g, hgk, e⟩ := y3 P ⟨hP, no⟩
    obtain ⟨o', hz'⟩ := hZF P' m'
    obtain ⟨hl', hs'⟩ := hz' g hgk
    subst e
    exact ⟨fun p hp pp => TotallyRealModularity.ModularityQuadraticParameters.nat_smul hgk (o' p hp pp), hl', hs'⟩
  have kF : k ≤ F := kF₀.trans hF₀F
  have fF : FiniteDimensional ℚ F := inferInstance
  have hgk := Gal_anti kF
  have genq : L.IsDecomposedGenericPrime k (red R) q := genericPrime_of_frobenius_conj hR.rep.1.red hR.gq gX' kX' cX' redX m₀ pQ₀ fσ qp ql
    (fun P hP h => (sq P hP h).trans gk₀) mQ qQ fφ₀ hσφ fun P hP h g hg => by
      simp [red, unq P hP h g hg]
  have hoff : ∀ P : Ideal Zb, P.IsMaximal → P ∉ {P : Ideal Zb | P.IsMaximal ∧ ¬ Off S' P} → Off S' P :=
    fun P hP hU' => by_contra fun hn => hU' ⟨hP, hn⟩
  have imF := largeImage_of_unramified_extension (l := l) (by omega) kF fF lF.unr kp2 res hd hR.img
  have tg : IsLiftingTarget F {P : Ideal Zb | P.IsMaximal ∧ ¬ Off S' P} R :=
    { rep := ⟨fun a ha b hb => hR.rep.1 a (hgk ha) b (hgk hb), hR.rep.2.mono hgk⟩
      det := fun g h => hR.det g (hgk h)
      unr := fun P hP hU' hlP g h => (okP P hP (off_mono SS' (hoff P hP hU')) hlP).2 g ⟨h.1, hgk h.2⟩
      box := fun P hP hlP => box_up fF kF (hR.box P hP hlP)
      img := Or.inl imF
      gen := hGO l k F (red R) q kF genq qF
      triv := fun P hP g h => redX g ((hU P hP.1 hP.2).1 h)
      uni := fun P hP g h => by
        have hl := not_mem lS' hP.1 hP.2
        by_cases o : Off (BR.erase l) P
        · rw [hBR P hP.1 (off_erase o hl) g ⟨h.1, hgk h.2⟩]
          simp
        · have hN := (hU P hP.1 hP.2).2 h
          rw [Gal_sup] at hN
          exact hNQ P hP.1 o hl g ⟨⟨h.1, hgk h.2⟩, hN.1⟩ }
  have hyF : L.KnownFormCongruenceHypotheses ι R π₀ := ⟨wπ, fun P hP hl => (hπ P hP (lF₀ P hP hl).2).1, insert l S, fun P hP o => by
    obtain ⟨o1, o2⟩ := TotallyRealModularity.ModularityQuadraticParameters.not_mem_and_off_of_off_insert Fact.out o
    have g := (okP P hP o2 o1).1
    exact ⟨(hπ P hP g).1, (hπ P hP g).2 o1⟩⟩
  obtain ⟨π₂, B, hB, lev₂, cg₂⟩ := hBc l F₀ F (NQ ⊔ NA) ι R π₀ S' T₁ hF₀F hyF
    (fun P hP τ hτ hN => kNA P hP τ hτ (by rw [Gal_sup] at hN; exact hN.2)) repF₀ (irreducible_of_big_image imF)
    (fun P hP o => by
      by_cases hl : (l : Zb) ∈ P
      · exact (hπ P hP (lF₀ P hP hl).2).1
      · exact (hπ P hP (okP P hP (off_mono SS' o) hl).1).1) (fun P hP no => (hU P hP no).2)
    (fun P hP no => ⟨(zP P hP no).1, (zP P hP no).2.1, fun φ hφ => by
      have o := off_of T₁S hP no
      obtain ⟨o1, o2⟩ := TotallyRealModularity.ModularityQuadraticParameters.not_mem_and_off_of_off_insert Fact.out o
      exact (hπ P hP (okP P hP o2 o1).1).2 o1 φ hφ⟩)
  obtain ⟨π, lev, fr⟩ := hL l F ι B _ π₂ R bF lF lvF tg lev₂ cg₂ (hT F π₂ lev₂.1) (fun hb => by
    obtain ⟨P₀, p₀, hp₀, pp₀, pP₀, m', pu⟩ := pure₀ hb
    have mT : p₀ ∈ T₁ := hT₁ ▸ Finset.mem_union_left _ hp₀
    have n₀ : ¬ Off T₁ P₀ := fun o => o p₀ mT pp₀ pP₀
    obtain ⟨oS', hloc, sp⟩ := zP P₀ m' n₀
    obtain ⟨o1, o2⟩ := TotallyRealModularity.ModularityQuadraticParameters.not_mem_and_off_of_off_insert Fact.out (off_of T₁S m' n₀)
    exact ⟨P₀, m', ⟨off_one m' pp₀ pP₀ fun h => hB p₀ h mT, fun h => h.2 oS', o1, sp⟩, fun φ hφ =>
      pure_up kF m' o1 (PolarisedDeformation.hu.hom_gen hR.rep.1) (okP P₀ m' o2 o1).2 hR.det pu hφ⟩)
  refine ⟨F, nF, cmF, π, Z₂, q, kF, lF.unr, ⟨fun P m => ⟨(z1 P m).1, fun g hg => ?_⟩, fun g hg => ?_⟩, genq, qF,
    lev.1, fun P hP hl => lev.2.1 P hP fun h => lvF.ne P h hl, insert l (B ∪ S'), fun P hP o hD => ?_⟩
  · have hm := isMaximal_galois_smul₃ g (z1 P m).1
    have mT : pz P ∈ T₁ := hT₁ ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ m)
    have no : ¬ Off T₁ (g • P) := fun o => o (pz P) mT (hpz P m).1 (natCast_mem_galois_smul hg (hpz P m).2)
    exact fun y hy => (zP _ hm no).2.1 ⟨hy, (far₂.spl P m).2 g hg hy⟩
  · obtain ⟨P, m, P', m', a, ha, c, hc, e⟩ := far₂.gen g hg
    exact ⟨P, m, P', m', a, ha, c, hc, Gal_anti XX' e⟩
  · obtain ⟨o1, o2⟩ := TotallyRealModularity.ModularityQuadraticParameters.not_mem_and_off_of_off_insert Fact.out o
    obtain ⟨o3, o4⟩ := TotallyRealModularity.ModularityQuadraticParameters.off_union o2
    exact ⟨lev.2.1 P hP fun h => h.2 o4, fr P hP ⟨o3, fun h => h.2 o4, o1, fun x hx => hD hx.1⟩⟩
end ModularityOverCMFields
namespace ModularityOverCMFields.U
section
open ModularityOverCMFields.CMGaloisClosure

theorem potential_modularity_galois_unram_reduction (H : RamanujanSelberg.TemperedSatakeParameter.H) : GaloisPotentialModularityUnramImpl := by
  rintro b ⟨c, hP⟩ hC - hB h0 hW hE hK hI
  refine ⟨max c 5, fun l _ k X _ _ ι R r q₀ hl hS hQ hR fX gX => ?_⟩
  have hc : c < l := lt_of_le_of_lt (le_max_left _ _) hl
  have h5 : 5 < l := lt_of_le_of_lt (le_max_right _ _) hl
  obtain ⟨F, nF, cF, π, Z, q, hkF, uF, far, gq, sq, w, sl, B, m⟩ := hP l k X ι R r q₀ hc hS hQ hR fX gX
  obtain ⟨K, nK, cK, gK, hFK, eK⟩ := exists_cm_galois_closure hkF
  have uK : UnramIn l K := unr_core eK uF
  have hkK := hkF.trans hFK
  have gk := Gal_anti hkK
  have rep : IsRep (Gal K) R := ⟨fun a ha b hb => hQ.rep.1 a (gk ha) b (gk hb), hQ.rep.2.mono gk⟩
  obtain ⟨-, sl2, -⟩ := hK l k K r h5.le (inferInstance : FiniteDimensional ℚ K) gK uK hR.res
  have dK : TotallyRealModularity.DualRed (Gal K) R r := by
    obtain ⟨i, Y, hd⟩ := hR.dual
    exact ⟨i, Y, fun g hg => hd g (gk hg)⟩
  have hi : Irr (Gal K) (red R) := TotallyRealModularity.ModularityQuadraticParameters.irr_mono inf_le_left (hI l K (red R) h5 (AutomorphyLiftingStatement.IsHom.red rep.1)
    (fun g hg => LiftingChainCMField.det_one hg.2 (hQ.det g (gk hg.1))) (.inl (largeImage_of_specialLinear_le dK sl2)))
  obtain ⟨A, uA, rA, cA, pr, sA, eA⟩ := bcD H hB h0 hW hE hFK w
  have fr : ∀ P hP, Off B P → Dec P ≤ Gal K → UnramifiedWithFrobeniusCharpoly ι K P R (hs (GaloisComparison.qq K P) (sI A P hP)) ∧ AutomorphicTensorProduct.SphI A (pt K P hP).v :=
    fun P hP o d => by
      obtain ⟨s, f⟩ := m P hP o (d.trans (Gal_anti hFK))
      have dl : loc F P ≤ Gal K := inf_le_left.trans d
      have f' := IrreducibilityFromTraces.fr_up hFK hP dl f
      have q' : GaloisComparison.qq K P = GaloisComparison.qq F P := PolarisedDeformation.mh1.residueCard_eq_of_split₂ hFK hP dl
      refine ⟨?_, sA P hP s⟩
      rw [eA P hP s dl, q']
      exact f'
  obtain ⟨π', rfl⟩ := hC l K ι A R uA rA cA rep hi ⟨B, fun P hP o d => (fr P hP o d).1⟩
  have uπ : π'.Unitary := uA _ (Multiset.mem_singleton_self _)
  have parC : ∀ w, π'.parC w = {(1, 0), (-1, 0)} := fun w => by simpa [TotallyRealFunctoriality.coI] using cA w
  have prπ : ∀ᶠ v in cofinite, (RamanujanSelberg.satR π' v).prod = 1 := pr.mono fun v h => by rwa [TotallyRealModularity.Bx.satI_singleton₂] at h
  have gp : Gal k ≤ Gal (kp k) := Gal_anti inf_le_left
  have spl : ∀ P ∈ Z, Dec P ≤ Gal K := fun P hP => dec_core eK fun x hx => (far.spl P hP).2 x (gp hx)
  refine ⟨K, nK, cK, π', q, gK, uK, fun g hg => ?_, gq, fun P hP hq => dec_core eK fun x _ =>
    sq _ (WeilDeligneTheory.max_smul _ hP) (nat_smul _ _ hq), ⟨uπ, parC, TotallyRealModularity.cc K 2 π' two_pos uπ prπ⟩,
    fun P hP hl' => ⟨hP, AutomorphicTensorProduct.isobaric_spherical_singleton_iff.1 (sA P hP (sl P hP hl'))⟩, B, fun P hP o d => ?_⟩
  · obtain ⟨P, hP, P', hP', a, ha, b', hb, e⟩ := far.gen g hg
    exact ⟨a * b', mul_mem (spl P hP ha) (spl P' hP' hb), e⟩
  · obtain ⟨f, s⟩ := fr P hP o d
    refine ⟨⟨hP, AutomorphicTensorProduct.isobaric_spherical_singleton_iff.1 s⟩, ?_⟩
    have e : sI {cf π' two_pos} P hP = AutomorphicTensorProduct.sat (π'.loc (pt K P hP).v) := TotallyRealModularity.Bx.satI_singleton₂ _ _ _
    rw [e] at f
    exact f
end
section
open GenericPrimeChange

theorem fontaine_mazur_unram_reduction : FontaineMazurUnramImplication := by
  rintro b ⟨C1, pm⟩ ds ⟨C2, cg⟩ ⟨C3, ml⟩ kp hI
  refine ⟨max (max (max C1 C2) C3) 5, fun l _ k _ _ ι R r q hC sp hq rq => ?_⟩
  have c1 : C1 < l := by omega
  have c2 : C2 < l := by omega
  have c3 : C3 < l := by omega
  obtain ⟨X₀, f₀, h₀, -⟩ := closure_ex (⊥ : Fld)
  obtain ⟨K₁, _, _, π₁, q₁, g₁, u₁, -, gq, s₁, m₁⟩ := pm l k X₀ ι R r q c1 sp hq rq f₀ h₀
  obtain ⟨X, fX, gX, hX⟩ := closure_ex K₁
  obtain ⟨K₂, _, _, π₂, q₂, g₂, u₂, d₂, -, -, m₂⟩ := pm l k X ι R r q c1 sp hq rq fX gX
  have two : Two l k K₁ K₂ := ⟨g₁, g₂, ⟨⟨inferInstance, inferInstance⟩, ⟨inferInstance, inferInstance⟩⟩, disj_mono hX d₂,
    ⟨u₁, u₂⟩⟩
  obtain ⟨ρ, hρ⟩ := ds l k K₁ K₂ ι R π₁ π₂ two hq.rep hq.unr hq.det
    (irr_two kp hI (by omega) two hq.rep hq.det rq.res rq.dual) m₁ m₂
  have hF := cg l k K₁ K₂ ι R r q₁ ρ c2 sp (hypotheses_false_of_genericPrime hq gq) rq.res rq.dual two s₁ hρ
  exact ml l k ι R q₁ ρ c3 sp (hypotheses_change_genericPrime hq gq) hF
end
end ModularityOverCMFields.U
