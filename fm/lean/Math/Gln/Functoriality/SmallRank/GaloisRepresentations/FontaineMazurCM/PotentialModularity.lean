import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCM.FieldsAndFrobenius
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityLiftingCM.BaseChange
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.ResidualPotentialModularity
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.NonintegralJInvariant
import Gln.Functoriality.SmallRank.LFunctions.EllipticCurvesOverCMFields.ComplexGammaFactor
import Gln.Functoriality.SmallRank.EllipticCurves.HasseWeilCM.ParameterBaseChange
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCM.ChebotarevPlaces
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp Hecke)
open PolarisedDeformation (pt Sph kp Spl)
open EllipticTateModule (IsEllipticCurveOver GoodAt TorIso Tate du md)
open AutomorphicTensorProduct (Isob cf satI)
open TotallyRealModularity (hp2 pl hs sI sE)
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields.PotentialModularityFields
variable {l : ℕ} [Fact l.Prime]

theorem infinityParameters_of_elliptic_weights (w0 : WeightZeroOrTowerImplication) {K : Fld} [NumberField K] [IsCMField K] (A : Isob K) (uA : AutomorphicTensorProduct.Unit A) (rk : AutomorphicTensorProduct.rank A = 2)
    (hi : ∀ φ, BaseChangeAndInduction.isobaricInfinitesimalCharacter A φ = {1 / 2, -1 / 2}) (pr : ∀ᶠ v in cofinite, (satI A v).prod = 1) (w) :
    TotallyRealFunctoriality.coI A w = {(1, 0), (-1, 0)} := by
  refine w0 K A uA rk pr (fun w x hx => ?_) w
  have sh : ∀ a : ℤ × ℂ, a.1.natAbs = 1 ∧ a.2 = 0 → a = (1, 0) ∨ a = (-1, 0) := fun ⟨a, b⟩ ⟨h1, h2⟩ => by
    simp only at h1 h2
    subst h2
    rcases Int.natAbs_eq a with h | h <;> rw [h1] at h <;> simp [h]
  by_cases hall : ∀ c ∈ A, c.rk = 1
  · have h2 : Multiset.card A = 2 := by
      rw [← rk, AutomorphicTensorProduct.rank, Multiset.map_congr rfl hall]
      simp
    obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.1 h2
    have ra : a.rk = 1 := hall a (by simp)
    have rb : b.rk = 1 := hall b (by simp)
    have ua : a.f.Unitary := uA a (by simp)
    have ub : b.f.Unitary := uA b (by simp)
    have hx2 : x ∈ a.f.parC w + b.f.parC w := by rwa [TotallyRealModularity.ChebotarevDegreeOne₃.coI_pair] at hx
    obtain ⟨⟨n, χ₁⟩, hn⟩ := a
    obtain ⟨⟨m, χ₂⟩, hm⟩ := b
    obtain rfl : n = 1 := ra
    obtain rfl : m = 1 := rb
    have u₁ : χ₁.Unitary := ua
    have u₂ : χ₂.Unitary := ub
    have c1 : Multiset.card (χ₁.parC w) = 1 := by simpa [TotallyRealFunctoriality.coI, AutomorphicTensorProduct.CF.f, AutomorphicTensorProduct.rank, AutomorphicTensorProduct.CF.rk] using TotallyRealModularity.Bx.card_coI_eq_rank ({cf χ₁ one_pos} : Isob K) w
    have c2 : Multiset.card (χ₂.parC w) = 1 := by simpa [TotallyRealFunctoriality.coI, AutomorphicTensorProduct.CF.f, AutomorphicTensorProduct.rank, AutomorphicTensorProduct.CF.rk] using TotallyRealModularity.Bx.card_coI_eq_rank ({cf χ₂ one_pos} : Isob K) w
    obtain ⟨a, ha⟩ := Multiset.card_eq_one.1 c1
    obtain ⟨b, hb⟩ := Multiset.card_eq_one.1 c2
    obtain ⟨s1, s2⟩ := GodementJacquetRankOne.inf_sh χ₁ χ₂ u₁ u₂ hi w ha hb
    rcases Multiset.mem_add.1 hx2 with h | h
    · have : x = a := by
        have h' : x ∈ χ₁.parC w := h
        simpa [ha] using h'
      exact this ▸ sh a s1
    · have : x = b := by
        have h' : x ∈ χ₂.parC w := h
        simpa [hb] using h'
      exact this ▸ sh b s2
  · obtain ⟨π, rfl⟩ := NonintegralJNoCM.one_of hall rk
    have u : π.Unitary := uA (cf π two_pos) (by simp)
    have hi' : ∀ φ, π.inf φ = {1 / 2, -1 / 2} := fun φ => by simpa [BaseChangeAndInduction.isobaricInfinitesimalCharacter, AutomorphicTensorProduct.CF.f, cf] using hi φ
    exact NonintegralJNoCM.complexParameter_eq_one_or_neg_one π u hi' w x (by simpa [TotallyRealFunctoriality.coI, AutomorphicTensorProduct.CF.f, cf] using hx)

theorem exists_form_of_dual_reduction (mf : IsobaricModularityOverCMFields) (w0 : WeightZeroOrTowerImplication) {k : Fld} [NumberField k] [IsCMField k] {A : WeierstrassCurve Qb} (hA : IsEllipticCurveOver k A)
    (ι : Ql l ≃+* ℂ) {R : Rep 2 (Ol l)} {r : Rep 2 (ZMod l)} (hR : IsRep (Gal k) R) (irr : Irr (Gal k) (red R))
    (ti : TorIso k (Gal k) A r) (hd : TotallyRealModularity.DualRed (Gal k) R r) :
    ∃ π : Cusp k (Fin 2), W0 π ∧ ∀ P hP, (∃ a, GoodAt k A P a) → Sph π P ∧ ((l : Zb) ∉ P → ∀ φ, IsFrob k P φ →
      ∃ H : (Ol l)[X], (H.map (algebraMap (Ol l) (Ql l))).map ι.toRingHom = hp2 π P hP ∧
        H.map (residue (Ol l)) = (red R φ⁻¹).val.charpoly) := by
  let W : WeierstrassCurve k := ⟨⟨_, hA.a₁⟩, ⟨_, hA.a₂⟩, ⟨_, hA.a₃⟩, ⟨_, hA.a₄⟩, ⟨_, hA.a₆⟩⟩
  have eW : W.map (algebraMap k Qb) = A := rfl
  have hΔ : W.Δ ≠ 0 := fun h => hA.ne (by rw [← eW, WeierstrassCurve.map_Δ, h, map_zero])
  have : W.IsElliptic := ⟨hΔ.isUnit⟩
  obtain ⟨A', hM⟩ := mf k W
  obtain ⟨e, ρ, hT⟩ := ((EllipticTateModule.L.existenceProperty k A hA).2.2.2.2 l).1
  have iso := ti e ρ hT
  have good : ∀ P hP, (∃ a, GoodAt k A P a) → TotallyRealModularity.Good W (pl k P hP) := fun P hP ⟨a₀, g₀⟩ => by
    have b := EllipticTateModule.br k (algebraMap k Qb) k W (pl k P hP) P (fun x => ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨y, h⟩ => h ▸ y.2⟩) hΔ hP
      (fun x z e => by
        have : z = algebraMap (𝓞 k) Zb x := Subtype.ext e
        rw [this]; rfl)
    rw [eW] at b
    exact b.2.2.2 a₀ g₀
  have cgp : ∀ P hP, (∃ a, GoodAt k A P a) → (l : Zb) ∉ P → ∀ φ, IsFrob k P φ →
      CuspidalCongruenceTransfer.ReducesToResidualCharpoly ι R (hs (GaloisComparison.qq k P) (sE W (pl k P hP))) φ := fun P hP ⟨a₀, g₀⟩ hl φ hφ => by
    have b := EllipticTateModule.br k (algebraMap k Qb) k W (pl k P hP) P (fun x => ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨y, h⟩ => h ▸ y.2⟩) hΔ hP
      (fun x z e => by
        have : z = algebraMap (𝓞 k) Zb x := Subtype.ext e
        rw [this]; rfl)
    rw [eW] at b
    have gd := b.2.2.2 a₀ g₀
    obtain ⟨u, t⟩ := EllipticTateModule.L.tateModuleGoodReduction₂ l k A e ρ P _ hA hT hP (b.2.2.1 gd) hl
    have d := EllipticTateModule.du' l (Gal k) ρ
    refine ⟨(du ρ φ⁻¹).val.charpoly, ?_, TotallyRealModularity.SolubleFieldChebotarev.charpoly_dual_map_residue iso hd (inv_mem hφ.1)⟩
    have e1 : ((du ρ φ⁻¹).val.charpoly.map (algebraMap (Ol l) (Ql l))) = (gen (du ρ) φ⁻¹).val.charpoly := by
      rw [← Matrix.charpoly_map]
      rfl
    rw [e1, TotallyRealModularity.ModularityQuadraticParameters.hs_sE_eq_map_HE, d.2.1 (((EllipticTateModule.L.existenceProperty k A hA).2.2.2.2 l).2 e ρ hT).1 φ hφ.1 _ (EllipticTateModule.normOfPlaceUnder k P) (t φ hφ).1
      (by rw [(t φ hφ).2.1]; simp)]
    simp [TotallyRealModularity.HeckePolynomialOfCurve, EllipticTateModule.normOfPlaceUnder, GaloisComparison.qq]
  obtain ⟨B₂, hB₂⟩ := (EllipticTateModule.L.goodReductionBasics₂ k A hA).1
  have pr : ∀ᶠ v in cofinite, (satI A' v).prod = 1 := ((TotallyRealModularity.gm k W).2).mono fun v hv => by
    rw [(IntegralJLocalFactor.spherical_and_satake_eq_of_good hM v hv).2, TotallyRealModularity.SolubleFieldChebotarev.prod_satakeParameters_ellipticCurve]
  have cA := infinityParameters_of_elliptic_weights w0 A' hM.1 hM.2.1 hM.2.2.1 pr
  have hf : TotallyRealModularity.AlmostAllDegreeOnePlaces k fun P hP => ∀ φ, IsFrob k P φ → CuspidalCongruenceTransfer.ReducesToResidualCharpoly ι R (hs (GaloisComparison.qq k P) (sI A' P hP)) φ := by
    refine ⟨insert l B₂, fun P hP o _ φ hφ => ?_⟩
    obtain ⟨o1, o2⟩ := TotallyRealModularity.ModularityQuadraticParameters.not_mem_and_off_of_off_insert Fact.out o
    have g := hB₂ P hP o2
    rw [(hM.2.2.2 P hP (good P hP g)).2]
    exact cgp P hP g o1 φ hφ
  obtain ⟨π, rfl⟩ := CuspidalCongruenceTransfer.cusp_cg ι A' R hM.2.1 cA hR irr hf
  have uπ : π.Unitary := hM.1 _ (Multiset.mem_singleton_self _)
  have parC : ∀ w, π.parC w = {(1, 0), (-1, 0)} := fun w => by simpa [TotallyRealFunctoriality.coI] using cA w
  have prπ : ∀ᶠ v in cofinite, (RamanujanSelberg.satR π v).prod = 1 := pr.mono fun v h => by rwa [TotallyRealModularity.Bx.satI_singleton₂] at h
  refine ⟨π, ⟨uπ, parC, TotallyRealModularity.cc k 2 π two_pos uπ prπ⟩, fun P hP g => ?_⟩
  have m := hM.2.2.2 P hP (good P hP g)
  refine ⟨⟨hP, AutomorphicTensorProduct.isobaric_spherical_singleton_iff.1 m.1⟩, fun hl φ hφ => ?_⟩
  have h := cgp P hP g hl φ hφ
  rw [← m.2, BaseChangeFrobenius.hp2_eq] at h
  exact h

end ModularityOverCMFields.PotentialModularityFields
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke)
open PolarisedDeformation (pt Sph HasIwahoriFixedVector UnramifiedWithFrobeniusCharpoly Lrg kp Spl)
open TotallyRealModularity (hp2 pl)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
noncomputable section
namespace ModularityOverCMFields
open BigImageIrreducibility LiftingHypothesesRestriction PotentialModularityFields in
theorem U.potential_modularity_reduction (w0 : WeightZeroOrTowerImplication) (ch : TotallyRealModularity.ChebotarevDegreeOne₂) : U.PotentialModularityImplication₂ := by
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
      (fun g hg => res.det g hg.2) ⟨i, Y, fun g hg => hY g hg.2⟩ (hR.box P hP hl)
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
  obtain ⟨F, S', hF₀F, ⟨nF, cmF⟩, bF, lF, -, qF, SS', lS', qS', lvF, hU, hZF⟩ :=
    hFl CL l k F₀ S Z₁ X' (NQ ⊔ NA) q n fX' gX' (AutomorphyLiftingStatement.fd_sup fNQ fNA) (go_sup gNQ gNA) (by omega) uF₀
      ⟨inferInstance, inferInstance⟩ kF₀ hsl dF₀ qp sq hn (by omega) (by omega) lS nS qS ql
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
end
end
