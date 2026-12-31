import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.BaseChange
import Gln.Functoriality.SmallRank.GaloisRepresentations.ModularityLiftingCM.Statements
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.LocalParameter
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.Temperedness
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.SphericalEigenvalues
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp Hecke)
open AutomorphicTensorProduct (cf satI und fd)
open TotallyRealModularity (pl hs sI)
set_option linter.unusedSectionVars false
noncomputable section
namespace ModularityOverCMFields
theorem L.baseChangeForLiftingImplication_holds (I : AutomorphicTensorProduct.In) : L.BaseChangeForLiftingImplication := by
  intro hB hX hT hC hCC h0 hW hE hA hL l _ K F N₀ _ _ _ _ ι R π S T₁ hKF hF hKl hR hIrr hS hSN hT₁
  obtain ⟨w0, -, B₀, hB₀⟩ := hF
  have u₀ : AutomorphicTensorProduct.Unit {cf π two_pos} := fun c hc => by rw [Multiset.mem_singleton.1 hc]; exact w0.1
  obtain ⟨A, uA, wb⟩ := hB K F hKF (.inr ‹_›) (.inr ‹_›) _ u₀
  have r₀ : AutomorphicTensorProduct.rank {cf π two_pos} = 2 := by
    rw [AutomorphicTensorProduct.rank, Multiset.map_singleton, Multiset.sum_singleton]
  have sU : ∀ᶠ v in cofinite, (π.loc (AutomorphicTensorProduct.und hKF v)).Sph := BaseChangeAndInduction.eventually_placeUnder (BaseChangeAndInduction.CuspFormLocalComponents₂.sph_ae π)
  have : Infinite (AutomorphicTensorProduct.Pl F) := WeilDeligneTheory.A.infinite_heightOneSpectrum₂
  obtain ⟨v, e, s, s₀⟩ := (wb.and ((PolarisedDeformation.mm2.sph_ae' A).and sU)).exists
  have rA : AutomorphicTensorProduct.rank A = 2 := by
    have a := AutomorphicTensorProduct.card_isobaricSatake_of_spherical I s
    have b := AutomorphicTensorProduct.card_isobaricSatake_of_spherical I (A := {cf π two_pos}) (v := AutomorphicTensorProduct.und hKF v) (AutomorphicTensorProduct.isobaric_spherical_singleton_iff.2 s₀)
    rw [e, Multiset.card_map, b, r₀] at a
    exact a.symm
  have pr : ∀ᶠ v in cofinite, (satI A v).prod = 1 := (wb.and sU).mono fun v ⟨e, s⟩ => by
    have p : (AutomorphicTensorProduct.sat (π.loc (AutomorphicTensorProduct.und hKF v))).prod = 1 := TotallyRealModularity.IwahoriLevelLocal.sat_prod π w0.2.2 _ s
    rw [e, TotallyRealModularity.Bx.satI_singleton₂, Multiset.prod_map_pow, Multiset.map_id', p, one_pow]
  have c₀ : ∀ w', TotallyRealFunctoriality.coI {cf π two_pos} w' = {(1, 0), (-1, 0)} := fun w' => by simpa [TotallyRealFunctoriality.coI] using w0.2.1 w'
  have cA := h0 F A uA rA pr ((hW K F hKF _ A u₀ uA).1 wb fun w' x hx => by
    rw [c₀] at hx
    simpa using hx)
  obtain ⟨Bw, hBw⟩ := LocalLanglandsCorrespondence.pg.off_of_ev wb
  obtain ⟨N, fN, hN⟩ := AutomorphyLiftingStatement.exists_ker (inferInstance : FiniteDimensional ℚ K) hR
  obtain ⟨B₃, hB₃⟩ := DworkFamily.CharacterTwistImage.ram_B fN
  set B : Finset ℕ := B₀ ∪ Bw ∪ B₃ with hBdef
  have loc1 : ∀ P hP, Off B P → ∀ φ, IsFrob F P φ → CuspidalCongruenceTransfer.ReducesToResidualCharpoly ι R (hs (GaloisComparison.qq F P) (sI A P hP)) φ :=
    fun P hP o φ hφ => by
      have o₀ : Off B₀ P := fun p hp => o p (by simp [B, hp])
      have ow : Off Bw P := fun p hp => o p (by simp [B, hp])
      have o₃ : Off B₃ P := fun p hp => o p (by simp [B, hp])
      obtain ⟨sp, hc⟩ := hB₀ P hP o₀
      exact CuspidalCongruenceTransfer.frob_cg I hKF ι R π A P hP sp hR.1.red
        (fun g hg => (hN g (hB₃ P hP o₃ hg.1)).2) (hBw P hP ow) hc φ hφ
  have iR : IsRep (Gal F) R := ⟨fun a ha b hb => hR.1 a (Gal_anti hKF ha) b (Gal_anti hKF hb),
    hR.2.mono fun x hx => Gal_anti hKF hx⟩
  obtain ⟨π', rfl⟩ := CuspidalCongruenceTransfer.cusp_cg ι A R rA cA iR hIrr ⟨B, fun P hP o _ => loc1 P hP o⟩
  have uπ : π'.Unitary := uA _ (Multiset.mem_singleton_self _)
  have parC : ∀ w, π'.parC w = {(1, 0), (-1, 0)} := fun w => by simpa [TotallyRealFunctoriality.coI] using cA w
  have prπ : ∀ᶠ v in cofinite, (RamanujanSelberg.satR π' v).prod = 1 := pr.mono fun v h => by rwa [TotallyRealModularity.Bx.satI_singleton₂] at h
  have cc : π'.IsCC (Hecke.one F) := hCC F 2 π' two_pos uπ prπ
  have w0' : W0 π' := ⟨uπ, parC, cc⟩
  have rw' := (hX K F hKF (.inr ‹_›) (.inr ‹_›) _ _ u₀ uA).1 wb
  have last : ∀ P hP, ∀ g ∈ WeilDeligneTheory.WW F P, Z.tr π' P hP g = Z.tr π P hP g := fun P hP g hg => by
    have := congrFun (rw' P hP) g
    have e2 : WeilDeligneTheory.restrictConjCharacter (PolarisedDeformation.pt F P hP).W 1 (LocalLanglandsCorrespondence.wI (PolarisedDeformation.pt K P hP) {cf π two_pos}) g =
        LocalLanglandsCorrespondence.wI (PolarisedDeformation.pt K P hP) {cf π two_pos} g := by
      have hg' : g ∈ (PolarisedDeformation.pt F P hP).W := hg
      simp [WeilDeligneTheory.restrictConjCharacter, WeilDeligneTheory.subgroupExtendByZero₃, hg']
    exact this.trans e2
  have sph : ∀ P : Ideal Zb, P.IsMaximal → Off S P → PolarisedDeformation.Sph π' P := fun P hP o => by
    obtain ⟨hP', s⟩ := hS P hP o
    have x := (hE K F hKF _ _ u₀ uA r₀ wb P hP).1 (AutomorphicTensorProduct.isobaric_spherical_singleton_iff.2 s)
    exact ⟨hP, AutomorphicTensorProduct.isobaric_spherical_singleton_iff.1 x⟩
  have iw : ∀ P ∈ {P : Ideal Zb | P.IsMaximal ∧ ¬ Off S P}, PolarisedDeformation.HasIwahoriFixedVector π' P := fun P hPU => by
    obtain ⟨hP, hO⟩ := hPU
    exact (hL F π' w0' P hP fun τ hτ => by
      have hτW : τ ∈ WeilDeligneTheory.WW F P := ((hA F π' cc).1 P hP).2.2.2 hτ
      rw [last P hP τ hτW]
      exact hKl P hP τ ⟨hτ.1, Gal_anti hKF hτ.2⟩ (hSN P hP hO hτ)).1
  refine ⟨π', B.filter (· ∉ T₁), fun p hp => (Finset.mem_filter.1 hp).2,
    ⟨w0', fun P hP nU => sph P hP (by_contra fun h => nU ⟨hP, h⟩), iw⟩, fun P hP c φ hφ => ?_⟩
  by_cases o : Off T₁ P
  · have oB : Off B P := fun p hp pp => by
      by_cases m : p ∈ T₁
      · exact o p m pp
      · exact c.1 p (Finset.mem_filter.2 ⟨hp, m⟩) pp
    have h := loc1 P hP oB φ hφ
    rwa [BaseChangeFrobenius.hp2_eq] at h
  · obtain ⟨oS, hloc, hc⟩ := hT₁ P hP o
    have := hP
    have q : GaloisComparison.qq F P = GaloisComparison.qq K P := PolarisedDeformation.hi.qq_eq_of_loc_le_gal hKF hloc
    have hK : IsFrob K P φ := ⟨Gal_anti hKF hφ.1, fun x => by
      change φ • x - x ^ GaloisComparison.qq K P ∈ P
      rw [← q]
      exact hφ.2 x⟩
    obtain ⟨H, h1, h2⟩ := hc φ hK
    obtain ⟨hP', s⟩ := hS P hP oS
    have e := ((hE K F hKF _ _ u₀ uA r₀ wb P hP).2 hloc).2 (AutomorphicTensorProduct.isobaric_spherical_singleton_iff.2 s)
    refine ⟨H, ?_, h2⟩
    rw [h1, ← BaseChangeFrobenius.hp2_eq π', ← BaseChangeFrobenius.hp2_eq π, q, e]
theorem L.bcL (I : AutomorphicTensorProduct.In) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems) (bw : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (x2 : TotallyRealFunctoriality.X2) (tb : TotallyRealModularity.BaseChangeInductionTraces) (w0 : WeightZeroOrTowerImplication)
    (wt : WtC) (ex : SphericalBaseChangeExactCM) : L.BcL :=
  L.baseChangeForLiftingImplication_holds I bw x2 tb (TotallyRealModularity.cuspCMOf TotallyRealModularity.chebotarevDegreeOne_holds) TotallyRealModularity.cc w0 wt ex (Z.localParameterDetOne_of S) (Z.inertiaTrivialSphericalOrSteinberg_of S C Z.psU)
end ModularityOverCMFields
