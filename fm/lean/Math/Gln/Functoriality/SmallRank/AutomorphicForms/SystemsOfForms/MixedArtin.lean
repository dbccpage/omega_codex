import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.CosetProjectors
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.LocalFactors
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.SymmetricPowerInduction
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.PrescribedCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.WeilCharactersSupports
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.NonsplitInduction
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.Main
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.TensorProductBaseCase
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.CyclicPatching
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.SolubleSteps
import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.MatrixAveraging
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.SphericalBaseChange
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.InfinitesimalCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.InfinitesimalCharacters
import Gln.Functoriality.SmallRank.Statements.SolubleTransfers.TotallyRealExtensionSteps
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.StrongArtin
import Gln.Functoriality.SmallRank.LFunctions.Asai.DualsAndTwists
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.BrauerScalarProducts
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace SolubleTowers.MixedArtinSystems
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SymmetricPowerDeduction.Loc LocalLanglandsCorrespondence
open SolubleTowers.N
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
variable {k : Fld} [NumberField k]
theorem weilSystem_of_isMaximal₂ (A : Isob k) {P : Ideal Zb} (hP : P.IsMaximal) : wS A P = wI (PolarisedDeformation.pt k P hP) A := dif_pos hP
theorem weilSystem_of_not_isMaximal₂ (A : Isob k) {P : Ideal Zb} (hP : ¬ P.IsMaximal) : wS A P = 0 := dif_neg hP
theorem localChar_eq_weilChar_support (I : In) (Z : SupercuspidalCorrespondenceExists) (A : Isob k) (P : Ideal Zb) (hP : P.IsMaximal) :
    wI (PolarisedDeformation.pt k P hP) A = continuous_galois_character_reciprocity.SupportCharacterSum (PolarisedDeformation.pt k P hP) (sP A P hP) := rect.isobaricChar_eq_sum_isobaricSupport Z I.glob (recS galA) (PolarisedDeformation.pt k P hP) A
theorem ic (I : In) (Z : SupercuspidalCorrespondenceExists) (A : Isob k) (P : Ideal Zb) (hP : P.IsMaximal) : IC (PolarisedDeformation.pt k P hP) (rank A) (wS A P) := by
  obtain ⟨s, hs⟩ := Z (PolarisedDeformation.pt k P hP)
  have iw := continuous_galois_character_reciprocity.ic_rk_Wc galA Z hs (pg.cus_sP_holds A P hP)
  rw [pg.rank_localSupport] at iw
  rw [weilSystem_of_isMaximal₂ A hP, localChar_eq_weilChar_support I Z]
  exact iw
theorem localChar_eq_zero_of_not_mem_weil (Z : SupercuspidalCorrespondenceExists) (A : Isob k) {P : Ideal Zb} (hP : P.IsMaximal) {g : G} (hg : g ∉ (PolarisedDeformation.pt k P hP).W) : wI (PolarisedDeformation.pt k P hP) A g = 0 :=
  bct.wI_eq_zero_of_notMem Z M.rs (PolarisedDeformation.pt k P hP) A hg
theorem localChar_congr_place {P : Ideal Zb} {m : P.IsMaximal} {v v' : AutomorphicTensorProduct.Pl k} (o : P.under (𝓞 k) = v.asIdeal)
    (o' : P.under (𝓞 k) = v'.asIdeal) (f f' : FiniteDimensional ℚ k) (h : v = v') (T : Isob k) :
    wI (Pt.mk k f v P m o) T = wI (Pt.mk k f' v' P m o') T := by
  subst h; rfl
theorem mixed_characterSystem_conj_equivariant (Z : SupercuspidalCorrespondenceExists) (A : Isob k) {s : G} (hs : s ∈ Gal k) (P : Ideal Zb) (g : G) :
    wS A (s • P) (s * g * s⁻¹) = wS A P g := by
  by_cases hP : P.IsMaximal
  · have hQ : (s • P).IsMaximal := WeilDeligneTheory.max_smul s hP
    have ho : (s • P).under (𝓞 k) = (PolarisedDeformation.pt k P hP).v.asIdeal := LocalLanglandsCorrespondence.ml.under_smul hs
    have R := (M.rt Z).2 (PolarisedDeformation.pt k P hP) s hQ ho A hs
    have hc := (WeilDeligneTheory.weil.conj (PolarisedDeformation.pt k P hP) s (s * g * s⁻¹) hs).1
    have e0 : s⁻¹ * (s * g * s⁻¹) * s = g := by group
    rw [weilSystem_of_isMaximal₂ A hQ, weilSystem_of_isMaximal₂ A hP]
    have E : wI (PolarisedDeformation.pt k (s • P) hQ) A = restrictConjCharacter (WW k (s • P)) s (wI (PolarisedDeformation.pt k P hP) A) :=
      (localChar_congr_place (PolarisedDeformation.pt k (s • P) hQ).ov ho _ _ (IsDedekindDomain.HeightOneSpectrum.ext ((PolarisedDeformation.pt k (s • P) hQ).ov.symm.trans ho)) A).trans R
    rw [E]
    by_cases hg : g ∈ WW k P
    · have m : s * g * s⁻¹ ∈ WW k (s • P) := hc.2 (by rw [e0]; exact hg)
      rw [restrictConjCharacter_of_mem m, e0]
    · have m : s * g * s⁻¹ ∉ WW k (s • P) := fun m => hg (by have := hc.1 m; rwa [e0] at this)
      rw [restrictConjCharacter_of_not_mem m, localChar_eq_zero_of_not_mem_weil Z A hP hg]
  · have hQ : ¬ (s • P).IsMaximal := fun m => hP (by
      have := WeilDeligneTheory.max_smul s⁻¹ m
      rwa [inv_smul_smul] at this)
    rw [weilSystem_of_not_isMaximal₂ A hP, weilSystem_of_not_isMaximal₂ A hQ]; rfl
theorem add (Z : SupercuspidalCorrespondenceExists) (A B : Isob k) : wS (A + B) = wS A + wS B := funext fun P => by
  by_cases hP : P.IsMaximal
  · rw [Pi.add_apply, weilSystem_of_isMaximal₂ _ hP, weilSystem_of_isMaximal₂ _ hP, weilSystem_of_isMaximal₂ _ hP]
    exact bct.wI_map_add Z M.rs (PolarisedDeformation.pt k P hP) A B
  · rw [Pi.add_apply, weilSystem_of_not_isMaximal₂ _ hP, weilSystem_of_not_isMaximal₂ _ hP, weilSystem_of_not_isMaximal₂ _ hP, add_zero]
theorem dual (I : In) (Z : SupercuspidalCorrespondenceExists) (A : Isob k) : wS (dualI A) = fun P => dv (wS A P) := funext fun P => by
  by_cases hP : P.IsMaximal
  · obtain ⟨s, hs⟩ := Z (PolarisedDeformation.pt k P hP)
    rw [weilSystem_of_isMaximal₂ _ hP, weilSystem_of_isMaximal₂ _ hP, localChar_eq_weilChar_support I Z, localChar_eq_weilChar_support I Z, ← continuous_galois_character_reciprocity.weilParam_map_dualClass Z hs (pg.cus_sP_holds A P hP)]
    exact congrArg _ ((pg.localSupport_eq_coe_isobaricSupport _ P hP).trans (pg.isobaricSupport_dual I A _))
  · rw [weilSystem_of_not_isMaximal₂ _ hP, weilSystem_of_not_isMaximal₂ _ hP]; rfl
theorem tw (I : In) (Z : SupercuspidalCorrespondenceExists) (η : Hecke k) (A : Isob k) : wS (twI η A) = wS A * hq η := funext fun P => by
  by_cases hP : P.IsMaximal
  · rw [Pi.mul_apply, weilSystem_of_isMaximal₂ _ hP, weilSystem_of_isMaximal₂ _ hP, hq, dif_pos hP]
    exact bct.wI_twI Z I.glob M.ri M.rf M.rs η A hP
  · rw [Pi.mul_apply, weilSystem_of_not_isMaximal₂ _ hP, weilSystem_of_not_isMaximal₂ _ hP, zero_mul]
set_option backward.isDefEq.respectTransparency false in
theorem heckeSystem_of_isArtin {ψ : Gal k →* ℂˣ} {η : Hecke k} (f : HasFiniteLevel₅ ψ) (a : AutomorphicRepresentationsGL.IsArt ψ η) : hq η = cS k ψ := funext fun P => by
  by_cases hP : P.IsMaximal
  · rw [hq, dif_pos hP, cS, if_pos hP]
    funext g
    by_cases hg : g ∈ WW k P
    · have gk := InductionMatching.W_le P hP hg
      have e := ((art k).2.2 ψ η f a).2 P hP ⟨g, gk⟩ ⟨g, hg⟩ rfl
      rw [InductionMatching.res1 hg, subgroupExtendByZero_of_mem₂ _ gk, e, chQ, subgroupExtendByZero_of_mem₂ _ hg]
      rfl
    · rw [restrictConjCharacter_of_not_mem hg, chQ, subgroupExtendByZero_of_not_mem _ hg]
  · rw [hq, dif_neg hP, cS, if_neg hP]
theorem supp_eq (I : In) (Z : SupercuspidalCorrespondenceExists) (A B : Isob k) (P : Ideal Zb) (hP : P.IsMaximal) :
    wS A P = wS B P ↔ isobaricSupport A (PolarisedDeformation.pt k P hP).v = isobaricSupport B (PolarisedDeformation.pt k P hP).v := by
  rw [← tg.localSupport_eq_isobaricSupport A P hP, ← tg.localSupport_eq_isobaricSupport B P hP, weilSystem_of_isMaximal₂ _ hP, weilSystem_of_isMaximal₂ _ hP, localChar_eq_weilChar_support I Z, localChar_eq_weilChar_support I Z]
  exact ⟨fun e => CMBaseChange.weilCharacter_injective galA Z (pg.cus_sP_holds A P hP) (pg.cus_sP_holds B P hP) e, fun e => by rw [e]⟩
theorem weilSystem_heckeIsobaric (I : In) (Z : SupercuspidalCorrespondenceExists) (η : Hecke k) : wS (CMBaseChange.heckeCharIsobaric η) = hq η := funext fun P => by
  by_cases hP : P.IsMaximal
  · obtain ⟨s, hs⟩ := Z (PolarisedDeformation.pt k P hP)
    rw [weilSystem_of_isMaximal₂ _ hP, localChar_eq_weilChar_support I Z, hq, dif_pos hP]
    have e : sP (CMBaseChange.heckeCharIsobaric η) P hP = ({BaseChangeAndInduction.ch (x := PolarisedDeformation.pt k P hP) (lch η (PolarisedDeformation.pt k P hP).v)} : Multiset (Cl (PolarisedDeformation.pt k P hP))) := by
      rw [tg.localSupport_eq_isobaricSupport, CMBaseChange.heckeCharIsobaric]
      simp only [isobaricSupport, Multiset.singleton_bind]
      exact BaseChangeAndInduction.QuadraticCharacterInduction.supp_hecke η _
    rw [e]
    simp only [continuous_galois_character_reciprocity.SupportCharacterSum, Multiset.map_singleton, Multiset.sum_singleton]
    exact continuous_galois_character_reciprocity.wc_ch_eq_chQ Z hs (BaseChangeAndInduction.continuous_heckeChar_localChar η _)
  · rw [weilSystem_of_not_isMaximal₂ _ hP, hq, dif_neg hP]
theorem weilChar_eq_res_weilChar_pullback (Z : SupercuspidalCorrespondenceExists) {x y : Pt} {s : G} {c : x.k ≃+* y.k} {e : x.K ≃+* y.K} (T : WeilDeligneTheory.A.Tp x y s c e) (te : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso e)
    (hs : AutomorphicRepresentationsGL.GaloisRepresentationBasics.Tr s x.k y.k) {b : Cl y} (hb : Cu b) : wc y b = restrictConjCharacter y.W s (wc x (pull e.toRingHom b)) := by
  have R := (LocalCoefficients.recs Z).2 x y s e T.pl T.ex.1 (fun a => ⟨c a, T.res a, T.ex.2 a⟩)
    (fun b => ⟨c.symm b, by rw [← T.res]; simp⟩) _ b.out.2 (bct.good_out hb)
  have cu := BaseChangeAndInduction.cuspidal_pull_class te hb
  have w := bct.wc_cl_eq_chP_rec Z (ρ := ⟨b.out.2.Y, b.out.2.π.comp (Matrix.GeneralLinearGroup.map e.toRingHom)⟩) (bct.good_out cu)
  show chP y (rec' y _ b.out.2) = _
  rw [R, bct.paramChar_restrict_smul_prime T.pl hs]
  exact congrArg _ w.symm
theorem conj_pt' (g : BaseChangeAndInduction.Glob) {P : Ideal Zb} (hP : P.IsMaximal) {s : G} {σ : k ≃+* k} (hs : ∀ a : k, (σ a : Qb) = s a)
    (hQ : (s • P).IsMaximal) : ∃ e : (PolarisedDeformation.pt k P hP).K ≃+* (PolarisedDeformation.pt k (s • P) hQ).K, WeilDeligneTheory.A.Tp (PolarisedDeformation.pt k P hP) (PolarisedDeformation.pt k (s • P) hQ) s σ e ∧
      AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso e ∧ ∀ X : Isob k, sP (cjI σ X) P hP = (sP X (s • P) hQ).map (pull e.toRingHom) := by
  obtain ⟨F, t⟩ := WeilDeligneTheory.A.exists_localTransport (x := PolarisedDeformation.pt k P hP) (x' := PolarisedDeformation.pt k (s • P) hQ) (s := s) (σ := σ) hs rfl
  have kb : below σ.toRingHom (PolarisedDeformation.pt k (s • P) hQ).v = (PolarisedDeformation.pt k P hP).v := (below_eq_iff _ _ _).2 t.ov
  obtain ⟨e, he, te, f⟩ := bct.exists_supI_cjI_eq_map_pull g σ kb
  refine ⟨e, ⟨hs, rfl, he⟩, te, fun X => ?_⟩
  rw [tg.localSupport_eq_isobaricSupport, tg.localSupport_eq_isobaricSupport]
  exact f X
theorem cj (I : In) (Z : SupercuspidalCorrespondenceExists) (A : Isob k) {s : G} {σ : k ≃+* k} (hs : ∀ a : k, (σ a : Qb) = s a) (P : Ideal Zb) (g : G) :
    wS (cjI σ A) P g = wS A (s • P) (s * g * s⁻¹) := by
  by_cases hP : P.IsMaximal
  · have hQ : (s • P).IsMaximal := WeilDeligneTheory.max_smul s hP
    obtain ⟨e, T, te, f⟩ := conj_pt' I.glob hP hs hQ
    have tr : AutomorphicRepresentationsGL.GaloisRepresentationBasics.Tr s k k := fun a => by
      have e0 : s⁻¹ * (s * a * s⁻¹) * s = a := by group
      have := T.gal (g := s * a * s⁻¹)
      rw [e0] at this
      exact this.symm
    have e0 : s⁻¹ * (s * g * s⁻¹) * s = g := by group
    have hW := ClassFieldsTheory.X.mem_weilGroup_transport_iff ClassFieldsTheory.classFieldTheory_of_reciprocity T (s * g * s⁻¹)
    rw [e0] at hW
    rw [weilSystem_of_isMaximal₂ _ hP, weilSystem_of_isMaximal₂ _ hQ]
    by_cases hg : g ∈ (PolarisedDeformation.pt k P hP).W
    · have hm : s * g * s⁻¹ ∈ (PolarisedDeformation.pt k (s • P) hQ).W := hW.2 hg
      rw [localChar_eq_weilChar_support I Z, localChar_eq_weilChar_support I Z, f A, continuous_galois_character_reciprocity.SupportCharacterSum, continuous_galois_character_reciprocity.SupportCharacterSum, Multiset.map_map, bct.sum_app, bct.sum_app]
      refine congrArg Multiset.sum (Multiset.map_congr rfl fun b hb => ?_)
      have := congrFun (weilChar_eq_res_weilChar_pullback Z T te tr (pg.cus_sP_holds A _ hQ b hb)) (s * g * s⁻¹)
      rw [restrictConjCharacter_of_mem hm, e0] at this
      exact this.symm
    · rw [localChar_eq_zero_of_not_mem_weil Z _ hP hg, localChar_eq_zero_of_not_mem_weil Z _ hQ fun m => hg (hW.1 m)]
  · have hQ : ¬ (s • P).IsMaximal := fun m => hP (by
      have := WeilDeligneTheory.max_smul s⁻¹ m
      rwa [inv_smul_smul] at this)
    rw [weilSystem_of_not_isMaximal₂ _ hP, weilSystem_of_not_isMaximal₂ _ hQ]; rfl
end SolubleTowers.MixedArtinSystems
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.MixedArtinSystems
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open SolubleTowers.N SolubleTowers.InductionMatching
open LocalLanglandsCorrespondence (wI hq)
variable {k K : Fld} [NumberField k] [NumberField K]
theorem cls (Θ : PrimeIndexedFunctionSystem) (hΘ : ∀ u ∈ Gal K, ∀ Q g, Θ (u • Q) (u * g * u⁻¹) = Θ Q g) {Q : Ideal Zb} (hQ : Q.IsMaximal) {u : G}
    (hu : u ∈ WW K Q) (a : G) : Θ Q (u⁻¹ * a * u) = Θ Q a := by
  have hd : u ∈ (PolarisedDeformation.pt K Q hQ).D := (WeilDeligneTheory.weil.le (PolarisedDeformation.pt K Q hQ)).2 hu
  have d1 : u • Q = Q := mem_Dec.1 (Subgroup.mem_inf.1 hd).1
  have d2 : u ∈ Gal K := (Subgroup.mem_inf.1 hd).2
  have e := hΘ u d2 Q (u⁻¹ * a * u)
  rw [d1] at e
  have e0 : u * (u⁻¹ * a * u) * u⁻¹ = a := by group
  rw [e0] at e
  exact e.symm
theorem decomp_g (h : k ≤ K) (P : Ideal Zb) (hP : P.IsMaximal) (s : AutomorphicTensorProduct.Pl K → G)
    (hs : ∀ w ∈ BaseChangeAndInduction.ov h (PolarisedDeformation.pt k P hP).v, s w ∈ Gal k ∧ (s w • P).under (𝓞 K) = w.asIdeal)
    (Θ : PrimeIndexedFunctionSystem) (hΘ : ∀ u ∈ Gal K, ∀ Q g, Θ (u • Q) (u * g * u⁻¹) = Θ Q g) {g : G} (hg : g ∈ WW k P) :
    ∑ᶠ t : Gal k ⧸ (Gal K).subgroupOf (Gal k), Θ ((t.out : G)⁻¹ • P) ((t.out : G)⁻¹ * g * (t.out : G)) =
      ∑ w ∈ BaseChangeAndInduction.ov h (PolarisedDeformation.pt k P hP).v, induceCharacter (WW k (s w • P)) (WW K (s w • P)) (Θ (s w • P)) (s w * g * (s w)⁻¹) := by
  generalize hV : BaseChangeAndInduction.ov h (PolarisedDeformation.pt k P hP).v = V at hs ⊢
  have hW := WeilDeligneTheory.weil
  have hm : ∀ w : V, (s w • P).IsMaximal := fun w => WeilDeligneTheory.max_smul _ hP
  have o : ∀ w : V, WeilDeligneTheory.Ov (PolarisedDeformation.pt k P hP) (PolarisedDeformation.pt K (s w • P) (hm w)) (s w) := fun w => ⟨h, (hs w w.2).1, rfl⟩
  choose T fT ρ hρ using fun w => (o w).reps hW
  have hD : ∀ (w : V) τ, ρ w τ • (s w • P) = s w • P := fun w τ =>
    mem_Dec.1 (Subgroup.mem_inf.1 ((hW.le (PolarisedDeformation.pt k (s w • P) (hm w))).2 ((hρ w).mem τ))).1
  have eP : ∀ (w : V) τ, ((s w)⁻¹ * ρ w τ)⁻¹ • P = s w • P := fun w τ => by
    rw [mul_inv_rev, inv_inv, mul_smul, inv_smul_eq_iff, hD]
  have H' : Reps (Gal k) (Gal K) fun p : Σ w : V, T w => (s p.1)⁻¹ * ρ p.1 p.2 := by
    refine ⟨fun p => (Gal k).mul_mem (inv_mem (hs p.1 p.1.2).1)
      (Subgroup.mem_inf.1 ((hW.le (PolarisedDeformation.pt k _ (hm p.1))).2 ((hρ p.1).mem p.2))).2, fun γ hγ => ?_, ?_⟩
    · have hQ' : (γ⁻¹ • P).IsMaximal := WeilDeligneTheory.max_smul _ hP
      have hw0 : (PolarisedDeformation.pt K (γ⁻¹ • P) hQ').v ∈ V := hV ▸ BaseChangeAndInduction.mem_placesOver₆.2 (by
        rw [PolarisedDeformation.ka.under_place_point h _ hQ']
        exact IsDedekindDomain.HeightOneSpectrum.ext (LocalLanglandsCorrespondence.ml.under_smul (inv_mem hγ)))
      let w : V := ⟨_, hw0⟩
      have e1 : (s w • P).under (𝓞 K) = (γ⁻¹ • P).under (𝓞 K) := (hs w hw0).2
      have := (hm w).isPrime; have := hQ'.isPrime
      obtain ⟨u, hu, e⟩ := trans_primes K _ _ e1
      have hd : s w * γ * u ∈ (PolarisedDeformation.pt k (s w • P) (hm w)).D := Subgroup.mem_inf.2
        ⟨mem_Dec.2 (show (s w * γ * u) • (s w • P) = s w • P by rw [mul_smul, mul_smul, ← e, smul_inv_smul]),
          (Gal k).mul_mem ((Gal k).mul_mem (hs w hw0).1 hγ) (Gal_anti h hu)⟩
      obtain ⟨ω, h1, h2⟩ := hW.dense _ K inferInstance _ hd
      obtain ⟨τ, hτ⟩ := (hρ w).ex ω h1
      refine ⟨⟨w, τ⟩, ?_⟩
      have hyW : (ρ w τ)⁻¹ * ω ∈ Gal K := (Subgroup.mem_inf.1 ((hW.le (PolarisedDeformation.pt K _ (hm w))).2 hτ)).2
      have := (Gal K).mul_mem ((Gal K).mul_mem hyW h2) (inv_mem hu)
      simpa [mul_assoc] using this
    · rintro ⟨w, τ⟩ ⟨w', τ'⟩ hx
      have e : s w' • P = (((s w)⁻¹ * ρ w τ)⁻¹ * ((s w')⁻¹ * ρ w' τ'))⁻¹ • (s w • P) := by
        rw [← eP w τ, ← mul_smul, ← eP w' τ']
        congr 1
        group
      have hww : (w : AutomorphicTensorProduct.Pl K) = w' := by
        apply IsDedekindDomain.HeightOneSpectrum.ext
        rw [← (hs w w.2).2, ← (hs w' w'.2).2, e, LocalLanglandsCorrespondence.ml.under_smul (inv_mem hx)]
      obtain rfl : w = w' := Subtype.ext hww
      obtain rfl := (hρ w).inj τ τ' (by
        rw [(o w).eqW hW]
        refine Subgroup.mem_inf.2 ⟨Subgroup.mul_mem _ (Subgroup.inv_mem _ ((hρ w).mem τ)) ((hρ w).mem τ'), ?_⟩
        show _ ∈ Gal K
        simpa [mul_assoc] using hx)
      rfl
  obtain ⟨e, -⟩ := H'.equiv (reps_out (Gal k) (Gal K))
  have := Fintype.ofEquiv _ e
  rw [finsum_eq_sum_of_fintype, ← Finset.sum_coe_sort V]
  refine ((reps_out (Gal k) (Gal K)).sum_eq H' (fun u => Θ (u⁻¹ • P) (u⁻¹ * g * u)) (fun a _ u _ hu => ?_)).trans ?_
  · have := hΘ u⁻¹ (inv_mem hu) (a⁻¹ • P) (a⁻¹ * g * a)
    rw [← mul_smul] at this
    simp only [mul_inv_rev, mul_assoc, inv_inv] at this ⊢
    exact this
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hc := WeilDeligneTheory.weil.conj (PolarisedDeformation.pt k P hP) (s w) (s w * g * (s w)⁻¹) (hs w w.2).1
  have hg' : s w * g * (s w)⁻¹ ∈ WW k (s w • P) := hc.1.2 (by
    have e0 : (s w)⁻¹ * (s w * g * (s w)⁻¹) * s w = g := by group
    rw [e0]; exact hg)
  refine Eq.trans ?_ (induceCharacter_eq_sum (hρ w) _ (fun u _ hu a => cls Θ hΘ (hm w) hu a) hg').symm
  refine Finset.sum_congr rfl fun τ _ => ?_
  show Θ _ _ = Θ _ _
  rw [eP w τ]
  congr 1
end SolubleTowers.MixedArtinSystems
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.MixedArtinSystems
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SymmetricPowerDeduction.Loc
open SolubleTowers.N SolubleTowers.InductionMatching
open LocalLanglandsCorrespondence (wI hq)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
variable {k K : Fld} [NumberField k] [NumberField K]
theorem weilChar_unramified_eq_zpow_neg_deg (Z : SupercuspidalCorrespondenceExists) (P : Ideal Zb) (hP : P.IsMaximal) (z : ℂ) {g : G} (hg : g ∈ WW k P) :
    LocalLanglandsCorrespondence.wc (PolarisedDeformation.pt k P hP) (BaseChangeAndInduction.ch (nu (ptV k (PolarisedDeformation.pt k P hP).v) z)) g = (AutomorphicTensorProduct.TensorLocalData.gv _ (BaseChangeAndInduction.ch (nu (ptV k (PolarisedDeformation.pt k P hP).v) z))) ^ (-deg k P g) := by
  obtain ⟨σ, hs⟩ := Z (PolarisedDeformation.pt k P hP)
  have e2 : LocalLanglandsCorrespondence.wc (PolarisedDeformation.pt k P hP) (BaseChangeAndInduction.ch (nu (ptV k (PolarisedDeformation.pt k P hP).v) z)) = chQ (PolarisedDeformation.pt k P hP) (nu (PolarisedDeformation.pt k P hP) z) :=
    (congrArg (LocalLanglandsCorrespondence.wc (PolarisedDeformation.pt k P hP)) (UnramifiedConstituents.class_normPow_pointPlace_eq P hP z).symm).trans (LocalLanglandsCorrespondence.continuous_galois_character_reciprocity.wc_ch_eq_chQ Z hs (nu_cont z))
  have e3 : AutomorphicTensorProduct.TensorLocalData.gv (ptV k (PolarisedDeformation.pt k P hP).v) (BaseChangeAndInduction.ch (nu (ptV k (PolarisedDeformation.pt k P hP).v) z)) = ((PolarisedDeformation.pt k P hP).q : ℂ) ^ (-z) :=
    (AutomorphicTensorProduct.TensorLocalData.gv_ptV_ch_nu_eq_qv_cpow _ z).trans (by rw [UnramifiedConstituents.q_eq (x := PolarisedDeformation.pt k P hP)])
  have e4 := UnramifiedConstituents.character_normPow_eq_pow_neg_deg (x := PolarisedDeformation.pt k P hP) z (g := g) hg
  rw [← e3] at e4
  exact (congrFun e2 g).trans e4
theorem weilSystem_spherical_eq_sum_zpow (I : In) (Z : SupercuspidalCorrespondenceExists) (A : Isob k) (P : Ideal Zb) (hP : P.IsMaximal) (s : SphI A (PolarisedDeformation.pt k P hP).v) {g : G}
    (hg : g ∈ WW k P) : wS A P g = ((satI A (PolarisedDeformation.pt k P hP).v).map (· ^ (-deg k P g))).sum := by
  rw [weilSystem_of_isMaximal₂ _ hP, localChar_eq_weilChar_support I Z, AutomorphicTensorProduct.TensorLocalData.isobaric_satake_eq_map_support I A _ s, Multiset.map_map, LocalLanglandsCorrespondence.continuous_galois_character_reciprocity.SupportCharacterSum, UnramifiedConstituents.multiset_map_sum_apply, LocalLanglandsCorrespondence.tg.localSupport_eq_isobaricSupport]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun a m => ?_)
  obtain ⟨z, rfl⟩ := AutomorphicTensorProduct.TensorLocalData.exists_eq_ch_nu_of_mem_supI I s a m
  exact weilChar_unramified_eq_zpow_neg_deg Z P hP z hg
theorem off_sph (I : In) (A : Isob k) : ∃ B : Finset ℕ, ∀ P hP, Off B P → SphI A (PolarisedDeformation.pt k P hP).v := LocalLanglandsCorrespondence.pg.off_of_ev (sph_ev I A)
theorem xb (I : In) (Z : SupercuspidalCorrespondenceExists) (h : k ≤ K) (A : Isob k) (B : Isob K) (X : wS B = CharacterSystemRestriction K (wS A)) : WBC h A B := by
  obtain ⟨Ba, ha⟩ := off_sph I A
  obtain ⟨Bb, hb⟩ := off_sph I B
  refine LocalLanglandsCorrespondence.pg.ev_of_off (B := Ba ∪ Bb) fun P hP o => sat_eq (k := K) P hP fun g hg => ?_
  obtain ⟨f, f0, fe, e, d⟩ := sub_data h P hP
  have hk : g ∈ WW k P := (e ▸ hg : g ∈ WW k P ⊓ Gal K).1
  have e1 := weilSystem_spherical_eq_sum_zpow I Z A P hP (ha P hP fun p m => o p (Finset.mem_union_left _ m)) hk
  have e2 := weilSystem_spherical_eq_sum_zpow I Z B P hP (hb P hP fun p m => o p (Finset.mem_union_right _ m)) hg
  have e3 : wS B P g = wS A P g := by rw [X]; exact res1 hg
  rw [← e2, e3, e1, PolarisedDeformation.ka.under_place_point h P hP, fe, d g hg, Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun a _ => ?_)
  simp only [Function.comp]
  rw [← zpow_natCast, ← zpow_mul]
  congr 1
  ring
theorem xt (I : In) (Z : SupercuspidalCorrespondenceExists) (X Y B : Isob k) (H : wS B = wS X * wS Y) : IsWeakTensorProduct₂ X Y B := by
  obtain ⟨Bx, hx⟩ := off_sph I X
  obtain ⟨By, hy⟩ := off_sph I Y
  obtain ⟨Bb, hb⟩ := off_sph I B
  refine LocalLanglandsCorrespondence.pg.ev_of_off (B := Bx ∪ By ∪ Bb) fun P hP o => sat_eq (k := k) P hP fun g hg => ?_
  have o1 : Off Bx P := fun p m => o p (Finset.mem_union_left _ (Finset.mem_union_left _ m))
  have o2 : Off By P := fun p m => o p (Finset.mem_union_left _ (Finset.mem_union_right _ m))
  have o3 : Off Bb P := fun p m => o p (Finset.mem_union_right _ m)
  rw [← weilSystem_spherical_eq_sum_zpow I Z B P hP (hb P hP o3) hg, LocalLanglandsCorrespondence.t3s.sum_zpow_tensor, H, Pi.mul_apply, Pi.mul_apply,
    weilSystem_spherical_eq_sum_zpow I Z X P hP (hx P hP o1) hg, weilSystem_spherical_eq_sum_zpow I Z Y P hP (hy P hP o2) hg]
theorem exists_eulerPoly_ind_weilSystem (I : In) (Z : SupercuspidalCorrespondenceExists) (h : k ≤ K) (B : Isob K) : ∃ Bd : Finset ℕ, ∀ P hP, Off Bd P → ∃ t : Multiset ℂ, 0 ∉ t ∧
    eulerPolynomial₂ t = CMBaseChange.inducedEulerFactor h B (PolarisedDeformation.pt k P hP).v ∧ ∀ g ∈ WW k P, IndS k K (wS B) P g = (t.map (· ^ (-deg k P g))).sum := by
  obtain ⟨Bs, hBs⟩ := off_sph I B
  obtain ⟨n, n0, hn⟩ := CharactersWithLocalConditions.ram_finite K
  have hΘ : ∀ u ∈ Gal K, ∀ Q g, wS B (u • Q) (u * g * u⁻¹) = wS B Q g := fun u hu Q g => mixed_characterSystem_conj_equivariant Z B hu Q g
  refine ⟨Bs ∪ n.primeFactors, fun P hP o => ?_⟩
  have o2 : Off Bs P := fun p m => o p (Finset.mem_union_left _ m)
  have o3 : Off n.primeFactors P := fun p m => o p (Finset.mem_union_right _ m)
  choose s hs using exists_s h P hP
  have data : ∀ w ∈ BaseChangeAndInduction.ov h (PolarisedDeformation.pt k P hP).v, ∃ t : Multiset ℂ, 0 ∉ t ∧
      AutomorphicTensorProduct.eulerPolynomial₂ t = Polynomial.expand ℂ (AutomorphicTensorProduct.fd h w) (AutomorphicTensorProduct.eulerPolynomial₂ (satI B w)) ∧ ∀ g ∈ WW k P,
        induceCharacter (WW k (s w • P)) (WW K (s w • P)) (wS B (s w • P)) (s w * g * (s w)⁻¹) = (t.map (· ^ (-deg k P g))).sum := fun w hw => by
    obtain ⟨hsk, hsu⟩ := hs w hw
    have hQ := WeilDeligneTheory.max_smul (s w) hP
    have hyv : (PolarisedDeformation.pt K (s w • P) hQ).v = w := IsDedekindDomain.HeightOneSpectrum.ext hsu
    have sph : SphI B w := hyv ▸ hBs _ hQ (AutomorphicRepresentationsGL.GaloisRepresentationBasics.off_smul o2)
    obtain ⟨f, f0, hq', hind⟩ := ind_term (x := PolarisedDeformation.pt k (s w • P) hQ) (y := PolarisedDeformation.pt K (s w • P) hQ) ⟨h, rfl⟩
      (fun a ha => hn _ (LocalLanglandsCorrespondence.ml.off_ne n0 hQ (AutomorphicRepresentationsGL.GaloisRepresentationBasics.off_smul o3)) (Subgroup.mem_inf.1 ha).1)
      (wS B (s w • P)) (fun d => ((satI B w).map (· ^ (-d))).sum)
      (fun a ha g => cls _ hΘ hQ ha g)
      (fun a ha => by
        have := weilSystem_spherical_eq_sum_zpow I Z B _ hQ (hyv.symm ▸ sph) ha
        rw [hyv] at this
        exact this)
      (fun a ha => by
        rw [weilSystem_of_isMaximal₂ _ hQ]
        exact localChar_eq_zero_of_not_mem_weil Z B hQ fun m => ha (W_le (k := K) _ hQ m))
    have hfd : AutomorphicTensorProduct.fd h w = f := by
      have p1 := WeilDeligneTheory.weil.phi (PolarisedDeformation.pt k (s w • P) hQ)
      have p2 := WeilDeligneTheory.weil.phi (PolarisedDeformation.pt K (s w • P) hQ)
      rw [← hyv, AutomorphicTensorProduct.fd, PolarisedDeformation.ka.under_place_point h _ hQ]
      have := Nat.log_pow p1.2.2.1 f
      rw [← hq', p1.2.2.2, p2.2.2.2] at this
      exact this
    obtain ⟨t, t0, te, tsum⟩ := roots_S (satI B w) (LocalLanglandsCorrespondence.pg.ne_zero_of_mem_satake_isobaric I sph) f f0
    refine ⟨t, t0, by rw [hfd, te], fun g hg => ?_⟩
    have hc := WeilDeligneTheory.weil.conj (PolarisedDeformation.pt k P hP) (s w) (s w * g * (s w)⁻¹) hsk
    have hg' : s w * g * (s w)⁻¹ ∈ (PolarisedDeformation.pt k (s w • P) hQ).W := hc.1.2 (by
      have e0 : (s w)⁻¹ * (s w * g * (s w)⁻¹) * s w = g := by group
      rw [e0]; exact hg)
    have hdg : deg k (s w • P) (s w * g * (s w)⁻¹) = deg k P g := by
      refine hc.2.trans ?_
      have e0 : (s w)⁻¹ * (s w * g * (s w)⁻¹) * s w = g := by group
      rw [e0]; rfl
    have hdg' : deg (PolarisedDeformation.pt k (s w • P) hQ).k (PolarisedDeformation.pt k (s w • P) hQ).P (s w * g * (s w)⁻¹) = deg k P g := hdg
    refine (hind _ hg').trans ?_
    rw [hdg', tsum]
  choose! t ht using data
  refine ⟨∑ w ∈ BaseChangeAndInduction.ov h (PolarisedDeformation.pt k P hP).v, t w, fun h0 => ?_, ?_, fun g hg => ?_⟩
  · obtain ⟨w, hw, e⟩ := Multiset.mem_sum.1 h0
    exact (ht w hw).1 e
  · rw [LocalLanglandsCorrespondence.ml.eulerPoly_finset_sum, CMBaseChange.inducedEulerFactor]
    exact Finset.prod_congr rfl fun w hw => (ht w hw).2.1
  · rw [LocalLanglandsCorrespondence.ml.sum_map_finset_sum]
    exact (decomp_g h P hP s hs _ hΘ hg).trans (Finset.sum_congr rfl fun w hw => (ht w hw).2.2 g hg)
theorem xa (I : In) (Z : SupercuspidalCorrespondenceExists) (h : k ≤ K) (A : Isob k) (B : Isob K) (X : wS A = IndS k K (wS B)) : IsWeakAutomorphicInduction h B A := by
  obtain ⟨Bd, hB⟩ := exists_eulerPoly_ind_weilSystem I Z h B
  obtain ⟨Ba, hA⟩ := off_sph I A
  refine LocalLanglandsCorrespondence.pg.ev_of_off (B := Bd ∪ Ba) fun P hP o => ?_
  obtain ⟨t, t0, te, tg⟩ := hB P hP fun p m => o p (Finset.mem_union_left _ m)
  have e : satI A (PolarisedDeformation.pt k P hP).v = t := sat_eq (k := k) P hP fun g hg => by
    rw [← weilSystem_spherical_eq_sum_zpow I Z A P hP (hA P hP fun p m => o p (Finset.mem_union_right _ m)) hg, X, tg g hg]
  rw [e, te, fin_eq]
end SolubleTowers.MixedArtinSystems
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.MixedArtinSystems
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open SolubleTowers.N SolubleTowers.InductionMatching
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le AllAutomorphicInduction AllUnitaryCuspFormsHaveBaseChange)
variable {k k₁ : Fld} [NumberField k] [NumberField k₁]
def HasSatakeClassesAE (k : Fld) [NumberField k] (Θ : PrimeIndexedFunctionSystem) (t : AutomorphicTensorProduct.Pl k → Multiset ℂ) : Prop := ∃ B : Finset ℕ, ∀ P hP, Off B P →
  0 ∉ t (PolarisedDeformation.pt k P hP).v ∧ ∀ g ∈ WW k P, Θ P g = ((t (PolarisedDeformation.pt k P hP).v).map (· ^ (-deg k P g))).sum
def IsGoodPrimeOfSets (B : Finset ℕ) (R : Finset (AutomorphicTensorProduct.Pl Q0)) (P : Ideal Zb) (hP : P.IsMaximal) : Prop := Off B P ∨ (PolarisedDeformation.pt Q0 P hP).v ∈ R
theorem rationalPlace_smul_eq {P : Ideal Zb} (hP : P.IsMaximal) {s : G} (hs : s ∈ Gal k) (hQ : (s • P).IsMaximal) :
    (PolarisedDeformation.pt Q0 (s • P) hQ).v = (PolarisedDeformation.pt Q0 P hP).v :=
  IsDedekindDomain.HeightOneSpectrum.ext ((PolarisedDeformation.pt Q0 (s • P) hQ).ov.symm.trans
    (LocalLanglandsCorrespondence.ml.under_smul (Gal_anti (rationals_le k) hs)))
theorem goodPrime_smul {B R} {P : Ideal Zb} (hP : P.IsMaximal) {s : G} (hs : s ∈ Gal k) (hQ : (s • P).IsMaximal) (g : IsGoodPrimeOfSets B R P hP) :
    IsGoodPrimeOfSets B R (s • P) hQ := g.elim (fun o => .inl (AutomorphicRepresentationsGL.GaloisRepresentationBasics.off_smul o)) fun r => .inr (by rw [rationalPlace_smul_eq hP hs hQ]; exact r)
theorem sat_of (I : In) (Z : SupercuspidalCorrespondenceExists) (h : k ≤ k₁) {Θ : PrimeIndexedFunctionSystem} {t} (hT : HasSatakeClassesAE k Θ t) {Y : Isob k₁} {B₁ : Finset ℕ}
    (hY : ∀ P, P.IsMaximal → Off B₁ P → wS Y P = CharacterSystemRestriction k₁ Θ P) :
    ∃ B₂ : Finset ℕ, ∀ P hP, Off B₂ P → SphI Y (PolarisedDeformation.pt k₁ P hP).v ∧
      satI Y (PolarisedDeformation.pt k₁ P hP).v = (t (PolarisedDeformation.pt k P hP).v).map (· ^ fd h (PolarisedDeformation.pt k₁ P hP).v) := by
  obtain ⟨Bt, ht⟩ := hT
  obtain ⟨Bs, hs⟩ := off_sph I Y
  refine ⟨Bt ∪ Bs ∪ B₁, fun P hP o => ?_⟩
  have o1 : Off Bt P := fun p m => o p (Finset.mem_union_left _ (Finset.mem_union_left _ m))
  have o2 : Off Bs P := fun p m => o p (Finset.mem_union_left _ (Finset.mem_union_right _ m))
  have o3 : Off B₁ P := fun p m => o p (Finset.mem_union_right _ m)
  have sY := hs P hP o2
  refine ⟨sY, sat_eq (k := k₁) P hP fun g hg => ?_⟩
  obtain ⟨f, f0, fe, e, d⟩ := sub_data h P hP
  have hk : g ∈ WW k P := (e ▸ hg : g ∈ WW k P ⊓ Gal k₁).1
  have e2 := weilSystem_spherical_eq_sum_zpow I Z Y P hP sY hg
  have e3 : wS Y P g = Θ P g := by rw [hY P hP o3]; exact res1 hg
  rw [← e2, e3, (ht P hP o1).2 g hk, fe, d g hg, Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun a _ => ?_)
  simp only [Function.comp]
  rw [← zpow_natCast, ← zpow_mul]
  congr 1
  ring
theorem dbl (I : In) (Z : SupercuspidalCorrespondenceExists) (wa : WXa) {τ₀ τ} {η : Hecke k} (D : CycExt k k₁ 2 τ₀ τ η) {Θ : PrimeIndexedFunctionSystem} {t} (hT : HasSatakeClassesAE k Θ t)
    {Y : Isob k₁} {X : Isob k} (uY : AutomorphicTensorProduct.Unit Y) (uX : AutomorphicTensorProduct.Unit X) (wX : IsWeakAutomorphicInduction D.le Y X) {B₁ : Finset ℕ}
    (hY : ∀ P, P.IsMaximal → Off B₁ P → wS Y P = CharacterSystemRestriction k₁ Θ P) :
    ∀ᶠ v in cofinite, satI X v = TotallyRealFunctoriality.doubledMultiset (lch η v (SymplecticTransfer.unif v) : ℂ) (t v) := by
  obtain ⟨B₂, h2⟩ := sat_of I Z D.le hT hY
  obtain ⟨Bt, ht⟩ := hT
  have ev : ∀ᶠ v in cofinite, 0 ∉ t v ∧ ∀ x ∈ BaseChangeAndInduction.ov D.le v, SphI Y x ∧ satI Y x = (t v).map (· ^ fd D.le x) :=
    LocalLanglandsCorrespondence.pg.ev_of_off (B := B₂ ∪ Bt) fun P hP o => by
      refine ⟨(ht P hP fun p m => o p (Finset.mem_union_right _ m)).1, fun x hx => ?_⟩
      obtain ⟨s, hs⟩ := exists_s D.le P hP x
      obtain ⟨hsk, hsu⟩ := hs hx
      have hQ := WeilDeligneTheory.max_smul s hP
      have hyv : (PolarisedDeformation.pt k₁ (s • P) hQ).v = x := IsDedekindDomain.HeightOneSpectrum.ext hsu
      have hkv : (PolarisedDeformation.pt k (s • P) hQ).v = (PolarisedDeformation.pt k P hP).v := by
        rw [← PolarisedDeformation.ka.under_place_point D.le (s • P) hQ, hyv]; exact BaseChangeAndInduction.mem_placesOver₆.1 hx
      have := h2 _ hQ (AutomorphicRepresentationsGL.GaloisRepresentationBasics.off_smul fun p m => o p (Finset.mem_union_left _ m))
      rw [hyv, hkv] at this
      exact this
  filter_upwards [LocalCoefficients.BaseChangeRankOne.unr_ae η, ev] with v hu ht2
  obtain ⟨t0, tx⟩ := ht2
  obtain ⟨sA, eA⟩ := wa k k₁ D.le Y X v uY uX wX ((TotallyRealFunctoriality.V4.unr_iff D v).1 hu) (fun w e => (tx w (BaseChangeAndInduction.mem_placesOver₆.2 e)).1)
  refine BaseChangeAndInduction.eq_of_eulerPoly_eq (Tc.satake_isobaric_ne_zero I sA) (Tc.ne_zero_of_mem_dM _ (Units.ne_zero _) fun a m h => t0 (h ▸ m)) ?_
  rw [eA, CMBaseChange.inducedEulerFactor, ← TotallyRealFunctoriality.step D hu]
  exact Finset.prod_congr rfl fun x hx => by rw [(tx x hx).2]
theorem spl_W (h : k ≤ k₁) {P : Ideal Zb} (hP : P.IsMaximal) (sp : Dec P ⊓ Gal k ≤ Gal k₁) : WW k₁ P = WW k P := by
  obtain ⟨f, f0, fe, e, d⟩ := sub_data h P hP
  rw [e]
  exact inf_eq_left.2 fun g hg => sp ((WeilDeligneTheory.weil.le (PolarisedDeformation.pt k P hP)).2 hg)
theorem res_spl (h : k ≤ k₁) {P : Ideal Zb} (hP : P.IsMaximal) (sp : Dec P ⊓ Gal k ≤ Gal k₁) {Θ : PrimeIndexedFunctionSystem}
    (z : ∀ g ∉ WW k P, Θ P g = 0) : CharacterSystemRestriction k₁ Θ P = Θ P := by
  funext g
  by_cases hg : g ∈ WW k₁ P
  · exact res1 hg
  · have h2 : g ∉ WW k P := fun m => hg (by rw [spl_W h hP sp]; exact m)
    rw [CharacterSystemRestriction, restrictConjCharacter_of_not_mem hg, z g h2]
theorem weilSystem_baseChange_eq_of_split (I : In) (Z : SupercuspidalCorrespondenceExists) (h : k ≤ k₁) {P : Ideal Zb} (hP : P.IsMaximal) (sp : Dec P ⊓ Gal k ≤ Gal k₁)
    {A : Isob k} {A' : Isob k₁} (x : IsExactAtSplitPlaces h A A') : wS A' P = wS A P := by
  have D : (PolarisedDeformation.pt k P hP).D = (PolarisedDeformation.pt k₁ P hP).D :=
    le_antisymm (le_inf inf_le_left sp) (inf_le_inf_left _ (Gal_anti h))
  rw [weilSystem_of_isMaximal₂ A' hP, weilSystem_of_isMaximal₂ A hP]
  exact LocalLanglandsCorrespondence.exT Z I.glob LocalLanglandsCorrespondence.M.rt LocalLanglandsCorrespondence.M.rs (PolarisedDeformation.pt k P hP) (PolarisedDeformation.pt k₁ P hP) ⟨h, rfl⟩ A A' D x
theorem characterSystem_vanish_off_weilGroup {m : ℕ} {Θ : PrimeIndexedFunctionSystem} (hS : IsCharacterSystem k m Θ) {P : Ideal Zb} (hP : P.IsMaximal) : ∀ g ∉ WW k P, Θ P g = 0 :=
  ((LocalLanglandsCorrespondence.galA (PolarisedDeformation.pt k P hP) m m (Θ P) (Θ P)).1 (hS.1 P hP)).2.1
theorem two (I : In) (Z : SupercuspidalCorrespondenceExists) (hW : WsA) {τ₀ τ} {η : Hecke k} (D : CycExt k k₁ 2 τ₀ τ η) (hd : AllUnitaryCuspFormsHaveBaseChange D.le) {m : ℕ} {Θ : PrimeIndexedFunctionSystem}
    (hS : IsCharacterSystem k m Θ) {Y : Isob k₁} {X : Isob k} (uY : AutomorphicTensorProduct.Unit Y) (uX : AutomorphicTensorProduct.Unit X) (wX : IsWeakAutomorphicInduction D.le Y X) {P : Ideal Zb}
    (hP : P.IsMaximal) (sp : Dec P ⊓ Gal k ≤ Gal k₁) (sp2 : Dec (τ₀ • P) ⊓ Gal k ≤ Gal k₁)
    (y1 : wS Y P = CharacterSystemRestriction k₁ Θ P) (y2 : wS Y (τ₀ • P) = CharacterSystemRestriction k₁ Θ (τ₀ • P)) : wS X P = Θ P + Θ P := by
  have wb : WBC D.le X (orb τ 2 Y) := ((I.p1 k k₁ 2 τ₀ τ η D Nat.prime_two X X Y Y uX uX uY uY).2.1.1 wX).1
  obtain ⟨X₁, u₁, w₁, x₁⟩ := TwistActionPoleCount.hasBaseChange_of_unitary_of_cusp BaseChangeAndInduction.Main.wOps D.le hd X uX
  have e : X₁ = orb τ 2 Y := AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds I k₁ X₁ _ (by
    filter_upwards [w₁, wb] with w a b
    rw [a, b])
  have f := weilSystem_baseChange_eq_of_split I Z D.le hP sp x₁
  rw [e] at f
  have o : orb τ 2 Y = cjI (τ ^ 0) Y + cjI (τ ^ 1) Y := by simp [orb, Finset.sum_range_succ]
  have c0 : ∀ g, wS (cjI (τ ^ 0) Y) P g = wS Y P g := fun g => by
    have := (hW k₁ Y Y).2.2.2.2.2.2 1 (τ ^ 0) (fun a => by simp) P g
    simpa using this
  have c1 : ∀ g, wS (cjI (τ ^ 1) Y) P g = wS Y (τ₀ • P) (τ₀ * g * τ₀⁻¹) := fun g =>
    (hW k₁ Y Y).2.2.2.2.2.2 τ₀ (τ ^ 1) (fun a => by simpa using D.res a) P g
  have hQ := WeilDeligneTheory.max_smul τ₀ hP
  rw [← f, o, (hW k₁ _ _).2.1]
  funext g
  show wS (cjI (τ ^ 0) Y) P g + wS (cjI (τ ^ 1) Y) P g = Θ P g + Θ P g
  rw [c0, c1, y1, y2, res_spl D.le hP sp (characterSystem_vanish_off_weilGroup hS hP), res_spl D.le hQ sp2 (characterSystem_vanish_off_weilGroup hS hQ), hS.2.2 τ₀ D.mem P g]
end SolubleTowers.MixedArtinSystems
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.MixedArtinSystems
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open SolubleTowers.N SolubleTowers.InductionMatching
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le AllAutomorphicInduction AllUnitaryCuspFormsHaveBaseChange)
variable {k k₁ : Fld} [NumberField k] [NumberField k₁]
theorem desc (I : In) (Z : SupercuspidalCorrespondenceExists) (hW : WsA) (wa : WXa) {m : ℕ} {Θ : PrimeIndexedFunctionSystem} {t} (hS : IsCharacterSystem k m Θ) (hT : HasSatakeClassesAE k Θ t)
    (H : ∀ B : Finset (AutomorphicTensorProduct.Pl k), ∃ (k₁ : Fld) (_ : NumberField k₁) (τ₀ : G) (τ : k₁ ≃+* k₁) (η : Hecke k) (D : CycExt k k₁ 2 τ₀ τ η)
      (R : Finset (AutomorphicTensorProduct.Pl Q0)) (Y : Isob k₁) (B₁ : Finset ℕ), AllAutomorphicInduction D.le ∧ AllUnitaryCuspFormsHaveBaseChange D.le ∧ AutomorphicTensorProduct.Unit Y ∧ (∀ v ∈ B, TotallyRealFunctoriality.TrivAt η v) ∧
      (∃ p ∉ B, ¬ η.Unr p) ∧ (∀ P hP, (PolarisedDeformation.pt Q0 P hP).v ∈ R → Dec P ⊓ Gal k ≤ Gal k₁) ∧
      (∀ P hP, (PolarisedDeformation.pt k P hP).v ∈ B → (PolarisedDeformation.pt Q0 P hP).v ∈ R) ∧ ∀ P hP, IsGoodPrimeOfSets B₁ R P hP → wS Y P = CharacterSystemRestriction k₁ Θ P) :
    ∃ U : Isob k, AutomorphicTensorProduct.Unit U ∧ wS U = Θ := by
  obtain ⟨U, hU⟩ := TotallyRealFunctoriality.half I.glob (AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds I) k t (fun B X => AutomorphicTensorProduct.Unit X ∧ ∀ P hP, (PolarisedDeformation.pt k P hP).v ∈ B → wS X P = Θ P + Θ P)
    (fun B B' X s H => ⟨H.1, fun P hP m => H.2 P hP (s m)⟩) (fun B => by
      obtain ⟨k₁, _, τ₀, τ, η, D, R, Y, B₁, ai, bc, uY, tv, pr, sp, rB, hY⟩ := H B
      obtain ⟨X, uX, wX, -⟩ := CompositumBaseChange.hasAutomorphicInduction_mem BaseChangeAndInduction.Main.wOps D.le Y (fun π hπ => ai π (uY π hπ)) uY
      refine ⟨η, X, ⟨TotallyRealFunctoriality.V4.eta_sq D, dbl I Z wa D hT uY uX wX fun P hP o => hY P hP (.inl o)⟩, ⟨uX, fun P hP m => ?_⟩, tv, pr⟩
      have r := rB P hP m
      have hQ := WeilDeligneTheory.max_smul τ₀ hP
      have r2 : (PolarisedDeformation.pt Q0 (τ₀ • P) hQ).v ∈ R := by rw [rationalPlace_smul_eq hP D.mem hQ]; exact r
      exact two I Z hW D bc hS uY uX wX hP (sp P hP r) (sp _ hQ r2) (hY P hP (.inr r)) (hY _ hQ (.inr r2)))
  refine ⟨U, ?_, funext fun P => ?_⟩
  · obtain ⟨χ, -, -, u, -⟩ := hU ∅
    exact fun π m => u π (Multiset.mem_add.2 (.inl m))
  · by_cases hP : P.IsMaximal
    · obtain ⟨χ, tv, -, -, e⟩ := hU {(PolarisedDeformation.pt k P hP).v}
      have e1 := e P hP (Finset.mem_singleton_self _)
      have tr : LocalLanglandsCorrespondence.hq χ P = chQ (PolarisedDeformation.pt k P hP) 1 := by
        have h1 : lch χ (PolarisedDeformation.pt k P hP).v = 1 := tv _ (Finset.mem_singleton_self _)
        rw [LocalLanglandsCorrespondence.hq, dif_pos hP]
        exact congrArg _ h1
      have e3 : wS U P * LocalLanglandsCorrespondence.hq χ P = wS U P := by
        rw [tr]
        exact ((LocalLanglandsCorrespondence.galA (PolarisedDeformation.pt k P hP) (rank U) 0 (wS U P) 0).1 ((hW k U U).1.1 P hP)).2.2.2.2.2.2.2
      have e1' : wS U P + wS U P = Θ P + Θ P := by
        rw [(hW k U _).2.1, ((hW k U U).2.2.2.2.1 χ).1] at e1
        rw [← e1]
        show _ = wS U P + wS U P * LocalLanglandsCorrespondence.hq χ P
        rw [e3]
      funext g
      have := congrFun e1' g
      simp only [Pi.add_apply] at this
      linear_combination this / 2
    · rw [weilSystem_of_not_isMaximal₂ U hP, hS.2.1 P hP]
theorem exists_baseChange_exact_at_good_primes (I : In) (Z : SupercuspidalCorrespondenceExists) (hW : WsA) {τ₀ τ} {η : Hecke k} (D : CycExt k k₁ 2 τ₀ τ η) (bc : AllUnitaryCuspFormsHaveBaseChange D.le)
    {R : Finset (AutomorphicTensorProduct.Pl Q0)} (hR : ∀ P hP, (PolarisedDeformation.pt Q0 P hP).v ∈ R → Dec P ⊓ Gal k ≤ Gal k₁) {A : Isob k} (uA : AutomorphicTensorProduct.Unit A) :
    ∃ (A₁ : Isob k₁) (B : Finset ℕ), AutomorphicTensorProduct.Unit A₁ ∧ WBC D.le A A₁ ∧ ∀ P hP, IsGoodPrimeOfSets B R P hP → wS A₁ P = CharacterSystemRestriction k₁ (wS A) P := by
  obtain ⟨A₁, u₁, w₁, x₁⟩ := TwistActionPoleCount.hasBaseChange_of_unitary_of_cusp BaseChangeAndInduction.Main.wOps D.le bc A uA
  obtain ⟨Ba, ha⟩ := off_sph I A
  obtain ⟨Bb, hb⟩ := off_sph I A₁
  obtain ⟨Bw, hw⟩ := LocalLanglandsCorrespondence.pg.off_of_ev w₁
  refine ⟨A₁, Ba ∪ Bb ∪ Bw, u₁, w₁, fun P hP g => g.elim (fun o => ?_) fun r => ?_⟩
  · have o1 : Off Ba P := fun p m => o p (Finset.mem_union_left _ (Finset.mem_union_left _ m))
    have o2 : Off Bb P := fun p m => o p (Finset.mem_union_left _ (Finset.mem_union_right _ m))
    have o3 : Off Bw P := fun p m => o p (Finset.mem_union_right _ m)
    funext g
    by_cases hg : g ∈ WW k₁ P
    · obtain ⟨f, f0, fe, e, d⟩ := sub_data D.le P hP
      have hk : g ∈ WW k P := (e ▸ hg : g ∈ WW k P ⊓ Gal k₁).1
      rw [show CharacterSystemRestriction k₁ (wS A) P g = wS A P g from res1 hg, weilSystem_spherical_eq_sum_zpow I Z A₁ P hP (hb P hP o2) hg, weilSystem_spherical_eq_sum_zpow I Z A P hP (ha P hP o1) hk,
        hw P hP o3, PolarisedDeformation.ka.under_place_point D.le P hP, fe, d g hg, Multiset.map_map]
      refine congrArg _ (Multiset.map_congr rfl fun a _ => ?_)
      simp only [Function.comp]
      rw [← zpow_natCast, ← zpow_mul]
      congr 1
      ring
    · rw [CharacterSystemRestriction, restrictConjCharacter_of_not_mem hg, weilSystem_of_isMaximal₂ A₁ hP]
      exact localChar_eq_zero_of_not_mem_weil Z A₁ hP hg
  · rw [weilSystem_baseChange_eq_of_split I Z D.le hP (hR P hP r) x₁, res_spl D.le hP (hR P hP r) (characterSystem_vanish_off_weilGroup (hW k A A).1 hP)]
theorem hasSatakeClassesAE_res_weilSystem (I : In) (Z : SupercuspidalCorrespondenceExists) (h : k ≤ k₁) (A : Isob k) :
    HasSatakeClassesAE k₁ (CharacterSystemRestriction k₁ (wS A)) (fun w => (satI A (und h w)).map (· ^ fd h w)) := by
  obtain ⟨Ba, ha⟩ := off_sph I A
  refine ⟨Ba, fun P hP o => ?_⟩
  beta_reduce
  rw [PolarisedDeformation.ka.under_place_point h P hP]
  refine ⟨fun m => ?_, fun g hg => ?_⟩
  · obtain ⟨a, am, e⟩ := Multiset.mem_map.1 m
    exact pow_ne_zero _ (Tc.satake_isobaric_ne_zero I (ha P hP o) a am) e
  · obtain ⟨f, f0, fe, e, d⟩ := sub_data h P hP
    have hk : g ∈ WW k P := (e ▸ hg : g ∈ WW k P ⊓ Gal k₁).1
    rw [show CharacterSystemRestriction k₁ (wS A) P g = wS A P g from res1 hg, weilSystem_spherical_eq_sum_zpow I Z A P hP (ha P hP o) hk, fe, d g hg, Multiset.map_map]
    refine congrArg _ (Multiset.map_congr rfl fun a _ => ?_)
    simp only [Function.comp]
    rw [← zpow_natCast, ← zpow_mul]
    congr 1
    ring
theorem hasSatakeClassesAE_mul_weilSystem (I : In) (Z : SupercuspidalCorrespondenceExists) (X Y : Isob k) : HasSatakeClassesAE k (wS X * wS Y) (fun v => tens (satI X v) (satI Y v)) := by
  obtain ⟨Bx, hx⟩ := off_sph I X
  obtain ⟨By, hy⟩ := off_sph I Y
  refine ⟨Bx ∪ By, fun P hP o => ?_⟩
  have o1 := hx P hP fun p m => o p (Finset.mem_union_left _ m)
  have o2 := hy P hP fun p m => o p (Finset.mem_union_right _ m)
  beta_reduce
  refine ⟨fun m => Tc.tens_nz (Tc.satake_isobaric_ne_zero I o1) (Tc.satake_isobaric_ne_zero I o2) 0 m rfl, fun g hg => ?_⟩
  rw [LocalLanglandsCorrespondence.t3s.sum_zpow_tensor, Pi.mul_apply, Pi.mul_apply, weilSystem_spherical_eq_sum_zpow I Z X P hP o1 hg, weilSystem_spherical_eq_sum_zpow I Z Y P hP o2 hg]
theorem exists_hasSatakeClassesAE_ind (I : In) (Z : SupercuspidalCorrespondenceExists) (h : k ≤ k₁) (B : Isob k₁) : ∃ t, HasSatakeClassesAE k (IndS k k₁ (wS B)) t := by
  obtain ⟨Bd, hB⟩ := exists_eulerPoly_ind_weilSystem I Z h B
  refine ⟨fun v => Classical.epsilon fun t => 0 ∉ t ∧ eulerPolynomial₂ t = CMBaseChange.inducedEulerFactor h B v, Bd, fun P hP o => ?_⟩
  obtain ⟨t, t0, te, tg⟩ := hB P hP o
  have sp := Classical.epsilon_spec (p := fun t => 0 ∉ t ∧ eulerPolynomial₂ t = CMBaseChange.inducedEulerFactor h B (PolarisedDeformation.pt k P hP).v) ⟨t, t0, te⟩
  have e := BaseChangeAndInduction.eq_of_eulerPoly_eq (fun a m h => by subst h; exact sp.1 m) (fun a m h => by subst h; exact t0 m) (sp.2.trans te.symm)
  beta_reduce
  rw [e]
  exact ⟨t0, tg⟩
theorem ind_congr (F K : Fld) (Θ Θ' : PrimeIndexedFunctionSystem) {P : Ideal Zb} (h : ∀ s ∈ Gal F, Θ (s • P) = Θ' (s • P)) :
    IndS F K Θ P = IndS F K Θ' P := by
  funext g
  unfold IndS
  exact finsum_congr fun t => by rw [h _ (inv_mem t.out.2)]
theorem resSystem_mul_eq (L : Fld) (Θ Θ' : PrimeIndexedFunctionSystem) : CharacterSystemRestriction L (Θ * Θ') = CharacterSystemRestriction L Θ * CharacterSystemRestriction L Θ' := by
  funext P g
  by_cases hg : g ∈ WW L P
  · simp [CharacterSystemRestriction, restrictConjCharacter, subgroupExtendByZero₃, hg]
  · simp [CharacterSystemRestriction, restrictConjCharacter, subgroupExtendByZero₃, hg]
end SolubleTowers.MixedArtinSystems
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.MixedArtinSystems
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open SolubleTowers.N SolubleTowers.InductionMatching
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le AllAutomorphicInduction AllUnitaryCuspFormsHaveBaseChange)
def LiesInSolubleExtension (F K : Fld) : Prop := ∃ L, K ≤ L ∧ SolStep F L
theorem liesInSolubleExtension_cyclic {k' k'' : Fld} [NumberField k'] [NumberField k''] {d : ℕ} {s : G} {σ : k'' ≃+* k''} {η : Hecke k'}
    (C : CycExt k' k'' d s σ η) {F : Fld} (h : LiesInSolubleExtension F k') : LiesInSolubleExtension F k'' := by
  obtain ⟨L, b, S⟩ := h
  obtain ⟨ξ, hξ, -⟩ := C.hom
  obtain ⟨E, hS, hE⟩ := WeilDeligneTheory.B.core_field (Tw.sol_of S) (ξ.comp (Subgroup.inclusion (CharactersWithLocalConditions.Gal_anti b))) k''
    fun g hg => (hξ _).2 hg
  refine ⟨E, fun x hx => mem_of_fixed fun g hg => ?_, hS.step⟩
  obtain ⟨gL, f⟩ := (hE g).1 hg
  exact CharactersWithLocalConditions.mem_Gal.1 ((hξ _).1 (f 1 (one_mem _) ⟨g, gL⟩ (by simp))) x hx
theorem liesInSolubleExtension_primeCyclicTower {n : ℕ} {k K : Fld} (h : PrimeCyclicTowerLe n k K) {F : Fld} (a : LiesInSolubleExtension F k) : LiesInSolubleExtension F K := by
  induction h with
  | refl n k => exact a
  | step n k k' k'' d s σ η C _ hd ih => exact liesInSolubleExtension_cyclic C (ih a)
variable {F₀ M K K' E : Fld} [NumberField F₀] [NumberField M] [NumberField K] [NumberField K'] [NumberField E]
  [NumberField (K ⊔ E : Fld)] [NumberField (K' ⊔ E : Fld)]
theorem qq (QA : ExactLiftsAllDegrees) (TF : TwF) (cm : IsCMField E) (tr : IsTotallyReal F₀) (SM : SolStep F₀ M) (a : F₀ ≤ K) (b : K ≤ K') (c : K' ≤ M) :
    AIx (K ⊔ E) (K' ⊔ E) ∧ BCx (K ⊔ E) (K' ⊔ E) ∧ TPx (K ⊔ E) := by
  obtain ⟨_, -, -⟩ := TF.2.2.2.2.2.2 M E
  obtain ⟨_, cm2, -⟩ := TF.2.2.2.2.2.2 E F₀
  have cmF := cm2 tr cm
  have tc : IsTowerOverCMField (E ⊔ F₀) := ⟨_, inferInstance, 0, cmF, .refl 0 _⟩
  have le : F₀ ≤ E ⊔ F₀ := le_sup_right
  have S := (TF.2.2.2.1 F₀ M (E ⊔ F₀) (Tc.fdQ _) le SM).1
  have e : M ⊔ (E ⊔ F₀) = M ⊔ E := by
    rw [sup_comm E F₀, ← sup_assoc, sup_eq_left.2 (a.trans (b.trans c))]
  rw [e] at S
  exact QA ((E ⊔ F₀).relfinrank (M ⊔ E) + 1) (E ⊔ F₀) (M ⊔ E) (K ⊔ E) (K' ⊔ E) tc S (Nat.lt_succ_self _)
    (sup_le le_sup_right (a.trans le_sup_left)) (sup_le_sup_right b E) (sup_le_sup_right c E)
theorem exists_split_cyclic_ext_induction_baseChange (Cm : Cmp) (AO : ComplexCyclicInductionAndBaseChange) {s σ} {χ : Hecke Q0} (C : CycExt Q0 E 2 s σ χ) (cm : IsCMField E) (nE : ¬ E ≤ K) (ad : Adm K)
    {R : Finset (AutomorphicTensorProduct.Pl Q0)} (hR : ∀ r ∈ R, lch χ r = 1) :
    ∃ (τ₀ : G) (τ : (K ⊔ E : Fld) ≃+* (K ⊔ E : Fld)) (D : CycExt K (K ⊔ E) 2 τ₀ τ (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (rationals_le K) χ)), AllAutomorphicInduction D.le ∧ AllUnitaryCuspFormsHaveBaseChange D.le ∧
      ∀ P hP, (PolarisedDeformation.pt Q0 P hP).v ∈ R → Dec P ⊓ Gal K ≤ Gal (K ⊔ E) := by
  rcases Cm Q0 E 2 s σ χ C Nat.prime_two K (K ⊔ E) (rationals_le K) rfl with c | ⟨τ₀, τ, -, D⟩
  · exact absurd c nE
  have tc : IsTotallyComplex (K ⊔ E : Fld) := CyclicPatching.isTotallyComplex_of_le₃ le_sup_right (inferInstance : IsTotallyComplex E)
  obtain ⟨aAI, aBC, -⟩ := AO K (K ⊔ E) 2 _ _ _ D Nat.prime_two ad (.inr ⟨rfl, tc⟩)
  refine ⟨τ₀, τ, D, aAI, aBC, fun P hP m => ?_⟩
  have sp := ((CMBaseChange.f1 Q0 E (Tc.gal_of C)).1 P hP).1 ((splitIn_iff AutomorphicTensorProduct.places C Nat.prime_two _).2 (hR _ m))
  rw [show Gal (K ⊔ E) = Gal K ⊓ Gal E from IntermediateField.fixingSubgroup_sup]
  exact fun g hg => ⟨hg.2, sp ⟨hg.1, Gal_anti (rationals_le K) hg.2⟩⟩
theorem trivialAt_heckeCharCompNorm {χ : Hecke Q0} {B : Finset (AutomorphicTensorProduct.Pl K)} (hR : ∀ r ∈ B.image (und (rationals_le K)), lch χ r = 1) :
    ∀ v ∈ B, TotallyRealFunctoriality.TrivAt (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (rationals_le K) χ) v := fun v hv => by
  show lch _ v = 1
  rw [localCharacter_nmH_eq_characterCompNorm rfl, hR _ (Finset.mem_image_of_mem _ hv)]
  rfl
theorem rationalPlace_mem_image_under {B : Finset (AutomorphicTensorProduct.Pl K)} (P : Ideal Zb) (hP : P.IsMaximal) (m : (PolarisedDeformation.pt K P hP).v ∈ B) :
    (PolarisedDeformation.pt Q0 P hP).v ∈ B.image (und (rationals_le K)) := by
  rw [← PolarisedDeformation.ka.under_place_point (rationals_le K) P hP]
  exact Finset.mem_image_of_mem _ m
theorem exact_baseChange_admissible_soluble (I : In) (Z : SupercuspidalCorrespondenceExists) (hW : WsA) (hS : SyA) (wa : WXa) (Q : SplitImaginaryQuadraticExists₂) (Cm : Cmp) (TF : TwF) (AO : ComplexCyclicInductionAndBaseChange) (QA : ExactLiftsAllDegrees)
    (tr : IsTotallyReal F₀) (SM : SolStep F₀ M) (a : F₀ ≤ K) (b : K ≤ K') (c : K' ≤ M) (aK : Adm K) (aK' : Adm K') : BCx K K' := by
  intro A uA
  have iS := (hS K K' b (rank A) 0 (wS A) 0).2.1 (hW K A A).1
  obtain ⟨U, uU, eU⟩ := desc I Z hW wa iS (hasSatakeClassesAE_res_weilSystem I Z b A) fun B => by
    obtain ⟨E, _, s, σ, χ, cmE, C, hR, hE⟩ := Q M (B.image (und (rationals_le K')))
    have nK := (hE K (b.trans c)).1
    obtain ⟨nK', p, hp, hpu⟩ := hE K' c
    obtain ⟨_, -, -⟩ := TF.2.2.2.2.2.2 K E
    obtain ⟨_, -, -⟩ := TF.2.2.2.2.2.2 K' E
    obtain ⟨τ₀, τ, D, -, bc, sp⟩ := exists_split_cyclic_ext_induction_baseChange Cm AO C cmE nK aK hR
    obtain ⟨τ₀', τ', D', ai', bc', sp'⟩ := exists_split_cyclic_ext_induction_baseChange Cm AO C cmE nK' aK' hR
    obtain ⟨A₁, B₁, u₁, -, g₁⟩ := exists_baseChange_exact_at_good_primes I Z hW D bc sp uA
    obtain ⟨-, bcx, -⟩ := qq (E := E) QA TF cmE tr SM a b c
    obtain ⟨Y, uY, eY⟩ := bcx A₁ u₁
    refine ⟨K' ⊔ E, inferInstance, τ₀', τ', _, D', _, Y, B₁, ai', bc', uY, trivialAt_heckeCharCompNorm hR,
      ⟨p, fun m => hp (Finset.mem_image_of_mem _ m), hpu⟩, sp', fun P hP m => rationalPlace_mem_image_under P hP m, fun P hP g => ?_⟩
    have e1 : CharacterSystemRestriction (K' ⊔ E) (CharacterSystemRestriction (K ⊔ E) (wS A)) = CharacterSystemRestriction (K' ⊔ E) (wS A) :=
      ((hS K (K ⊔ E) le_sup_left 0 0 (wS A) 0).2.2.2 (K' ⊔ E) (sup_le_sup_right b E)).2
    have e2 : CharacterSystemRestriction (K' ⊔ E) (CharacterSystemRestriction K' (wS A)) = CharacterSystemRestriction (K' ⊔ E) (wS A) :=
      ((hS K K' b 0 0 (wS A) 0).2.2.2 (K' ⊔ E) le_sup_left).2
    rw [eY, e2, ← e1]
    show restrictConjCharacter _ 1 (wS A₁ P) = restrictConjCharacter _ 1 (CharacterSystemRestriction (K ⊔ E) (wS A) P)
    rw [g₁ P hP g]
  exact ⟨U, uU, eU⟩
end SolubleTowers.MixedArtinSystems
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.MixedArtinSystems
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open SolubleTowers.N SolubleTowers.InductionMatching
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le AllAutomorphicInduction AllUnitaryCuspFormsHaveBaseChange)
variable {F₀ M K K' : Fld} [NumberField F₀] [NumberField M] [NumberField K] [NumberField K']
theorem temperedAE_of_temperedAE_weakBaseChange {k k₁ : Fld} [NumberField k] [NumberField k₁] (I : In) (h : k ≤ k₁) {X : Isob k} {X₁ : Isob k₁} (t : CMBaseChange.IsTemperedAlmostEverywhere₃ X)
    (w : WBC h X X₁) : CMBaseChange.IsTemperedAlmostEverywhere₃ X₁ := by
  have e : ∀ᶠ w in cofinite, CMBaseChange.Tp X (und h w) := BaseChangeAndInduction.ev_ov'.2 (t.mono fun v hv w e => e ▸ hv)
  filter_upwards [e, w, sph_ev I X₁] with w a b c
  refine ⟨c, fun α m => ?_⟩
  rw [b] at m
  obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 m
  rw [norm_pow, a.2 β hβ, one_pow]
theorem exact_tensor_of_soluble_step (I : In) (Z : SupercuspidalCorrespondenceExists) (hW : WsA) (hS : SyA) (wa : WXa) (Q : SplitImaginaryQuadraticExists₂) (Cm : Cmp) (TF : TwF) (AO : ComplexCyclicInductionAndBaseChange) (QA : ExactLiftsAllDegrees)
    (tr : IsTotallyReal F₀) (SM : SolStep F₀ M) (a : F₀ ≤ K) (c : K ≤ M) (aK : Adm K) : TPx K := by
  intro X W uX uW tX
  have iS := ((hS K K le_rfl (rank X) (rank W) (wS X) (wS W)).1 (hW K X X).1).2.2.1 (hW K W W).1
  obtain ⟨U, uU, eU⟩ := desc I Z hW wa iS.2.1 (hasSatakeClassesAE_mul_weilSystem I Z X W) fun B => by
    obtain ⟨E, _, s, σ, χ, cmE, C, hR, hE⟩ := Q M (B.image (und (rationals_le K)))
    obtain ⟨nK, p, hp, hpu⟩ := hE K c
    obtain ⟨_, -, -⟩ := TF.2.2.2.2.2.2 K E
    obtain ⟨τ₀, τ, D, ai, bc, sp⟩ := exists_split_cyclic_ext_induction_baseChange Cm AO C cmE nK aK hR
    obtain ⟨X₁, B₁, u₁, w₁, g₁⟩ := exists_baseChange_exact_at_good_primes I Z hW D bc sp uX
    obtain ⟨W₁, B₂, u₂, -, g₂⟩ := exists_baseChange_exact_at_good_primes I Z hW D bc sp uW
    obtain ⟨-, -, tpx⟩ := qq (E := E) (K' := K) QA TF cmE tr SM a le_rfl c
    obtain ⟨Y, uY, eY⟩ := tpx X₁ W₁ u₁ u₂ (temperedAE_of_temperedAE_weakBaseChange I D.le tX w₁)
    refine ⟨K ⊔ E, inferInstance, τ₀, τ, _, D, _, Y, B₁ ∪ B₂, ai, bc, uY, trivialAt_heckeCharCompNorm hR,
      ⟨p, fun m => hp (Finset.mem_image_of_mem _ m), hpu⟩, sp, fun P hP m => rationalPlace_mem_image_under P hP m, fun P hP g => ?_⟩
    have a1 : IsGoodPrimeOfSets B₁ _ P hP := g.imp (fun o q m => o q (Finset.mem_union_left _ m)) id
    have a2 : IsGoodPrimeOfSets B₂ _ P hP := g.imp (fun o q m => o q (Finset.mem_union_right _ m)) id
    rw [eY, resSystem_mul_eq]
    show wS X₁ P * wS W₁ P = CharacterSystemRestriction _ (wS X) P * CharacterSystemRestriction _ (wS W) P
    rw [g₁ P hP a1, g₂ P hP a2]
  exact ⟨U, uU, eU⟩
theorem z2 : ∀ x y : Multiplicative (ZMod 2), x ≠ 1 → y ≠ 1 → x⁻¹ * y = 1 := by decide
theorem exact_induction_of_soluble_step (I : In) (Z : SupercuspidalCorrespondenceExists) (hW : WsA) (hS : SyA) (wa : WXa) (Q : SplitImaginaryQuadraticExists₂) (Cm : Cmp) (TF : TwF) (AO : ComplexCyclicInductionAndBaseChange) (QA : ExactLiftsAllDegrees)
    (tr : IsTotallyReal F₀) (SM : SolStep F₀ M) (a : F₀ ≤ K) (b : K ≤ K') (c : K' ≤ M) (aK : Adm K) (aK' : Adm K') : AIx K K' := by
  intro A uA
  have iB := (hW K' A A).1
  obtain ⟨t, hT⟩ := exists_hasSatakeClassesAE_ind I Z b A
  have iS := ((hS K K' b (rank A) 0 (wS A) 0).1 iB).1
  obtain ⟨U, uU, eU⟩ := desc I Z hW wa iS hT fun B => by
    obtain ⟨E, _, s, σ, χ, cmE, C, hR, hE⟩ := Q M (B.image (und (rationals_le K)))
    obtain ⟨nK, p, hp, hpu⟩ := hE K (b.trans c)
    have nK' := (hE K' c).1
    obtain ⟨_, -, -⟩ := TF.2.2.2.2.2.2 K E
    obtain ⟨_, -, -⟩ := TF.2.2.2.2.2.2 K' E
    obtain ⟨τ₀, τ, D, ai, bc, sp⟩ := exists_split_cyclic_ext_induction_baseChange Cm AO C cmE nK aK hR
    obtain ⟨τ₀', τ', D', -, bc', sp'⟩ := exists_split_cyclic_ext_induction_baseChange Cm AO C cmE nK' aK' hR
    obtain ⟨A₁, B₁, u₁, -, g₁⟩ := exists_baseChange_exact_at_good_primes I Z hW D' bc' sp' uA
    obtain ⟨aix, -, -⟩ := qq (E := E) QA TF cmE tr SM a b c
    obtain ⟨Y, uY, eY⟩ := aix A₁ u₁
    refine ⟨K ⊔ E, inferInstance, τ₀, τ, _, D, _, Y, B₁, ai, bc, uY, trivialAt_heckeCharCompNorm hR,
      ⟨p, fun m => hp (Finset.mem_image_of_mem _ m), hpu⟩, sp, fun P hP m => rationalPlace_mem_image_under P hP m, fun P hP g => ?_⟩
    have n1 : τ₀' ∉ Gal (K ⊔ E) := fun m => by
      obtain ⟨ξ, hξ, e⟩ := D'.hom
      have m2 : τ₀' ∈ Gal (K' ⊔ E) := by
        rw [show Gal (K' ⊔ E) = Gal K' ⊓ Gal E from IntermediateField.fixingSubgroup_sup]
        exact ⟨D'.mem, Gal_anti le_sup_right m⟩
      have e1 := (hξ ⟨τ₀', D'.mem⟩).2 m2
      rw [e] at e1
      exact absurd e1 (by decide)
    have sur : ∀ g ∈ Gal K, ∃ a ∈ Gal K', a⁻¹ * g ∈ Gal (K ⊔ E) := fun g hg => by
      by_cases m : g ∈ Gal (K ⊔ E)
      · exact ⟨1, one_mem _, by simpa using m⟩
      · obtain ⟨ξ, hξ, -⟩ := D.hom
        have a1 : τ₀' ∈ Gal K := Gal_anti b D'.mem
        have x1 : ξ ⟨τ₀', a1⟩ ≠ 1 := fun e => n1 ((hξ _).1 e)
        have x2 : ξ ⟨g, hg⟩ ≠ 1 := fun e => m ((hξ _).1 e)
        have x3 : ξ ((⟨τ₀', a1⟩ : Gal K)⁻¹ * ⟨g, hg⟩) = 1 := by
          rw [map_mul, map_inv]
          exact z2 _ _ x1 x2
        exact ⟨τ₀', D'.mem, (hξ _).1 x3⟩
    have m := ((hS K K' b (rank A) 0 (wS A) 0).1 iB).2.2.2.2 (K ⊔ E) (Tc.gal_of D) sur
    have eK : K' ⊔ (K ⊔ E) = K' ⊔ E := by rw [← sup_assoc, sup_eq_left.2 b]
    rw [eK] at m
    rw [eY, m]
    exact ind_congr _ _ _ _ fun s hs => g₁ _ (WeilDeligneTheory.max_smul s hP) (goodPrime_smul hP hs _ g)
  exact ⟨U, uU, eU⟩
theorem endX (I : In) (Z : SupercuspidalCorrespondenceExists) (hW : WsA) (hS : SyA) (wa : WXa) (Q : SplitImaginaryQuadraticExists₂) (Cm : Cmp) (TF : TwF) (AO : ComplexCyclicInductionAndBaseChange) (QA : ExactLiftsAllDegrees) : ExactTransferSolubleClosure := by
  intro K K' _ _ aK ⟨hK, L, hL, SL⟩
  obtain ⟨F₀, L₀, nF, tr, a, b, S⟩ := id aK
  obtain ⟨n, tw⟩ := TF.2.1 K L (Tc.fdQ K) SL
  obtain ⟨M, hM, SM⟩ := liesInSolubleExtension_primeCyclicTower tw (F := F₀) ⟨L₀, b, S⟩
  have nM : NumberField M := { to_finiteDimensional := SM.2.1 }
  have c : K' ≤ M := hL.trans hM
  have aK' : Adm K' := ⟨F₀, M, nF, tr, a.trans hK, c, SM⟩
  exact ⟨exact_induction_of_soluble_step I Z hW hS wa Q Cm TF AO QA tr SM a hK c aK aK', exact_baseChange_admissible_soluble I Z hW hS wa Q Cm TF AO QA tr SM a hK c aK aK',
    exact_tensor_of_soluble_step I Z hW hS wa Q Cm TF AO QA tr SM a (hK.trans c) aK⟩
end SolubleTowers.MixedArtinSystems
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.MixedArtinSystems
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct SymmetricPowerDeduction.Loc LocalLanglandsCorrespondence LocalLanglandsCorrespondence.pg LocalLanglandsCorrespondence.virtualInductionSum_of_inputs
open LocalLanglandsCorrespondence.ga (chi)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open SolubleTowers.N SolubleTowers.InductionMatching
variable {k K : Fld} [NumberField k] [NumberField K]
theorem spherical_of_unramified_support (I : In) (A : Isob k) (v : AutomorphicTensorProduct.Pl k) (z : Cl (ptV k v) → ℂ)
    (h : ∀ a ∈ isobaricSupport A v, |(z a).re| < 1 / 2 ∧ a = BaseChangeAndInduction.ch (nu _ (z a))) : SphI A v := fun π m => by
  have h' : ∀ a ∈ supp (localComponentClass π.f v), _ := fun a ha => h a (Multiset.mem_bind.2 ⟨π, m, ha⟩)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, g, -⟩ := I.glob k _ π.f v π.2
  refine (g ((supp (localComponentClass π.f v)).map z) (by
    rw [Multiset.map_map]
    exact (Multiset.map_id _).symm.trans (Multiset.map_congr rfl fun a ha => (h' a ha).2)) fun a ha b hb => ?_).1
  obtain ⟨a, ka, rfl⟩ := Multiset.mem_map.1 ha
  obtain ⟨b, kb, rfl⟩ := Multiset.mem_map.1 hb
  have b1 := abs_lt.1 (h' a ka).1
  have b2 := abs_lt.1 (h' b kb).1
  rw [Complex.sub_re, abs_lt]
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]
theorem sph4 (I : In) (A : Isob k) (P : Ideal Zb) (hP : P.IsMaximal) (z : Cl (PolarisedDeformation.pt k P hP) → ℂ)
    (h : ∀ a ∈ sP A P hP, |(z a).re| < 1 / 2 ∧ a = BaseChangeAndInduction.ch (nu _ (z a))) : SphI A (PolarisedDeformation.pt k P hP).v := by
  have := spherical_of_unramified_support I A (PolarisedDeformation.pt k P hP).v z
  rw [← localSupport_eq_coe_isobaricSupport A P hP] at this
  exact this fun a m => ⟨(h a m).1, (h a m).2.trans (UnramifiedConstituents.class_normPow_pointPlace_eq P hP _)⟩
theorem sph_z (I : In) {A : Isob k} {v : AutomorphicTensorProduct.Pl k} (uA : AutomorphicTensorProduct.Unit A) (s : SphI A v) : ∃ Zs : Multiset ℂ,
    satI A v = Zs.map (fun z => (SymplecticTransfer.qv v : ℂ) ^ (-z)) ∧ isobaricSupport A v = Zs.map (fun z => BaseChangeAndInduction.ch (nu _ z)) ∧ ∀ z ∈ Zs, |z.re| < 1 / 2 := by
  refine CMBaseChange.exists_exponents_satake_support A v _ fun π m => ?_
  obtain ⟨-, Z', e1, e2⟩ := (I.glob k _ π.f v π.2).2.2.2.2.2.2.2.2.2.1 (s π m)
  refine ⟨Z', e1, e2, fun z hz => ?_⟩
  have b := ((I.exp k _ π.f v π.2 (uA π m)).1 (s π m)).1 ((SymplecticTransfer.qv v : ℂ) ^ (-z)) (by rw [e1]; exact Multiset.mem_map_of_mem _ hz)
  have q1 : (1 : ℝ) < SymplecticTransfer.qv v := SymplecticTransfer.one_lt_residueCard₇ v
  have q0 : (0 : ℝ) ≤ SymplecticTransfer.qv v := by linarith
  have n1 : ‖(SymplecticTransfer.qv v : ℂ) ^ (-z)‖ = (SymplecticTransfer.qv v : ℝ) ^ (-z.re) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    simp
  have n2 : ‖((SymplecticTransfer.qv v : ℂ) ^ (-z))⁻¹‖ = (SymplecticTransfer.qv v : ℝ) ^ z.re := by
    rw [norm_inv, n1, Real.rpow_neg q0, inv_inv]
  have key : ∀ t : ℝ, ((SymplecticTransfer.qv v : ℝ) ^ t) ^ 2 < SymplecticTransfer.qv v → t * 2 < 1 := fun t h => by
    have h2 : (SymplecticTransfer.qv v : ℝ) ^ (t * 2) < (SymplecticTransfer.qv v : ℝ) ^ (1 : ℝ) := by
      rw [Real.rpow_one, Real.rpow_mul q0, Real.rpow_two]
      exact h
    exact (Real.rpow_lt_rpow_left_iff q1).1 h2
  have c1 := key _ (n1 ▸ b.1)
  have c2 := key _ (n2 ▸ b.2)
  exact abs_lt.2 ⟨by linarith, by linarith⟩
theorem sum_ap {ι : Type} (s : Multiset ι) (f : ι → G → ℂ) (g : G) : (s.map f).sum g = (s.map fun i => f i g).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih]
theorem q_pow (q f : ℕ) (u : ℂ) : (((q ^ f : ℕ)) : ℂ) ^ u = ((q : ℂ) ^ u) ^ f := by
  induction f with
  | zero => simp
  | succ f ih =>
    rw [pow_succ, pow_succ, ← ih, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
theorem spherical_and_satake_baseChange (I : In) (Z : SupercuspidalCorrespondenceExists) (h : k ≤ K) {A : Isob k} {A' : Isob K} (uA : AutomorphicTensorProduct.Unit A) (uA' : AutomorphicTensorProduct.Unit A')
    (eW : wS A' = CharacterSystemRestriction K (wS A)) (w : AutomorphicTensorProduct.Pl K) (s : SphI A (und h w)) :
    SphI A' w ∧ satI A' w = (satI A (und h w)).map (· ^ fd h w) := by
  have ex : ∃ P, ∃ hP : P.IsMaximal, (PolarisedDeformation.pt K P hP).v = w := ⟨(ptV K w).P, (ptV K w).max, LocalLanglandsCorrespondence.pg.place_point_of_placePoint w⟩
  obtain ⟨P, hP, hw⟩ := ex
  subst hw
  rw [PolarisedDeformation.ka.under_place_point h P hP] at s ⊢
  obtain ⟨Zs, a, b, cz⟩ := sph_z I uA s
  obtain ⟨e, f, f0, qy, d, -⟩ := WeilDeligneTheory.weil.sub (PolarisedDeformation.pt k P hP) (PolarisedDeformation.pt K P hP) ⟨h, rfl⟩
  have fe : fd h (PolarisedDeformation.pt K P hP).v = f := by
    have p1 := (WeilDeligneTheory.weil.phi (PolarisedDeformation.pt k P hP)).2.2
    have p2 := (WeilDeligneTheory.weil.phi (PolarisedDeformation.pt K P hP)).2.2
    rw [fd, PolarisedDeformation.ka.under_place_point h P hP]
    exact (congrArg₂ Nat.log p1.2.symm p2.2.symm).trans (by rw [qy]; exact Nat.log_pow p1.1 f)
  have d' : ∀ g ∈ WW K P, deg k P g = f * deg K P g := d
  have hkW : ∀ g ∈ WW K P, g ∈ WW k P := fun g hg => (e ▸ hg : g ∈ WW k P ⊓ Gal K).1
  have θe : wS A' P = (Zs.map fun z => chQ (PolarisedDeformation.pt K P hP) (nu (PolarisedDeformation.pt K P hP) z)).sum := by
    funext g
    rw [sum_ap]
    by_cases hg : g ∈ WW K P
    · rw [eW, show CharacterSystemRestriction K (wS A) P g = wS A P g from res1 hg, weilSystem_spherical_eq_sum_zpow I Z A P hP s (hkW g hg), a, Multiset.map_map]
      refine congrArg _ (Multiset.map_congr rfl fun z _ => ?_)
      simp only [Function.comp]
      rw [UnramifiedConstituents.character_normPow_eq_pow_neg_deg (x := PolarisedDeformation.pt K P hP) z hg, show deg (PolarisedDeformation.pt K P hP).k (PolarisedDeformation.pt K P hP).P g = deg K P g from rfl, d' g hg, UnramifiedConstituents.q_eq (x := PolarisedDeformation.pt k P hP), qy, q_pow, ← zpow_natCast, ← zpow_mul]
      congr 1
      ring
    · rw [eW]
      have e0 : CharacterSystemRestriction K (wS A) P g = 0 := by rw [CharacterSystemRestriction, restrictConjCharacter_of_not_mem hg]
      rw [e0]
      refine (Multiset.sum_eq_zero fun x m => ?_).symm
      obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 m
      exact ((galA (PolarisedDeformation.pt K P hP) 1 1 (chQ (PolarisedDeformation.pt K P hP) (nu (PolarisedDeformation.pt K P hP) z)) 0).1 (ga.isCharacter_chQ (nu_cont z))).2.1 g hg
  obtain ⟨σ, hs⟩ := Z (PolarisedDeformation.pt K P hP)
  have c := cus_sP_holds A' P hP
  have ic := continuous_galois_character_reciprocity.ic_rk_Wc galA Z hs c
  have we : wS A' P = continuous_galois_character_reciprocity.SupportCharacterSum (PolarisedDeformation.pt K P hP) (sP A' P hP) := (weilSystem_of_isMaximal₂ A' hP).trans (localChar_eq_weilChar_support I Z A' P hP)
  have hne : Nonempty (BoundedIrreducibleWeilCharacter (PolarisedDeformation.pt K P hP).k (PolarisedDeformation.pt K P hP).P × ℝ) := ⟨(trivialIrreducibleWeilCharacter _ _, 0)⟩
  have hff : ∀ a ∈ sP A' P hP, ∃ p, wc (PolarisedDeformation.pt K P hP) a = chi (PolarisedDeformation.pt K P hP) p := fun a m => ga.exists_eq_chi_of_isIrredWeilChar (continuous_galois_character_reciprocity.irC_wc Z hs (c a m))
  choose! ff hf using hff
  have irz : ∀ z : ℂ, ∃ p, chQ (PolarisedDeformation.pt K P hP) (nu (PolarisedDeformation.pt K P hP) z) = chi (PolarisedDeformation.pt K P hP) p := fun z =>
    ga.exists_eq_chi_of_isIrredWeilChar ((galA (PolarisedDeformation.pt K P hP) 0 0 0 0).2.2.2.2.1 (nu (PolarisedDeformation.pt K P hP) z) 1 (nu_cont z)).1
  choose f2 hf2 using irz
  have d1 := ga.dec_eq ic (M := (sP A' P hP).map ff) (by
    rw [Multiset.map_map]
    exact congrArg _ (Multiset.map_congr rfl fun a m => (hf a m).symm))
  have d2 := ga.dec_eq ic (M := Zs.map f2) (by
    rw [Multiset.map_map, ← we, θe]
    exact congrArg _ (Multiset.map_congr rfl fun z _ => (hf2 z).symm))
  have de := d1.symm.trans d2
  have key : ∀ a ∈ sP A' P hP, ∃ z : ℂ, |z.re| < 1 / 2 ∧ a = BaseChangeAndInduction.ch (nu _ z) := fun a m => by
    have m2 : ff a ∈ Zs.map f2 := de ▸ Multiset.mem_map_of_mem ff m
    obtain ⟨z, hz, e⟩ := Multiset.mem_map.1 m2
    have e' : wc _ a = chQ _ (nu _ z) := (hf a m).trans (by rw [← e]; exact (hf2 z).symm)
    have dd : dm a = 1 := by
      have a1 := ga.isWeilChar_apply_one (ga.ic_of_irC (continuous_galois_character_reciprocity.irC_wc Z hs (c a m)))
      rw [e', ga.isWeilChar_apply_one (ga.isCharacter_chQ (nu_cont z))] at a1
      exact_mod_cast a1.symm
    obtain ⟨χ, kχ, rfl⟩ := exists_charClass_of_dim_eq_one dd
    exact ⟨z, cz z hz, congrArg _ (UnramifiedConstituents.localCharacter_injective ((continuous_galois_character_reciprocity.wc_ch_eq_chQ Z hs kχ).symm.trans e'))⟩
  choose! zf h1 h2 using key
  have sA' : SphI A' (PolarisedDeformation.pt K P hP).v := sph4 I A' P hP zf fun a m => ⟨h1 a m, h2 a m⟩
  refine ⟨sA', sat_eq (k := K) P hP fun g hg => ?_⟩
  rw [← weilSystem_spherical_eq_sum_zpow I Z A' P hP sA' hg, eW, show CharacterSystemRestriction K (wS A) P g = wS A P g from res1 hg, weilSystem_spherical_eq_sum_zpow I Z A P hP s (hkW g hg),
    fe, d' g hg, Multiset.map_map]
  refine congrArg _ (Multiset.map_congr rfl fun a _ => ?_)
  simp only [Function.comp]
  rw [← zpow_natCast, ← zpow_mul]
  congr 1
  ring
end SolubleTowers.MixedArtinSystems
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.MixedArtinSystems
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open SolubleTowers.N SolubleTowers.InductionMatching
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le AllAutomorphicInduction AllUnitaryCuspFormsHaveBaseChange)
theorem sum_embeddings_fiber_tower {a b c : Fld} [NumberField a] [NumberField b] [NumberField c] (h₁ : a ≤ b) (h₂ : b ≤ c) (h₃ : a ≤ c) (φ : a →+* ℂ)
    (F : (c →+* ℂ) → Multiset ℂ) :
    ∑ χ ∈ Finset.univ.filter (fun χ : c →+* ℂ => χ.comp (incl h₃) = φ), F χ =
      ∑ ψ ∈ Finset.univ.filter (fun ψ : b →+* ℂ => ψ.comp (incl h₁) = φ),
        ∑ χ ∈ Finset.univ.filter (fun χ : c →+* ℂ => χ.comp (incl h₂) = ψ), F χ := by
  have e : ∀ χ : c →+* ℂ, χ.comp (incl h₃) = (χ.comp (incl h₂)).comp (incl h₁) := fun χ => rfl
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter (fun χ : c →+* ℂ => χ.comp (incl h₃) = φ))
    (t := Finset.univ.filter (fun ψ : b →+* ℂ => ψ.comp (incl h₁) = φ)) (g := fun χ => χ.comp (incl h₂))
    (fun χ m => Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [← e]; exact (Finset.mem_filter.1 m).2⟩)]
  refine Finset.sum_congr rfl fun ψ m => Finset.sum_congr (Finset.ext fun χ => ?_) fun _ _ => rfl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rw [e, h]
  exact (Finset.mem_filter.1 m).2
set_option synthInstance.maxHeartbeats 400000 in
theorem ext_emb {k K : Fld} [NumberField k] [NumberField K] (h : k ≤ K) (φ : k →+* ℂ) : ∃ ψ : K →+* ℂ, ψ.comp (incl h) = φ := by
  let _ := (incl h).toAlgebra
  let _ := φ.toAlgebra
  have : FiniteDimensional k K := Module.Finite.of_restrictScalars_finite ℚ k K
  have : Algebra.IsAlgebraic k K := Algebra.IsAlgebraic.of_finite k K
  let ψ : K →ₐ[k] ℂ := IsAlgClosed.lift
  exact ⟨ψ.toRingHom, RingHom.ext ψ.commutes⟩
variable {F₀ M K K' E : Fld} [NumberField F₀] [NumberField M] [NumberField K] [NumberField K'] [NumberField E]
  [NumberField (K ⊔ E : Fld)] [NumberField (K' ⊔ E : Fld)]
theorem weilSystem_eq_res_ind_at_good_prime (hW : WsA) (hS : SyA) {τ₀ τ} {η : Hecke K} (D : CycExt K (K ⊔ E) 2 τ₀ τ η) {τ₀' τ'} {η' : Hecke K'}
    (D' : CycExt K' (K' ⊔ E) 2 τ₀' τ' η') (b : K ≤ K') {A : Isob K'} {A₁ : Isob (K' ⊔ E)} {Y : Isob (K ⊔ E)}
    (eY : wS Y = IndS (K ⊔ E) (K' ⊔ E) (wS A₁)) {B₁ : Finset ℕ} {R : Finset (AutomorphicTensorProduct.Pl Q0)}
    (g₁ : ∀ P hP, IsGoodPrimeOfSets B₁ R P hP → wS A₁ P = CharacterSystemRestriction (K' ⊔ E) (wS A) P) {P : Ideal Zb} (hP : P.IsMaximal) (g : IsGoodPrimeOfSets B₁ R P hP) :
    wS Y P = CharacterSystemRestriction (K ⊔ E) (IndS K K' (wS A)) P := by
  have iB := (hW K' A A).1
  have n1 : τ₀' ∉ Gal (K ⊔ E) := fun m => by
    obtain ⟨ξ, hξ, e⟩ := D'.hom
    have m2 : τ₀' ∈ Gal (K' ⊔ E) := by
      rw [show Gal (K' ⊔ E) = Gal K' ⊓ Gal E from IntermediateField.fixingSubgroup_sup]
      exact ⟨D'.mem, Gal_anti le_sup_right m⟩
    have e1 := (hξ ⟨τ₀', D'.mem⟩).2 m2
    rw [e] at e1
    exact absurd e1 (by decide)
  have sur : ∀ g ∈ Gal K, ∃ a ∈ Gal K', a⁻¹ * g ∈ Gal (K ⊔ E) := fun g hg => by
    by_cases m : g ∈ Gal (K ⊔ E)
    · exact ⟨1, one_mem _, by simpa using m⟩
    · obtain ⟨ξ, hξ, -⟩ := D.hom
      have a1 : τ₀' ∈ Gal K := Gal_anti b D'.mem
      have x1 : ξ ⟨τ₀', a1⟩ ≠ 1 := fun e => n1 ((hξ _).1 e)
      have x2 : ξ ⟨g, hg⟩ ≠ 1 := fun e => m ((hξ _).1 e)
      have x3 : ξ ((⟨τ₀', a1⟩ : Gal K)⁻¹ * ⟨g, hg⟩) = 1 := by
        rw [map_mul, map_inv]
        exact z2 _ _ x1 x2
      exact ⟨τ₀', D'.mem, (hξ _).1 x3⟩
  have m := ((hS K K' b (rank A) 0 (wS A) 0).1 iB).2.2.2.2 (K ⊔ E) (Tc.gal_of D) sur
  have eK : K' ⊔ (K ⊔ E) = K' ⊔ E := by rw [← sup_assoc, sup_eq_left.2 b]
  rw [eK] at m
  rw [eY, m]
  exact ind_congr _ _ _ _ fun s hs => g₁ _ (WeilDeligneTheory.max_smul s hP) (goodPrime_smul hP hs _ g)
omit [NumberField (K ⊔ E : Fld)] [NumberField (K' ⊔ E : Fld)] [NumberField E] in
theorem infinityType_exactInduction (I : In) (Z : SupercuspidalCorrespondenceExists) (hW : WsA) (hS : SyA) (Q : SplitImaginaryQuadraticExists₂) (Cm : Cmp) (TF : TwF) (AO : ComplexCyclicInductionAndBaseChange) (QA : ExactLiftsAllDegrees) (IA : CyclicTransferInfinitesimalCharacters) (hd : ArchimedeanWhittakerTheory.HeckeInfinityTypesDense)
    (tr : IsTotallyReal F₀) (SM : SolStep F₀ M) (a : F₀ ≤ K) (b : K ≤ K') (c : K' ≤ M) (aK : Adm K) (aK' : Adm K')
    {B : Isob K'} {A : Isob K} (uB : AutomorphicTensorProduct.Unit B) (x : IsExactInduction K B A) (φ : K →+* ℂ) :
    isobaricInfinitesimalCharacter A φ = ∑ φ' ∈ Finset.univ.filter (fun φ' : K' →+* ℂ => φ'.comp (incl b) = φ), isobaricInfinitesimalCharacter B φ' := by
  obtain ⟨E, _, s, σ, χ, cmE, C, hR, hE⟩ := Q M ∅
  have nK := (hE K (b.trans c)).1
  have nK' := (hE K' c).1
  obtain ⟨_, -, -⟩ := TF.2.2.2.2.2.2 K E
  obtain ⟨_, -, -⟩ := TF.2.2.2.2.2.2 K' E
  obtain ⟨τ₀, τ, D, -, bc, sp⟩ := exists_split_cyclic_ext_induction_baseChange Cm AO C cmE nK aK hR
  obtain ⟨τ₀', τ', D', -, bc', sp'⟩ := exists_split_cyclic_ext_induction_baseChange Cm AO C cmE nK' aK' hR
  obtain ⟨A₁, B₁, u₁, w₁, g₁⟩ := exists_baseChange_exact_at_good_primes I Z hW D bc sp x.1
  obtain ⟨Bb, B₂, ub, wb, g₂⟩ := exists_baseChange_exact_at_good_primes I Z hW D' bc' sp' uB
  obtain ⟨aix, -, -⟩ := qq (E := E) QA TF cmE tr SM a b c
  obtain ⟨Y, uY, eY⟩ := aix Bb ub
  have h₁ : K ⊔ E ≤ K' ⊔ E := sup_le_sup_right b E
  obtain ⟨Bs, hs⟩ := off_sph I A₁
  obtain ⟨Bt, ht⟩ := off_sph I Y
  have eq : A₁ = Y := AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds I _ A₁ Y (LocalLanglandsCorrespondence.pg.ev_of_off (B := B₁ ∪ B₂ ∪ Bs ∪ Bt) fun P hP o =>
    sat_eq (k := K ⊔ E) P hP fun g hg => by
      have o1 : Off B₁ P := fun p m => o p (by simp [m])
      have o2 : Off B₂ P := fun p m => o p (by simp [m])
      have o3 : Off Bs P := fun p m => o p (by simp [m])
      have o4 : Off Bt P := fun p m => o p (by simp [m])
      rw [← weilSystem_spherical_eq_sum_zpow I Z A₁ P hP (hs P hP o3) hg, ← weilSystem_spherical_eq_sum_zpow I Z Y P hP (ht P hP o4) hg, g₁ P hP (.inl o1),
        weilSystem_eq_res_ind_at_good_prime hW hS D D' b eY g₂ hP (.inl o2), x.2])
  have tc : IsTotallyComplex (K ⊔ E : Fld) := CyclicPatching.isTotallyComplex_of_le₃ le_sup_right (inferInstance : IsTotallyComplex E)
  have wai : IsWeakAutomorphicInduction h₁ Bb Y := xa I Z h₁ Y Bb eY
  have ind : ∀ ψ, isobaricInfinitesimalCharacter A₁ ψ = ∑ χ' ∈ Finset.univ.filter (fun χ' : (K' ⊔ E : Fld) →+* ℂ => χ'.comp (incl h₁) = ψ), isobaricInfinitesimalCharacter Bb χ' := fun ψ => by
    rw [eq]
    exact UnitaryConverseTheorem.SolubleBaseChangeInduction.CyclicInfinitesimalCharacter.infinitesimalCharacter_eq_sum_of_isWeakInduction h₁ hd BaseChangeAndInduction.Main.gammaComparisonOverExtensions_holds BaseChangeAndInduction.Main.glob RankinSelbergTheory.Main.fe RankinSelbergTheory.Main.gj0 RankinSelbergTheory.Main.ms ub uY wai ψ
  have iA : ∀ ψ, isobaricInfinitesimalCharacter A₁ ψ = isobaricInfinitesimalCharacter A (ψ.comp (incl D.le)) := (IA K (K ⊔ E) 2 _ _ _ D Nat.prime_two aK A A₁ x.1 u₁).1 w₁
  have iB : ∀ χ', isobaricInfinitesimalCharacter Bb χ' = isobaricInfinitesimalCharacter B (χ'.comp (incl D'.le)) := (IA K' (K' ⊔ E) 2 _ _ _ D' Nat.prime_two aK' B Bb uB ub).1 wb
  have h₃ : K ≤ K' ⊔ E := b.trans le_sup_left
  have L1 := sum_embeddings_fiber_tower D.le h₁ h₃ φ (fun χ' => isobaricInfinitesimalCharacter Bb χ')
  have L2 := sum_embeddings_fiber_tower b D'.le h₃ φ (fun χ' => isobaricInfinitesimalCharacter Bb χ')
  have c1 : ∑ ψ ∈ Finset.univ.filter (fun ψ : (K ⊔ E : Fld) →+* ℂ => ψ.comp (incl D.le) = φ),
      ∑ χ' ∈ Finset.univ.filter (fun χ' : (K' ⊔ E : Fld) →+* ℂ => χ'.comp (incl h₁) = ψ), isobaricInfinitesimalCharacter Bb χ' = 2 • isobaricInfinitesimalCharacter A φ := by
    have : ∀ ψ ∈ Finset.univ.filter (fun ψ : (K ⊔ E : Fld) →+* ℂ => ψ.comp (incl D.le) = φ),
        ∑ χ' ∈ Finset.univ.filter (fun χ' : (K' ⊔ E : Fld) →+* ℂ => χ'.comp (incl h₁) = ψ), isobaricInfinitesimalCharacter Bb χ' = isobaricInfinitesimalCharacter A φ := fun ψ m => by
      rw [← ind, iA, (Finset.mem_filter.1 m).2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, In.card_fib D Nat.prime_two φ]
  have c2 : ∑ φ' ∈ Finset.univ.filter (fun φ' : K' →+* ℂ => φ'.comp (incl b) = φ),
      ∑ χ' ∈ Finset.univ.filter (fun χ' : (K' ⊔ E : Fld) →+* ℂ => χ'.comp (incl D'.le) = φ'), isobaricInfinitesimalCharacter Bb χ' =
      2 • ∑ φ' ∈ Finset.univ.filter (fun φ' : K' →+* ℂ => φ'.comp (incl b) = φ), isobaricInfinitesimalCharacter B φ' := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun φ' _ => ?_
    have : ∀ χ' ∈ Finset.univ.filter (fun χ' : (K' ⊔ E : Fld) →+* ℂ => χ'.comp (incl D'.le) = φ'), isobaricInfinitesimalCharacter Bb χ' = isobaricInfinitesimalCharacter B φ' := fun χ' m => by
      rw [iB, (Finset.mem_filter.1 m).2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, In.card_fib D' Nat.prime_two φ']
  refine Tc.half_cancel ?_
  rw [← two_nsmul, ← two_nsmul, ← c1, ← c2, ← L1, ← L2]
omit [NumberField (K ⊔ E : Fld)] [NumberField (K' ⊔ E : Fld)] [NumberField E] in
theorem infinityType_weakBaseChange (I : In) (Z : SupercuspidalCorrespondenceExists) (TF : TwF) (bt : BCt) {L : Fld} (h : K ≤ K') (hL : K' ≤ L) (SL : SolStep K L) (aK : Adm K) (aK' : Adm K')
    {A : Isob K} {A' : Isob K'} (uA : AutomorphicTensorProduct.Unit A) (uA' : AutomorphicTensorProduct.Unit A') (w : WBC h A A') (φ : K' →+* ℂ) :
    isobaricInfinitesimalCharacter A' φ = isobaricInfinitesimalCharacter A (φ.comp (incl h)) := by
  have nL : NumberField L := { to_finiteDimensional := SL.2.1 }
  have hKL : K ≤ L := h.trans hL
  have SL' : SolStep K' L := by
    have := (TF.2.2.2.1 K L K' (Tc.fdQ K') h SL).1
    rwa [sup_eq_left.2 hL] at this
  obtain ⟨n, tw⟩ := TF.2.1 K L (Tc.fdQ K) SL
  obtain ⟨n', tw'⟩ := TF.2.1 K' L (Tc.fdQ K') SL'
  obtain ⟨AL, -, hU, sp⟩ := bt n K L hKL aK tw A
  obtain ⟨AL', -, hU', sp'⟩ := bt n' K' L hL aK' tw' A'
  obtain ⟨-, -, iL⟩ := hU uA
  obtain ⟨-, -, iL'⟩ := hU' uA'
  have wL : WBC hKL A AL := by
    have e : ∀ᶠ x in cofinite, SphI A (und hKL x) := BaseChangeAndInduction.ev_ov'.2 ((sph_ev I A).mono fun v hv x e => e ▸ hv)
    exact e.mono fun x s => (sp x s).2
  have wL' : WBC hL A' AL' := by
    have e : ∀ᶠ x in cofinite, SphI A' (und hL x) := BaseChangeAndInduction.ev_ov'.2 ((sph_ev I A').mono fun v hv x e => e ▸ hv)
    exact e.mono fun x s => (sp' x s).2
  have wT : WBC (h.trans hL) A AL' := ((BaseChangeAndInduction.Main.wOps K K' h A A A' A').2 w).2.2.2.2.2 L hL AL' wL'
  have e : AL = AL' := AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds I L _ _ (by
    filter_upwards [wL, wT] with x a b
    rw [a, b])
  obtain ⟨ψ, hψ⟩ := ext_emb hL φ
  rw [← hψ, ← iL' ψ, ← e, iL ψ]
  rfl
theorem endW (I : In) (Z : SupercuspidalCorrespondenceExists) (hW : WsA) (hS : SyA) (wa : WXa) (Q : SplitImaginaryQuadraticExists₂) (Cm : Cmp) (TF : TwF) (AO : ComplexCyclicInductionAndBaseChange) (QA : ExactLiftsAllDegrees) (IA : CyclicTransferInfinitesimalCharacters)
    (bt : BCt) (hd : ArchimedeanWhittakerTheory.HeckeInfinityTypesDense) : WeakTransferSolubleClosure := by
  intro K K' _ _ h aK sc
  have ex := endX I Z hW hS wa Q Cm TF AO QA K K' aK sc
  obtain ⟨hK, L, hL, SL⟩ := sc
  obtain ⟨F₀, L₀, nF, tr, a, b, S⟩ := id aK
  obtain ⟨n, tw⟩ := TF.2.1 K L (Tc.fdQ K) SL
  obtain ⟨M, hM, SM⟩ := liesInSolubleExtension_primeCyclicTower tw (F := F₀) ⟨L₀, b, S⟩
  have nM : NumberField M := { to_finiteDimensional := SM.2.1 }
  have c : K' ≤ M := hL.trans hM
  have aK' : Adm K' := ⟨F₀, M, nF, tr, a.trans hK, c, SM⟩
  refine ⟨fun X W uX uW tX => ?_, fun B uB => ?_, fun A uA => ?_⟩
  · obtain ⟨B, uB, eB⟩ := ex.2.2 X W uX uW tX
    exact ⟨B, uB, xt I Z X W B eB⟩
  · obtain ⟨A, x⟩ := ex.1 B uB
    exact ⟨A, x.1, xa I Z h A B x.2, infinityType_exactInduction I Z hW hS Q Cm TF AO QA IA hd tr SM a h c aK aK' uB x⟩
  · obtain ⟨A', x⟩ := ex.2.1 A uA
    have w := xb I Z h A A' x.2
    exact ⟨A', x.1, ((BaseChangeAndInduction.Main.wOps K K' h A A A' A').2 w).2.1, infinityType_weakBaseChange I Z TF bt h hL SL aK aK' uA x.1 w,
      fun v s => spherical_and_satake_baseChange I Z h uA x.1 x.2 v s⟩
end SolubleTowers.MixedArtinSystems
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.QuadraticAdmissibleFields
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open SolubleTowers.N SolubleTowers.InductionMatching SolubleTowers.MixedArtinSystems
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le AllAutomorphicInduction AllUnitaryCuspFormsHaveBaseChange)

theorem le_of_gal {a b : Fld} (h : Gal a ≤ Gal b) : b ≤ a :=
  fun x hx => mem_of_fixed fun g hg => mem_Gal.1 (h hg) x hx
theorem q0_mem (g : G) : g ∈ Gal Q0 := Gal_anti (rationals_le ⊥) (mem_Gal.2 fun x hx => by
  obtain ⟨y, rfl⟩ := IntermediateField.mem_bot.1 hx
  exact g.commutes y)
theorem quad {E : Fld} [NumberField E] {s σ} {χ : Hecke Q0} (C : CycExt Q0 E 2 s σ χ) {a b : G} (ha : a ∉ Gal E) (hb : b ∉ Gal E) :
    a⁻¹ * b ∈ Gal E := by
  obtain ⟨ξ, hξ, -⟩ := C.hom
  have x1 : ξ ⟨a, q0_mem a⟩ ≠ 1 := fun e => ha ((hξ _).1 e)
  have x2 : ξ ⟨b, q0_mem b⟩ ≠ 1 := fun e => hb ((hξ _).1 e)
  have x3 : ξ ((⟨a, q0_mem a⟩ : Gal Q0)⁻¹ * ⟨b, q0_mem b⟩) = 1 := by
    rw [map_mul, map_inv]
    exact z2 _ _ x1 x2
  exact (hξ _).1 x3
theorem adm_mid (TF : TwF) {X Y M : Fld} [NumberField X] (aX : Adm X) (SM : SolStep X M) (a : X ≤ Y) (b : Y ≤ M) : Adm Y := by
  obtain ⟨F₀, L₀, nF, tr, p, q, S⟩ := aX
  obtain ⟨n, tw⟩ := TF.2.1 X M (Tc.fdQ X) SM
  obtain ⟨M', hM, SM'⟩ := liesInSolubleExtension_primeCyclicTower tw (F := F₀) ⟨L₀, q, S⟩
  exact ⟨F₀, M', nF, tr, p.trans a, b.trans hM, SM'⟩
variable {X Y W : Fld} [NumberField X] [NumberField Y] [NumberField W]
theorem exactInduction_trans (hW : WsA) (hS : SyA) (a : X ≤ Y) (b : Y ≤ W) (p : AIx X Y) (q : AIx Y W) : AIx X W := fun B uB => by
  obtain ⟨A, uA, eA⟩ := q B uB
  obtain ⟨A₂, u₂, e₂⟩ := p A uA
  refine ⟨A₂, u₂, ?_⟩
  rw [e₂, eA]
  exact ((hS X Y a (rank B) 0 (wS B) 0).2.2.2 W b).1 (hW W B B).1
theorem exactBaseChange_trans (hS : SyA) (a : X ≤ Y) (b : Y ≤ W) (p : BCx X Y) (q : BCx Y W) : BCx X W := fun A uA => by
  obtain ⟨A₁, u₁, e₁⟩ := p A uA
  obtain ⟨A₂, u₂, e₂⟩ := q A₁ u₁
  refine ⟨A₂, u₂, ?_⟩
  rw [e₂, e₁]
  exact ((hS X Y a 0 0 (wS A) 0).2.2.2 W b).2
set_option maxHeartbeats 2000000 in
theorem core (TF : TwF) (g : TotallyRealExtensionOverTowers) (x : CMExtensionExactTransfers) (eX : ExactTransferSolubleClosure) (hW : WsA) (hS : SyA)
    {F F' L K E : Fld} [NumberField F] [NumberField F'] [NumberField K] [NumberField E] [NumberField (K ⊔ E : Fld)]
    [NumberField (K ⊔ F' ⊔ E : Fld)] (tr : IsTotallyReal F) (tr' : IsTotallyReal F') (fF : F ≤ F') (SL : SolStep F L) (a : F ≤ K) (c : K ≤ L)
    (cm : IsCMField E) {s σ} {χ : Hecke Q0} (C : CycExt Q0 E 2 s σ χ) (nE : ¬ E ≤ L ⊔ F') :
    AIx (K ⊔ E) (K ⊔ F' ⊔ E) ∧ BCx (K ⊔ E) (K ⊔ F' ⊔ E) := by
  have nL : NumberField L := { to_finiteDimensional := SL.2.1 }
  obtain ⟨τ, hτ, nτ⟩ : ∃ τ ∈ Gal (L ⊔ F'), τ ∉ Gal E := by
    by_contra hh
    exact nE (le_of_gal fun t ht => by_contra fun n => hh ⟨t, ht, n⟩)
  have τF : τ ∈ Gal F' := Gal_anti le_sup_right hτ
  have τL : τ ∈ Gal L := Gal_anti le_sup_left hτ
  obtain ⟨nN, -⟩ := SL.2.2
  obtain ⟨F₂, l₂, fd₂, e₂⟩ := SolubleArtinAutomorphy.fld_of SL.2.1 (RelativeGaloisSubgroup F F' ⊔ RelativeGaloisSubgroup F L) (fun g hg => Subgroup.mem_sup_right hg)
  have n₂ : NumberField F₂ := { to_finiteDimensional := fd₂ }
  have m₂ : ∀ g (hg : g ∈ Gal F), g ∈ Gal F₂ ↔ (⟨g, hg⟩ : Gal F) ∈ RelativeGaloisSubgroup F F' ⊔ RelativeGaloisSubgroup F L := fun g hg => by
    rw [← e₂]; rfl
  have b₁ : F₂ ≤ F' := le_of_gal fun g hg => (m₂ g (Gal_anti fF hg)).2 (Subgroup.mem_sup_left hg)
  have b₂ : F₂ ≤ L := le_of_gal fun g hg => (m₂ g (Gal_anti SL.1 hg)).2 (Subgroup.mem_sup_right hg)
  have tr₂ : IsTotallyReal F₂ := SolubleArtinAutomorphy.tr_of fun y hy φ => AutomorphicRepresentationsGL.La.real_of tr' (b₁ hy) φ
  obtain ⟨_, cm₂, -⟩ := TF.2.2.2.2.2.2 E F₂
  obtain ⟨_, cm₃, -⟩ := TF.2.2.2.2.2.2 E F'
  obtain ⟨_, cm₄, -⟩ := TF.2.2.2.2.2.2 E F
  obtain ⟨_, -, -⟩ := TF.2.2.2.2.2.2 (K ⊔ E) F₂
  have c₂ := cm₂ tr₂ cm
  have c₃ := cm₃ tr' cm
  have c₄ := cm₄ tr cm
  have t₂ : IsTowerOverCMField (E ⊔ F₂) := ⟨_, inferInstance, 0, c₂, .refl 0 _⟩
  have t₃ : IsTowerOverCMField (E ⊔ F') := ⟨_, inferInstance, 0, c₃, .refl 0 _⟩
  have S₂ : SolStep (E ⊔ F₂) (L ⊔ E) := by
    have S := (TF.2.2.2.1 F L (E ⊔ F₂) (Tc.fdQ _) (l₂.trans le_sup_right) SL).1
    rwa [show L ⊔ (E ⊔ F₂) = L ⊔ E by rw [sup_comm E F₂, ← sup_assoc, sup_eq_left.2 b₂]] at S
  have S₄ : SolStep (E ⊔ F) (L ⊔ E) := by
    have S := (TF.2.2.2.1 F L (E ⊔ F) (Tc.fdQ _) le_sup_right SL).1
    rwa [show L ⊔ (E ⊔ F) = L ⊔ E by rw [sup_comm E F, ← sup_assoc, sup_eq_left.2 SL.1]] at S
  have S₅ : SolStep (K ⊔ E) (L ⊔ E) := by
    have S := (TF.2.2.2.1 F L (K ⊔ E) (Tc.fdQ _) (a.trans le_sup_left) SL).1
    rwa [show L ⊔ (K ⊔ E) = L ⊔ E by rw [← sup_assoc, sup_eq_left.2 c]] at S
  have dj : IsDisjointOver (E ⊔ F₂) (E ⊔ F') (L ⊔ E) := fun g hg => by
    rw [Gal_sup] at hg
    obtain ⟨gE, gF⟩ := hg
    have gF₀ : g ∈ Gal F := Gal_anti l₂ gF
    have mm : (⟨g, gF₀⟩ : Gal F) ∈ ((RelativeGaloisSubgroup F F' : Set (Gal F)) * (RelativeGaloisSubgroup F L : Set (Gal F))) := by
      rw [← Subgroup.mul_normal]
      exact (m₂ g gF₀).1 gF
    obtain ⟨p, hp, q, hq, e⟩ := Set.mem_mul.1 mm
    have e' : g = (p : G) * (q : G) := by
      have := congrArg (fun y : Gal F => (y : G)) e
      simpa using this.symm
    have hp' : (p : G) ∈ Gal F' := hp
    have hq' : (q : G) ∈ Gal L := hq
    by_cases pE : (p : G) ∈ Gal E
    · refine ⟨p, ?_, ?_⟩
      · rw [Gal_sup]; exact ⟨pE, hp'⟩
      · have : (p : G)⁻¹ * g = q := by rw [e']; group
        rw [this, Gal_sup]
        refine ⟨hq', ?_⟩
        rw [← this]
        exact (Gal E).mul_mem ((Gal E).inv_mem pE) gE
    · have n2 : τ⁻¹ ∉ Gal E := fun m => nτ (by simpa using inv_mem m)
      have pτ : (p : G) * τ ∈ Gal E := by
        have := quad C (a := (p : G)⁻¹) (b := τ) (fun m => pE (by simpa using inv_mem m)) nτ
        simpa using this
      refine ⟨(p : G) * τ, ?_, ?_⟩
      · rw [Gal_sup]; exact ⟨pτ, mul_mem hp' τF⟩
      · have : ((p : G) * τ)⁻¹ * g = τ⁻¹ * q := by rw [e']; group
        rw [Gal_sup]
        refine ⟨?_, (Gal E).mul_mem ((Gal E).inv_mem pτ) gE⟩
        rw [this]
        exact (Gal L).mul_mem ((Gal L).inv_mem τL) hq'
  have le₁ : E ⊔ F₂ ≤ K ⊔ E ⊔ F₂ := sup_le (le_sup_right.trans le_sup_left) le_sup_right
  have le₂ : K ⊔ E ⊔ F₂ ≤ L ⊔ E := sup_le (sup_le_sup_right c E) (b₂.trans le_sup_left)
  have le₃ : K ⊔ E ≤ K ⊔ E ⊔ F₂ := le_sup_left
  have le₄ : K ⊔ E ⊔ F₂ ≤ K ⊔ F' ⊔ E :=
    sup_le (sup_le_sup_right le_sup_left E) ((b₁.trans le_sup_right).trans le_sup_left)
  have eq : K ⊔ F' ⊔ E = K ⊔ E ⊔ F₂ ⊔ (E ⊔ F') := le_antisymm
    (sup_le (sup_le (le_sup_left.trans (le_sup_left.trans le_sup_left)) (le_sup_right.trans le_sup_right))
      (le_sup_right.trans (le_sup_left.trans le_sup_left)))
    (sup_le le₄ (sup_le le_sup_right (le_sup_right.trans le_sup_left)))
  obtain ⟨ai₀, bc₀⟩ := x (E ⊔ F₂) (E ⊔ F') c₂ c₃ (sup_le_sup_left b₁ E)
  obtain ⟨ai₂, bc₂⟩ := g (E ⊔ F₂) (E ⊔ F') (L ⊔ E) (K ⊔ E ⊔ F₂) (K ⊔ F' ⊔ E) t₂ t₃ (sup_le_sup_left b₁ E) S₂ dj le₁ le₂ eq ai₀ bc₀
  have aK : Adm (K ⊔ E) := adm_mid TF (((TF.2.2.2.2.2.1 (E ⊔ F)).1 (.inr c₄))) S₄
    (sup_le le_sup_right (a.trans le_sup_left)) (sup_le_sup_right c E)
  obtain ⟨ai₁, bc₁, -⟩ := eX (K ⊔ E) (K ⊔ E ⊔ F₂) aK ⟨le₃, L ⊔ E, le₂, S₅⟩
  exact ⟨exactInduction_trans hW hS le₃ le₄ ai₁ ai₂, exactBaseChange_trans hS le₃ le₄ bc₁ bc₂⟩
end SolubleTowers.QuadraticAdmissibleFields
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.QuadraticAdmissibleFields
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open SolubleTowers.N SolubleTowers.InductionMatching SolubleTowers.MixedArtinSystems
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le AllAutomorphicInduction AllUnitaryCuspFormsHaveBaseChange)

def CMCompositeInductionBaseChange (K K' M : Fld) [NumberField K] [NumberField K'] : Prop := ∀ (E : Fld) [NumberField E] [NumberField (K ⊔ E : Fld)]
  [NumberField (K' ⊔ E : Fld)] (s : G) (σ : E ≃+* E) (χ : Hecke Q0), CycExt Q0 E 2 s σ χ → IsCMField E → ¬ E ≤ M →
    AIx (K ⊔ E) (K' ⊔ E) ∧ BCx (K ⊔ E) (K' ⊔ E)
variable {M K K' : Fld} [NumberField M] [NumberField K] [NumberField K']
theorem dAI (I : In) (Z : SupercuspidalCorrespondenceExists) (hW : WsA) (hS : SyA) (wa : WXa) (Q : SplitImaginaryQuadraticExists₂) (Cm : Cmp) (TF : TwF) (AO : ComplexCyclicInductionAndBaseChange)
    (H : CMCompositeInductionBaseChange K K' M) (b : K ≤ K') (c : K' ≤ M) (aK : Adm K) (aK' : Adm K') : AIx K K' := by
  intro A uA
  have iB := (hW K' A A).1
  obtain ⟨t, hT⟩ := exists_hasSatakeClassesAE_ind I Z b A
  have iS := ((hS K K' b (rank A) 0 (wS A) 0).1 iB).1
  obtain ⟨U, uU, eU⟩ := desc I Z hW wa iS hT fun B => by
    obtain ⟨E, _, s, σ, χ, cmE, C, hR, hE⟩ := Q M (B.image (und (rationals_le K)))
    obtain ⟨nK, p, hp, hpu⟩ := hE K (b.trans c)
    have nK' := (hE K' c).1
    obtain ⟨_, -, -⟩ := TF.2.2.2.2.2.2 K E
    obtain ⟨_, -, -⟩ := TF.2.2.2.2.2.2 K' E
    obtain ⟨τ₀, τ, D, ai, bc, sp⟩ := exists_split_cyclic_ext_induction_baseChange Cm AO C cmE nK aK hR
    obtain ⟨τ₀', τ', D', -, bc', sp'⟩ := exists_split_cyclic_ext_induction_baseChange Cm AO C cmE nK' aK' hR
    obtain ⟨A₁, B₁, u₁, -, g₁⟩ := exists_baseChange_exact_at_good_primes I Z hW D' bc' sp' uA
    obtain ⟨aix, -⟩ := H E s σ χ C cmE (hE M le_rfl).1
    obtain ⟨Y, uY, eY⟩ := aix A₁ u₁
    refine ⟨K ⊔ E, inferInstance, τ₀, τ, _, D, _, Y, B₁, ai, bc, uY, trivialAt_heckeCharCompNorm hR,
      ⟨p, fun m => hp (Finset.mem_image_of_mem _ m), hpu⟩, sp, fun P hP m => rationalPlace_mem_image_under P hP m, fun P hP g => ?_⟩
    have n1 : τ₀' ∉ Gal (K ⊔ E) := fun m => by
      obtain ⟨ξ, hξ, e⟩ := D'.hom
      have m2 : τ₀' ∈ Gal (K' ⊔ E) := by
        rw [show Gal (K' ⊔ E) = Gal K' ⊓ Gal E from IntermediateField.fixingSubgroup_sup]
        exact ⟨D'.mem, Gal_anti le_sup_right m⟩
      have e1 := (hξ ⟨τ₀', D'.mem⟩).2 m2
      rw [e] at e1
      exact absurd e1 (by decide)
    have sur : ∀ g ∈ Gal K, ∃ a ∈ Gal K', a⁻¹ * g ∈ Gal (K ⊔ E) := fun g hg => by
      by_cases m : g ∈ Gal (K ⊔ E)
      · exact ⟨1, one_mem _, by simpa using m⟩
      · obtain ⟨ξ, hξ, -⟩ := D.hom
        have a1 : τ₀' ∈ Gal K := Gal_anti b D'.mem
        have x1 : ξ ⟨τ₀', a1⟩ ≠ 1 := fun e => n1 ((hξ _).1 e)
        have x2 : ξ ⟨g, hg⟩ ≠ 1 := fun e => m ((hξ _).1 e)
        have x3 : ξ ((⟨τ₀', a1⟩ : Gal K)⁻¹ * ⟨g, hg⟩) = 1 := by
          rw [map_mul, map_inv]
          exact z2 _ _ x1 x2
        exact ⟨τ₀', D'.mem, (hξ _).1 x3⟩
    have m := ((hS K K' b (rank A) 0 (wS A) 0).1 iB).2.2.2.2 (K ⊔ E) (Tc.gal_of D) sur
    have eK : K' ⊔ (K ⊔ E) = K' ⊔ E := by rw [← sup_assoc, sup_eq_left.2 b]
    rw [eK] at m
    rw [eY, m]
    exact ind_congr _ _ _ _ fun s hs => g₁ _ (WeilDeligneTheory.max_smul s hP) (goodPrime_smul hP hs _ g)
  exact ⟨U, uU, eU⟩
theorem dBC (I : In) (Z : SupercuspidalCorrespondenceExists) (hW : WsA) (hS : SyA) (wa : WXa) (Q : SplitImaginaryQuadraticExists₂) (Cm : Cmp) (TF : TwF) (AO : ComplexCyclicInductionAndBaseChange)
    (H : CMCompositeInductionBaseChange K K' M) (b : K ≤ K') (c : K' ≤ M) (aK : Adm K) (aK' : Adm K') : BCx K K' := by
  intro A uA
  have iS := (hS K K' b (rank A) 0 (wS A) 0).2.1 (hW K A A).1
  obtain ⟨U, uU, eU⟩ := desc I Z hW wa iS (hasSatakeClassesAE_res_weilSystem I Z b A) fun B => by
    obtain ⟨E, _, s, σ, χ, cmE, C, hR, hE⟩ := Q M (B.image (und (rationals_le K')))
    have nK := (hE K (b.trans c)).1
    obtain ⟨nK', p, hp, hpu⟩ := hE K' c
    obtain ⟨_, -, -⟩ := TF.2.2.2.2.2.2 K E
    obtain ⟨_, -, -⟩ := TF.2.2.2.2.2.2 K' E
    obtain ⟨τ₀, τ, D, -, bc, sp⟩ := exists_split_cyclic_ext_induction_baseChange Cm AO C cmE nK aK hR
    obtain ⟨τ₀', τ', D', ai', bc', sp'⟩ := exists_split_cyclic_ext_induction_baseChange Cm AO C cmE nK' aK' hR
    obtain ⟨A₁, B₁, u₁, -, g₁⟩ := exists_baseChange_exact_at_good_primes I Z hW D bc sp uA
    obtain ⟨-, bcx⟩ := H E s σ χ C cmE (hE M le_rfl).1
    obtain ⟨Y, uY, eY⟩ := bcx A₁ u₁
    refine ⟨K' ⊔ E, inferInstance, τ₀', τ', _, D', _, Y, B₁, ai', bc', uY, trivialAt_heckeCharCompNorm hR,
      ⟨p, fun m => hp (Finset.mem_image_of_mem _ m), hpu⟩, sp', fun P hP m => rationalPlace_mem_image_under P hP m, fun P hP g => ?_⟩
    have e1 : CharacterSystemRestriction (K' ⊔ E) (CharacterSystemRestriction (K ⊔ E) (wS A)) = CharacterSystemRestriction (K' ⊔ E) (wS A) :=
      ((hS K (K ⊔ E) le_sup_left 0 0 (wS A) 0).2.2.2 (K' ⊔ E) (sup_le_sup_right b E)).2
    have e2 : CharacterSystemRestriction (K' ⊔ E) (CharacterSystemRestriction K' (wS A)) = CharacterSystemRestriction (K' ⊔ E) (wS A) :=
      ((hS K K' b 0 0 (wS A) 0).2.2.2 (K' ⊔ E) le_sup_left).2
    rw [eY, e2, ← e1]
    show restrictConjCharacter _ 1 (wS A₁ P) = restrictConjCharacter _ 1 (CharacterSystemRestriction (K ⊔ E) (wS A) P)
    rw [g₁ P hP g]
  exact ⟨U, uU, eU⟩
theorem mixX (I : In) (Z : SupercuspidalCorrespondenceExists) (hW : WsA) (hS : SyA) (wa : WXa) (Q : SplitImaginaryQuadraticExists₂) (Cm : Cmp) (TF : TwF) (AO : ComplexCyclicInductionAndBaseChange)
    (g : TotallyRealExtensionOverTowers) (x : CMExtensionExactTransfers) (eX : ExactTransferSolubleClosure) : ExactTransferTotallyRealCompositum := by
  intro K K' _ _ ⟨F, F', nF, nF', tr, tr', fF, ⟨a, L, c, SL⟩, sc⟩
  have nL : NumberField L := { to_finiteDimensional := SL.2.1 }
  obtain ⟨_, -, -⟩ := TF.2.2.2.2.2.2 K F'
  obtain ⟨_, -, -⟩ := TF.2.2.2.2.2.2 L F'
  have SL' : SolStep F' (L ⊔ F') := (TF.2.2.2.1 F L F' (Tc.fdQ _) fF SL).1
  have aK₁ : Adm (K ⊔ F') := ⟨F', L ⊔ F', nF', tr', le_sup_right, sup_le_sup_right c _, SL'⟩
  have aK : Adm K := ⟨F, L, nF, tr, a, c, SL⟩
  have H : CMCompositeInductionBaseChange K (K ⊔ F') (L ⊔ F') := fun E _ _ _ s σ χ C cm nE => core TF g x eX hW hS tr tr' fF SL a c cm C nE
  have b : K ≤ K ⊔ F' := le_sup_left
  have c₁ : K ⊔ F' ≤ L ⊔ F' := sup_le_sup_right c _
  obtain ⟨ai₂, bc₂, -⟩ := eX (K ⊔ F') K' aK₁ sc
  exact ⟨exactInduction_trans hW hS b sc.1 (dAI I Z hW hS wa Q Cm TF AO H b c₁ aK aK₁) ai₂,
    exactBaseChange_trans hS b sc.1 (dBC I Z hW hS wa Q Cm TF AO H b c₁ aK aK₁) bc₂⟩
end SolubleTowers.QuadraticAdmissibleFields
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.QuadraticAdmissibleFields
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open SolubleTowers.N SolubleTowers.InductionMatching SolubleTowers.MixedArtinSystems
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le AllAutomorphicInduction AllUnitaryCuspFormsHaveBaseChange)

open UnitaryConverseTheorem.SolubleBaseChangeInduction.CyclicInfinitesimalCharacter (exists_unitary_heckeCharacter_even_weight complexParameter_heckeCharCompNorm_refl infinitesimalCharacter_eq_sum_of_isWeakInduction)
theorem sum_flt {ι α : Type} (T : Finset ι) (g : ι → Multiset α) (p : α → Prop) [DecidablePred p] :
    (∑ i ∈ T, g i).filter p = ∑ i ∈ T, (g i).filter p := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.filter_add, ih]
theorem multiset_eq_of_sum_map_shift_eq {ι : Type} (T : Finset ι) {i₀ : ι} (m : i₀ ∈ T) (X : ι → Multiset ℂ) (Y : Multiset ℂ) (s : ι → ℂ) (R : ℝ) (hR : 0 < R)
    (h₀ : 4 * R = |(s i₀).re|) (h₁ : ∀ i ∈ T, i ≠ i₀ → (s i).re = 0) (bX : ∀ i ∈ T, ∀ z ∈ X i, |z.re| < R) (bY : ∀ z ∈ Y, |z.re| < R)
    (e : ∑ i ∈ T, (X i).map (s i + ·) = ∑ i ∈ T, Y.map (s i + ·)) : X i₀ = Y := by
  let p : ℂ → Prop := fun z => 2 * R < |z.re|
  have big : ∀ z, |z.re| < R → p (s i₀ + z) := fun z hz => by
    have := abs_sub_abs_le_abs_sub (s i₀).re (-z.re)
    simp only [abs_neg, sub_neg_eq_add] at this
    show 2 * R < |(s i₀ + z).re|
    rw [Complex.add_re]
    linarith
  have small : ∀ i, i ∈ T → i ≠ i₀ → ∀ z, |z.re| < R → ¬ p (s i + z) := fun i hi ne z hz => by
    show ¬ 2 * R < |(s i + z).re|
    rw [Complex.add_re, h₁ i hi ne, zero_add]
    linarith
  have F : ∀ W : ι → Multiset ℂ, (∀ i ∈ T, ∀ z ∈ W i, |z.re| < R) →
      (∑ i ∈ T, (W i).map (s i + ·)).filter p = (W i₀).map (s i₀ + ·) := fun W hW => by
    have E1 : (∑ i ∈ T, (W i).map (s i + ·)).filter p = ∑ i ∈ T, ((W i).map (s i + ·)).filter p :=
      sum_flt T _ p
    rw [E1, Finset.sum_eq_single_of_mem i₀ m]
    · refine Multiset.filter_eq_self.2 fun z hz => ?_
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
      exact big y (hW _ m y hy)
    · intro i hi ne
      refine Multiset.filter_eq_nil.2 fun z hz => ?_
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
      exact small i hi ne y (hW _ hi y hy)
  have e2 := F X bX
  rw [e, F (fun _ => Y) (fun _ _ => bY)] at e2
  exact (Multiset.map_injective (add_right_injective (s i₀)) e2).symm
theorem sum_bd {ι α β : Type} (T : Finset ι) (g : ι → Multiset α) (f : α → Multiset β) :
    (∑ i ∈ T, g i).bind f = ∑ i ∈ T, (g i).bind f := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.add_bind, ih]
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem bd_ex (A : Isob k) (A' : Isob k') (φ : k →+* ℂ) : ∃ R : ℕ, 0 < R ∧ (∀ ψ : k' →+* ℂ, ∀ z ∈ isobaricInfinitesimalCharacter A' ψ, |z.re| < R) ∧
    ∀ z ∈ isobaricInfinitesimalCharacter A φ, |z.re| < R := by
  let T₀ : Finset ℂ := (Finset.univ.biUnion fun ψ : k' →+* ℂ => (isobaricInfinitesimalCharacter A' ψ).toFinset) ∪ (isobaricInfinitesimalCharacter A φ).toFinset
  obtain ⟨c, hc⟩ := (T₀.image fun z => |z.re|).bddAbove
  obtain ⟨R, hR⟩ := exists_nat_gt (max c 0)
  have h1 : c < R := (le_max_left _ _).trans_lt hR
  have h2 : (0 : ℝ) < R := (le_max_right _ _).trans_lt hR
  have B : ∀ z ∈ T₀, |z.re| < R := fun z hz => (hc (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hz))).trans_lt h1
  refine ⟨R, by exact_mod_cast h2, fun ψ z hz => B z ?_, fun z hz => B z ?_⟩
  · exact Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨ψ, Finset.mem_univ _, Multiset.mem_toFinset.2 hz⟩)
  · exact Finset.mem_union_right _ (Multiset.mem_toFinset.2 hz)
theorem one_inf [IsTotallyComplex k] (μ : Hecke k) (a : CP k → ℤ) (t : CP k → ℝ)
    (hμ : ∀ w (y : ℂˣ), (μ.co w y : ℂ) = chC (2 * a w) (t w * Complex.I) y) (ψ : k →+* ℂ) :
    ∃ z : ℂ, isobaricInfinitesimalCharacter (CMBaseChange.heckeCharIsobaric (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (le_refl k) μ)) ψ = {z} ∧ |z.re| = |(a (BaseChangeAndInduction.Ar.wOf ψ) : ℝ)| := by
  have e : BaseChangeAndInduction.Ar.complexPlaceParameters (CMBaseChange.heckeCharIsobaric (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (le_refl k) μ)) (BaseChangeAndInduction.Ar.wOf ψ) = {(2 * a (BaseChangeAndInduction.Ar.wOf ψ), t (BaseChangeAndInduction.Ar.wOf ψ) * Complex.I)} := by
    rw [← complexParameter_heckeCharCompNorm_refl LocalHarmonicAnalysis.locAll.2.1 μ a t hμ]
    simp [BaseChangeAndInduction.Ar.complexPlaceParameters, CMBaseChange.heckeCharIsobaric]
  rw [BaseChangeAndInduction.Ar.isobaricInfChar_eq_ite]
  split_ifs with c
  · refine ⟨t (BaseChangeAndInduction.Ar.wOf ψ) * Complex.I + ((2 * a (BaseChangeAndInduction.Ar.wOf ψ) : ℤ) : ℂ) / 2, ?_, ?_⟩
    · show AutomorphicRepresentationsGL.pz (BaseChangeAndInduction.Ar.complexPlaceParameters _ (BaseChangeAndInduction.Ar.wOf ψ)) = _
      rw [e]; simp [AutomorphicRepresentationsGL.pz]
    · simp
  · refine ⟨t (BaseChangeAndInduction.Ar.wOf ψ) * Complex.I - ((2 * a (BaseChangeAndInduction.Ar.wOf ψ) : ℤ) : ℂ) / 2, ?_, ?_⟩
    · show AutomorphicRepresentationsGL.antiholomorphicExponents (BaseChangeAndInduction.Ar.complexPlaceParameters _ (BaseChangeAndInduction.Ar.wOf ψ)) = _
      rw [e]; simp [AutomorphicRepresentationsGL.antiholomorphicExponents]
    · simp
theorem infTw [IsTotallyComplex k] (I : In) (Z : SupercuspidalCorrespondenceExists) (hW : WsA) (hS : SyA) (tc : InfCharTensorTotallyComplex) (hd : ArchimedeanWhittakerTheory.HeckeInfinityTypesDense) (h : k ≤ k') (aix : AIx k k')
    {A : Isob k} {A' : Isob k'} (uA : AutomorphicTensorProduct.Unit A) (uA' : AutomorphicTensorProduct.Unit A') (eA : wS A' = CharacterSystemRestriction k' (wS A)) (φ' : k' →+* ℂ) :
    isobaricInfinitesimalCharacter A' φ' = isobaricInfinitesimalCharacter A (φ'.comp (incl h)) := by
  let _ := (incl h).toAlgebra
  have tk' : IsTotallyComplex k' := isTotallyComplex_of_algebra k k'
  obtain ⟨R, hR0, bX, bY⟩ := bd_ex A A' (φ'.comp (incl h))
  let a : CP k' → ℤ := fun w => if w = BaseChangeAndInduction.Ar.wOf φ' then 4 * (R : ℤ) else 0
  obtain ⟨μ, t, uμ, hμ⟩ := exists_unitary_heckeCharacter_even_weight hd a
  have uη : UH (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (le_refl k') μ) := BaseChangeAndInduction.SupportCharacterSeparation.isUnitaryHeckeCharacter_heckeCharCompNorm _ uμ
  generalize hη : LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (le_refl k') μ = η at uη
  choose s hs1 hs2 using fun ψ => hη ▸ one_inf μ a t hμ ψ
  have uC : AutomorphicTensorProduct.Unit (CMBaseChange.heckeCharIsobaric η) := fun π hπ => by
    rw [CMBaseChange.heckeCharIsobaric, Multiset.mem_singleton] at hπ
    subst hπ
    exact BaseChangeAndInduction.QuadraticBaseChangeDatum.hecke_unit uη
  have ut : AutomorphicTensorProduct.Unit (twI η A') := AutomorphicTensorProduct.Ar.unit_tw uη uA'
  obtain ⟨Cc, uCc, eC⟩ := aix (CMBaseChange.heckeCharIsobaric η) uC
  obtain ⟨Bb, uB, eB⟩ := aix (twI η A') ut
  have wT : wS (twI η A') = wS (CMBaseChange.heckeCharIsobaric η) * wS A' := by
    rw [((hW k' A' A').2.2.2.2.1 η).1, ((hW k' A' A').2.2.2.2.1 η).2, mul_comm]
  have wB : wS Bb = wS Cc * wS A := by
    rw [eB, eC, wT, eA]
    exact ((hS k k' h (rank (CMBaseChange.heckeCharIsobaric η)) (rank A) (wS (CMBaseChange.heckeCharIsobaric η)) (wS A)).1 (hW k' (CMBaseChange.heckeCharIsobaric η) (CMBaseChange.heckeCharIsobaric η)).1).2.1 (hW k A A).1
  have i₁ := tc k Cc A Bb uCc uA uB (xt I Z _ _ _ wB) (φ'.comp (incl h))
  have i₂ := UnitaryConverseTheorem.SolubleBaseChangeInduction.CyclicInfinitesimalCharacter.infinitesimalCharacter_eq_sum_of_isWeakInduction h hd BaseChangeAndInduction.Main.gammaComparisonOverExtensions_holds BaseChangeAndInduction.Main.glob RankinSelbergTheory.Main.fe RankinSelbergTheory.Main.gj0 RankinSelbergTheory.Main.ms ut uB (xa I Z h Bb _ eB) (φ'.comp (incl h))
  have i₃ := UnitaryConverseTheorem.SolubleBaseChangeInduction.CyclicInfinitesimalCharacter.infinitesimalCharacter_eq_sum_of_isWeakInduction h hd BaseChangeAndInduction.Main.gammaComparisonOverExtensions_holds BaseChangeAndInduction.Main.glob RankinSelbergTheory.Main.fe RankinSelbergTheory.Main.gj0 RankinSelbergTheory.Main.ms uC uCc (xa I Z h Cc _ eC) (φ'.comp (incl h))
  have i₄ : ∀ ψ, isobaricInfinitesimalCharacter (twI η A') ψ = (isobaricInfinitesimalCharacter A' ψ).map (s ψ + ·) := fun ψ => by
    rw [tc k' _ _ _ uC uA' ut (xt I Z _ _ _ wT) ψ, hs1 ψ, Multiset.singleton_bind]
  refine multiset_eq_of_sum_map_shift_eq (Finset.univ.filter (fun ψ : k' →+* ℂ => ψ.comp (incl h) = φ'.comp (incl h))) (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
    (fun ψ => isobaricInfinitesimalCharacter A' ψ) (isobaricInfinitesimalCharacter A (φ'.comp (incl h))) s (R : ℝ) (by exact_mod_cast hR0) ?_ ?_ (fun ψ _ => bX ψ) bY ?_
  · rw [hs2 φ']
    simp [a, abs_of_nonneg]
  · intro ψ hψ ne
    have nw : BaseChangeAndInduction.Ar.wOf ψ ≠ BaseChangeAndInduction.Ar.wOf φ' := fun e => by
      have e1 : InfinitePlace.mk ψ = InfinitePlace.mk φ' := congrArg Subtype.val e
      rcases InfinitePlace.mk_eq_iff.1 e1 with c | c
      · exact ne c
      · have r := (Finset.mem_filter.1 hψ).2
        refine BaseChangeAndInduction.Ar.conj_ne (φ'.comp (incl h)) ?_
        rw [← r]
        ext x
        have c1 : (starRingEnd ℂ) (ψ (incl h x)) = φ' (incl h x) := by
          rw [← c]; simp [ComplexEmbedding.conjugate_coe_eq]
        have r1 : ψ (incl h x) = φ' (incl h x) := congrArg (fun f : k →+* ℂ => f x) r
        simpa [ComplexEmbedding.conjugate_coe_eq, r1] using c1.trans r1.symm
    have := hs2 ψ
    simp only [a, if_neg nw, Int.cast_zero, abs_zero] at this
    exact abs_eq_zero.1 this
  · have r : ∑ ψ ∈ Finset.univ.filter (fun ψ : k' →+* ℂ => ψ.comp (incl h) = φ'.comp (incl h)), (isobaricInfinitesimalCharacter A' ψ).map (s ψ + ·) = isobaricInfinitesimalCharacter Bb (φ'.comp (incl h)) := by
      rw [i₂]
      exact Finset.sum_congr rfl fun ψ _ => (i₄ ψ).symm
    rw [r, i₁, i₃, sum_bd]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    rw [hs1 ψ, Multiset.singleton_bind]
end SolubleTowers.QuadraticAdmissibleFields
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.QuadraticAdmissibleFields
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open SolubleTowers.N SolubleTowers.InductionMatching SolubleTowers.MixedArtinSystems
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le AllAutomorphicInduction AllUnitaryCuspFormsHaveBaseChange)

variable {K K' : Fld} [NumberField K] [NumberField K']
theorem mix_up (Cm : Cmp) (TF : TwF) {E : Fld} [NumberField E] [NumberField (K ⊔ E : Fld)] [NumberField (K' ⊔ E : Fld)] {s σ} {χ : Hecke Q0}
    (C : CycExt Q0 E 2 s σ χ) (d : IsSolubleTotallyRealCompositumPair K K') : IsSolubleTotallyRealCompositumPair (K ⊔ E) (K' ⊔ E) := by
  obtain ⟨F, F', nF, nF', tr, tr', fF, ⟨a, L, c, SL⟩, ⟨b, L₂, c₂, S₂⟩⟩ := d
  have nL : NumberField L := { to_finiteDimensional := SL.2.1 }
  obtain ⟨_, -, -⟩ := TF.2.2.2.2.2.2 L E
  obtain ⟨_, -, -⟩ := TF.2.2.2.2.2.2 (K ⊔ E) F'
  have af : MixedArtinSystems.LiesInSolubleExtension F (L ⊔ E) := by
    by_cases hE : E ≤ L
    · rw [sup_eq_left.2 hE]
      exact ⟨L, le_rfl, SL⟩
    · rcases Cm Q0 E 2 _ _ _ C Nat.prime_two L (L ⊔ E) (rationals_le L) rfl with h | ⟨t, τ, -, D⟩
      · exact absurd h hE
      · exact liesInSolubleExtension_cyclic D ⟨L, le_rfl, SL⟩
  obtain ⟨L', l', S'⟩ := af
  have hX : K ⊔ F' ≤ K ⊔ E ⊔ F' := sup_le_sup_right le_sup_left F'
  have S := (TF.2.2.2.1 (K ⊔ F') L₂ (K ⊔ E ⊔ F') (Tc.fdQ _) hX S₂).1
  exact ⟨F, F', nF, nF', tr, tr', fF, ⟨a.trans le_sup_left, L', (sup_le_sup_right c E).trans l', S'⟩,
    ⟨sup_le (sup_le_sup_right (le_sup_left.trans b) E) ((le_sup_right.trans b).trans le_sup_left), _,
      sup_le (c₂.trans le_sup_left) ((le_sup_right.trans le_sup_left).trans le_sup_right), S⟩⟩
theorem infinityType_exactInduction_eq_sum (I : In) (Z : SupercuspidalCorrespondenceExists) (hW : WsA) (hS : SyA) (Q : SplitImaginaryQuadraticExists₂) (Cm : Cmp) (TF : TwF) (AO : ComplexCyclicInductionAndBaseChange) (IA : CyclicTransferInfinitesimalCharacters) (hd : ArchimedeanWhittakerTheory.HeckeInfinityTypesDense)
    (X : ExactTransferTotallyRealCompositum) (d : IsSolubleTotallyRealCompositumPair K K') (b : K ≤ K') (aK : Adm K) (aK' : Adm K')
    {B : Isob K'} {A : Isob K} (uB : AutomorphicTensorProduct.Unit B) (x : IsExactInduction K B A) (φ : K →+* ℂ) :
    isobaricInfinitesimalCharacter A φ = ∑ φ' ∈ Finset.univ.filter (fun φ' : K' →+* ℂ => φ'.comp (incl b) = φ), isobaricInfinitesimalCharacter B φ' := by
  obtain ⟨E, _, s, σ, χ, cmE, C, hR, hE⟩ := Q K' ∅
  have nK := (hE K b).1
  have nK' := (hE K' le_rfl).1
  obtain ⟨_, -, -⟩ := TF.2.2.2.2.2.2 K E
  obtain ⟨_, -, -⟩ := TF.2.2.2.2.2.2 K' E
  obtain ⟨τ₀, τ, D, -, bc, sp⟩ := exists_split_cyclic_ext_induction_baseChange Cm AO C cmE nK aK hR
  obtain ⟨τ₀', τ', D', -, bc', sp'⟩ := exists_split_cyclic_ext_induction_baseChange Cm AO C cmE nK' aK' hR
  obtain ⟨A₁, B₁, u₁, w₁, g₁⟩ := exists_baseChange_exact_at_good_primes I Z hW D bc sp x.1
  obtain ⟨Bb, B₂, ub, wb, g₂⟩ := exists_baseChange_exact_at_good_primes I Z hW D' bc' sp' uB
  obtain ⟨aix, -⟩ := X (K ⊔ E) (K' ⊔ E) (mix_up Cm TF C d)
  obtain ⟨Y, uY, eY⟩ := aix Bb ub
  have h₁ : K ⊔ E ≤ K' ⊔ E := sup_le_sup_right b E
  obtain ⟨Bs, hs⟩ := off_sph I A₁
  obtain ⟨Bt, ht⟩ := off_sph I Y
  have eq : A₁ = Y := AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds I _ A₁ Y (LocalLanglandsCorrespondence.pg.ev_of_off (B := B₁ ∪ B₂ ∪ Bs ∪ Bt) fun P hP o =>
    sat_eq (k := K ⊔ E) P hP fun g hg => by
      have o1 : Off B₁ P := fun p m => o p (by simp [m])
      have o2 : Off B₂ P := fun p m => o p (by simp [m])
      have o3 : Off Bs P := fun p m => o p (by simp [m])
      have o4 : Off Bt P := fun p m => o p (by simp [m])
      rw [← weilSystem_spherical_eq_sum_zpow I Z A₁ P hP (hs P hP o3) hg, ← weilSystem_spherical_eq_sum_zpow I Z Y P hP (ht P hP o4) hg, g₁ P hP (.inl o1),
        weilSystem_eq_res_ind_at_good_prime hW hS D D' b eY g₂ hP (.inl o2), x.2])
  have tc : IsTotallyComplex (K ⊔ E : Fld) := CyclicPatching.isTotallyComplex_of_le₃ le_sup_right (inferInstance : IsTotallyComplex E)
  have wai : IsWeakAutomorphicInduction h₁ Bb Y := xa I Z h₁ Y Bb eY
  have ind : ∀ ψ, isobaricInfinitesimalCharacter A₁ ψ = ∑ χ' ∈ Finset.univ.filter (fun χ' : (K' ⊔ E : Fld) →+* ℂ => χ'.comp (incl h₁) = ψ), isobaricInfinitesimalCharacter Bb χ' := fun ψ => by
    rw [eq]
    exact UnitaryConverseTheorem.SolubleBaseChangeInduction.CyclicInfinitesimalCharacter.infinitesimalCharacter_eq_sum_of_isWeakInduction h₁ hd BaseChangeAndInduction.Main.gammaComparisonOverExtensions_holds BaseChangeAndInduction.Main.glob RankinSelbergTheory.Main.fe RankinSelbergTheory.Main.gj0 RankinSelbergTheory.Main.ms ub uY wai ψ
  have iA : ∀ ψ, isobaricInfinitesimalCharacter A₁ ψ = isobaricInfinitesimalCharacter A (ψ.comp (incl D.le)) := (IA K (K ⊔ E) 2 _ _ _ D Nat.prime_two aK A A₁ x.1 u₁).1 w₁
  have iB : ∀ χ', isobaricInfinitesimalCharacter Bb χ' = isobaricInfinitesimalCharacter B (χ'.comp (incl D'.le)) := (IA K' (K' ⊔ E) 2 _ _ _ D' Nat.prime_two aK' B Bb uB ub).1 wb
  have h₃ : K ≤ K' ⊔ E := b.trans le_sup_left
  have L1 := sum_embeddings_fiber_tower D.le h₁ h₃ φ (fun χ' => isobaricInfinitesimalCharacter Bb χ')
  have L2 := sum_embeddings_fiber_tower b D'.le h₃ φ (fun χ' => isobaricInfinitesimalCharacter Bb χ')
  have c1 : ∑ ψ ∈ Finset.univ.filter (fun ψ : (K ⊔ E : Fld) →+* ℂ => ψ.comp (incl D.le) = φ),
      ∑ χ' ∈ Finset.univ.filter (fun χ' : (K' ⊔ E : Fld) →+* ℂ => χ'.comp (incl h₁) = ψ), isobaricInfinitesimalCharacter Bb χ' = 2 • isobaricInfinitesimalCharacter A φ := by
    have : ∀ ψ ∈ Finset.univ.filter (fun ψ : (K ⊔ E : Fld) →+* ℂ => ψ.comp (incl D.le) = φ),
        ∑ χ' ∈ Finset.univ.filter (fun χ' : (K' ⊔ E : Fld) →+* ℂ => χ'.comp (incl h₁) = ψ), isobaricInfinitesimalCharacter Bb χ' = isobaricInfinitesimalCharacter A φ := fun ψ m => by
      rw [← ind, iA, (Finset.mem_filter.1 m).2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, In.card_fib D Nat.prime_two φ]
  have c2 : ∑ φ' ∈ Finset.univ.filter (fun φ' : K' →+* ℂ => φ'.comp (incl b) = φ),
      ∑ χ' ∈ Finset.univ.filter (fun χ' : (K' ⊔ E : Fld) →+* ℂ => χ'.comp (incl D'.le) = φ'), isobaricInfinitesimalCharacter Bb χ' =
      2 • ∑ φ' ∈ Finset.univ.filter (fun φ' : K' →+* ℂ => φ'.comp (incl b) = φ), isobaricInfinitesimalCharacter B φ' := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun φ' _ => ?_
    have : ∀ χ' ∈ Finset.univ.filter (fun χ' : (K' ⊔ E : Fld) →+* ℂ => χ'.comp (incl D'.le) = φ'), isobaricInfinitesimalCharacter Bb χ' = isobaricInfinitesimalCharacter B φ' := fun χ' m => by
      rw [iB, (Finset.mem_filter.1 m).2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, In.card_fib D' Nat.prime_two φ']
  refine Tc.half_cancel ?_
  rw [← two_nsmul, ← two_nsmul, ← c1, ← c2, ← L1, ← L2]
theorem infinityType_weakBaseChange_eq_comp (I : In) (Z : SupercuspidalCorrespondenceExists) (hW : WsA) (hS : SyA) (Q : SplitImaginaryQuadraticExists₂) (Cm : Cmp) (TF : TwF) (AO : ComplexCyclicInductionAndBaseChange) (IA : CyclicTransferInfinitesimalCharacters) (tc : InfCharTensorTotallyComplex) (hd : ArchimedeanWhittakerTheory.HeckeInfinityTypesDense)
    (X : ExactTransferTotallyRealCompositum) (d : IsSolubleTotallyRealCompositumPair K K') (b : K ≤ K') (aK : Adm K) (aK' : Adm K')
    {A : Isob K} {A' : Isob K'} (uA : AutomorphicTensorProduct.Unit A) (uA' : AutomorphicTensorProduct.Unit A') (w : WBC b A A') (φ' : K' →+* ℂ) :
    isobaricInfinitesimalCharacter A' φ' = isobaricInfinitesimalCharacter A (φ'.comp (incl b)) := by
  obtain ⟨E, _, s, σ, χ, cmE, C, hR, hE⟩ := Q K' ∅
  have nK := (hE K b).1
  have nK' := (hE K' le_rfl).1
  obtain ⟨_, -, -⟩ := TF.2.2.2.2.2.2 K E
  obtain ⟨_, -, -⟩ := TF.2.2.2.2.2.2 K' E
  obtain ⟨τ₀, τ, D, -, bc, sp⟩ := exists_split_cyclic_ext_induction_baseChange Cm AO C cmE nK aK hR
  obtain ⟨τ₀', τ', D', -, bc', sp'⟩ := exists_split_cyclic_ext_induction_baseChange Cm AO C cmE nK' aK' hR
  obtain ⟨A₁, B₁, u₁, w₁, -⟩ := exists_baseChange_exact_at_good_primes I Z hW D bc sp uA
  obtain ⟨Bb, B₂, ub, wb, -⟩ := exists_baseChange_exact_at_good_primes I Z hW D' bc' sp' uA'
  obtain ⟨aix, bcx⟩ := X (K ⊔ E) (K' ⊔ E) (mix_up Cm TF C d)
  obtain ⟨A₂, u₂, e₂⟩ := bcx A₁ u₁
  have h₁ : K ⊔ E ≤ K' ⊔ E := sup_le_sup_right b E
  have tK : IsTotallyComplex (K ⊔ E : Fld) := CyclicPatching.isTotallyComplex_of_le₃ le_sup_right (inferInstance : IsTotallyComplex E)
  have key := infTw I Z hW hS tc hd h₁ aix u₁ u₂ e₂
  have wA : WBC h₁ A₁ A₂ := xb I Z h₁ A₁ A₂ e₂
  have t1 : WBC (D.le.trans h₁) A A₂ := ((BaseChangeAndInduction.Main.wOps K (K ⊔ E) D.le A A A₁ A₁).2 w₁).2.2.2.2.2 (K' ⊔ E) h₁ A₂ wA
  have t2 : WBC (b.trans D'.le) A Bb := ((BaseChangeAndInduction.Main.wOps K K' b A A A' A').2 w).2.2.2.2.2 (K' ⊔ E) D'.le Bb wb
  have e : A₂ = Bb := AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds I _ _ _ (by
    filter_upwards [t1, t2] with x p q
    rw [p, q])
  obtain ⟨ψ, hψ⟩ := ext_emb D'.le φ'
  have iA := (IA K (K ⊔ E) 2 _ _ _ D Nat.prime_two aK A A₁ uA u₁).1 w₁
  have iB := (IA K' (K' ⊔ E) 2 _ _ _ D' Nat.prime_two aK' A' Bb uA' ub).1 wb
  rw [← hψ, ← iB ψ, ← e, key ψ, iA]
  rfl
theorem mixW (I : In) (Z : SupercuspidalCorrespondenceExists) (hW : WsA) (hS : SyA) (Q : SplitImaginaryQuadraticExists₂) (Cm : Cmp) (TF : TwF) (AO : ComplexCyclicInductionAndBaseChange) (IA : CyclicTransferInfinitesimalCharacters) (tc : InfCharTensorTotallyComplex) (hd : ArchimedeanWhittakerTheory.HeckeInfinityTypesDense)
    (X : ExactTransferTotallyRealCompositum) : WeakTransferTotallyRealCompositum := by
  intro K K' _ _ h d
  have ex := X K K' d
  obtain ⟨aK, aK'⟩ : Adm K ∧ Adm K' := by
    obtain ⟨F, F', nF, nF', tr, tr', fF, ⟨a, L, c, SL⟩, ⟨b, L₂, c₂, S₂⟩⟩ := id d
    have nL : NumberField L := { to_finiteDimensional := SL.2.1 }
    obtain ⟨_, -, -⟩ := TF.2.2.2.2.2.2 K F'
    obtain ⟨_, -, -⟩ := TF.2.2.2.2.2.2 L F'
    have SL' : SolStep F' (L ⊔ F') := (TF.2.2.2.1 F L F' (Tc.fdQ _) fF SL).1
    exact ⟨⟨F, L, nF, tr, a, c, SL⟩, adm_mid TF ⟨F', L ⊔ F', nF', tr', le_sup_right, sup_le_sup_right c _, SL'⟩ S₂ b c₂⟩
  refine ⟨fun B uB => ?_, fun A uA => ?_⟩
  · obtain ⟨A, x⟩ := ex.1 B uB
    exact ⟨A, x.1, xa I Z h A B x.2, infinityType_exactInduction_eq_sum I Z hW hS Q Cm TF AO IA hd X d h aK aK' uB x⟩
  · obtain ⟨A', x⟩ := ex.2 A uA
    have w := xb I Z h A A' x.2
    exact ⟨A', x.1, ((BaseChangeAndInduction.Main.wOps K K' h A A A' A').2 w).2.1, infinityType_weakBaseChange_eq_comp I Z hW hS Q Cm TF AO IA tc hd X d h aK aK' uA x.1 w,
      fun v s => spherical_and_satake_baseChange I Z h uA x.1 x.2 v s⟩
end SolubleTowers.QuadraticAdmissibleFields
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.MixedArtinSystems
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open SolubleTowers.N SolubleTowers.InductionMatching
theorem charFn_one (k : Fld) : Chf k (1 : G → ℂ) :=
  ⟨1, 1, ⟨⊥, inferInstance, fun _ _ => rfl⟩, fun g => by simp⟩
theorem ind_res_eq_indChar {F K : Fld} (χ : Gal K →* ℂˣ) (ψ : RelativeGaloisSubgroup F K →* ℂˣ) (hψ : ∀ (g : Gal F) (h : (g : G) ∈ Gal K), ψ ⟨g, h⟩ = χ ⟨g, h⟩)
    [Finite (Gal F ⧸ RelativeGaloisSubgroup F K)] (g : Gal F) :
    induceCharacter (Gal F) (Gal K) (restrictConjCharacter (Gal K) 1 (subgroupExtendByZero₃ fun g => (χ g : ℂ))) g = SymmetricPowerDeduction.indChar (RelativeGaloisSubgroup F K) ψ g := by
  have := BrauerQuotientLemmas.proj 1 (charFn_one F) χ ψ hψ g
  simpa only [one_mul, Pi.one_apply] using this
theorem mt0 (k : Fld) [NumberField k] : MatchesAlmostEverywhere₂ (0 : Isob k) 0 :=
  ⟨fun π h => absurd h (Multiset.notMem_zero _), ∅, fun P hP _ g _ => by simp [MatchesSatakeAt, satI]⟩
theorem strongArtin_admissible_fields (hE : WeakTransferSolubleClosure) (eg : Eig) (mi : MonomialRepresentationOfCocycle) (va : VAg) (hA : MtA) (hB : MtB) (h1 : VirtualIrreducibleCuspidal) (hR : ArtinReciprocityForCharacters) : StrongArtinAdmissible := by
  intro K _ n ρ aK fl ir sol
  have fl₀ := fl
  obtain ⟨L₁, fL₁, hL₁⟩ := fl
  obtain ⟨L, le, fd, e⟩ := SolubleArtinAutomorphy.fld_of fL₁ ρ.ker fun g hg => hL₁ g hg
  have nL : NumberField L := { to_finiteDimensional := fd }
  have nN : (RelativeGaloisSubgroup K L).Normal := by rw [e]; infer_instance
  have go : GalOver K L := ⟨le, fun g hg h hh => nN.conj_mem ⟨h, Gal_anti le hh⟩ hh ⟨g, hg⟩⟩
  have SL : SolStep K L := by
    have x : ∃ _ : ρ.ker.Normal, Group.IsSolvable (Gal K ⧸ ρ.ker) := ⟨inferInstance, sol⟩
    rw [← e] at x
    exact ⟨le, fd, x⟩
  have t : ∀ g : Gal K, (g : G) ∈ Gal L → ρ g = 1 := fun g hg => by
    have m : g ∈ RelativeGaloisSubgroup K L := hg
    rw [e] at m
    exact m
  obtain ⟨I, _, m, E, fdE, leE, χ, ψ, q0, q1, q2, q3, -⟩ := CMBaseChange.exists_brauer_decomposition_trivial_count ρ go t
  have fq : ∀ i, Finite (Gal K ⧸ RelativeGaloisSubgroup K (E i)) := fun i => by
    have := fdE i
    have := finiteIndex_gal_of_finiteDimensional (E i)
    have : (RelativeGaloisSubgroup K (E i)).FiniteIndex := inferInstance
    exact Subgroup.finite_quotient_of_finiteIndex
  refine h1 K (WeilDeligneTheory.ch ρ) ⟨n, ρ, fl₀, ir, fun g => SolubleArtinAutomorphy.e0 _ g⟩ ((va K).2.1 I m
    (fun i => induceCharacter (Gal K) (Gal (E i)) (restrictConjCharacter (Gal (E i)) 1 (subgroupExtendByZero₃ fun g => (χ i g : ℂ)))) (WeilDeligneTheory.ch ρ) (fun i => ?_) (fun g hg => ?_))
  · have nE : NumberField (E i) := { to_finiteDimensional := fdE i }
    have flχ : HasFiniteLevel₅ (χ i) := ⟨L, fd, q1 i⟩
    obtain ⟨η, art, -⟩ := (hR (E i)).1 (χ i) flχ
    obtain ⟨-, mt, -⟩ := (hA (E i) 0 0 0 0 (mt0 _)).2.2.2.2.2.2.2.2.1 (χ i) η flχ art
    obtain ⟨-, hai, -⟩ := hE K (E i) (leE i) aK ⟨leE i, L, q0 i, SL⟩
    obtain ⟨A, uA, wA, -⟩ := hai _ mt.1
    have mI := ((hB K (E i) (leE i) A _ _).2 (SolubleArtinAutomorphy.charFn_chr (χ i) flχ) mt uA).1 wA
    have := fq i
    have lN : RelativeGaloisSubgroup K L ≤ RelativeGaloisSubgroup K (E i) := fun g hg => Gal_anti (q0 i) hg
    have tψ : ∀ x (h : x ∈ RelativeGaloisSubgroup K L), ψ i ⟨x, lN h⟩ = 1 := fun x h => by
      rw [q2 i x (lN h)]
      exact q1 i ⟨x, lN h⟩ h
    obtain ⟨c, ck, cc⟩ := BrauerQuotientLemmas.exists_cocycle_character_eq_indChar (RelativeGaloisSubgroup K (E i)) eg (ψ i) (RelativeGaloisSubgroup K L) lN tψ
    have cm : Chf K (subgroupExtendByZero₃ c.ch) := (mi K K L L (Gal K ⧸ RelativeGaloisSubgroup K (E i)) c ((1 : Gal K) : Gal K ⧸ RelativeGaloisSubgroup K (E i)) le_rfl le go inferInstance ck
      fun a ha x => (ck a ha x).1).1
    obtain ⟨m', ρ', fl', hρ⟩ := cm
    refine (va K).2.2.1 A _ ⟨m', ρ', fl', fun g => ?_⟩ mI
    rw [← hρ, ind_res_eq_indChar (χ i) (ψ i) (q2 i) g, SolubleArtinAutomorphy.e0, cc]
  · have := fq
    have e1 := q3 ⟨g, hg⟩
    show WeilDeligneTheory.ch ρ g = _
    rw [show WeilDeligneTheory.ch ρ g = (ρ ⟨g, hg⟩).trace from SolubleArtinAutomorphy.e0 _ ⟨g, hg⟩, ← e1]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := fq i
    rw [show induceCharacter (Gal K) (Gal (E i)) (restrictConjCharacter (Gal (E i)) 1 (subgroupExtendByZero₃ fun g => (χ i g : ℂ))) g = _ from ind_res_eq_indChar (χ i) (ψ i) (q2 i) ⟨g, hg⟩]
end SolubleTowers.MixedArtinSystems
end
end
section
open NumberField
noncomputable section
namespace SolubleTowers.N
open AutomorphicRepresentationsGL hiding WBC
theorem endX (I : AutomorphicTensorProduct.In) (Z : SupercuspidalCorrespondenceExists) (hW : WsA) (hS : SyA) (wa : WXa) (Q : SplitImaginaryQuadraticExists₂) (Cm : Cmp) (TF : TwF) (AO : ComplexCyclicInductionAndBaseChange) (QA : ExactLiftsAllDegrees) : ExactTransferSolubleClosure :=
  MixedArtinSystems.endX I Z hW hS wa Q Cm TF AO QA
theorem endW (I : AutomorphicTensorProduct.In) (Z : SupercuspidalCorrespondenceExists) (hW : WsA) (hS : SyA) (wa : WXa) (Q : SplitImaginaryQuadraticExists₂) (Cm : Cmp) (TF : TwF) (AO : ComplexCyclicInductionAndBaseChange) (QA : ExactLiftsAllDegrees) (IA : CyclicTransferInfinitesimalCharacters)
    (bt : BCt) (hd : ArchimedeanWhittakerTheory.HeckeInfinityTypesDense) : WeakTransferSolubleClosure :=
  MixedArtinSystems.endW I Z hW hS wa Q Cm TF AO QA IA bt hd
theorem strongArtinAdmissible_holds (hE : WeakTransferSolubleClosure) (eg : Eig) (mi : MonomialRepresentationOfCocycle) (va : VAg) (hA : MtA) (hB : MtB) (h1 : VirtualIrreducibleCuspidal) (hR : ArtinReciprocityForCharacters) : StrongArtinAdmissible :=
  MixedArtinSystems.strongArtin_admissible_fields hE eg mi va hA hB h1 hR
end SolubleTowers.N
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.QuadraticAdmissibleFields
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open SolubleTowers.N SolubleTowers.InductionMatching SolubleTowers.MixedArtinSystems
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le AllAutomorphicInduction AllUnitaryCuspFormsHaveBaseChange)

open SolubleTowers.SolubleArtinAutomorphy (sol_up sol_quot Chf_ch_of_FL hasFiniteLevel_twist_character)
theorem sol_KL {Ki T L : Fld} (b : Ki ≤ T) (c : SolStep Ki T) (S : SolStep T L) [(RelativeGaloisSubgroup Ki L).Normal] :
    Group.IsSolvable (Gal Ki ⧸ RelativeGaloisSubgroup Ki L) := by
  obtain ⟨nH, sH⟩ := c.2.2
  obtain ⟨nT, sT⟩ := S.2.2
  exact sol_up (RelativeGaloisSubgroup Ki L) (RelativeGaloisSubgroup Ki T) (RelativeGaloisSubgroup T L) (inc b) (fun h hh => ⟨⟨h, hh⟩, rfl⟩) (fun n hn => hn)
    (fun x hx => Gal_anti S.1 hx) sH sT
theorem piece (TF : TwF) (hM : WeakTransferTotallyRealCompositum) (hAA : StrongArtinAdmissible) (hA : MtA) (hB : MtB) (hV : VAg) {F L₀ L K Ki : Fld}
    [NumberField F] [NumberField L₀] [NumberField K] [NumberField (K ⊔ L₀ : Fld)] {n : ℕ} (ρ : Gal K →* Mat n ℂ) (fl : HasFiniteLevel₅ ρ)
    (trF : IsTotallyReal F) (trL₀ : IsTotallyReal L₀) (gL₀ : GalOver F L₀) (gL : GalOver F L) (SK : HasSolubleGaloisClosure F K) (ST : SolStep (K ⊔ L₀) L)
    (hρ : ∀ g : Gal K, (g : G) ∈ Gal L → ρ g = 1) (ai : K ≤ Ki) (b : Ki ≤ K ⊔ L₀) (c : SolStep Ki (K ⊔ L₀)) (χ : Gal Ki →* ℂˣ)
    (d : ∀ g : Gal Ki, (g : G) ∈ Gal (K ⊔ L₀) → χ g = 1)
    (hc : Chf K (induceCharacter (Gal K) (Gal Ki) (restrictConjCharacter (Gal Ki) 1 (WeilDeligneTheory.ch ρ * subgroupExtendByZero₃ fun g => (χ g : ℂ))))) :
    IsVirtuallyAutomorphic K (induceCharacter (Gal K) (Gal Ki) (restrictConjCharacter (Gal Ki) 1 (WeilDeligneTheory.ch ρ * subgroupExtendByZero₃ fun g => (χ g : ℂ)))) := by
  have a : F ≤ K := SK.1
  have fT : FiniteDimensional ℚ (K ⊔ L₀ : Fld) := Tc.fdQ _
  have fK : FiniteDimensional ℚ Ki :=
    FiniteDimensional.of_injective (IntermediateField.inclusion b).toLinearMap (IntermediateField.inclusion_injective b)
  have nK : NumberField Ki := { to_charZero := inferInstance, to_finiteDimensional := fK }
  have lF : F ≤ Ki := a.trans ai
  have nN : (RelativeGaloisSubgroup F L₀).Normal := ⟨fun h hh g => gL₀.2 g g.2 h hh⟩
  obtain ⟨Fi, l₂, fd₂, e₂⟩ := SolubleArtinAutomorphy.fld_of (Tc.fdQ L₀) (RelativeGaloisSubgroup F Ki ⊔ RelativeGaloisSubgroup F L₀) (fun g hg => Subgroup.mem_sup_right hg)
  have n₂ : NumberField Fi := { to_finiteDimensional := fd₂ }
  have m₂ : ∀ g (hg : g ∈ Gal F), g ∈ Gal Fi ↔ (⟨g, hg⟩ : Gal F) ∈ RelativeGaloisSubgroup F Ki ⊔ RelativeGaloisSubgroup F L₀ := fun g hg => by
    rw [← e₂]; rfl
  have b₁ : Fi ≤ Ki := le_of_gal fun g hg => (m₂ g (Gal_anti lF hg)).2 (Subgroup.mem_sup_left hg)
  have b₂ : Fi ≤ L₀ := le_of_gal fun g hg => (m₂ g (Gal_anti gL₀.1 hg)).2 (Subgroup.mem_sup_right hg)
  have trFi : IsTotallyReal Fi := SolubleArtinAutomorphy.tr_of fun y hy φ => AutomorphicRepresentationsGL.La.real_of trL₀ (b₂ hy) φ
  obtain ⟨_, -, -⟩ := TF.2.2.2.2.2.2 K Fi
  have eK : Ki = K ⊔ Fi := le_antisymm (le_of_gal fun g hg => by
    rw [Gal_sup] at hg
    obtain ⟨gK, gF⟩ := hg
    have g₀ : g ∈ Gal F := Gal_anti a gK
    have mm : (⟨g, g₀⟩ : Gal F) ∈ ((RelativeGaloisSubgroup F Ki : Set (Gal F)) * (RelativeGaloisSubgroup F L₀ : Set (Gal F))) := by
      rw [← Subgroup.mul_normal]
      exact (m₂ g g₀).1 gF
    obtain ⟨p, hp, q, hq, e⟩ := Set.mem_mul.1 mm
    have e' : g = (p : G) * (q : G) := by
      have := congrArg (fun y : Gal F => (y : G)) e
      simpa using this.symm
    have hp' : (p : G) ∈ Gal Ki := hp
    have hq' : (q : G) ∈ Gal L₀ := hq
    have qK : (q : G) ∈ Gal K := by
      have : (q : G) = (p : G)⁻¹ * g := by rw [e']; group
      rw [this]
      exact (Gal K).mul_mem ((Gal K).inv_mem (Gal_anti ai hp')) gK
    have qT : (q : G) ∈ Gal (K ⊔ L₀) := by rw [Gal_sup]; exact ⟨qK, hq'⟩
    rw [e']
    exact (Gal Ki).mul_mem hp' (Gal_anti b qT)) (sup_le ai b₁)
  have md : IsSolubleTotallyRealCompositumPair K Ki := ⟨F, Fi, inferInstance, n₂, trF, trFi, l₂, SK, by
    rw [← eK]; exact ⟨le_rfl, _, b, c⟩⟩
  obtain ⟨-, L', c', S'⟩ := id SK
  have aKi : Adm Ki := ⟨Fi, L' ⊔ Fi, n₂, trFi, b₁, by rw [eK]; exact sup_le_sup_right c' Fi, (TF.2.2.2.1 F L' Fi (Tc.fdQ _) l₂ S').1⟩
  have flρ : HasFiniteLevel₅ (ρ.comp (inc ai)) := by
    obtain ⟨N, fN, hN⟩ := fl
    exact ⟨N, fN, fun g hg => hN _ hg⟩
  have flχ : HasFiniteLevel₅ χ := ⟨K ⊔ L₀, fT, d⟩
  have flτ := hasFiniteLevel_twist_character flρ flχ
  have nLi : (RelativeGaloisSubgroup Ki L).Normal := ⟨fun h hh g => gL.2 g (Gal_anti lF g.2) h hh⟩
  have s₁ := sol_KL b c ST
  have kτ : RelativeGaloisSubgroup Ki L ≤ (SolubleArtinAutomorphy.twR (ρ.comp (inc ai)) χ).ker := fun x hx => by
    have m : (x : G) ∈ Gal L := hx
    show ((χ x : ℂˣ) : ℂ) • ρ (inc ai x) = 1
    rw [hρ _ m, d x (Gal_anti ST.1 m)]
    simp
  have sτ : Sol (SolubleArtinAutomorphy.twR (ρ.comp (inc ai)) χ) := sol_quot _ _ kτ s₁
  obtain ⟨J, _, dd, r, hr, ech⟩ := (hV Ki).2.2.2 n _ flτ
  have P : ∀ j, ∃ π : CF Ki, MatchesAlmostEverywhere₂ {π} (WeilDeligneTheory.ch (r j)) := fun j => by
    have flr : HasFiniteLevel₅ (r j) := by
      obtain ⟨N, fN, hN⟩ := flτ
      exact ⟨N, fN, fun g hg => (hr j).2 g (hN g hg)⟩
    have sr : Sol (r j) := sol_quot _ _ (fun x hx => (hr j).2 x hx) sτ
    exact hAA Ki (dd j) (r j) aKi flr (hr j).1 sr
  choose π hπ using P
  have S : ∀ T : Finset J, ∃ A : Isob Ki, MatchesAlmostEverywhere₂ A (∑ j ∈ T, WeilDeligneTheory.ch (r j)) := fun T => by
    induction T using Finset.induction_on with
    | empty => exact ⟨0, by simpa using mt0 Ki⟩
    | insert j T hj ih =>
      obtain ⟨A, hA'⟩ := ih
      rw [Finset.sum_insert hj]
      exact ⟨_, (hA Ki {π j} A _ _ (hπ j)).2.2.2.1 hA'⟩
  obtain ⟨A, mA⟩ := S Finset.univ
  rw [← ech] at mA
  obtain ⟨X, uX, wX, -⟩ := (hM K Ki ai md).1 A mA.1
  have mI := ((hB K Ki ai X A _).2 (Chf_ch_of_FL _ flτ) mA uX).1 wX
  have eq : restrictConjCharacter (Gal Ki) 1 (WeilDeligneTheory.ch (SolubleArtinAutomorphy.twR (ρ.comp (inc ai)) χ)) =
      restrictConjCharacter (Gal Ki) 1 (WeilDeligneTheory.ch ρ * subgroupExtendByZero₃ fun g => (χ g : ℂ)) := by
    show subgroupExtendByZero₃ _ = subgroupExtendByZero₃ _
    congr 1
    funext g
    simp only [inv_one, one_mul, mul_one]
    rw [Pi.mul_apply, SolubleArtinAutomorphy.e0, show WeilDeligneTheory.ch ρ (g : G) = _ from SolubleArtinAutomorphy.e0 _ (⟨g, Gal_anti ai g.2⟩ : Gal K),
      show WeilDeligneTheory.ch (SolubleArtinAutomorphy.twR (ρ.comp (inc ai)) χ) (g : G) = _ from SolubleArtinAutomorphy.e0 _ g]
    show (((χ g : ℂˣ) : ℂ) • ρ (inc ai g)).trace = _
    rw [Matrix.trace_smul, smul_eq_mul, mul_comm]
    rfl
  rw [eq] at mI
  exact (hV K).2.2.1 X _ hc mI
theorem strongArtin_radical_case (I : In) (TF : TwF) (hM : WeakTransferTotallyRealCompositum) (hAA : StrongArtinAdmissible) (hBr : BrauerInductionGalois) (hA : MtA) (hB : MtB) (hV : VAg) (h1 : VirtualIrreducibleCuspidal) (h0 : ArtinInfinityTypeOfMatching) : StrongArtinRadical := by
  intro K _ n ρ ir ⟨F, L₀, L, nF, nL₀, trF, trL₀, gL₀, SS, gL, SK, KL, hρ⟩
  have fdL : FiniteDimensional ℚ L := SS.2.1
  have nL : NumberField L := { to_finiteDimensional := fdL }
  have fl : HasFiniteLevel₅ ρ := ⟨L, fdL, hρ⟩
  obtain ⟨_, -, -⟩ := TF.2.2.2.2.2.2 K L₀
  have a : F ≤ K := SK.1
  have tL : K ⊔ L₀ ≤ L := sup_le KL SS.1
  have gT : GalOver K (K ⊔ L₀) := ⟨le_sup_left, fun g hg h hh => by
    rw [Gal_sup] at hh ⊢
    exact ⟨(Gal K).mul_mem ((Gal K).mul_mem hg hh.1) ((Gal K).inv_mem hg), gL₀.2 g (Gal_anti a hg) h hh.2⟩⟩
  have ST : SolStep (K ⊔ L₀) L := by
    have := (TF.2.2.2.1 L₀ L (K ⊔ L₀) (Tc.fdQ _) le_sup_right SS).1
    rwa [sup_eq_left.2 tL] at this
  have ex : ∃ π : CF K, MatchesAlmostEverywhere₂ {π} (WeilDeligneTheory.ch ρ) := by
    obtain ⟨J, _, m, Ki, χ, hK, hθ⟩ := hBr K (K ⊔ L₀) gT
    obtain ⟨hc, hs⟩ := hθ (WeilDeligneTheory.ch ρ) (Chf_ch_of_FL ρ fl)
    refine h1 K (WeilDeligneTheory.ch ρ) ⟨n, ρ, fl, ir, fun g => SolubleArtinAutomorphy.e0 _ g⟩ ((hV K).2.1 J m _ (WeilDeligneTheory.ch ρ) (fun i => ?_) hs)
    obtain ⟨p, q, r, s⟩ := hK i
    exact piece TF hM hAA hA hB hV ρ fl trF trL₀ gL₀ gL SK ST hρ p q r (χ i) s (hc i).2
  obtain ⟨π, mπ⟩ := ex
  refine ⟨π, mπ, fun φ => ?_⟩
  have md : IsSolubleTotallyRealCompositumPair K (K ⊔ L₀) := ⟨F, L₀, nF, nL₀, trF, trL₀, gL₀.1, SK, le_rfl, L, tL, ST⟩
  have le : K ≤ K ⊔ L₀ := le_sup_left
  obtain ⟨A', uA', -, iA, sp⟩ := (hM K (K ⊔ L₀) le md).2 {π} mπ.1
  have wB : WBC le {π} A' := by
    have e : ∀ᶠ x in cofinite, SphI {π} (und le x) := BaseChangeAndInduction.ev_ov'.2 ((sph_ev I {π}).mono fun v hv x e => e ▸ hv)
    exact e.mono fun x s => (sp x s).2
  have mA := ((hB K (K ⊔ L₀) le {π} A' (WeilDeligneTheory.ch ρ)).1 mπ uA').1 wB
  have mA' : MatchesAlmostEverywhere₂ A' (WeilDeligneTheory.ch (ρ.comp (inc le))) := (hA _ A' A' _ _ mA).1 fun g hg => by
    rw [show WeilDeligneTheory.ch (ρ.comp (inc le)) g = _ from SolubleArtinAutomorphy.e0 _ (⟨g, hg⟩ : Gal (K ⊔ L₀)),
      show WeilDeligneTheory.ch ρ g = _ from SolubleArtinAutomorphy.e0 _ (⟨g, Gal_anti le hg⟩ : Gal K)]
    rfl
  have flρ : HasFiniteLevel₅ (ρ.comp (inc le)) := by
    obtain ⟨N, fN, hN⟩ := fl
    exact ⟨N, fN, fun g hg => hN _ hg⟩
  obtain ⟨nT, sT⟩ := ST.2.2
  have sol : Sol (ρ.comp (inc le)) := sol_quot (RelativeGaloisSubgroup (K ⊔ L₀) L) _ (fun x hx => hρ _ hx) sT
  have aT : Adm (K ⊔ L₀) := ⟨L₀, L, nL₀, trL₀, le_sup_right, tL, SS⟩
  have z := h0 (K ⊔ L₀) n _ A' flρ mA' (.inl ⟨aT, sol⟩)
  obtain ⟨ψ, hψ⟩ := ext_emb le φ
  rw [← hψ, ← iA ψ, z ψ]
end SolubleTowers.QuadraticAdmissibleFields
end
end
section
open NumberField
noncomputable section
namespace SolubleTowers.N
open AutomorphicRepresentationsGL hiding WBC
theorem mixX (I : AutomorphicTensorProduct.In) (Z : SupercuspidalCorrespondenceExists) (hW : WsA) (hS : SyA) (wa : WXa) (Q : SplitImaginaryQuadraticExists₂) (Cm : Cmp) (TF : TwF) (AO : ComplexCyclicInductionAndBaseChange)
    (g : TotallyRealExtensionOverTowers) (x : CMExtensionExactTransfers) (eX : ExactTransferSolubleClosure) : ExactTransferTotallyRealCompositum :=
  QuadraticAdmissibleFields.mixX I Z hW hS wa Q Cm TF AO g x eX
theorem mixW (I : AutomorphicTensorProduct.In) (Z : SupercuspidalCorrespondenceExists) (hW : WsA) (hS : SyA) (Q : SplitImaginaryQuadraticExists₂) (Cm : Cmp) (TF : TwF) (AO : ComplexCyclicInductionAndBaseChange) (IA : CyclicTransferInfinitesimalCharacters) (tc : InfCharTensorTotallyComplex)
    (hd : ArchimedeanWhittakerTheory.HeckeInfinityTypesDense) (X : ExactTransferTotallyRealCompositum) : WeakTransferTotallyRealCompositum :=
  QuadraticAdmissibleFields.mixW I Z hW hS Q Cm TF AO IA tc hd X
theorem strongArtinRadical_holds (I : AutomorphicTensorProduct.In) (TF : TwF) (hM : WeakTransferTotallyRealCompositum) (hAA : StrongArtinAdmissible) (hBr : BrauerInductionGalois) (hA : MtA) (hB : MtB) (hV : VAg) (h1 : VirtualIrreducibleCuspidal) (h0 : ArtinInfinityTypeOfMatching) : StrongArtinRadical :=
  QuadraticAdmissibleFields.strongArtin_radical_case I TF hM hAA hBr hA hB hV h1 h0
end SolubleTowers.N
end
end
