import Gln.Functoriality.SmallRank.AutomorphicForms.SystemsOfForms.CosetProjectors
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.LocalFactors
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.SymmetricPowerInduction
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.PrescribedCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.WeilCharactersSupports
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.NonsplitInduction
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.Main
import Gln.Functoriality.SmallRank.Statements.SolubleTransfers.TotallyRealExtensionSteps
import Gln.Functoriality.SmallRank.Statements.CMFields.TensorSymmetricPowers
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace SolubleTowers.SystemsOfFormsBasic
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SymmetricPowerDeduction.Loc LocalLanglandsCorrespondence
open SolubleTowers.N
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
variable {k : Fld} [NumberField k]
theorem weilSystem_of_isMaximal (A : Isob k) {P : Ideal Zb} (hP : P.IsMaximal) : wS A P = wI (PolarisedDeformation.pt k P hP) A := dif_pos hP
theorem weilSystem_of_not_isMaximal (A : Isob k) {P : Ideal Zb} (hP : ¬ P.IsMaximal) : wS A P = 0 := dif_neg hP
theorem weilCharacter_eq_of_support (I : In) (Z : SupercuspidalCorrespondenceExists) (A : Isob k) (P : Ideal Zb) (hP : P.IsMaximal) :
    wI (PolarisedDeformation.pt k P hP) A = continuous_galois_character_reciprocity.SupportCharacterSum (PolarisedDeformation.pt k P hP) (sP A P hP) := rect.isobaricChar_eq_sum_isobaricSupport Z I.glob (recS galA) (PolarisedDeformation.pt k P hP) A
theorem ic (I : In) (Z : SupercuspidalCorrespondenceExists) (A : Isob k) (P : Ideal Zb) (hP : P.IsMaximal) : IC (PolarisedDeformation.pt k P hP) (rank A) (wS A P) := by
  obtain ⟨s, hs⟩ := Z (PolarisedDeformation.pt k P hP)
  have iw := continuous_galois_character_reciprocity.ic_rk_Wc galA Z hs (pg.cus_sP_holds A P hP)
  rw [pg.rank_localSupport] at iw
  rw [weilSystem_of_isMaximal A hP, weilCharacter_eq_of_support I Z]
  exact iw
theorem weilCharacter_eq_zero_of_not_mem (Z : SupercuspidalCorrespondenceExists) (A : Isob k) {P : Ideal Zb} (hP : P.IsMaximal) {g : G} (hg : g ∉ (PolarisedDeformation.pt k P hP).W) : wI (PolarisedDeformation.pt k P hP) A g = 0 :=
  bct.wI_eq_zero_of_notMem Z M.rs (PolarisedDeformation.pt k P hP) A hg
theorem weilCharacter_congr_place {P : Ideal Zb} {m : P.IsMaximal} {v v' : AutomorphicTensorProduct.Pl k} (o : P.under (𝓞 k) = v.asIdeal)
    (o' : P.under (𝓞 k) = v'.asIdeal) (f f' : FiniteDimensional ℚ k) (h : v = v') (T : Isob k) :
    wI (Pt.mk k f v P m o) T = wI (Pt.mk k f' v' P m o') T := by
  subst h; rfl
theorem characterSystem_conj_equivariant (Z : SupercuspidalCorrespondenceExists) (A : Isob k) {s : G} (hs : s ∈ Gal k) (P : Ideal Zb) (g : G) :
    wS A (s • P) (s * g * s⁻¹) = wS A P g := by
  by_cases hP : P.IsMaximal
  · have hQ : (s • P).IsMaximal := WeilDeligneTheory.max_smul s hP
    have ho : (s • P).under (𝓞 k) = (PolarisedDeformation.pt k P hP).v.asIdeal := LocalLanglandsCorrespondence.ml.under_smul hs
    have R := (M.rt Z).2 (PolarisedDeformation.pt k P hP) s hQ ho A hs
    have hc := (WeilDeligneTheory.weil.conj (PolarisedDeformation.pt k P hP) s (s * g * s⁻¹) hs).1
    have e0 : s⁻¹ * (s * g * s⁻¹) * s = g := by group
    rw [weilSystem_of_isMaximal A hQ, weilSystem_of_isMaximal A hP]
    have E : wI (PolarisedDeformation.pt k (s • P) hQ) A = restrictConjCharacter (WW k (s • P)) s (wI (PolarisedDeformation.pt k P hP) A) :=
      (weilCharacter_congr_place (PolarisedDeformation.pt k (s • P) hQ).ov ho _ _ (IsDedekindDomain.HeightOneSpectrum.ext ((PolarisedDeformation.pt k (s • P) hQ).ov.symm.trans ho)) A).trans R
    rw [E]
    by_cases hg : g ∈ WW k P
    · have m : s * g * s⁻¹ ∈ WW k (s • P) := hc.2 (by rw [e0]; exact hg)
      rw [restrictConjCharacter_of_mem m, e0]
    · have m : s * g * s⁻¹ ∉ WW k (s • P) := fun m => hg (by have := hc.1 m; rwa [e0] at this)
      rw [restrictConjCharacter_of_not_mem m, weilCharacter_eq_zero_of_not_mem Z A hP hg]
  · have hQ : ¬ (s • P).IsMaximal := fun m => hP (by
      have := WeilDeligneTheory.max_smul s⁻¹ m
      rwa [inv_smul_smul] at this)
    rw [weilSystem_of_not_isMaximal A hP, weilSystem_of_not_isMaximal A hQ]; rfl
theorem add (Z : SupercuspidalCorrespondenceExists) (A B : Isob k) : wS (A + B) = wS A + wS B := funext fun P => by
  by_cases hP : P.IsMaximal
  · rw [Pi.add_apply, weilSystem_of_isMaximal _ hP, weilSystem_of_isMaximal _ hP, weilSystem_of_isMaximal _ hP]
    exact bct.wI_map_add Z M.rs (PolarisedDeformation.pt k P hP) A B
  · rw [Pi.add_apply, weilSystem_of_not_isMaximal _ hP, weilSystem_of_not_isMaximal _ hP, weilSystem_of_not_isMaximal _ hP, add_zero]
theorem dual (I : In) (Z : SupercuspidalCorrespondenceExists) (A : Isob k) : wS (dualI A) = fun P => dv (wS A P) := funext fun P => by
  by_cases hP : P.IsMaximal
  · obtain ⟨s, hs⟩ := Z (PolarisedDeformation.pt k P hP)
    rw [weilSystem_of_isMaximal _ hP, weilSystem_of_isMaximal _ hP, weilCharacter_eq_of_support I Z, weilCharacter_eq_of_support I Z, ← continuous_galois_character_reciprocity.weilParam_map_dualClass Z hs (pg.cus_sP_holds A P hP)]
    exact congrArg _ ((pg.localSupport_eq_coe_isobaricSupport _ P hP).trans (pg.isobaricSupport_dual I A _))
  · rw [weilSystem_of_not_isMaximal _ hP, weilSystem_of_not_isMaximal _ hP]; rfl
theorem tw (I : In) (Z : SupercuspidalCorrespondenceExists) (η : Hecke k) (A : Isob k) : wS (twI η A) = wS A * hq η := funext fun P => by
  by_cases hP : P.IsMaximal
  · rw [Pi.mul_apply, weilSystem_of_isMaximal _ hP, weilSystem_of_isMaximal _ hP, hq, dif_pos hP]
    exact bct.wI_twI Z I.glob M.ri M.rf M.rs η A hP
  · rw [Pi.mul_apply, weilSystem_of_not_isMaximal _ hP, weilSystem_of_not_isMaximal _ hP, zero_mul]
set_option backward.isDefEq.respectTransparency false in
theorem heckeSystem_eq_of_isArtin {ψ : Gal k →* ℂˣ} {η : Hecke k} (f : HasFiniteLevel₅ ψ) (a : AutomorphicRepresentationsGL.IsArt ψ η) : hq η = cS k ψ := funext fun P => by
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
  rw [← tg.localSupport_eq_isobaricSupport A P hP, ← tg.localSupport_eq_isobaricSupport B P hP, weilSystem_of_isMaximal _ hP, weilSystem_of_isMaximal _ hP, weilCharacter_eq_of_support I Z, weilCharacter_eq_of_support I Z]
  exact ⟨fun e => CMBaseChange.weilCharacter_injective galA Z (pg.cus_sP_holds A P hP) (pg.cus_sP_holds B P hP) e, fun e => by rw [e]⟩
theorem weilSystem_heckeCharacter (I : In) (Z : SupercuspidalCorrespondenceExists) (η : Hecke k) : wS (CMBaseChange.heckeCharIsobaric η) = hq η := funext fun P => by
  by_cases hP : P.IsMaximal
  · obtain ⟨s, hs⟩ := Z (PolarisedDeformation.pt k P hP)
    rw [weilSystem_of_isMaximal _ hP, weilCharacter_eq_of_support I Z, hq, dif_pos hP]
    have e : sP (CMBaseChange.heckeCharIsobaric η) P hP = ({BaseChangeAndInduction.ch (x := PolarisedDeformation.pt k P hP) (lch η (PolarisedDeformation.pt k P hP).v)} : Multiset (Cl (PolarisedDeformation.pt k P hP))) := by
      rw [tg.localSupport_eq_isobaricSupport, CMBaseChange.heckeCharIsobaric]
      simp only [isobaricSupport, Multiset.singleton_bind]
      exact BaseChangeAndInduction.QuadraticCharacterInduction.supp_hecke η _
    rw [e]
    simp only [continuous_galois_character_reciprocity.SupportCharacterSum, Multiset.map_singleton, Multiset.sum_singleton]
    exact continuous_galois_character_reciprocity.wc_ch_eq_chQ Z hs (BaseChangeAndInduction.continuous_heckeChar_localChar η _)
  · rw [weilSystem_of_not_isMaximal _ hP, hq, dif_neg hP]
theorem weilCharacter_cuspidal_eq_res_pull (Z : SupercuspidalCorrespondenceExists) {x y : Pt} {s : G} {c : x.k ≃+* y.k} {e : x.K ≃+* y.K} (T : WeilDeligneTheory.A.Tp x y s c e) (te : AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso e)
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
    rw [weilSystem_of_isMaximal _ hP, weilSystem_of_isMaximal _ hQ]
    by_cases hg : g ∈ (PolarisedDeformation.pt k P hP).W
    · have hm : s * g * s⁻¹ ∈ (PolarisedDeformation.pt k (s • P) hQ).W := hW.2 hg
      rw [weilCharacter_eq_of_support I Z, weilCharacter_eq_of_support I Z, f A, continuous_galois_character_reciprocity.SupportCharacterSum, continuous_galois_character_reciprocity.SupportCharacterSum, Multiset.map_map, bct.sum_app, bct.sum_app]
      refine congrArg Multiset.sum (Multiset.map_congr rfl fun b hb => ?_)
      have := congrFun (weilCharacter_cuspidal_eq_res_pull Z T te tr (pg.cus_sP_holds A _ hQ b hb)) (s * g * s⁻¹)
      rw [restrictConjCharacter_of_mem hm, e0] at this
      exact this.symm
    · rw [weilCharacter_eq_zero_of_not_mem Z _ hP hg, weilCharacter_eq_zero_of_not_mem Z _ hQ fun m => hg (hW.1 m)]
  · have hQ : ¬ (s • P).IsMaximal := fun m => hP (by
      have := WeilDeligneTheory.max_smul s⁻¹ m
      rwa [inv_smul_smul] at this)
    rw [weilSystem_of_not_isMaximal _ hP, weilSystem_of_not_isMaximal _ hQ]; rfl
end SolubleTowers.SystemsOfFormsBasic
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
namespace SolubleTowers.SystemsOfFormsBasic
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
end SolubleTowers.SystemsOfFormsBasic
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
namespace SolubleTowers.SystemsOfFormsBasic
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction SymmetricPowerDeduction.Loc
open SolubleTowers.N SolubleTowers.InductionMatching
open LocalLanglandsCorrespondence (wI hq)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
variable {k K : Fld} [NumberField k] [NumberField K]
theorem weilCharacter_normPow_eq_pow_neg_deg (Z : SupercuspidalCorrespondenceExists) (P : Ideal Zb) (hP : P.IsMaximal) (z : ℂ) {g : G} (hg : g ∈ WW k P) :
    LocalLanglandsCorrespondence.wc (PolarisedDeformation.pt k P hP) (BaseChangeAndInduction.ch (nu (ptV k (PolarisedDeformation.pt k P hP).v) z)) g = (AutomorphicTensorProduct.TensorLocalData.gv _ (BaseChangeAndInduction.ch (nu (ptV k (PolarisedDeformation.pt k P hP).v) z))) ^ (-deg k P g) := by
  obtain ⟨σ, hs⟩ := Z (PolarisedDeformation.pt k P hP)
  have e2 : LocalLanglandsCorrespondence.wc (PolarisedDeformation.pt k P hP) (BaseChangeAndInduction.ch (nu (ptV k (PolarisedDeformation.pt k P hP).v) z)) = chQ (PolarisedDeformation.pt k P hP) (nu (PolarisedDeformation.pt k P hP) z) :=
    (congrArg (LocalLanglandsCorrespondence.wc (PolarisedDeformation.pt k P hP)) (UnramifiedConstituents.class_normPow_pointPlace_eq P hP z).symm).trans (LocalLanglandsCorrespondence.continuous_galois_character_reciprocity.wc_ch_eq_chQ Z hs (nu_cont z))
  have e3 : AutomorphicTensorProduct.TensorLocalData.gv (ptV k (PolarisedDeformation.pt k P hP).v) (BaseChangeAndInduction.ch (nu (ptV k (PolarisedDeformation.pt k P hP).v) z)) = ((PolarisedDeformation.pt k P hP).q : ℂ) ^ (-z) :=
    (AutomorphicTensorProduct.TensorLocalData.gv_ptV_ch_nu_eq_qv_cpow _ z).trans (by rw [UnramifiedConstituents.q_eq (x := PolarisedDeformation.pt k P hP)])
  have e4 := UnramifiedConstituents.character_normPow_eq_pow_neg_deg (x := PolarisedDeformation.pt k P hP) z (g := g) hg
  rw [← e3] at e4
  exact (congrFun e2 g).trans e4
theorem weilSystem_spherical_eq_satake_sum (I : In) (Z : SupercuspidalCorrespondenceExists) (A : Isob k) (P : Ideal Zb) (hP : P.IsMaximal) (s : SphI A (PolarisedDeformation.pt k P hP).v) {g : G}
    (hg : g ∈ WW k P) : wS A P g = ((satI A (PolarisedDeformation.pt k P hP).v).map (· ^ (-deg k P g))).sum := by
  rw [weilSystem_of_isMaximal _ hP, weilCharacter_eq_of_support I Z, AutomorphicTensorProduct.TensorLocalData.isobaric_satake_eq_map_support I A _ s, Multiset.map_map, LocalLanglandsCorrespondence.continuous_galois_character_reciprocity.SupportCharacterSum, UnramifiedConstituents.multiset_map_sum_apply, LocalLanglandsCorrespondence.tg.localSupport_eq_isobaricSupport]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun a m => ?_)
  obtain ⟨z, rfl⟩ := AutomorphicTensorProduct.TensorLocalData.exists_eq_ch_nu_of_mem_supI I s a m
  exact weilCharacter_normPow_eq_pow_neg_deg Z P hP z hg
theorem off_sph (I : In) (A : Isob k) : ∃ B : Finset ℕ, ∀ P hP, Off B P → SphI A (PolarisedDeformation.pt k P hP).v := LocalLanglandsCorrespondence.pg.off_of_ev (sph_ev I A)
theorem xb (I : In) (Z : SupercuspidalCorrespondenceExists) (h : k ≤ K) (A : Isob k) (B : Isob K) (X : wS B = CharacterSystemRestriction K (wS A)) : WBC h A B := by
  obtain ⟨Ba, ha⟩ := off_sph I A
  obtain ⟨Bb, hb⟩ := off_sph I B
  refine LocalLanglandsCorrespondence.pg.ev_of_off (B := Ba ∪ Bb) fun P hP o => sat_eq (k := K) P hP fun g hg => ?_
  obtain ⟨f, f0, fe, e, d⟩ := sub_data h P hP
  have hk : g ∈ WW k P := (e ▸ hg : g ∈ WW k P ⊓ Gal K).1
  have e1 := weilSystem_spherical_eq_satake_sum I Z A P hP (ha P hP fun p m => o p (Finset.mem_union_left _ m)) hk
  have e2 := weilSystem_spherical_eq_satake_sum I Z B P hP (hb P hP fun p m => o p (Finset.mem_union_right _ m)) hg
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
  rw [← weilSystem_spherical_eq_satake_sum I Z B P hP (hb P hP o3) hg, LocalLanglandsCorrespondence.t3s.sum_zpow_tensor, H, Pi.mul_apply, Pi.mul_apply,
    weilSystem_spherical_eq_satake_sum I Z X P hP (hx P hP o1) hg, weilSystem_spherical_eq_satake_sum I Z Y P hP (hy P hP o2) hg]
theorem induced_weilSystem_eq_sum_pow (I : In) (Z : SupercuspidalCorrespondenceExists) (h : k ≤ K) (B : Isob K) : ∃ Bd : Finset ℕ, ∀ P hP, Off Bd P → ∃ t : Multiset ℂ, 0 ∉ t ∧
    eulerPolynomial₂ t = CMBaseChange.inducedEulerFactor h B (PolarisedDeformation.pt k P hP).v ∧ ∀ g ∈ WW k P, IndS k K (wS B) P g = (t.map (· ^ (-deg k P g))).sum := by
  obtain ⟨Bs, hBs⟩ := off_sph I B
  obtain ⟨n, n0, hn⟩ := CharactersWithLocalConditions.ram_finite K
  have hΘ : ∀ u ∈ Gal K, ∀ Q g, wS B (u • Q) (u * g * u⁻¹) = wS B Q g := fun u hu Q g => characterSystem_conj_equivariant Z B hu Q g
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
        have := weilSystem_spherical_eq_satake_sum I Z B _ hQ (hyv.symm ▸ sph) ha
        rw [hyv] at this
        exact this)
      (fun a ha => by
        rw [weilSystem_of_isMaximal _ hQ]
        exact weilCharacter_eq_zero_of_not_mem Z B hQ fun m => ha (W_le (k := K) _ hQ m))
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
  obtain ⟨Bd, hB⟩ := induced_weilSystem_eq_sum_pow I Z h B
  obtain ⟨Ba, hA⟩ := off_sph I A
  refine LocalLanglandsCorrespondence.pg.ev_of_off (B := Bd ∪ Ba) fun P hP o => ?_
  obtain ⟨t, t0, te, tg⟩ := hB P hP fun p m => o p (Finset.mem_union_left _ m)
  have e : satI A (PolarisedDeformation.pt k P hP).v = t := sat_eq (k := k) P hP fun g hg => by
    rw [← weilSystem_spherical_eq_satake_sum I Z A P hP (hA P hP fun p m => o p (Finset.mem_union_right _ m)) hg, X, tg g hg]
  rw [e, te, fin_eq]
end SolubleTowers.SystemsOfFormsBasic
end
end
section
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace SolubleTowers.N
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
theorem wsA (I : AutomorphicTensorProduct.In) (Z : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) : WsA := by
  intro K _ A B
  refine ⟨⟨fun P hP => SystemsOfFormsBasic.ic I Z A P hP, fun P hP => SystemsOfFormsBasic.weilSystem_of_not_isMaximal A hP, fun s hs P g => SystemsOfFormsBasic.characterSystem_conj_equivariant Z A hs P g⟩, SystemsOfFormsBasic.add Z A B,
    SystemsOfFormsBasic.dual I Z A, fun ψ η f a => ?_, fun η => ⟨SystemsOfFormsBasic.tw I Z η A, SystemsOfFormsBasic.weilSystem_heckeCharacter I Z η⟩, fun P hP => SystemsOfFormsBasic.supp_eq I Z A B P hP,
    fun s σ hs P g => SystemsOfFormsBasic.cj I Z A hs P g⟩
  rw [SystemsOfFormsBasic.tw I Z η A, SystemsOfFormsBasic.heckeSystem_eq_of_isArtin f a]
theorem exactLiftsAreWeakLifts_holds (I : AutomorphicTensorProduct.In) (Z : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) : ExactLiftsAreWeakLifts := by
  intro F K _ _ h A B
  exact ⟨fun _ x => SystemsOfFormsBasic.xa I Z h A B x.2, fun _ x => SystemsOfFormsBasic.xb I Z h A B x.2, fun X Y _ _ _ x => SystemsOfFormsBasic.xt I Z X Y B x.2⟩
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
namespace SolubleTowers.N
namespace DeepCharacterCandidates
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open LocalLanglandsCorrespondence (wI)
variable {k K : Fld} [NumberField k] [NumberField K]
theorem isCharacterSystem_eq_zero_of_not_mem {m : ℕ} {Θ : PrimeIndexedFunctionSystem} (s : IsCharacterSystem k m Θ) {P : Ideal Zb} (hP : P.IsMaximal) {g : G} (hg : g ∉ WW k P) : Θ P g = 0 := by
  obtain ⟨ρ, -, e⟩ := s.1 P hP
  rw [e]
  exact dif_neg hg
theorem res_w {A : Isob k} {A' : Isob K} (e : TotallyRealFunctoriality.IsWeilRestriction A A') : wS A' = CharacterSystemRestriction K (wS A) := by
  funext P
  by_cases hP : P.IsMaximal
  · rw [SystemsOfFormsBasic.weilSystem_of_isMaximal _ hP, e P hP, CharacterSystemRestriction, SystemsOfFormsBasic.weilSystem_of_isMaximal _ hP]
    rfl
  · rw [SystemsOfFormsBasic.weilSystem_of_not_isMaximal _ hP]
    funext g
    simp [CharacterSystemRestriction, SystemsOfFormsBasic.weilSystem_of_not_isMaximal _ hP, restrictConjCharacter, subgroupExtendByZero₃]
theorem weilSystem_placePoint_eq_localChar (A : Isob k) (v : AutomorphicTensorProduct.Pl k) : wS A (ptV k v).P = wI (ptV k v) A := by
  rw [SystemsOfFormsBasic.weilSystem_of_isMaximal _ (ptV k v).max]
  exact SystemsOfFormsBasic.weilCharacter_congr_place (PolarisedDeformation.pt k _ (ptV k v).max).ov (ptV k v).ov _ _
    (IsDedekindDomain.HeightOneSpectrum.ext ((PolarisedDeformation.pt k _ (ptV k v).max).ov.symm.trans (ptV k v).ov)) A
theorem mv_spec (h : k ≤ K) (v : AutomorphicTensorProduct.Pl k) (w : AutomorphicTensorProduct.Pl K) (hw : w ∈ BaseChangeAndInduction.ov h v) :
    mv (ptV k v) (ptV K w) ∈ Gal k ∧ (ptV K w).P = mv (ptV k v) (ptV K w) • (ptV k v).P := by
  have hP := (ptV k v).max
  have hv : (PolarisedDeformation.pt k _ hP).v = v :=
    IsDedekindDomain.HeightOneSpectrum.ext ((PolarisedDeformation.pt k _ hP).ov.symm.trans (ptV k v).ov)
  have hu := BaseChangeAndInduction.mem_placesOver₆.1 hw
  have hQ : (WeilDeligneTheory.ptV K w).P.IsMaximal := (WeilDeligneTheory.ptV K w).max
  have e2 := PolarisedDeformation.ka.under_place_point h _ hQ
  rw [PolarisedDeformation.ka.place_point_of_place, hu] at e2
  have e3 : (ptV k v).P.under (𝓞 k) = (WeilDeligneTheory.ptV K w).P.under (𝓞 k) := (ptV k v).ov.trans (congrArg (·.asIdeal) e2)
  have := hP.isPrime; have := hQ.isPrime
  obtain ⟨s, hs, e⟩ := trans_primes k _ _ e3
  exact Classical.epsilon_spec (p := fun s => s ∈ Gal (ptV k v).k ∧ (ptV K w).P = s • (ptV k v).P) ⟨s, hs, e⟩
theorem ind_pt (WS : WsA) (S : SyA) (h : k ≤ K) {A : Isob k} {B : Isob K} (e : TotallyRealFunctoriality.IsWeilInduction h B A) (v : AutomorphicTensorProduct.Pl k) :
    wS A (ptV k v).P = IndS k K (wS B) (ptV k v).P := by
  have hP := (ptV k v).max
  have sB := (WS K B 0).1
  have sI := ((S k K h (rank B) 0 (wS B) 0).1 sB).1
  have sA := (WS k A 0).1
  have hv : (PolarisedDeformation.pt k _ hP).v = v :=
    IsDedekindDomain.HeightOneSpectrum.ext ((PolarisedDeformation.pt k _ hP).ov.symm.trans (ptV k v).ov)
  funext g
  by_cases hg : g ∈ WW k (ptV k v).P
  · have D := SystemsOfFormsBasic.decomp_g h _ hP (fun w => mv (ptV k v) (ptV K w)) (fun w hw => by
      rw [hv] at hw
      have m := mv_spec h v w hw
      exact ⟨m.1, by rw [← m.2]; exact (ptV K w).ov⟩) (wS B) sB.2.2 hg
    rw [hv] at D
    show _ = ∑ᶠ t : Gal k ⧸ (Gal K).subgroupOf (Gal k), _
    rw [D, weilSystem_placePoint_eq_localChar, e v, Finset.sum_apply]
    refine Finset.sum_congr rfl fun w hw => ?_
    have m := mv_spec h v w hw
    have hg' : g ∈ (ptV k v).W := hg
    rw [restrictConjCharacter_of_mem hg', inv_inv, ← m.2, weilSystem_placePoint_eq_localChar]
    rfl
  · rw [isCharacterSystem_eq_zero_of_not_mem sA hP hg, isCharacterSystem_eq_zero_of_not_mem sI hP hg]
theorem ind_w (WS : WsA) (S : SyA) (h : k ≤ K) {A : Isob k} {B : Isob K} (e : TotallyRealFunctoriality.IsWeilInduction h B A) : wS A = IndS k K (wS B) := by
  have sA := (WS k A 0).1
  have sI := ((S k K h (rank B) 0 (wS B) 0).1 (WS K B 0).1).1
  funext P
  by_cases hP : P.IsMaximal
  · have hQ := (ptV k (PolarisedDeformation.pt k P hP).v).max
    have := hP.isPrime; have := hQ.isPrime
    have e3 : (ptV k (PolarisedDeformation.pt k P hP).v).P.under (𝓞 k) = P.under (𝓞 k) := (ptV k _).ov.trans (PolarisedDeformation.pt k P hP).ov.symm
    obtain ⟨t, ht, et⟩ := trans_primes k _ _ e3
    funext g
    have E := congrFun (ind_pt WS S h e (PolarisedDeformation.pt k P hP).v) (t⁻¹ * g * t)
    have a := sA.2.2 t ht (ptV k (PolarisedDeformation.pt k P hP).v).P (t⁻¹ * g * t)
    have b := sI.2.2 t ht (ptV k (PolarisedDeformation.pt k P hP).v).P (t⁻¹ * g * t)
    have e0 : t * (t⁻¹ * g * t) * t⁻¹ = g := by group
    rw [e0, ← et] at a b
    rw [a, b, E]
  · rw [sA.2.1 P hP, sI.2.1 P hP]
end DeepCharacterCandidates
theorem xCM (WS : WsA) (S : SyA) (a : TotallyRealFunctoriality.WeakInductionRealOrCM) (b : TotallyRealFunctoriality.WeakBaseChangeRealOrCM) (x : TotallyRealFunctoriality.X2) : CMExtensionExactTransfers := by
  intro k k' _ _ hk hk' h
  refine ⟨fun B uB => ?_, fun A uA => ?_⟩
  · obtain ⟨A, uA, w⟩ := a k k' h (Or.inr hk) (Or.inr hk') B uB
    exact ⟨A, uA, DeepCharacterCandidates.ind_w WS S h ((x k k' h (Or.inr hk) (Or.inr hk') A B uA uB).2 w)⟩
  · obtain ⟨A', uA', w⟩ := b k k' h (Or.inr hk) (Or.inr hk') A uA
    exact ⟨A', uA', DeepCharacterCandidates.res_w ((x k k' h (Or.inr hk) (Or.inr hk') A A' uA uA').1 w)⟩
end SolubleTowers.N
end
end
