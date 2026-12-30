import Gln.Functoriality.SmallRank.GaloisRepresentations.WeightZeroForms.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingOverCMFields.DeformationRingPoints
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingOverCMFields.BaseLevel
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.MinimalLifting
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing NumberField PolarisedDeformation PolarisedDeformation.th1 DerivedPatching.PowerSeriesFramings

noncomputable section
namespace DerivedPatching.U.UnramifiedDegreeSum
variable {l : ℕ} [Fact l.Prime]

open Classical in
theorem sum_localDegree_le_finrank {K : Fld} (hK : FiniteDimensional ℚ K) {T : Finset (Ideal Zb)} (hT : GreenbergWilesCohomology.Reps K T) :
    ∑ P ∈ T with (l : Zb) ∈ P, PerfectRingCohomology.deg l K P ≤ Module.finrank ℚ K := by
  let S := T.filter fun P => (l : Zb) ∈ P
  let Φ : (Σ P : S, PerfectRingCohomology.Emb l K P.1) → (K →ₐ[ℚ] Ql l) := fun p => (p.2.1).toRatAlgHom
  have inj : Function.Injective Φ := by
    rintro ⟨⟨P, hP⟩, τ, hτ⟩ ⟨⟨P', hP'⟩, τ', hτ'⟩ h
    have e : τ = τ' := RingHom.ext fun a => congrArg (fun φ : K →ₐ[ℚ] Ql l => φ a) h
    subst e
    obtain ⟨j, hj, ej⟩ := id hτ
    obtain ⟨j', hj', ej'⟩ := id hτ'
    obtain ⟨g, eg⟩ := th2.emb_conj j j'
    have gF : g ∈ Gal K := mem_Gal.2 fun a ha => j.injective (by
      rw [eg]; exact (ej' ⟨a, ha⟩).trans (ej ⟨a, ha⟩).symm)
    have e1 : P' = g⁻¹ • P := th2.induces_uniq hj' (th2.induces_smul eg hj)
    have eP : P' = P := hT.2 P' (Finset.mem_filter.1 hP').1 P (Finset.mem_filter.1 hP).1
      ⟨g, gF, by rw [e1, smul_inv_smul]⟩
    subst eP; rfl
  have fin : ∀ P : S, Finite (PerfectRingCohomology.Emb l K P.1) := fun P =>
    Finite.of_injective (fun τ => Φ ⟨P, τ⟩) fun a b h => by
      have := inj h; simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at this; exact this
  calc ∑ P ∈ S, PerfectRingCohomology.deg l K P = ∑ P : S, Nat.card (PerfectRingCohomology.Emb l K P.1) := by
        rw [← Finset.sum_coe_sort S]
        exact Finset.sum_congr rfl fun P _ => (Nat.card_coe_set_eq _).symm
    _ = Nat.card (Σ P : S, PerfectRingCohomology.Emb l K P.1) := Nat.card_sigma.symm
    _ ≤ Nat.card (K →ₐ[ℚ] Ql l) := Nat.card_le_card_of_injective Φ inj
    _ ≤ Module.finrank ℚ K := card_algHom_le_finrank ℚ K (Ql l)

variable {E : Cf l} {F : Fld} [NumberField F] {B : Finset ℕ} {U : Set (Ideal Zb)}
  {D : Finset (TameTaylorWilesSystems.Pl F)} {T : Finset (Ideal Zb)} {R : Rep 2 (Ol l)} {τ : Ideal Zb → G} {ζ : (OE E)ˣ}
  {cU : ∀ w : TameTaylorWilesSystems.Pl F, TameTaylorWilesSystems.Fv w → OE E} {ϖ : ∀ w : TameTaylorWilesSystems.Pl F, (TameTaylorWilesSystems.Fv w)ˣ} {a₀ : HeckePolynomialComparisonPlaces l F B U → OE E} {q N : ℕ}
  {Q : TaylorWilesData F E q}

theorem isTaylorWilesLift_of_levelType_of_pow_eq_one (hDi : G.DiamondCharactersExist) (hS : WeightZeroSetup F B U D T E R τ ζ cU ϖ a₀) (hQ : Q.In T (red R) N)
    {c' : ∀ w : TameTaylorWilesSystems.Pl F, TameTaylorWilesSystems.Fv w → OE E} {A : CompleteNoetherianLocalAlgebra E} {ρ : Rep 2 A.R} {dm : ∀ i, TameTaylorWilesSystems.Fv (Q.w i) → A.R}
    (hT : IsLiftOfLevelType F U (red R) Q c' A ρ dm) (hd : ∀ i y, dm i y ^ l ^ N = 1) : IsTaylorWilesLift F T (red R) Q.P N A ρ := by
  have key : ∀ i φ, IsFrob F (Q.P i) φ → _ := fun i φ hφ =>
    hDi l E F (Q.P i) φ (red R) (Q.α i) (Q.β i) A ρ inferInstance hS.residualCondition.fd (hQ.1.ov i).1
      (hS.residualCondition.ell _ (hQ.1.ov i).1 (hQ.2 i).1) hφ (hQ.1.reg i) (hS.residualCondition.unr _ (hQ.1.ov i).1 (hQ.2 i).1)
      (lift_mono inf_le_right hT.lift)
  refine ⟨hT.lift, hT.det, fun P hP hO hs => ?_, fun i g hg h hh => ?_, fun i g hg => ?_⟩
  · obtain ⟨h1, h2⟩ := (hS.cov P hP).1 hO
    exact hT.unr P hP h1 h2 hs
  · have := (hQ.1.ov i).1
    obtain ⟨φ, hφ⟩ := exists_frob F (Q.P i)
    exact (key i φ hφ).1.2 ⟨_, _, hT.tw i φ hφ⟩ g hg h hh
  · have := (hQ.1.ov i).1
    obtain ⟨φ, hφ⟩ := exists_frob F (Q.P i)
    exact (((key i φ hφ).2 _ _ (hT.tw i φ hφ)).1 g hg (l ^ N)).2 ⟨hd _ _, hd _ _⟩

theorem comp_eq (hDi : G.DiamondCharactersExist) (hS : WeightZeroSetup F B U D T E R τ ζ cU ϖ a₀) (hQ : Q.In T (red R) N)
    {c : ∀ w : TameTaylorWilesSystems.Pl F, TameTaylorWilesSystems.Fv w → DiamondGroupRing E q N} {Rv : T → CompleteNoetherianLocalAlgebra E} {ρv : ∀ P, Rep 2 (Rv P).R} {Ri : CompleteNoetherianLocalAlgebra E}
    {f : ∀ P, (Rv P).R →ₐ[OE E] (Ri).R} {R₀ : CompleteNoetherianLocalAlgebra E} {r₀ : Rep 2 R₀.R}
    (L : LG F (red R) (HeckePolynomialComparisonPlaces l F B U) Q N c ρv Ri f R₀ r₀) (hg : Dgn Q N c) {c' : ∀ w : TameTaylorWilesSystems.Pl F, TameTaylorWilesSystems.Fv w → OE E}
    {A : CompleteNoetherianLocalAlgebra E} {ev : MvPolynomial (Q.off (HeckePolynomialComparisonPlaces l F B U)) (DiamondGroupRing E q N) →ₐ[OE E] A.R} {ρ : Rep 2 A.R}
    (hT : IsLiftOfLevelType F U (red R) Q c' A ρ fun i y => ev (MvPolynomial.C (c (Q.w i) y)))
    (hX : ∀ w P φ, TameTaylorWilesSystems.Ov w.1 P → IsFrob F P φ → ev (MvPolynomial.X w) = (ρ φ⁻¹).val.trace)
    {b : L.RN.R →ₐ[OE E] A.R} {β : GL (Fin 2) A.R} (hβ : One A β)
    (hb : ∀ g ∈ Gal F, push (b : L.RN.R →+* A.R) L.r g = cj β ρ g) : b.comp L.κ = ev := by
  refine ext_mv (fun w => ?_) fun i => ?_
  · obtain ⟨P, hP⟩ := TameTaylorWilesSystems.S1.exists_liesOver₂ w.1
    have := hP.1
    obtain ⟨φ, hφ⟩ := exists_frob F P
    rw [AlgHom.comp_apply, L.κX w P φ hP hφ, hX w P φ hP hφ, b_tr (hb φ⁻¹ (inv_mem hφ.1))]
  · obtain ⟨t, hτ, hc⟩ := (hg i).2
    have := (hQ.1.ov i).1
    obtain ⟨φ, hφ⟩ := exists_frob F (Q.P i)
    obtain ⟨d₁, d₂, hW, hκ⟩ := L.dia i φ hφ
    have k := hDi l E F (Q.P i) φ (red R) (Q.α i) (Q.β i) L.RN L.r inferInstance hS.residualCondition.fd (hQ.1.ov i).1
      (hS.residualCondition.ell _ (hQ.1.ov i).1 (hQ.2 i).1) hφ (hQ.1.reg i) (hS.residualCondition.unr _ (hQ.1.ov i).1 (hQ.2 i).1)
      (lift_mono inf_le_right L.un.1.lift)
    have n := (k.2 d₁ d₂ hW).2.2.2 A b β ρ _ _ hβ (fun g hg => hb g hg.2) (hT.tw i φ hφ) t hτ.1
    rw [← hc, AlgHom.comp_apply, hκ t hτ.1]
    exact n.1

theorem lca (hC : G.DiscreteLogarithmsExist) (hS : WeightZeroSetup F B U D T E R τ ζ cU ϖ a₀) (k : Bool) {A : CompleteNoetherianLocalAlgebra E} {ρ : Rep 2 A.R}
    {dm : ∀ i, TameTaylorWilesSystems.Fv (Q.w i) → A.R} (hT : IsLiftOfLevelType F U (red R) Q (if k then 1 else cU) A ρ dm) {P : Ideal Zb}
    (hP : P ∈ T) : LcA F (red R) P (τ P) (if k then 1 else ζ) A ρ := by
  have hm := hS.residualCondition.reps.1 P hP
  by_cases hl : (l : Zb) ∈ P
  · rw [LcA, if_pos hl]
    exact hT.fl P hm hl
  · rw [LcA, if_neg hl]
    have hU : P ∈ U := by
      by_contra h
      exact TameTaylorWilesSystems.S1.not_out hP ((hS.cov P hm).2 ⟨h, hl⟩)
    obtain ⟨w, hw⟩ : ∃ w : TameTaylorWilesSystems.Pl F, TameTaylorWilesSystems.Ov w P := ⟨_, TameTaylorWilesSystems.UnitaryFormTowers.liesOver_place₂ hm⟩
    have ht := (hS.tame.1 w ((hS.und w).2 ⟨P, hU, hw⟩))
    have hτ := hS.gen P hP hl
    have v1 := (hC l F w P 2 hw hl (hS.lv.q P hU)).2.2.1 _ hτ.1
    have e := hT.ih P hU w hw (τ P) hτ.1
    cases k
    · have h1 := hS.val P hP hl w hw
      have h2 : ((ζ⁻¹ : (OE E)ˣ) : OE E) = cU w (TameTaylorWilesSystems.rc w P (τ P))⁻¹ := by
        refine Units.inv_eq_of_mul_eq_one_right ?_
        have x0 : TameTaylorWilesSystems.rc w P (τ P) ≠ 0 := fun h => by simp [h] at v1
        have v2 : Valued.v (TameTaylorWilesSystems.rc w P (τ P))⁻¹ = 1 := by rw [map_inv₀, v1, inv_one]
        rw [← h1, ← ht.2.1 _ _ v1 v2, mul_inv_cancel₀ x0, ht.1]
      simpa [h1, h2] using e
    · simpa using e

theorem lg2 (hDi : G.DiamondCharactersExist) (hC : G.DiscreteLogarithmsExist) : A.LiftGivesLevelQuotient := by
  intro l _ E F _ B U D T R τ ζ cU ϖ a₀ q N Q c Rv ρv Ri f R₀ r₀ J L k A ev ρ hS hQ hDg hc hLo hCut hT hX
  have g := isTaylorWilesLift_of_levelType_of_pow_eq_one hDi hS hQ hT fun i y => by
    obtain ⟨n, e⟩ := hc i y
    rw [e, ← map_pow, ← map_pow, single_pow, map_one, map_one]
  obtain ⟨b, ⟨β, hβ, hb⟩, -⟩ := L.un.2 A ρ g
  refine ⟨b, comp_eq hDi hS hQ L hDg hT hX hβ hb, ?_⟩
  obtain ⟨ε, hF⟩ := L.framed₂
  rw [loI, Ideal.map_le_iff_le_comap]
  refine iSup_le fun P => Ideal.map_le_iff_le_comap.2 fun x hx => ?_
  obtain ⟨γ, hγ, hcl⟩ := hF P
  have hone : One (psC L.RN (4 * T.card)) γ := fun i j => by
    rw [hγ, add_sub_cancel_left]
    exact X_max _
  have := hCut P k A (psC A _) ρ (constPowerSeriesAlgHom A _) _ _ _ (lift_mono inf_le_right hT.lift) (lca hC hS k hT P.2)
    (CongruentToOne.mul (CongruentToOne.map hone (powerSeriesRingMap b _)) (CongruentToOne.map hβ (constPowerSeriesAlgHom A _))) (by
      have := map_max (powerSeriesRingMap b (4 * T.card)) (one_det hone)
      simpa using this) (cls_map b hb hcl) hx
  exact Ideal.mem_comap.2 (ker_powerSeriesRingMap_le b _ this)

open MvPolynomial

theorem dn_t (hU : G.Univ) (hD : G.Dens) (hS : WeightZeroSetup F B U D T E R τ ζ cU ϖ a₀) {R₀ : CompleteNoetherianLocalAlgebra E} {r₀ : Rep 2 R₀.R}
    (hn : UnG F T (red R) emptyPrimeFamily 0 R₀ r₀) {t : HeckePolynomialComparisonPlaces l F B U → R₀.R}
    (ht : ∀ w, ∃ P φ, TameTaylorWilesSystems.Ov w.1 P ∧ IsFrob F P φ ∧ t w = (r₀ φ⁻¹).val.trace) : IsTopologicallyGeneratedBy R₀ (Set.range t) := by
  obtain ⟨B₁, hB₁⟩ := hS.lv.fin
  have h1 := (hU l E F T (red R) 0 0 emptyPrimeFamily hS.residualCondition (fun i => i.elim0) (fun i => i.elim0)).2 R₀ r₀ hn
  have h2 := hD l E F (insert l (B ∪ B₁)) (red R) R₀ r₀ hS.residualCondition.cm hn.1.lift h1
  refine dn_mono h2 ?_
  rintro _ ⟨P, φ, hP, hO, hs, hφ, rfl⟩
  have hl : (l : Zb) ∉ P := hO l (by simp) Fact.out
  have hc : ModularityOverCMFields.Cmp l F B U P := ⟨fun p hp => hO p (by simp [hp]), fun hu => hB₁ P hu fun p hp => hO p (by simp [hp]),
    hl, hs⟩
  obtain ⟨w, o⟩ : ∃ w : TameTaylorWilesSystems.Pl F, TameTaylorWilesSystems.Ov w P := ⟨_, TameTaylorWilesSystems.UnitaryFormTowers.liesOver_place₂ hP⟩
  obtain ⟨P', φ', o', hφ', e⟩ := ht ⟨w, mem_heckePolynomialComparisonPlaces hS.bs.1 hS.lv o hc⟩
  exact ⟨_, e.trans (tr_ind hn.1 o' o hφ' hφ ((hS.cov P hP).2 ⟨hc.2.1, hl⟩))⟩

theorem bas_two (hSy : PGLTwoSystemExists) (hB : DerivedPatching.B.BCh) (hS : WeightZeroSetup F B U D T E R τ ζ cU ϖ a₀) {δ : ℕ} (hT2 : T2 F B U D R δ E)
    {R₀ : CompleteNoetherianLocalAlgebra E} {r₀ : Rep 2 R₀.R} (hn : UnG F T (red R) emptyPrimeFamily 0 R₀ r₀) {t : HeckePolynomialComparisonPlaces l F B U → R₀.R}
    (ht : ∀ w, ∃ P φ, TameTaylorWilesSystems.Ov w.1 P ∧ IsFrob F P φ ∧ t w = (r₀ φ⁻¹).val.trace)
    (Y₀ : PGL2IwahoriSystem (OE E) D 1 (HeckePolynomialComparisonPlaces l F B U) ϖ) (j r : ℕ) : ∃ 𝔧 : Ideal R₀.R, Finite (R₀.R ⧸ 𝔧) ∧ ∀ x, aeval t x ∈ 𝔧 →
      x ^ (δ + 1) ∈ Y₀.PrimaryCohomologyAnnihilator₂ (residualSystemMaximalIdeal (RingHom.id _) a₀) (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ r) j := by
  have tm : Tm ((emptyTaylorWilesData F E).lev D) (1 : ∀ w : TameTaylorWilesSystems.Pl F, TameTaylorWilesSystems.Fv w → DiamondGroupRing E 0 0) ϖ := tame_characters_one _ hS.tame.2
  obtain ⟨Y⟩ := hSy F (DiamondGroupRing E 0 0) _ 1 (HeckePolynomialComparisonPlaces l F B U) ϖ tm
  by_cases hne : ∃ j', PrimaryPart (residualSystemMaximalIdeal (aug E 0 0).toRingHom a₀) (Y.H (DiamondGroupRing E 0 0 ⧸ maximalIdealExtension₂ E (DiamondGroupRing E 0 0) ^ r) j') ≠ ⊥
  · obtain ⟨A, ev, ρ, hf, hT, hX, hK⟩ := hT2 0 0 r (emptyTaylorWilesData F E) 1 1 ϖ a₀ Y (emptyTaylorWilesData_admissible _ _) tm (emptyTaylorWilesData_characters hS.trc) hne
    have g : IsTaylorWilesLift F T (red R) emptyPrimeFamily 0 A ρ := ⟨hT.lift, hT.det, fun P hP hO _ =>
      hT.unr P hP ((hS.cov P hP).1 hO).1 ((hS.cov P hP).1 hO).2 (fun i => i.elim0), fun i => i.elim0, fun i => i.elim0⟩
    obtain ⟨b, ⟨β, -, hb⟩, -⟩ := hn.2 A ρ g
    refine ⟨RingHom.ker (b : R₀.R →+* A.R), Finite.of_injective _ (RingHom.kerLift_injective _), fun x hx z hz => ?_⟩
    obtain ⟨y, hy, hf'⟩ := trans_e hB (nil_lev D) hS.tame.2 a₀ Y Y₀ r j hz
    have e0 : ∀ w, ev (X (placeOffEmptyData _ w)) = b (t w) := fun w => by
      obtain ⟨P, φ, o, hφ, e⟩ := ht w
      rw [e, hX (placeOffEmptyData _ w) P φ o hφ, b_tr (hb _ (inv_mem hφ.1))]
    have e1 : rename (placeOffEmptyData _) (map (algebraMap (OE E) (DiamondGroupRing E 0 0)) x) ∈ RingHom.ker ev := by
      rw [RingHom.mem_ker, ev_off]
      simp only [e0]
      rw [← comp_aeval_apply]
      exact hx
    have h2 := hf' _ (hK j _ (Ideal.pow_mem_pow e1 δ) y hy)
    rw [map_pow, rename_inclusion_rename_placeOffEmptyData, map_pow, map_aug] at h2
    show x ^ (δ + 1) • z = 0
    rw [pow_succ', mul_smul, h2, smul_zero]
  · push Not at hne
    have : Subsingleton (R₀.R ⧸ (⊤ : Ideal R₀.R)) := Ideal.Quotient.subsingleton_iff.2 rfl
    refine ⟨⊤, Finite.of_subsingleton, fun x _ z hz => ?_⟩
    obtain ⟨y, hy, hf⟩ := trans_e hB (nil_lev D) hS.tame.2 a₀ Y Y₀ r j hz
    rw [hne j] at hy
    have h2 := hf (map (algebraMap (OE E) (DiamondGroupRing E 0 0)) (x ^ (δ + 1))) (by rw [(Submodule.mem_bot _).1 hy, smul_zero])
    rwa [map_aug] at h2

theorem bas (hU : G.Univ) (hD : G.Dens) (hB : DerivedPatching.B.BCh) (hSy : PGLTwoSystemExists) : A.Bas := by
  intro l _ E F _ B U D T R τ ζ cU ϖ a₀ δ R₀ r₀ Y₀ t hS hT2 hn ht
  exact ⟨dn_t hU hD hS hn ht, fun j r => bas_two hSy hB hS hT2 hn ht Y₀ j r⟩

end DerivedPatching.U.UnramifiedDegreeSum
end
end
section

open scoped Matrix Pointwise Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Module PolarisedDeformation TameTaylorWilesSystems
open IsDedekindDomain RankTwoModularityLifting.PrimeTypeCoefficientField DerivedPatching.PlaceRepresentatives₂ DerivedPatching.U.UnramifiedDegreeSum

noncomputable section
namespace DerivedPatching.U

theorem A.setup_exists (hC : G.DiscreteLogarithmsExist) : A.WeightZeroSetupExists := by
  intro l _ F _ B U D R E₁ ϖ bs lrg lv und t hϖ f₁
  have cm : CM (kp F) F := bs.1.1
  have fK : FiniteDimensional ℚ F := inferInstance
  have hF : kp F ≤ F := cm.le
  have big : 11 < l := lrg.lt
  have pl : l.Prime := Fact.out
  obtain ⟨E, le, fE, ovr, eig, lar, hz⟩ := field2 fK t.rep (PlaceRepresentativeSet l F D) E₁ f₁
  have out : ∀ {P : Ideal Zb}, P.IsMaximal → (GreenbergWilesCohomology.Out F (PlaceRepresentativeSet l F D) P ↔ P ∉ U ∧ (l : Zb) ∉ P) :=
    fun hP => out_iff hF lv und hP
  have hq : ∀ w ∈ D, (l : Zb) ∉ pv w ∧ loc F (pv w) ≤ Gal (cyc l) := fun w hw => by
    obtain ⟨P₁, hU, ov⟩ := (und w).1 hw
    obtain ⟨g, hg, e⟩ := UnitaryFormTowers.same_place_of_liesOver ov (ov_pv_self w)
    have hu : pv w ∈ U := e ▸ lv.inv _ hU g (Gal_anti hF hg)
    exact ⟨lv.ne _ hu, (lv.q _ hu).trans gal_cyc⟩
  obtain ⟨cU, tm, ord, val⟩ := exists_tame_characters_with_value hC (zu hz : OE E)
    (by rw [← Units.val_pow_eq_pow_val, (unit_root_of_unity_pow_eq_one_and_ne_one hz).1, Units.val_one]) hq hϖ
  have unr : ∀ P : Ideal Zb, P.IsMaximal → P ∉ U → (l : Zb) ∉ P → Unram F P (red R) := fun P hP h1 h2 g hg => by
    simp [red, t.unr P hP h1 h2 g hg]
  have tr : ∀ w : HeckePolynomialComparisonPlaces l F B U, ∃ a : OE E, Trc (red R) w.1 a := fun w => exists_frobenius_trace_lift ovr w.1 fun P ov =>
    unr P ov.1 (w.2 P ov).2.1 (w.2 P ov).2.2.1
  choose a₀ ha using tr
  have hmax : ∀ {P : Ideal Zb} (s : G), P.IsMaximal → (s • P).IsMaximal := fun s h => by
    have := h
    exact Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb s)
  have residualCondition : Rsi F (PlaceRepresentativeSet l F D) E (red R) :=
    { cm := cm, fd := fE, big := by omega, reps := reps_T, ne := ne_T,
      ell := fun P hP ho => ((out hP).1 ho).2
      split := fun P hP => (mem_T hF lv und hP).2.elim (lv.spl P)
        fun h => lrg.spl P (mem_T hF lv und hP).1 h
      inv := fun P hP s hs ho => by
        obtain ⟨h1, h2⟩ := (out (hmax s (mem_T hF lv und hP).1)).1 ho
        exact (mem_T hF lv und hP).2.elim (fun h => h1 (lv.inv P h s hs))
          fun h => h2 ((UnitaryFormTowers.same_nat ⟨s, hs, rfl⟩ l).1 h)
      ovr := ovr
      det := fun g hg => ModularityOverCMFields.ResidualHypothesesTransfer.residualCyclotomic_mul_det_eq_one₂ (t.det g hg)
      unr := fun P hP ho => unr P hP ((out hP).1 ho).1 ((out hP).1 ho).2
      irr := ModularityOverCMFields.imIrr l F (red R) (by omega) ovr.1 (fun g hg => by
        simpa [ModularityOverCMFields.ResidualHypothesesTransfer.residualCyclotomic_eq_one_of_mem_gal hg.2] using ModularityOverCMFields.ResidualHypothesesTransfer.residualCyclotomic_mul_det_eq_one₂ (t.det g hg.1)) t.img
      zeta := by
        obtain ⟨σ, hσ, he, -⟩ := t.gen
        exact ⟨σ, by simpa using hσ 1, fun hc => he (by rw [ModularityOverCMFields.ResidualHypothesesTransfer.residualCyclotomic_eq_one_of_mem_gal hc, one_pow])⟩
      eig := eig }
  refine ⟨E, PlaceRepresentativeSet l F D, tg l F, zu hz, cU, a₀, le, ⟨bs, lrg, lv, und, t, residualCondition, fun P hP => out hP, lar, (sum_localDegree_le_finrank fK reps_T).trans (fin_le cm),
    fun P hP hl => lGen_tg_of_notMem fK (mem_T hF lv und hP).1 hl, unit_root_of_unity_pow_eq_one_and_ne_one hz, tm, fun w hw y _ => ord w hw y,
    fun P hP hl w ov => ?_, ha⟩⟩
  obtain ⟨w', hw', rfl⟩ := Finset.mem_image.1 hP
  obtain rfl := place_eq_of_over₂ ov (ov_pv_self w')
  exact val w ((Finset.mem_union.1 hw').resolve_right fun h => hl ((mem_places_over_l_iff ov).1 h))

theorem A.unramified_liftGivesLevelQuotient_of_hypotheses (hDi : DerivedPatching.G.DiamondCharactersExist) (hC : DerivedPatching.G.DiscreteLogarithmsExist) : A.LiftGivesLevelQuotient := UnramifiedDegreeSum.lg2 hDi hC

theorem A.baseLevel_of_pglTwoSystemExists (hU : DerivedPatching.G.Univ) (hD : DerivedPatching.G.Dens) (hB : DerivedPatching.B.BCh) (hS : DerivedPatching.PGLTwoSystemExists) : A.Bas := UnramifiedDegreeSum.bas hU hD hB hS
end DerivedPatching.U
end
end
