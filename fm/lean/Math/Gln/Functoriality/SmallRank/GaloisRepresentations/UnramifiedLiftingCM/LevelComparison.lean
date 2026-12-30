import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingOverCMFields.LevelComparison
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeightZeroForms.Defs
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField MvPolynomial PolarisedDeformation PolarisedDeformation.th1 Module

noncomputable section
namespace DerivedPatching.U.UnramifiedTowerLevel
open DerivedPatching.TaylorWilesLevel
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {q N : ℕ} {F : Fld} [NumberField F]

theorem eq_annihilator_primaryPart (hx : B.ComplexProFree) (hp : B.PrimaryPartLocalisation) (hf : A1f) (fd : FiniteDimensional ℚ_[l] E) (hb : ModularityOverCMFields.IsAdmissibleCMField F) (hL : ModularityOverCMFields.LargeUnramifiedSplitPrime 5 l F)
    {D : Finset (TameTaylorWilesSystems.Pl F)} {c} {I : Set (TameTaylorWilesSystems.Pl F)} {ϖ} (Y : PGL2IwahoriSystem (DiamondGroupRing E q N) D c I ϖ)
    (a : I → OE E) [(residualSystemMaximalIdeal (aug E q N).toRingHom a).IsMaximal] {K : Ideal (DiamondGroupRing E q N)} {r : ℕ}
    (hK : maximalIdealExtension₂ E (DiamondGroupRing E q N) ^ r ≤ K) (j : ℕ) :
    Finite (Y.cx.LocalizedQuotientCohomology (residualSystemMaximalIdeal (aug E q N).toRingHom a) (K.map (C : DiamondGroupRing E q N →+* MvPolynomial I (DiamondGroupRing E q N))) j) ∧
    Nat.card (Y.cx.LocalizedQuotientCohomology (residualSystemMaximalIdeal (aug E q N).toRingHom a) (K.map (C : DiamondGroupRing E q N →+* MvPolynomial I (DiamondGroupRing E q N))) j) =
      Nat.card (PrimaryPart (residualSystemMaximalIdeal (aug E q N).toRingHom a) (Y.H (DiamondGroupRing E q N ⧸ K) j)) ∧
    Y.cx.Ann (residualSystemMaximalIdeal (aug E q N).toRingHom a) (K.map (C : DiamondGroupRing E q N →+* MvPolynomial I (DiamondGroupRing E q N))) j =
      {f | ∀ x ∈ PrimaryPart (residualSystemMaximalIdeal (aug E q N).toRingHom a) (Y.H (DiamondGroupRing E q N ⧸ K) j), f • x = 0} := by
  have := noeth_gr (q := q) (N := N) fd
  have h1 : Finite (DiamondGroupRing E q N ⧸ K) := by
    have := fin_gr (q := q) (N := N) fd r
    exact .of_surjective (Ideal.Quotient.factor hK) (Ideal.Quotient.factor_surjective hK)
  have h2 : ∃ r, ∀ x : DiamondGroupRing E q N ⧸ K, l ^ r • x = 0 := ⟨r, fun x => by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    have h3 : (l : DiamondGroupRing E q N) ∈ maximalIdealExtension₂ E _ := Ideal.subset_span ⟨l, norm_natCast_coefficientRing_lt_one, by simp⟩
    rw [← map_nsmul, Ideal.Quotient.eq_zero_iff_mem, nsmul_eq_mul]
    push_cast
    exact Ideal.mul_mem_right _ _ (hK (Ideal.pow_mem_pow h3 r))⟩
  exact hp _ Y.cx (residualSystemMaximalIdeal (aug E q N).toRingHom a) _ j _ (hf l F _ D c I ϖ Y _ j Fact.out hb hL h1 h2).1 ((hx F _ D c I ϖ Y).2.1 K j)

theorem gal_k (hx : B.ComplexProFree) (hp : B.PrimaryPartLocalisation) (hf : A1f) (h2 : A.LiftGivesLevelQuotient) {B : Finset ℕ} {U : Set (Ideal Zb)}
    {D : Finset (TameTaylorWilesSystems.Pl F)} {T : Finset (Ideal Zb)} {R : Rep 2 (Ol l)} {τ ζ cU ϖ a₀ δ}
    (hsu : WeightZeroSetup F B U D T E R τ ζ cU ϖ a₀) (hT2 : T2 F B U D R δ E) (hL : ModularityOverCMFields.LargeUnramifiedSplitPrime 5 l F) {Q : TaylorWilesData F E q}
    {lg : ∀ i, TameTaylorWilesSystems.Fv (Q.w i) → ZMod (l ^ N)} {Rv : T → CompleteNoetherianLocalAlgebra E} {ρv} {Ri : CompleteNoetherianLocalAlgebra E} {f} {R₀ : CompleteNoetherianLocalAlgebra E} {r₀}
    {J : Bool → ∀ P, Ideal (Rv P).R}
    (L0 : LG F (red R) (HeckePolynomialComparisonPlaces l F B U) Q N (TaylorWilesLevel.cc D 1 Q lg) ρv Ri f R₀ r₀) (k : Bool)
    (hok : Q.Ok (HeckePolynomialComparisonPlaces l F B U) (red R) N) (hIn : Q.In T (red R) N) (hDg : Dgn Q N (TaylorWilesLevel.cc D 1 Q lg))
    (hat : ∀ i y, ∃ n : ZMod (l ^ N), TaylorWilesLevel.cc D 1 Q lg (Q.w i) y = AddMonoidAlgebra.single (Pi.single i n) 1)
    (hLo : AreUniversalLocalLifts F (red R) Rv ρv) (hCut : Cut F (red R) τ ζ ρv J) {a : HeckePolynomialComparisonPlaces l F B U → OE E}
    [(residualSystemMaximalIdeal (aug E q N).toRingHom a).IsMaximal]
    (hD : ∀ i, Q.w i ∉ D) (tm : Tm (Q.lev D) (TaylorWilesLevel.cc D (if k then 1 else cU) Q lg) ϖ)
    (ch : Q.Ch N D _ (red R) (if k then 1 else cU) (TaylorWilesLevel.cc D (if k then 1 else cU) Q lg) a)
    (Y : PGL2IwahoriSystem (DiamondGroupRing E q N) (Q.lev D) (TaylorWilesLevel.cc D (if k then 1 else cU) Q lg) (HeckePolynomialComparisonPlaces l F B U) ϖ) :
    ∃ 𝔧 : Ideal L0.RN.R, Finite (L0.RN.R ⧸ 𝔧) ∧ (loI f (J k)).map L0.p ≤ 𝔧.map (constPowerSeriesAlgHom L0.RN (4 * T.card)) ∧
      ∀ j, ∀ g ∈ 𝔧.comap L0.κ ^ δ, iot (fun _ h => h.1) g ∈
        Y.cx.Ann (residualSystemMaximalIdeal (aug E q N).toRingHom a) (maximalIdealExtension₂ E (MvPolynomial (HeckePolynomialComparisonPlaces l F B U) (DiamondGroupRing E q N)) ^ N) j := by
  have hA : ∀ j, Y.cx.Ann (residualSystemMaximalIdeal (aug E q N).toRingHom a) (maximalIdealExtension₂ E (MvPolynomial (HeckePolynomialComparisonPlaces l F B U) (DiamondGroupRing E q N)) ^ N) j =
      {f | ∀ x ∈ PrimaryPart (residualSystemMaximalIdeal (aug E q N).toRingHom a) (Y.H (DiamondGroupRing E q N ⧸ maximalIdealExtension₂ E (DiamondGroupRing E q N) ^ N) j), f • x = 0} := fun j => by
    have := (eq_annihilator_primaryPart hx hp hf hsu.residualCondition.fd hsu.bs hL Y a (le_refl (maximalIdealExtension₂ E (DiamondGroupRing E q N) ^ N)) j).2.2
    rwa [Ideal.map_pow, lam_C] at this
  by_cases hne : ∃ j, PrimaryPart (residualSystemMaximalIdeal (aug E q N).toRingHom a) (Y.H (DiamondGroupRing E q N ⧸ maximalIdealExtension₂ E (DiamondGroupRing E q N) ^ N) j) ≠ ⊥
  · obtain ⟨A, ev, ρ, hfin, ty, htr, hann⟩ := hT2 q N N Q _ _ ϖ a Y hok tm ch hne
    have ee : (fun i y => ev (C (TaylorWilesLevel.cc D (if k then 1 else cU) Q lg (Q.w i) y))) =
        fun i y => ev (C (TaylorWilesLevel.cc D 1 Q lg (Q.w i) y)) := by
      funext i y; rw [TaylorWilesLevel.cc, TaylorWilesLevel.cc, if_neg (hD i), if_neg (hD i)]
    rw [ee] at ty
    obtain ⟨b, hb, hle⟩ := h2 l E F B U D T R τ ζ cU ϖ a₀ q N Q _ Rv ρv Ri f R₀ r₀ J L0 k A ev ρ hsu hIn hDg hat hLo hCut ty htr
    have hfq : Finite (L0.RN.R ⧸ RingHom.ker (b : L0.RN.R →+* A.R)) :=
      Finite.of_injective _ (RingHom.kerLift_injective _)
    have hke : RingHom.ker b = RingHom.ker (b : L0.RN.R →+* A.R) := rfl
    refine ⟨RingHom.ker b, by rw [hke]; exact hfq, hle, fun j g hg => ?_⟩
    have hk : (RingHom.ker b).comap L0.κ = RingHom.ker ev := by
      ext t
      rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.mem_ker, ← hb]
      rfl
    rw [hk] at hg
    rw [hA]
    exact fun x hx' => hann j g hg x hx'
  · simp only [not_exists, not_not] at hne
    refine ⟨⊤, ?_, by rw [Ideal.map_top]; exact le_top, fun j g _ => ?_⟩
    · have : Subsingleton (L0.RN.R ⧸ (⊤ : Ideal L0.RN.R)) := Ideal.Quotient.subsingleton_iff.2 rfl
      exact Finite.of_subsingleton
    · rw [hA]
      intro x hx'
      rw [hne j] at hx'
      rw [(Submodule.mem_bot _).1 hx', smul_zero]

theorem dat_ex (hT : G.TaylorWilesDataExist₄) (hA : G.EnA) (hB : G.AdjointResidualImageProperty) (hC : G.DiscreteLogarithmsExist) {B U D T R τ ζ cU ϖ a₀}
    (hsu : WeightZeroSetup (l := l) (E := E) F B U D T R τ ζ cU ϖ a₀) (Da : AdjointTraceZero₂ E F (red R))
    (hfin : Module.Finite Da.k (Submodule.span Da.k (GreenbergWilesCohomology.DualSelmerCocycles₃ F Da.a' T ∅ fun _ => 0)))
    (hrk : finrank Da.k (Submodule.span Da.k (GreenbergWilesCohomology.DualSelmerCocycles₃ F Da.a' T ∅ fun _ => 0)) ≤ q) :
    ∃ (Q : TaylorWilesData F E q) (e : Ideal Zb → sl2 Da.k) (lg : ∀ i, TameTaylorWilesSystems.Fv (Q.w i) → ZMod (l ^ N)) (B' : Finset ℕ),
      Q.In T (red R) N ∧ (∀ i, ModularityOverCMFields.Cmp l F B U (Q.P i)) ∧ Da.Prj Q.P e ∧
      finrank Da.k (Submodule.span Da.k (GreenbergWilesCohomology.DualSelmerCocycles₃ F Da.a' T (Finset.univ.image Q.P) fun P => Da.B (e P))) ≤ 3 ∧
      (∀ P, Off B' P → Spl F P → ModularityOverCMFields.Cmp l F B U P) ∧
      (∀ i x y, Valued.v x = 1 → Valued.v y = 1 → lg i (x * y) = lg i x + lg i y) ∧
      (∀ i x, Valued.v (x - 1) < 1 → lg i x = 0) ∧
      ∀ i, ∃ τ, TameTaylorWilesSystems.GeneratesProLInertia l F (Q.P i) τ ∧ lg i (TameTaylorWilesSystems.rc (Q.w i) (Q.P i) τ) = 1 := by
  obtain ⟨B₁, hB₁⟩ := hsu.lv.fin
  have hcmp : ∀ P, Off (B ∪ B₁ ∪ {l}) P → Spl F P → ModularityOverCMFields.Cmp l F B U P := fun P h hs =>
    ⟨fun p hp pr => h p (by simp [hp]) pr, fun hu => hB₁ P hu fun p hp pr => h p (by simp [hp]) pr,
      h l (by simp) Fact.out, hs⟩
  have hen : Da.HasEnormousImage := hsu.tg.img.elim (fun h => hA l E F T _ Da hsu.residualCondition hsu.lrg.lt h)
    fun h => hB l E F T _ Da hsu.residualCondition hsu.lrg.lt h
  obtain ⟨Q, e, hIn, hOff, hPrj, h3⟩ := hT l E F T _ Da q N (B ∪ B₁ ∪ {l}) hsu.residualCondition hen hfin hrk
  have hc : ∀ i, ModularityOverCMFields.Cmp l F B U (Q.P i) := fun i => hcmp _ (hOff i) (hIn.2 i).2
  have hch := fun i => hC l F (Q.w i) (Q.P i) N (hIn.1.ov i) (hc i).2.2.1 ((hIn.1.cyc i).trans gal_sub)
  choose τ' hτ using fun i => (hch i).2.1
  choose lg g1 g2 g3 using fun i => (hch i).2.2.2 (τ' i) (hτ i)
  exact ⟨Q, e, lg, _, hIn, hc, hPrj, h3, hcmp, g2, g3, fun i => ⟨τ' i, hτ i, g1 i⟩⟩

theorem alt_U (hC : G.DiscreteLogarithmsExist) {B U D T R τ ζ cU ϖ a₀} (hsu : WeightZeroSetup (l := l) (E := E) F B U D T R τ ζ cU ϖ a₀) :
    ∀ w ∈ D, ∃ y, Valued.v y = 1 ∧ cU w y ≠ 1 := fun w hw => by
  obtain ⟨P, hP, o⟩ := (hsu.und w).1 hw
  have hout : ¬ GreenbergWilesCohomology.Out F T P := fun h => ((hsu.cov P (hsu.lv.max P hP)).1 h).1 hP
  obtain ⟨P', hT, g, hg, rfl⟩ : ∃ P' ∈ T, Same F P' P := by simpa [GreenbergWilesCohomology.Out] using hout
  have hU : P' ∈ U := by
    simpa using hsu.lv.inv _ hP g⁻¹ (inv_mem (Gal_anti (TameTaylorWilesSystems.UnitaryFormTowers.subfield_le_self F) hg))
  have hl := hsu.lv.ne P' hU
  have o' : TameTaylorWilesSystems.Ov w P' := over_of_same_place₂ o ⟨g⁻¹, inv_mem hg, by simp⟩
  refine ⟨TameTaylorWilesSystems.rc w P' (τ P'), (hC l F w P' 2 o' hl (hsu.lv.q P' hU)).2.2.1 _ (hsu.gen P' hT hl).1, ?_⟩
  rw [hsu.val P' hT hl w o']
  exact fun h => hsu.zeta.2 (Units.ext h)

end DerivedPatching.U.UnramifiedTowerLevel
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField MvPolynomial PolarisedDeformation PolarisedDeformation.th1 Module

noncomputable section
namespace DerivedPatching.U.UnramifiedTowerLevel
open DerivedPatching.TaylorWilesLevel
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {q N : ℕ} {F : Fld} [NumberField F]

theorem lev_core (hC : G.DiscreteLogarithmsExist) (h1 : A.GaloisLevelExists) (h2 : A.LiftGivesLevelQuotient) (hS : PGLTwoSystemExists) (hf : A1f) (hx : B.ComplexProFree) (hp : B.PrimaryPartLocalisation)
    (hl : B.Low) (hF : G.FrmEx) {B U D} {T : Finset (Ideal Zb)} {R τ ζ cU ϖ a₀ g δ} {Rv : T → CompleteNoetherianLocalAlgebra E} {ρv}
    {Ri : CompleteNoetherianLocalAlgebra E} {f} {x : Fin g → Ri.R} {R₀ : CompleteNoetherianLocalAlgebra E} {r₀} {J : Bool → ∀ P, Ideal (Rv P).R}
    {Y₀ : PGL2IwahoriSystem (OE E) D 1 (HeckePolynomialComparisonPlaces l F B U) ϖ} {Da : AdjointTraceZero₂ E F (red R)} (hsu : WeightZeroSetup F B U D T E R τ ζ cU ϖ a₀)
    (hT2 : T2 F B U D R δ E) (hq : q ≤ g + 3 * finrank ℚ (kp F)) (hLo : AreUniversalLocalLifts F (red R) Rv ρv)
    (hCut : Cut F (red R) τ ζ ρv J) (hCop : IsCop Rv g Ri f x) (hUn : UnG F T (red R) emptyPrimeFamily 0 R₀ r₀)
    {Q : TaylorWilesData F E q} {e : Ideal Zb → sl2 Da.k} {lg : ∀ i, TameTaylorWilesSystems.Fv (Q.w i) → ZMod (l ^ N)} {B' : Finset ℕ}
    (hIn : Q.In T (red R) N) (hc : ∀ i, ModularityOverCMFields.Cmp l F B U (Q.P i)) (hPrj : Da.Prj Q.P e)
    (h3 : finrank Da.k (Submodule.span Da.k (GreenbergWilesCohomology.DualSelmerCocycles₃ F Da.a' T (Finset.univ.image Q.P) fun P => Da.B (e P))) ≤ 3)
    (hcmp : ∀ P, Off B' P → Spl F P → ModularityOverCMFields.Cmp l F B U P)
    (g1 : ∀ i x y, Valued.v x = 1 → Valued.v y = 1 → lg i (x * y) = lg i x + lg i y)
    (g2 : ∀ i x, Valued.v (x - 1) < 1 → lg i x = 0)
    (g3 : ∀ i, ∃ τ, TameTaylorWilesSystems.GeneratesProLInertia l F (Q.P i) τ ∧ lg i (TameTaylorWilesSystems.rc (Q.w i) (Q.P i) τ) = 1) :
    ∃ (L : Lw Ri R₀ (fun k => loI f (J k)) q (4 * T.card) δ N (HeckePolynomialComparisonPlaces l F B U) fun j =>
        Nat.card (PrimaryPart (residualSystemMaximalIdeal (RingHom.id _) a₀) (Y₀.H (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ 1) j))) (Z : Set (HeckePolynomialComparisonPlaces l F B U)),
      IsAdmissibleLevel Y₀ a₀ ρv f r₀ L Z := by
  have hok : Q.Ok (HeckePolynomialComparisonPlaces l F B U) (red R) N := taylorWiles_admissible_comparison_places hsu.bs.1 hsu.lv (exists_conjugation_of_base_field hsu.bs) hIn.1 hc
  have hi := hok.inj
  have hqi : Function.Injective Q.w := hi.comp Sum.inl_injective
  have hD : ∀ i, Q.w i ∉ D ∧ Q.w' i ∉ D := fun i =>
    ⟨not_D hsu.und (hok.mem i).1, not_D hsu.und (hok.mem i).2⟩
  have hL5 : ModularityOverCMFields.LargeUnramifiedSplitPrime 5 l F := largeUnramifiedSplitPrime_mono (by norm_num) hsu.lrg
  have fd := hsu.residualCondition.fd
  have tm1 : Tm (Q.lev D) (TaylorWilesLevel.cc D 1 Q lg) ϖ :=
    tame_characters_taylorWiles_level hi (fun _ _ => ⟨rfl, fun _ _ _ _ => (mul_one _).symm, fun _ _ => rfl⟩) hsu.tame.2 g1 g2
  have tmF : Tm (Q.lev D) (TaylorWilesLevel.cc D cU Q lg) ϖ := tame_characters_taylorWiles_level hi hsu.tame.1 hsu.tame.2 g1 g2
  have ch1 : Q.Ch N D (HeckePolynomialComparisonPlaces l F B U) (red R) 1 (TaylorWilesLevel.cc D 1 Q lg) (aa Q a₀) :=
    taylorWiles_level_characters hi hD (fun _ _ _ _ => one_pow _) (Or.inl fun _ _ _ _ => rfl) hsu.trc
  have chF : Q.Ch N D (HeckePolynomialComparisonPlaces l F B U) (red R) cU (TaylorWilesLevel.cc D cU Q lg) (aa Q a₀) :=
    taylorWiles_level_characters hi hD hsu.ord (Or.inr (alt_U hC hsu)) hsu.trc
  have tm : ∀ k : Bool, Tm (Q.lev D) (TaylorWilesLevel.cc D (if k then 1 else cU) Q lg) ϖ := fun k => by
    cases k <;> simpa
  have ch : ∀ k : Bool, Q.Ch N D (HeckePolynomialComparisonPlaces l F B U) (red R) (if k then 1 else cU) (TaylorWilesLevel.cc D (if k then 1 else cU) Q lg)
      (aa Q a₀) := fun k => by cases k <;> simpa
  have chT : Q.Ch N D (HeckePolynomialComparisonPlaces l F B U) (red R) 1 (TaylorWilesLevel.cc D (if true = true then 1 else cU) Q lg) (aa Q a₀) := by
    simpa using ch1
  have hDg : Dgn Q N (TaylorWilesLevel.cc D 1 Q lg) := fun i => ⟨tm1.1 _ (by simp [TaylorWilesData.lev]), by
    obtain ⟨t, ht, h⟩ := g3 i
    exact ⟨t, ht, by rw [TaylorWilesLevel.cc, if_neg (hD i).1, c0_at hqi, h]; rfl⟩⟩
  obtain ⟨L0⟩ := h1 l E F T (red R) (HeckePolynomialComparisonPlaces l F B U) q N g Q (TaylorWilesLevel.cc D 1 Q lg) Rv ρv Ri f x R₀ r₀ Da e hsu.residualCondition hIn hPrj h3 hq
    (fun w hw P o => (hsu.cov P o.1).2 ⟨(hw P o).2.1, (hw P o).2.2.1⟩)
    ⟨B', fun w P o h s => mem_heckePolynomialComparisonPlaces hsu.bs.1 hsu.lv o (hcmp P h s)⟩ hDg ch1.atQ hLo hCop hUn
  have Y : ∀ k : Bool, PGL2IwahoriSystem (DiamondGroupRing E q N) (Q.lev D) (TaylorWilesLevel.cc D (if k then 1 else cU) Q lg) (HeckePolynomialComparisonPlaces l F B U) ϖ :=
    fun k => (hS F (DiamondGroupRing E q N) (Q.lev D) _ _ ϖ (tm k)).some
  have hmx : (residualSystemMaximalIdeal (aug E q N).toRingHom (aa Q a₀)).IsMaximal :=
    residualSystemMaximalIdeal_isMaximal _ (fun o => ⟨algebraMap _ _ o, (aug E q N).commutes o⟩) _
  have := noeth_gr (q := q) (N := N) fd
  have hsub : Q.off (HeckePolynomialComparisonPlaces l F B U) ⊆ HeckePolynomialComparisonPlaces l F B U := fun _ h => h.1
  have hlow := fun r (hr : r ≤ N + 1) j => hl l E F D (HeckePolynomialComparisonPlaces l F B U) ϖ q N r Q (red R) _ a₀ (aa Q a₀) Y₀ (Y true) j fd
    hsu.bs hL5 hr (fun w hw => ⟨not_D hsu.und hw, fun P o => (hw P o).2.2.1⟩) hok (tm true) chT hsu.residualCondition.det hsu.trc
  have hrk : ∀ j, Finite ((Y true).cx.LocalizedQuotientCohomology (residualSystemMaximalIdeal (aug E q N).toRingHom (aa Q a₀))
        (Ideal.span (Set.range fun i => iot hsub (sc _ (gn E q N i)) - 1) ⊔ maximalIdealExtension₂ E (MvPolynomial (HeckePolynomialComparisonPlaces l F B U) (DiamondGroupRing E q N))) j) ∧
      Nat.card ((Y true).cx.LocalizedQuotientCohomology (residualSystemMaximalIdeal (aug E q N).toRingHom (aa Q a₀))
        (Ideal.span (Set.range fun i => iot hsub (sc _ (gn E q N i)) - 1) ⊔ maximalIdealExtension₂ E (MvPolynomial (HeckePolynomialComparisonPlaces l F B U) (DiamondGroupRing E q N))) j) =
      Nat.card (PrimaryPart (residualSystemMaximalIdeal (RingHom.id _) a₀) (Y₀.H (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ 1) j)) := fun j => by
    have h := eq_annihilator_primaryPart hx hp hf fd hsu.bs hL5 (Y true) (aa Q a₀) (r := 1)
      (le_sup_right : _ ≤ Ideal.span (Set.range fun i => gn E q N i - 1) ⊔ maximalIdealExtension₂ E (DiamondGroupRing E q N) ^ 1) j
    rw [map_augmentation_ideal_eq_span_sup hsub, pow_one] at h
    obtain ⟨e', -⟩ := hlow 1 (by omega) j
    exact ⟨h.1, h.2.1.trans (Nat.card_congr e'.toEquiv)⟩
  have hann : ∀ y ∈ supported (OE E) {w : HeckePolynomialComparisonPlaces l F B U | w.1 ∉ Q.off (HeckePolynomialComparisonPlaces l F B U)}ᶜ, ∀ j, ∀ r ≤ N,
      iot hsub (aeval (eta (E := E) (q := q) (N := N) (Q.off (HeckePolynomialComparisonPlaces l F B U))) y) ∈
        (Y true).cx.Ann (residualSystemMaximalIdeal (aug E q N).toRingHom (aa Q a₀))
          (Ideal.span (Set.range fun i => iot hsub (sc _ (gn E q N i)) - 1) ⊔
            maximalIdealExtension₂ E (MvPolynomial (HeckePolynomialComparisonPlaces l F B U) (DiamondGroupRing E q N)) ^ r) j ↔
      y ∈ Y₀.PrimaryCohomologyAnnihilator₂ (residualSystemMaximalIdeal (RingHom.id _) a₀) (OE E ⧸ maximalIdealExtension₂ E (OE E) ^ r) j := fun y hy j r hr => by
    have hy' : y ∈ supported (OE E) {w : HeckePolynomialComparisonPlaces l F B U | w.1 ∈ Q.off (HeckePolynomialComparisonPlaces l F B U)} := by
      rwa [show {w : HeckePolynomialComparisonPlaces l F B U | w.1 ∉ Q.off (HeckePolynomialComparisonPlaces l F B U)}ᶜ = {w | w.1 ∈ Q.off (HeckePolynomialComparisonPlaces l F B U)} from
        Set.ext fun _ => not_not] at hy
    have h := (eq_annihilator_primaryPart hx hp hf fd hsu.bs hL5 (Y true) (aa Q a₀) (r := r)
      (le_sup_right : _ ≤ Ideal.span (Set.range fun i => gn E q N i - 1) ⊔ maximalIdealExtension₂ E (DiamondGroupRing E q N) ^ r) j).2.2
    rw [map_augmentation_ideal_eq_span_sup hsub] at h
    obtain ⟨e', he'⟩ := hlow r (by omega) j
    rw [h, iot_aeval_eta hsub hy']
    exact ann_low e' he' hy'
  have hloc : ∀ t, iot hsub t ∈ residualSystemMaximalIdeal (aug E q N).toRingHom (aa Q a₀) ↔ L0.κ t ∈ maximalIdeal L0.RN.R :=
    rename_mem_residualSystemMaximalIdeal_iff L0.κ (aa Q a₀) (Set.inclusion hsub) (residue_group_generator_sub_one_mem L0) fun w => by
      rw [Set.inclusion, aa_eq_of_mem_off w.2]; exact res_X L0 w (hsu.trc ⟨w.1, w.2.1⟩)
  have hpf : ∀ k, (Y k).cx.HasProductTerms (C : DiamondGroupRing E q N →+* MvPolynomial (HeckePolynomialComparisonPlaces l F B U) (DiamondGroupRing E q N)) := fun k =>
    (hx F (DiamondGroupRing E q N) (Q.lev D) _ _ ϖ (Y k)).1
  have heq : (Y true).cx.Eqv (Y false).cx (maximalIdealExtension₂ E (MvPolynomial (HeckePolynomialComparisonPlaces l F B U) (DiamondGroupRing E q N))) := by
    have := (hx F (DiamondGroupRing E q N) (Q.lev D) _ _ ϖ (Y true)).2.2 _ (Y false) (maximalIdealExtension₂ E (DiamondGroupRing E q N)) (tm true) (tm false)
      (fun w _ y hy => by simpa using cc_diff hsu.ord w y hy)
    rwa [lam_C] at this
  refine ⟨{ T₀ := MvPolynomial (Q.off (HeckePolynomialComparisonPlaces l F B U)) (DiamondGroupRing E q N)
            T := MvPolynomial (HeckePolynomialComparisonPlaces l F B U) (DiamondGroupRing E q N)
            ι := iot hsub
            s := sc _
            𝔪 := residualSystemMaximalIdeal (aug E q N).toRingHom (aa Q a₀)
            mx := hmx
            C := fun k => (Y k).cx
            η := eta _
            RN := L0.RN
            κ := L0.κ
            p := L0.p
            a := L0.a
            pf := fun k j => by
              obtain ⟨ι', u, hu⟩ := hpf k j
              refine ⟨ι', u, fun a v => ?_⟩
              have h := hu a v
              rw [← iot_sc_eq_C hsub a] at h
              exact h
            eqv := by exact heq
            loc := by ext t; exact hloc t
            dn := by exact L0.dn
            ps := by exact L0.ps
            as := by exact L0.as
            ker := by exact L0.ker
            rk := by exact hrk
            gal := by
              exact fun k => gal_k hx hp hf h2 hsu hT2 hL5 L0 k hok hIn hDg ch1.atQ hLo hCut
                (fun i => (hD i).1) (tm k) (ch k) (Y k) }, {w | w.1 ∉ Q.off (HeckePolynomialComparisonPlaces l F B U)}, ?_⟩
  exact { far := fun w hw => far_w hC hsu.bs hok (fun i => (hc i).2.2.1) w.2 hw
          tr := fun w hw P φ o hφ => by
            have h : w.1 ∈ Q.off (HeckePolynomialComparisonPlaces l F B U) := not_not.1 hw
            show L0.a (L0.κ (eta _ w)) = _
            rw [TaylorWilesLevel.eta, dif_pos h]
            exact tr_w L0 ⟨w.1, h⟩ o hφ
          ann := hann
          lc := lc_w hF hsu.bs.1.1.fd fd hsu.residualCondition.reps.1 L0 }
end DerivedPatching.U.UnramifiedTowerLevel

open DerivedPatching DerivedPatching.U DerivedPatching.TaylorWilesLevel DerivedPatching.U.UnramifiedTowerLevel in
theorem DerivedPatching.U.A.levelComparison_of_pglTwoSystemExists (hT : DerivedPatching.G.TaylorWilesDataExist₄) (hA : DerivedPatching.G.EnA) (hB : DerivedPatching.U.G.AdjointResidualImageProperty) (hC : DerivedPatching.G.DiscreteLogarithmsExist) (h1 : DerivedPatching.A.GaloisLevelExists) (h2 : DerivedPatching.U.A.LiftGivesLevelQuotient)
    (hS : DerivedPatching.PGLTwoSystemExists) (hf : DerivedPatching.U.A1f) (hx : DerivedPatching.B.ComplexProFree) (hp : DerivedPatching.B.PrimaryPartLocalisation) (hl : DerivedPatching.U.B.Low) (hF : DerivedPatching.G.FrmEx) : DerivedPatching.U.A.Lev := by
  intro l _ E F _ B U D T R τ ζ cU ϖ a₀ q N g δ Rv ρv Ri f x R₀ r₀ J Y₀ Da hsu hT2 hfin hrk hq hLo hCut hCop hUn
  obtain ⟨Q, e, lg, B', hIn, hc, hPrj, h3, hcmp, g1, g2, g3⟩ := DerivedPatching.U.UnramifiedTowerLevel.dat_ex (N := N) hT hA hB hC hsu Da hfin hrk
  exact DerivedPatching.U.UnramifiedTowerLevel.lev_core hC h1 h2 hS hf hx hp hl hF hsu hT2 hq hLo hCut hCop hUn hIn hc hPrj h3 hcmp g1 g2 g3

end
end
