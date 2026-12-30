import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.LiftingWithBounds
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.GoodModelTransport
import Gln.Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.Main
import Gln.Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.RationalEndomorphisms
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.LocalPointsDefs
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp Hecke)
open PolarisedDeformation (pt Sph HasIwahoriFixedVector UnramifiedWithFrobeniusCharpoly Lrg kp Spl c1)
open AutomorphicTensorProduct (Isob CF cf satI WBC IsWeakAutomorphicInduction)
open BaseChangeAndInduction (ipI)
open CMBaseChange (IsTemperedAlmostEverywhere₃)
open TotallyRealModularity (hp2 pl IsEllipticCurveGaloisRep SphericalWithParameterAt WeightTwoMatchingOverCM sI sE PotentialModularityGaloisCM HasIrreducibleReduction)
noncomputable section
namespace ModularityOverCMFields
def WeightZeroOrTowerImplication : Prop := ∀ (K : Fld) [NumberField K] [IsCMField K] (A : Isob K), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.rank A = 2 →
  (∀ᶠ v in cofinite, (satI A v).prod = 1) → (∀ w, ∀ x ∈ TotallyRealFunctoriality.coI A w, x = (1, 0) ∨ x = (-1, 0)) →
  ∀ w, TotallyRealFunctoriality.coI A w = {(1, 0), (-1, 0)}
def WtC : Prop := ∀ (k K : Fld) [NumberField k] [IsCMField k] [NumberField K] [IsCMField K] (h : k ≤ K) (A : Isob k)
  (A' : Isob K), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' →
  (WBC h A A' → (∀ w, ∀ x ∈ TotallyRealFunctoriality.coI A w, x = (1, 0) ∨ x = (-1, 0)) → ∀ w, ∀ x ∈ TotallyRealFunctoriality.coI A' w, x = (1, 0) ∨ x = (-1, 0)) ∧
  (IsWeakAutomorphicInduction h A' A → (∀ w, ∀ x ∈ TotallyRealFunctoriality.coI A' w, x = (1, 0) ∨ x = (-1, 0)) → ∀ w, ∀ x ∈ TotallyRealFunctoriality.coI A w, x = (1, 0) ∨ x = (-1, 0))
def SphericalBaseChangeExactCM : Prop := ∀ (k K : Fld) [NumberField k] [IsCMField k] [NumberField K] [IsCMField K] (h : k ≤ K) (A : Isob k)
  (A' : Isob K), AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → AutomorphicTensorProduct.rank A = 2 → WBC h A A' → ∀ P hP,
  (AutomorphicTensorProduct.SphI A (pt k P hP).v → AutomorphicTensorProduct.SphI A' (pt K P hP).v) ∧ (loc k P ≤ Gal K →
    (AutomorphicTensorProduct.SphI A' (pt K P hP).v → AutomorphicTensorProduct.SphI A (pt k P hP).v) ∧ (AutomorphicTensorProduct.SphI A (pt k P hP).v → sI A' P hP = sI A P hP))
def Seed : Prop := ∀ (l : ℕ) [Fact l.Prime] (F M : Fld) [NumberField F] (ι : Ql l ≃+* ℂ) θ σ (T : Rep 2 (Ol l)),
  IsDihedralCMDatum F M θ σ T → Irr (Gal F) (red T) →
  ∃ π : Cusp F (Fin 2), W0 π ∧ ∀ P hP, Sph π P ∧ ((l : Zb) ∉ P → UnramifiedWithFrobeniusCharpoly ι F P T (hp2 π P hP))
def SeedOf : Prop := TotallyRealModularity.CentralCharacterFromSatake → TotallyRealModularity.CuspCM → WeightZeroOrTowerImplication → WtC → Seed
def Chain : Prop := ∃ C : ℕ, ∀ (l l' : ℕ) [Fact l.Prime] [Fact l'.Prime] (F : Fld) [NumberField F] (U : Set (Ideal Zb))
  (R : Rep 2 (Ol l)) (S : Rep 2 (Ol l')) (ι : Ql l ≃+* ℂ), LiftingChainData C F U R S → ∃ π : Cusp F (Fin 2), Lev U π ∧
    Irr (Gal F) (red R) ∧ ∀ P hP, Cmp l F {l'} U P → UnramifiedWithFrobeniusCharpoly ι F P R (hp2 π P hP)
def ChainOf : Prop := Lift' → WeightZeroTempered → Seed → ImIrr → Chain
section
variable (F : Fld) [NumberField F] (good : TotallyRealModularity.Pl F → Prop) (s : TotallyRealModularity.Pl F → Multiset ℂ)
def PotentialModularitySplitPlaces₂ : Prop := ∀ Z : Finset (Ideal Zb), (∀ P ∈ Z, ∃ hP, good (pl F P hP)) →
  ∃ (K : Fld) (_ : NumberField K) (_ : IsCMField K) (π : Cusp K (Fin 2)) (B : Finset ℕ), F ≤ K ∧ W0 π ∧
    (∀ P hP, Off B P → Dec P ≤ Gal K → SphericalWithParameterAt F s π P hP) ∧
    ∀ P ∈ Z, ∀ g ∈ Gal F, loc F (g • P) ≤ Gal K ∧ ∀ hP, SphericalWithParameterAt F s π (g • P) hP
def ModularAtGoodPlaces : Prop := ∃ π : Cusp F (Fin 2), W0 π ∧ ∀ P hP, good (pl F P hP) → SphericalWithParameterAt F s π P hP
end
def ForallCMSatakeData (p : ∀ (F : Fld) [NumberField F], (TotallyRealModularity.Pl F → Prop) → (TotallyRealModularity.Pl F → Multiset ℂ) → Prop) : Prop :=
  ∀ (F : Fld) [NumberField F] [IsCMField F] good s, (∀ᶠ v in cofinite, good v) → p F good s
def PotentialModularityGaloisCMField : Prop := ForallCMSatakeData fun F _ good s =>
  ∀ (l : ℕ) [Fact l.Prime] ι (R : Rep 2 (Ol l)), HasIrreducibleReduction F s ι R → PotentialModularitySplitPlaces₂ F good s → PotentialModularityGaloisCM F good s
def PotentialModularityGaloisImplication : Prop := TotallyRealModularity.ChebotarevDegreeOne₂ → TotallyRealModularity.CuspCM → TotallyRealModularity.BaseChangeInductionTraces → TotallyRealFunctoriality.WeakBaseChangeRealOrCM → WeightZeroOrTowerImplication → WtC → SphericalBaseChangeExactCM → PotentialModularityGaloisCMField
def EGc : Prop := ForallCMSatakeData fun F _ good s => (∀ᶠ v in cofinite, (s v).prod = 1) → PotentialModularityGaloisCM F good s → ModularAtGoodPlaces F good s
def EGcOf : Prop := TotallyRealFunctoriality.WeakInductionRealOrCM → TotallyRealFunctoriality.WeakBaseChangeRealOrCM → CyclicBaseChange.Adj → CyclicBaseChange.BcF → TotallyRealModularity.TrEq → TotallyRealModularity.BaseChangeInductionTraces → TotallyRealModularity.CentralCharacterFromSatake → WeightZeroOrTowerImplication → WtC → SphericalBaseChangeExactCM → EGc
def AllK (p : ∀ (K : Fld) [NumberField K], WeierstrassCurve K → Prop) : Prop :=
  ∀ (K : Fld) [NumberField K] [IsCMField K] (W : WeierstrassCurve K) [W.IsElliptic],
    HasUniformlyBigImage K (W.map (algebraMap K Qb)) → p K W
def ModularAtConjugateGoodPlaces : Prop := AllK fun K _ W => ∃ π : Cusp K (Fin 2), W0 π ∧ ∀ P hP, IsGoodAtConjugatePlaces W P → SphericalWithParameterAt K (sE W) π P hP
def Mod2Of : Prop := TotallyRealModularity.GoodModelsExist → Setup → Chain → PotentialModularityGaloisCMField → EGc → ModularAtConjugateGoodPlaces
def MatchingExtendsToAllGoodPlaces : Prop := AllK fun K _ W => ∀ π : Cusp K (Fin 2), W0 π → (∀ P hP, IsGoodAtConjugatePlaces W P → SphericalWithParameterAt K (sE W) π P hP) →
  ∀ P hP, TotallyRealModularity.Good W (pl K P hP) → SphericalWithParameterAt K (sE W) π P hP
def Loc4Of : Prop := LGp → MatchingExtendsToAllGoodPlaces
def IsIsobaricModular (K : Fld) [NumberField K] (W : WeierstrassCurve K) (A : Isob K) : Prop := AutomorphicTensorProduct.Unit A ∧ AutomorphicTensorProduct.rank A = 2 ∧
  (∀ φ, BaseChangeAndInduction.isobaricInfinitesimalCharacter A φ = {1 / 2, -1 / 2}) ∧
  ∀ P hP, TotallyRealModularity.Good W (pl K P hP) → AutomorphicTensorProduct.SphI A (pt K P hP).v ∧ sI A P hP = sE W (pl K P hP)
def IsobaricModularityOverCMFields : Prop := ∀ (K : Fld) [NumberField K] [IsCMField K] (W : WeierstrassCurve K) [W.IsElliptic], ∃ A, IsIsobaricModular K W A
def ModFOf : Prop := TotallyRealModularity.X.CMCriterionAlgClosure → EllipticTateModule.UnitaryHeckeCharacterCM.T.CMAssemblyOverSubfield → BigImageTrichotomyCM → ModularAtConjugateGoodPlaces → MatchingExtendsToAllGoodPlaces → IsobaricModularityOverCMFields
def EllipticModularityOverCMFields : Prop := ∀ (K : Type) [Field K] [NumberField K] [IsCMField K] (W : WeierstrassCurve K) [W.IsElliptic],
  EllipticTateModule.IsModular W ∧ TotallyRealModularity.HasseWeil W
def ModTOf : Prop := EllipticTateModule.UnitaryHeckeCharacterCM.T.PartialLFunctionEntire → IsobaricModularityOverCMFields → EllipticModularityOverCMFields
def STc : Prop := ∀ (K : Type) [Field K] [NumberField K] [IsCMField K] (W : WeierstrassCurve K) [W.IsElliptic],
  IsCuspModular W → ¬ TotallyRealModularity.IsOfCMType W → TotallyRealModularity.SatoTate W
def SatoTateCMFieldImplication : Prop := CyclicBaseChange.SatoTateGL2 → CyclicBaseChange.PrimeIdeal → TotallyRealModularity.GoodModelsExist → TotallyRealModularity.Quad → STc
def TwoCharactersForceCM : Prop := ∀ (K : Type) [Field K] [NumberField K] [IsCMField K] (W : WeierstrassCurve K) [W.IsElliptic],
  TwoChars W → EllipticTateModule.HasComplexMultiplication₂ W
def MainOf : Prop := EllipticModularityOverCMFields → STc → Main ∧ (TotallyRealModularity.SerreCMCriterion → TwoCharactersForceCM → ModularityOverCMViaEndomorphismRing)
end ModularityOverCMFields
end
end
section
open scoped Classical
open NumberField Filter Topology Polynomial
noncomputable section
namespace ModularityOverCMFields
namespace RankTwoSumDichotomy
open TotallyRealModularity TotallyRealModularity.SatoTateDeduction
variable {K : Type} [Field K] [NumberField K]

theorem inf_count {n : ℕ} {φ : RamanujanSelberg.G K n → ℂ} {τ : K →+* ℂ} {l : Multiset ℂ} (h : RamanujanSelberg.HasInfinitesimalCharacter τ φ l) :
    Multiset.card l = n := by
  by_cases hr : (InfinitePlace.mk τ).IsReal
  · exact (h.1 (InfinitePlace.Completion.ringEquivRealOfIsReal hr)).1
  · have hc := InfinitePlace.not_isReal_iff_isComplex.1 hr
    have hc0 : Continuous (InfinitePlace.Completion.ringEquivComplexOfIsComplex hc) :=
      (InfinitePlace.Completion.isometry_extensionEmbedding _).continuous
    have hv : ∀ x : K, InfinitePlace.Completion.ringEquivComplexOfIsComplex hc
        (algebraMap K (InfinitePlace.mk τ).Completion x) = (InfinitePlace.mk τ).embedding x := fun x =>
      InfinitePlace.Completion.extensionEmbedding_coe _ _
    rcases InfinitePlace.embedding_mk_eq τ with h1 | h1
    · exact (h.2 _ hc0 fun x => by rw [hv, h1]).1
    · refine (h.2 ((InfinitePlace.Completion.ringEquivComplexOfIsComplex hc).trans
        Complex.conjAe.toRingEquiv) (Complex.continuous_conj.comp hc0) fun x => ?_).1
      simp [h1, ComplexEmbedding.conjugate_coe_eq]

theorem sat_zero {S : RamanujanSelberg.RealIsobaricSum K} (hu : S.Unitary) {v : RamanujanSelberg.Pl K} {a : Multiset ℂ} (h : S.HasIsobaricSatakeParameters v a) :
    ∃ b : Fin S.r → Multiset ℂ, (∀ i, RamanujanSelberg.Sat v (S.f i).φ (b i)) ∧ a = ∑ i, b i := by
  obtain ⟨b, hb, rfl⟩ := h
  refine ⟨b, hb, Finset.sum_congr rfl fun i _ => ?_⟩
  rw [hu i]
  simp

theorem inf_zero {S : RamanujanSelberg.RealIsobaricSum K} (hu : S.Unitary) {τ : K →+* ℂ} {a : Multiset ℂ} (h : S.HasIsobaricInfinitesimalCharacter τ a) :
    ∃ b : Fin S.r → Multiset ℂ, (∀ i, RamanujanSelberg.HasInfinitesimalCharacter τ (S.f i).φ (b i)) ∧ a = ∑ i, b i := by
  obtain ⟨b, hb, rfl⟩ := h
  refine ⟨b, hb, Finset.sum_congr rfl fun i _ => ?_⟩
  rw [hu i]
  simp

theorem r_two (S : RamanujanSelberg.RealIsobaricSum K) (h : S.rank = 2) : S.r = 1 ∨ S.r = 2 := by
  have h1 : S.r ≤ S.rank := by
    have : ∑ _i : Fin S.r, 1 ≤ ∑ i, (S.f i).n := Finset.sum_le_sum fun i _ => (S.f i).pos
    simpa [RamanujanSelberg.RealIsobaricSum.rank] using this
  have h0 : S.r ≠ 0 := by
    intro h0
    obtain ⟨r, f, x⟩ := S
    dsimp only at h0
    subst h0
    simp [RamanujanSelberg.RealIsobaricSum.rank] at h
  omega

theorem split {W : WeierstrassCurve K} (h : EllipticTateModule.IsModular W) : IsCuspModular W ∨ TwoChars W := by
  obtain ⟨S, hr, hu, hi, hs⟩ := h
  rcases r_two S hr with h1 | h1
  · obtain ⟨r, f, x⟩ := S
    dsimp only at h1
    subst h1
    refine Or.inl ⟨f 0, by simpa [RamanujanSelberg.RealIsobaricSum.rank] using hr, fun τ => ?_, fun v hv => ?_⟩
    · obtain ⟨b, hb, he⟩ := inf_zero hu (hi τ)
      rw [Fin.sum_univ_one] at he
      rw [he]
      exact hb 0
    · obtain ⟨α, β, hsat, hab, ha⟩ := hs v hv
      obtain ⟨b, hb, he⟩ := sat_zero hu hsat
      rw [Fin.sum_univ_one] at he
      exact ⟨α, β, by rw [he]; exact hb 0, hab, ha⟩
  · obtain ⟨r, f, x⟩ := S
    dsimp only at h1
    subst h1
    have hn : (f 0).n + (f 1).n = 2 := by simpa [RamanujanSelberg.RealIsobaricSum.rank, Fin.sum_univ_two] using hr
    have p0 := (f 0).pos
    have p1 := (f 1).pos
    have h0 : (f 0).n = 1 := by omega
    have h2 : (f 1).n = 1 := by omega
    refine Or.inr ⟨f 0, f 1, h0, h2, fun τ => ?_, fun v hv => ?_⟩
    · obtain ⟨b, hb, he⟩ := inf_zero hu (hi τ)
      rw [Fin.sum_univ_two] at he
      obtain ⟨s, hs0⟩ := Multiset.card_eq_one.1 ((inf_count (hb 0)).trans h0)
      obtain ⟨t, ht0⟩ := Multiset.card_eq_one.1 ((inf_count (hb 1)).trans h2)
      refine ⟨s, t, hs0 ▸ hb 0, ht0 ▸ hb 1, ?_⟩
      rw [he, hs0, ht0]
      rfl
    · obtain ⟨α, β, hsat, hab, ha⟩ := hs v hv
      obtain ⟨b, hb, he⟩ := sat_zero hu hsat
      rw [Fin.sum_univ_two] at he
      obtain ⟨s, hs0⟩ := Multiset.card_eq_one.1 ((hb 0).1.trans h0)
      obtain ⟨t, ht0⟩ := Multiset.card_eq_one.1 ((hb 1).1.trans h2)
      rw [hs0, ht0] at he
      have e1 := congrArg Multiset.sum he
      have e2 := congrArg Multiset.prod he
      simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton, Multiset.prod_cons,
        Multiset.prod_singleton, Multiset.sum_add, Multiset.prod_add] at e1 e2
      exact ⟨s, t, hs0 ▸ hb 0, ht0 ▸ hb 1, by rw [← e2, hab], by rw [← e1, ha]⟩

theorem frobeniusRoots_eq_satake_pair {W : WeierstrassCurve K} {v : RamanujanSelberg.Pl K} {α β : ℂ} (hab : α * β = 1)
    (ha : ((√(TotallyRealModularity.q v) : ℝ) : ℂ) * (α + β) = TotallyRealModularity.a W v) : TotallyRealModularity.sE W v = {α, β} := by
  have hq : ((√(TotallyRealModularity.q v) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by exact_mod_cast q_pos v))
  have ht : (TotallyRealModularity.a W v : ℂ) / (√(TotallyRealModularity.q v) : ℝ) = α + β := by
    rw [← ha, mul_div_cancel_left₀ _ hq]
  have hp : (X ^ 2 - C (α + β) * X + 1 : ℂ[X]) = (X - C α) * (X - C β) := by
    have h1 : (1 : ℂ[X]) = C α * C β := by rw [← C_mul, hab, C_1]
    rw [h1, C_add]
    ring
  rw [TotallyRealModularity.sE, ht, hp, roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)), roots_X_sub_C,
    roots_X_sub_C]
  rfl
end RankTwoSumDichotomy
open RankTwoSumDichotomy TotallyRealModularity TotallyRealModularity.SatoTateDeduction

theorem satoTate_cmField_implication (hDn : RamanujanSelberg.Dn) : SatoTateCMFieldImplication := by
  intro hST hPI hGM hQ F _ _ _ W _ hM hCM
  obtain ⟨f, hn, hinf, hs⟩ := hM
  have hsat : ∀ v, Good W v → RamanujanSelberg.Sat v f.φ (sE W v) := fun v hv => by
    obtain ⟨α, β, h1, h2, h3⟩ := hs v hv
    rwa [frobeniusRoots_eq_satake_pair h2 h3]
  have hg : ∀ᶠ v in cofinite, Good W v := (hGM F W).2
  have hU : CyclicBaseChange.Unr f := hg.mono fun v hv => ⟨_, hsat v hv⟩
  have hτ : ∃ τ s t, RamanujanSelberg.HasInfinitesimalCharacter (τ : F →+* ℂ) f.φ {s, t} ∧ s ≠ t :=
    ⟨(Classical.arbitrary (InfinitePlace F)).embedding, 1 / 2, -1 / 2, hinf _, by norm_num⟩
  have hfull := (hST F (Or.inr inferInstance) f hn hU (not_dihedral_of_not_cmType hDn hQ hsat hg hCM) hτ).2.2
  intro x y hx hxy hy
  have hd := hfull 1 (cenOrd hsat hg) 1 (by norm_num) x y hx hxy hy
  have hd2 := hd.comp tendsto_natCast_atTop_atTop
  have hD := den_top hPI F
  have hB : {v : Pl F | ¬ Good W v}.Finite := Filter.eventually_cofinite.1 hg
  rw [Nat.cast_one, inv_one, one_mul] at hd2
  refine tend_aux (N := fun X : ℕ => ({v : Pl F | q v ≤ X ∧ ∃ α β, RamanujanSelberg.Sat v f.φ {α, β} ∧ α * β = (1 : ℂ) ^ 2 ∧
    ∃ t ∈ Set.Icc x y, α + β = 1 * ((t : ℝ) : ℂ)}.ncard : ℝ)) (B := ({v : Pl F | ¬ Good W v}.ncard : ℝ)) hD ?_ ?_
  · refine hd2.congr fun X => ?_
    simp only [Function.comp, q_le]
  · filter_upwards [hD.eventually_gt_atTop 0] with X hX
    have hfin : {v : Pl F | q v ≤ X}.Finite := Set.finite_of_ncard_pos (by exact_mod_cast hX)
    refine ncard_diff (hfin.subset fun v h => h.1) (hfin.subset fun v h => h.1) hB ?_ ?_
    · rintro v ⟨h1, h2⟩
      by_cases hv : Good W v
      · exact Or.inl ⟨h1, hv, (good_iff hDn hsat hv x y).1 h2⟩
      · exact Or.inr hv
    · rintro v ⟨h1, h2, h3⟩
      exact Or.inl ⟨h1, (good_iff hDn hsat h2 x y).2 h3⟩

theorem mainOf : MainOf := by
  intro hT hS
  refine ⟨fun K _ _ _ W _ => ?_, fun hC h2 K _ _ _ W _ => ?_⟩
  · obtain ⟨h1, h3⟩ := hT K W
    refine ⟨split h1, h3, fun hc ht => ?_⟩
    rcases split h1 with h | h
    · exact hS K W h hc
    · exact absurd h ht
  · obtain ⟨h1, h3⟩ := hT K W
    refine ⟨h1, h3, fun hn => ?_⟩
    have hc : ¬ TotallyRealModularity.IsOfCMType W := fun h => hn (hC K W h)
    rcases split h1 with h | h
    · exact ⟨h, hS K W h hc⟩
    · exact absurd (h2 K W h) hn
end ModularityOverCMFields
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule Polynomial
open scoped Classical Matrix Pointwise
noncomputable section
namespace ModularityOverCMFields.CurveReductionLemmas
def lg (e : Fin 3 → Qb) : WeierstrassCurve Qb :=
  ⟨0, -(e 0 + e 1 + e 2), 0, e 0 * e 1 + e 0 * e 2 + e 1 * e 2, -(e 0 * e 1 * e 2)⟩
def lam (e : Fin 3 → Qb) : Qb := (e 1 - e 0) / (e 2 - e 0)
def cc {e : Fin 3 → Qb} (C : Finset (Pt (lg e))) (a : Qb) : Qb := ∏ T ∈ C.erase 0, (xc T - a)
structure Quo (e e' : Fin 3 → Qb) (C : Finset (Pt (lg e))) (φ : Pt (lg e) →+ Pt (lg e')) : Prop where
  ker : ∀ P, P ∈ C ↔ φ P = 0
  onto : Function.Surjective φ
  rat : ∃ p₁ q₁ p₂ q₂ : MvPolynomial (Fin 2) Qb, {P : Pt (lg e) | ¬ ∃ x y h, P = .some x y h ∧ q₁.eval ![x, y] ≠ 0 ∧
    q₂.eval ![x, y] ≠ 0 ∧ ∃ h', φ P = .some (p₁.eval ![x, y] / q₁.eval ![x, y]) (p₂.eval ![x, y] / q₂.eval ![x, y]) h'}.Finite
  nrm : ∀ P ∉ C, ∀ i, xc (φ P) - e' i = (∏ T ∈ C, (xc (P + T) - e i)) / cc C (e i)
def DistinctRoots (e : Fin 3 → Qb) : Prop := e 0 ≠ e 1 ∧ e 0 ≠ e 2 ∧ e 1 ≠ e 2
def Sub {e : Fin 3 → Qb} (C : Finset (Pt (lg e))) : Prop := 0 ∈ C ∧ (∀ S ∈ C, ∀ T ∈ C, S + T ∈ C) ∧ Odd C.card
def OddOrderSubgroupQuotient : Prop := ∀ (e : Fin 3 → Qb) (C : Finset (Pt (lg e))), DistinctRoots e → Sub C → ∃ e', DistinctRoots e' ∧ ∃ φ, Quo e e' C φ
def Comp : Prop := (∀ (e e' e'' : Fin 3 → Qb) (C : Finset (Pt (lg e))) (C' : Finset (Pt (lg e'))) (D : Finset (Pt (lg e)))
    φ ψ, DistinctRoots e → DistinctRoots e' → Quo e e' C φ → Quo e' e'' C' ψ → (∀ P, P ∈ D ↔ φ P ∈ C') → Quo e e'' D (ψ.comp φ)) ∧
  (∀ (e e' : Fin 3 → Qb) (D : Finset (Pt (lg e))) φ (n : ℕ), DistinctRoots e → Odd n → (∀ P, P ∈ D ↔ n • P = 0) →
    Quo e e' D φ → lam e' = lam e) ∧
  (∀ (e e' : Fin 3 → Qb) (C : Finset (Pt (lg e))) φ, DistinctRoots e → Quo e e' C φ →
    lam e' = lam e ^ C.card * (cc C (e 2) / cc C (e 1)) ^ 2) ∧
  ∀ e e' : Fin 3 → Qb, DistinctRoots e → DistinctRoots e' → lam e = lam e' → ∃ ψ : Pt (lg e') →+ Pt (lg e), Function.Bijective ψ ∧
    ∃ u r : Qb, u ≠ 0 ∧ (∀ i, e i = u ^ 2 * e' i + r) ∧ ∀ x y h, ∃ h', ψ (.some x y h) = .some (u ^ 2 * x + r) (u ^ 3 * y) h'
structure GoodOrdinaryReductionAt (l : ℕ) (O : ValuationSubring Qb) (e : Fin 3 → Qb) : Prop where
  five : l.Prime ∧ 5 ≤ l ∧ O.valuation (l : Qb) < 1
  int : ∀ i, O.valuation (e i) ≤ 1
  unit : ∀ i j, i ≠ j → O.valuation (e i - e j) = 1
  ord : Nat.card {T : Pt (lg e) // l • T = 0 ∧ E1 O.valuation T} = l
def can (l : ℕ) (O : ValuationSubring Qb) (e : Fin 3 → Qb) : Set (Pt (lg e)) := {T | l • T = 0 ∧ E1 O.valuation T}
def Contr : Prop := ∀ (l : ℕ) (O : ValuationSubring Qb) (e e' f f' : Fin 3 → Qb) (D : Finset (Pt (lg e)))
  (D' : Finset (Pt (lg e'))) φ φ', GoodOrdinaryReductionAt l O e → GoodOrdinaryReductionAt l O e' → (↑D = can l O e) → (↑D' = can l O e') → Quo e f D φ →
  Quo e' f' D' φ' → O.valuation (lam e - lam e') ≤ O.valuation (l : Qb) →
  O.valuation (lam f - lam f') ≤ O.valuation (l : Qb) * O.valuation (lam e - lam e')
def Etl : Prop := ∀ (l : ℕ) (O : ValuationSubring Qb) (P : Ideal Zb) (k : Fld) (e f : Fin 3 → Qb) (C : Finset (Pt (lg e))) φ,
  GoodOrdinaryReductionAt l O e → Quo e f C φ → O.valuation (f 0) ≤ 1 → (∀ T ∈ C, l ^ C.card • T = 0) → (∀ T ∈ C, E1 O.valuation T → T = 0) → IsValuationRingOf O P →
  GoodOrdinaryReductionAt l O f ∧ (∀ T, T ∈ can l O e → φ T ∈ can l O f) ∧ O.valuation (lam f ^ C.card - lam e) < 1 ∧
  ((∀ i, e i ∈ k) → Dec P ≤ Gal k → (∀ g ∈ Dec P, ∀ T ∈ C, act (lg e) g T ∈ C) → ∀ g ∈ Dec P, g (lam f) = lam f)
def DecompositionFixedCongruence : Prop := ∀ (l : ℕ) (O : ValuationSubring Qb) (P : Ideal Zb) (k : Fld) (z z' : Qb), l.Prime → P.IsMaximal →
  (l : Zb) ∈ P → IsValuationRingOf O P → Dec P ≤ Gal k → normOfPlaceUnder k P = l → (∀ g ∈ Dec P, g z = z) → (∀ g ∈ Dec P, g z' = z') →
  O.valuation (z - z') < 1 → O.valuation (z - z') ≤ O.valuation (l : Qb)
def GaloisEtaleCyclicSubgroupSystem : Prop := ∀ (K : Type) [Field K] [NumberField K] [IsCMField K] (W : WeierstrassCurve K) [W.IsElliptic], TwoChars W →
  ∃ (e : Fin 3 → Qb) (l : ℕ) (O : ValuationSubring Qb) (P : Ideal Zb) (k : Fld) (C : ℕ → Finset (Pt (lg e))),
    DistinctRoots e ∧ ((∃ f : Pt (lg e) →+ Pt (lg e), RatEnd (lg e) f ∧ ∀ n : ℤ, ∃ T, f T ≠ n • T) → EllipticTateModule.HasComplexMultiplication₂ W) ∧
    GoodOrdinaryReductionAt l O e ∧ P.IsMaximal ∧ (l : Zb) ∈ P ∧ IsValuationRingOf O P ∧ (∀ i, e i ∈ k) ∧ Dec P ≤ Gal k ∧ normOfPlaceUnder k P = l ∧
    ∀ n, (C n).card = l ^ n ∧ Sub (C n) ∧ (∀ T ∈ C n, l ^ n • T = 0) ∧ (∀ T ∈ C n, E1 O.valuation T → T = 0) ∧
      (∀ T, T ∈ C n ↔ ∃ S ∈ C (n + 1), T = l • S) ∧ ∀ g ∈ Dec P, ∀ T ∈ C n, act (lg e) g T ∈ C n
def Crit2Of : Prop := OddOrderSubgroupQuotient → Comp → Contr → Etl → DecompositionFixedCongruence → GaloisEtaleCyclicSubgroupSystem → TwoCharactersForceCM
end ModularityOverCMFields.CurveReductionLemmas
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule Polynomial
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.CurveReductionLemmas.LegendreValuationStep
variable {O : ValuationSubring Qb}

lemma v_lt {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a b : Γ} (ha : a ≤ 1) (hb : b < 1) : a * b < 1 :=
  lt_of_le_of_lt (mul_le_of_le_one_left' ha) hb

lemma v_mem {x : Qb} (h : x ∈ O) : O.valuation x ≤ 1 := (O.valuation_le_one_iff x).2 h

lemma v_int (n : ℤ) : O.valuation (n : Qb) ≤ 1 := v_mem (intCast_mem O n)

lemma v_unit {l : ℕ} (hl : l.Prime) (h1 : O.valuation (l : Qb) < 1) {n : ℤ} (hn : ¬ (l : ℤ) ∣ n) :
    O.valuation (n : Qb) = 1 := by
  obtain ⟨a, b, hab⟩ := ((Nat.prime_iff_prime_int.mp hl).coprime_iff_not_dvd).mpr hn
  by_contra hne
  have hlt : O.valuation (n : Qb) < 1 := lt_of_le_of_ne (v_int n) hne
  have e : (1 : Qb) = a * l + b * n := by exact_mod_cast hab.symm
  have : O.valuation (1 : Qb) < 1 := by
    rw [e]
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [map_mul]; exact v_lt (v_int a) h1
    · rw [map_mul]; exact v_lt (v_int b) hlt
  simp at this

lemma exists_poly {x : Qb} (hx : x ≠ 0) : ∃ p : ℤ[X], aeval x p = 0 ∧ p.coeff 0 ≠ 0 := by
  have ha : IsAlgebraic ℤ x := (IsFractionRing.isAlgebraic_iff ℤ ℚ Qb).2 (Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨p, p0, hp⟩ := ha
  obtain ⟨q, hq, hd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p p0 0
  refine ⟨q, ?_, ?_⟩
  · rw [hq] at hp
    simpa [hx] using hp
  · intro h
    exact hd (by simpa using (X_dvd_iff.2 h))

lemma aeval_mem {x : Qb} (hx : x ∈ O) (q : ℤ[X]) : aeval x q ∈ O := by
  rw [aeval_eq_sum_range]
  exact sum_mem fun i _ => zsmul_mem (pow_mem hx i) _

lemma arch {l : ℕ} (hl : l.Prime) (h1 : O.valuation (l : Qb) < 1) {x : Qb} (hx1 : O.valuation x ≤ 1)
    (h : ∀ k : ℕ, O.valuation x ≤ O.valuation (l : Qb) ^ k) : x = 0 := by
  by_contra hx
  obtain ⟨p, hp, h0⟩ := exists_poly hx
  have hxO : x ∈ O := (O.valuation_le_one_iff x).1 hx1
  obtain ⟨s, u, hc, hu⟩ : ∃ s u, p.coeff 0 = (l : ℤ) ^ s * u ∧ ¬ (l : ℤ) ∣ u := ⟨_, (Int.finiteMultiplicity_iff.2 ⟨by simpa using hl.one_lt.ne', h0⟩ :
    FiniteMultiplicity (l : ℤ) (p.coeff 0)).exists_eq_pow_mul_and_not_dvd⟩
  have hvu := v_unit hl h1 hu
  have hvc : O.valuation ((p.coeff 0 : ℤ) : Qb) = O.valuation (l : Qb) ^ s := by
    rw [hc]; push_cast; rw [map_mul, map_pow, hvu, mul_one]
  have hw := aeval_mem hxO p.divX
  have e : ((p.coeff 0 : ℤ) : Qb) = - (aeval x p.divX * x) := by
    have := congrArg (aeval x) (divX_mul_X_add p)
    simp only [map_add, map_mul, aeval_X, aeval_C, hp] at this
    simp only [eq_intCast] at this
    linear_combination this
  have l0 : O.valuation (l : Qb) ≠ 0 := by
    simpa using hl.ne_zero
  have : O.valuation (l : Qb) ^ s ≤ O.valuation (l : Qb) ^ (s + 1) := by
    rw [← hvc, e, Valuation.map_neg, map_mul]
    exact (mul_le_of_le_one_left' (v_mem hw)).trans (h _)
  have hs : O.valuation (l : Qb) ^ (s + 1) < O.valuation (l : Qb) ^ s := by
    exact pow_lt_pow_right_of_lt_one₀ (zero_lt_iff.2 l0) h1 (Nat.lt_succ_self s)
  exact absurd this (not_le.2 hs)

lemma pow_close {l : ℕ} (hl : l.Prime) (h1 : O.valuation (l : Qb) < 1) {x y : Qb} (hx : O.valuation x ≤ 1)
    (hy : O.valuation y ≤ 1) (n : ℕ) (h : O.valuation (x ^ l ^ n - y ^ l ^ n) < 1) : O.valuation (x - y) < 1 := by
  have : Fact l.Prime := ⟨hl⟩
  have mx := (O.valuation_le_one_iff x).1 hx
  have my := (O.valuation_le_one_iff y).1 hy
  let a : O := ⟨x, mx⟩
  let b : O := ⟨y, my⟩
  let r := IsLocalRing.residue O
  have hl0 : r (l : O) = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
    simpa using h1
  have : CharP (IsLocalRing.ResidueField O) l := (CharP.charP_iff_prime_eq_zero hl).2 (by simpa using hl0)
  have h2 : r (a ^ l ^ n - b ^ l ^ n) = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
    simpa [a, b] using h
  have h3 : (r a - r b) ^ l ^ n = 0 := by
    rw [sub_pow_char_pow, ← map_pow, ← map_pow, ← map_sub]; exact h2
  have h4 : r (a - b) = 0 := by rw [map_sub]; exact (pow_eq_zero_iff (pow_ne_zero n hl.ne_zero)).1 h3
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff] at h4
  simpa [a, b] using h4

lemma frob_iter {l : ℕ} {z : Qb} (hz : O.valuation z ≤ 1) (h : O.valuation (z ^ l - z) < 1) (n : ℕ) :
    O.valuation (z ^ l ^ n - z) < 1 := by
  have mz := (O.valuation_le_one_iff z).1 hz
  let a : O := ⟨z, mz⟩
  let r := IsLocalRing.residue O
  have h2 : r (a ^ l - a) = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
    simpa [a] using h
  have h3 : r a ^ l = r a := by rw [map_sub, map_pow] at h2; exact sub_eq_zero.1 h2
  have h4 : ∀ n : ℕ, r a ^ l ^ n = r a := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, pow_mul, ih, h3]
  have h5 : r (a ^ l ^ n - a) = 0 := by rw [map_sub, map_pow, h4, sub_self]
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff] at h5
  simpa [a] using h5
end ModularityOverCMFields.CurveReductionLemmas.LegendreValuationStep
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain EllipticTateModule Polynomial
open scoped Classical
noncomputable section
namespace ModularityOverCMFields.CurveReductionLemmas.LegendreValuationStep
variable {O : ValuationSubring Qb} {k : Fld}

abbrev integerValuation (O : ValuationSubring Qb) (k : Fld) (c : 𝓞 k) := O.valuation (((c : k) : Qb))

lemma frac_aux (hR : ∀ c : 𝓞 k, integerValuation O k c ≤ 1) (z : k) (hz : O.valuation (z : Qb) ≤ 1) (d : ℕ) :
    ∀ p : (𝓞 k)[X], p.natDegree ≤ d → aeval z p = 0 → (∃ i, integerValuation O k (p.coeff i) = 1) →
    ∃ a b : 𝓞 k, integerValuation O k b = 1 ∧ z * (b : k) = (a : k) := by
  induction d with
  | zero =>
    intro p hd h0 ⟨i, hi⟩
    have hp : p = C (p.coeff 0) := eq_C_of_natDegree_le_zero hd
    rw [hp] at h0
    have h1 : p.coeff 0 = 0 := by
      have : ((p.coeff 0 : 𝓞 k) : k) = 0 := by simpa using h0
      exact RingOfIntegers.coe_eq_zero_iff.1 this
    rw [h1] at hp
    rw [hp] at hi
    simp [integerValuation] at hi
  | succ d ih =>
    intro p hd h0 hi
    rcases Nat.lt_or_ge p.natDegree (d + 1) with hlt | hge
    · exact ih p (Nat.lt_succ_iff.1 hlt) h0 hi
    have hnd : p.natDegree = d + 1 := le_antisymm hd hge
    have hint : IsIntegral ℤ (p.leadingCoeff • z) := isIntegral_trans _ (isIntegral_leadingCoeff_smul p z h0)
    let t : 𝓞 k := (⟨_, hint⟩ : integralClosure ℤ k)
    have ht : (t : k) = (p.coeff (d + 1) : k) * z := by
      have : (t : k) = p.leadingCoeff • z := rfl
      rw [this, leadingCoeff, hnd]; rfl
    by_cases hc : integerValuation O k (p.coeff (d + 1)) = 1
    · exact ⟨t, p.coeff (d + 1), hc, by rw [ht, mul_comm]⟩
    have hc' : integerValuation O k (p.coeff (d + 1)) < 1 := lt_of_le_of_ne (hR _) hc
    let q : (𝓞 k)[X] := p + C t * X ^ d - C (p.coeff (d + 1)) * X ^ (d + 1)
    have hq : ∀ N, q.coeff N = p.coeff N + (if N = d then t else 0) - (if N = d + 1 then p.coeff (d + 1) else 0) := by
      intro N
      simp [q, coeff_C_mul, coeff_X_pow]
    refine ih q ?_ ?_ ?_
    · refine natDegree_le_iff_coeff_eq_zero.2 fun N hN => ?_
      rw [hq]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hN) with rfl | h2
      · simp
      · have : p.coeff N = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        simp [this, show N ≠ d by omega, show N ≠ d + 1 by omega]
    · have e : aeval z q = aeval z p + (t : k) * z ^ d - (p.coeff (d + 1) : k) * z ^ (d + 1) := by
        simp [q]
      rw [e, h0, ht]; ring
    · obtain ⟨i, hi⟩ := hi
      have hid : i ≤ d := by
        by_contra hcon
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt (not_le.1 hcon)) with rfl | h2
        · exact hc hi
        · have : p.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
          rw [this] at hi
          simp [integerValuation] at hi
      rcases eq_or_lt_of_le hid with rfl | h2
      · refine ⟨i, ?_⟩
        have hvt : integerValuation O k t < 1 := by
          simp only [integerValuation, ht]
          push_cast
          rw [map_mul]
          exact lt_of_le_of_lt (mul_le_of_le_one_right' hz) hc'
        rw [hq]
        simp only [if_true, show i ≠ i + 1 by omega, if_false, sub_zero]
        simp only [integerValuation] at hi hvt ⊢
        push_cast
        rw [Valuation.map_add_eq_of_lt_left _ (by rw [hi]; exact hvt), hi]
      · refine ⟨i, ?_⟩
        rw [hq]
        simpa [show i ≠ d by omega, show i ≠ d + 1 by omega] using hi

lemma frac {l : ℕ} (hl : l.Prime) (h1 : O.valuation (l : Qb) < 1) (hR : ∀ c : 𝓞 k, integerValuation O k c ≤ 1) (z : k)
    (hz : O.valuation (z : Qb) ≤ 1) : ∃ a b : 𝓞 k, integerValuation O k b = 1 ∧ z * (b : k) = (a : k) := by
  have ha : IsAlgebraic ℤ (z : Qb) := (IsFractionRing.isAlgebraic_iff ℤ ℚ Qb).2 (Algebra.IsAlgebraic.isAlgebraic _)
  obtain ⟨p0, p00, hp0⟩ := ha
  have hz0 : aeval z p0 = 0 := by
    have := (aeval_algebraMap_apply Qb z p0)
    exact (FaithfulSMul.algebraMap_injective k Qb) (by rw [← this, map_zero]; exact hp0)
  have hc0 : (p0.content : k) ≠ 0 := by exact_mod_cast mt content_eq_zero_iff.1 p00
  have hz1 : aeval z p0.primPart = 0 := by
    have := congrArg (aeval z) p0.eq_C_content_mul_primPart
    rw [hz0, map_mul, aeval_C] at this
    simpa [hc0] using this.symm
  have hprim := p0.isPrimitive_primPart
  obtain ⟨i, hi⟩ : ∃ i, ¬ (l : ℤ) ∣ p0.primPart.coeff i := by
    by_contra hcon
    push Not at hcon
    have := hprim (l : ℤ) (C_dvd_iff_dvd_coeff _ _ |>.2 hcon)
    exact (Nat.prime_iff_prime_int.mp hl).not_isUnit this
  refine frac_aux hR z hz _ (p0.primPart.map (algebraMap ℤ (𝓞 k))) le_rfl ?_ ⟨i, ?_⟩
  · rw [aeval_map_algebraMap]; exact hz1
  · have := v_unit hl h1 hi
    simpa [integerValuation] using this

lemma pow_sub_mem {l : ℕ} (hl : l.Prime) (p : Ideal (𝓞 k)) [p.IsPrime] (hq : Nat.card (𝓞 k ⧸ p) = l) (a : 𝓞 k) :
    a ^ l - a ∈ p := by
  have : Finite (𝓞 k ⧸ p) := Nat.finite_of_card_ne_zero (by rw [hq]; exact hl.ne_zero)
  let := Fintype.ofFinite (𝓞 k ⧸ p)
  let _ : Field (𝓞 k ⧸ p) := Fintype.fieldOfDomain _
  have h := FiniteField.pow_card (Ideal.Quotient.mk p a)
  rw [← Nat.card_eq_fintype_card, hq] at h
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, h, sub_self]

theorem frob {l : ℕ} {P : Ideal Zb} (hl : l.Prime) (h1 : O.valuation (l : Qb) < 1) (hP : P.IsMaximal) (hC : IsValuationRingOf O P)
    (hq : normOfPlaceUnder k P = l) {z : Qb} (hzk : z ∈ k) (hz : O.valuation z ≤ 1) : O.valuation (z ^ l - z) < 1 := by
  have hco : ∀ c : 𝓞 k, (((algebraMap (𝓞 k) Zb c : Zb) : Qb)) = ((c : k) : Qb) := fun c => rfl
  have hR : ∀ c : 𝓞 k, integerValuation O k c ≤ 1 := fun c => by
    have := (hC (algebraMap (𝓞 k) Zb c)).1
    rw [hco] at this
    exact (O.valuation_le_one_iff _).2 this
  have hpw : ∀ c : 𝓞 k, integerValuation O k (c ^ l - c) < 1 := fun c => by
    have := pow_sub_mem hl (P.under (𝓞 k)) hq c
    have h2 := ((hC (algebraMap (𝓞 k) Zb (c ^ l - c))).2).1 (Ideal.mem_comap.1 this)
    rwa [hco] at h2
  obtain ⟨a, b, hb, hab⟩ := frac hl h1 hR ⟨z, hzk⟩ hz
  have hab' : z * ((b : k) : Qb) = ((a : k) : Qb) := by
    have := congrArg (fun w : k => (w : Qb)) hab
    simpa using this
  have ha1 := hpw a
  have hb1 := hpw b
  simp only [integerValuation] at hb ha1 hb1 hR
  push_cast at ha1 hb1
  set A : Qb := ((a : k) : Qb)
  set B : Qb := ((b : k) : Qb)
  have hA : O.valuation A ≤ 1 := hR a
  have e : (z ^ l - z) * B ^ (l + 1) = (A ^ l - A) * B - A * (B ^ l - B) := by
    rw [← hab']; ring
  have : O.valuation ((z ^ l - z) * B ^ (l + 1)) < 1 := by
    rw [e]
    refine Valuation.map_sub_lt _ ?_ ?_
    · rw [map_mul, hb, mul_one]; exact ha1
    · rw [map_mul]; exact v_lt hA hb1
  rwa [map_mul, map_pow, hb, one_pow, mul_one] at this
end ModularityOverCMFields.CurveReductionLemmas.LegendreValuationStep
end
end
