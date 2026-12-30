import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.LiftingWithBounds
import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.IntermediateStatements
import Gln.Functoriality.SmallRank.EllipticCurves.LocalGlobalCompatibility.Statements
import Gln.Functoriality.SmallRank.Statements.CMFields.OrdinaryModularityLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreFontaineMazur.EqualTracesConjugate
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreNebentypus.Deformations
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke)
open PolarisedDeformation (pt Sph HasIwahoriFixedVector UnramifiedWithFrobeniusCharpoly Lrg kp Spl)
open AutomorphicTensorProduct (cf)
open TotallyRealModularity (hp2 pl SphericalWithParameterAt hs)
noncomputable section
namespace ModularityOverCMFields.L
variable {l : ℕ} [Fact l.Prime]
def IsDecomposedGenericPrime (k : Fld) (ρb : Rep 2 (kl l)) (q : ℕ) : Prop := q.Prime ∧ q ≠ l ∧ EllipticTateModule.SplC q k ∧ ((q : ℕ) : kl l) ^ 12 ≠ 1 ∧
  ∀ (Q Q' : Ideal Zb) (φ φ' : G), Q.IsMaximal → Q'.IsMaximal → (q : Zb) ∈ Q → (q : Zb) ∈ Q' → IsFrob ⊥ Q φ →
    IsFrob ⊥ Q' φ' → (∀ g ∈ Ine Q ⊓ Gal k, ρb g = 1) ∧ ∀ α β α' β' : kl l,
      (ρb φ).val.charpoly = (X - C α) * (X - C β) → (ρb φ').val.charpoly = (X - C α') * (X - C β') →
      α ≠ (q : kl l) * β ∧ α * α' ≠ (q : kl l) ^ 2 * (β * β') ∧ α * α' ≠ (q : kl l) ^ 4 * (β * β')
structure LiftingRepHypotheses (k : Fld) (ι : Ql l ≃+* ℂ) (R : Rep 2 (Ol l)) (q : ℕ) : Prop where
  rep : IsRep (Gal k) R
  unr : ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram k P R
  det : ∀ g ∈ Gal k, eps l g * (gen R g).val.det = 1
  box : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → TameTaylorWilesSystems.Box 2 1 k P R
  img : ImA k (red R)
  gq : IsDecomposedGenericPrime k (red R) q
  pure : ∀ B : Finset ℕ, ∃ P : Ideal Zb, P.IsMaximal ∧ Off B P ∧ ∀ φ, IsFrob k P φ →
    ∃ t : ℝ, ι (gen R φ⁻¹).val.trace = t ∧ t ^ 2 ≤ 4 * (GaloisComparison.qq k P : ℝ)
def KnownFormCongruenceHypotheses {k : Fld} [NumberField k] (ι : Ql l ≃+* ℂ) (R : Rep 2 (Ol l)) (π' : Cusp k (Fin 2)) : Prop := W0 π' ∧
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Sph π' P) ∧ ∃ B : Finset ℕ, ∀ P hP, Off B P → Sph π' P ∧
    ∀ φ, IsFrob k P φ → ∃ H : (Ol l)[X], (H.map (algebraMap (Ol l) (Ql l))).map ι.toRingHom = hp2 π' P hP ∧
      H.map (residue (Ol l)) = (red R φ⁻¹).val.charpoly
def ModularityLiftingCMField : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (k : Fld) [NumberField k] [IsCMField k] (ι : Ql l ≃+* ℂ)
  (R : Rep 2 (Ol l)) (q : ℕ) (π' : Cusp k (Fin 2)), C < l → EllipticTateModule.SplC l k → LiftingRepHypotheses k ι R q → KnownFormCongruenceHypotheses ι R π' →
  ∃ π : Cusp k (Fin 2), W0 π ∧ ∃ B : Finset ℕ, ∀ P hP, Off B P → Sph π P ∧ UnramifiedWithFrobeniusCharpoly ι k P R (hp2 π P hP)
def TrOf : Prop := ModularityLiftingCMField → ModularityOverCMFields.ModLift
def QuasiUnipotentInertia : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (R : Rep 2 (Ol l)) (S : Finset ℕ), FiniteDimensional ℚ k →
  IsRep (Gal k) R → l ∉ S → ∃ N : Fld, FiniteDimensional ℚ N ∧ GalOver ⊥ N ∧ ∀ P : Ideal Zb, P.IsMaximal → ¬ Off S P →
    (l : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal k ⊓ Gal N, ((R g).val - 1) ^ 2 = 0
def GenOf : Prop := ∀ (l : ℕ) [Fact l.Prime] (k F : Fld) (ρb : Rep 2 (kl l)) (q : ℕ), k ≤ F → IsDecomposedGenericPrime k ρb q → EllipticTateModule.SplC q F →
  Gen F ρb
def SplitCMExtensionExists : Prop := ∀ (C l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] [IsCMField K] (S : Finset ℕ) (Z : Finset (Ideal Zb))
  (X N Y : Fld) (q n : ℕ), FiniteDimensional ℚ X → GalOver ⊥ X → FiniteDimensional ℚ N → GalOver ⊥ N →
  FiniteDimensional ℚ Y → GalOver ⊥ Y → C < l → EllipticTateModule.SplC l K → q.Prime → EllipticTateModule.SplC q K → n.Prime → 50 < n → n ≠ l →
  l ∉ S → n ∉ S → q ∉ S → (∀ P ∈ Z, P.IsMaximal ∧ Off S P ∧ (l : Zb) ∉ P) →
  ∃ (F : Fld) (S' : Finset ℕ), K ≤ F ∧ IsCMNumberField₃ F ∧ IsAdmissibleCMField F ∧ Lrg C l F ∧ EllipticTateModule.SplC q F ∧ S ⊆ S' ∧ l ∉ S' ∧ q ∉ S' ∧
    IsAuxiliaryLevelPlaceSet l F {P | P.IsMaximal ∧ ¬ Off S' P} ∧
    (∀ P : Ideal Zb, P.IsMaximal → ¬ Off S' P → AutomorphyLiftingStatement.loc F P ≤ Gal X ∧ Ine P ⊓ Gal F ≤ Gal N) ∧ LinearlyDisjointFromGalois K F Y ∧
    ∀ P ∈ Z, Off S' P ∧ ∀ g ∈ Gal (kp K), AutomorphyLiftingStatement.loc K (g • P) ≤ Gal F ∧ Spl F (g • P)
def TgL : Prop := ∀ (l : ℕ) [Fact l.Prime] (K F X Y N : Fld) (ι : Ql l ≃+* ℂ) (R : Rep 2 (Ol l)) (q : ℕ) (S : Finset ℕ),
  K ≤ F → FiniteDimensional ℚ F → LiftingRepHypotheses K ι R q → l ∉ S →
  (∀ P : Ideal Zb, P.IsMaximal → Off S P → (l : Zb) ∉ P → Unram K P R) → (∀ g ∈ Gal X, red R g = 1) →
  (∀ g ∈ Gal Y, red R g = 1 ∧ g ∈ Gal (cyc l)) → LinearlyDisjointFromGalois K F Y → EllipticTateModule.SplC l F → EllipticTateModule.SplC q F →
  (∀ P : Ideal Zb, P.IsMaximal → ¬ Off S P → (l : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal K ⊓ Gal N, ((R g).val - 1) ^ 2 = 0) →
  (∀ P : Ideal Zb, P.IsMaximal → ¬ Off S P → AutomorphyLiftingStatement.loc F P ≤ Gal X ∧ Ine P ⊓ Gal F ≤ Gal N) →
  IsLiftingTarget F {P | P.IsMaximal ∧ ¬ Off S P} R
def LiftingTargetOfGeneric : Prop := GenOf → TgL
def BcL : Prop := ∀ (l : ℕ) [Fact l.Prime] (K F N₀ : Fld) [NumberField K] [IsCMField K] [NumberField F] [IsCMField F]
  (ι : Ql l ≃+* ℂ) (R : Rep 2 (Ol l)) (π : Cusp K (Fin 2)) (S T₁ : Finset ℕ), K ≤ F → KnownFormCongruenceHypotheses ι R π → Z.InertiaTrivialOver π N₀ →
  IsRep (Gal K) R → Irr (Gal F) (red R) → (∀ P : Ideal Zb, P.IsMaximal → Off S P → Sph π P) →
  (∀ P : Ideal Zb, P.IsMaximal → ¬ Off S P → Ine P ⊓ Gal F ≤ Gal N₀) →
  (∀ P hP, ¬ Off T₁ P → Off S P ∧ AutomorphyLiftingStatement.loc K P ≤ Gal F ∧ ∀ φ, IsFrob K P φ → ∃ H : (Ol l)[X],
    (H.map (algebraMap (Ol l) (Ql l))).map ι.toRingHom = hp2 π P hP ∧ H.map (residue (Ol l)) = (red R φ⁻¹).val.charpoly) →
  ∃ (π' : Cusp F (Fin 2)) (B : Finset ℕ), (∀ p ∈ B, p ∉ T₁) ∧ Lev {P | P.IsMaximal ∧ ¬ Off S P} π' ∧
    HeckeCongruentResidual ι B {P | P.IsMaximal ∧ ¬ Off S P} π' (red R)
def BaseChangeForLiftingImplication : Prop := TotallyRealFunctoriality.WeakBaseChangeRealOrCM → TotallyRealFunctoriality.X2 → TotallyRealModularity.BaseChangeInductionTraces → TotallyRealModularity.CuspCM → TotallyRealModularity.CentralCharacterFromSatake → WeightZeroOrTowerImplication → WtC → SphericalBaseChangeExactCM → Z.LocalParameterDetOne₂ → Z.InertiaTrivialSphericalOrSteinberg → BcL
def PotentialModularityOfLift : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (k : Fld) [NumberField k] [IsCMField k] (ι : Ql l ≃+* ℂ)
  (R : Rep 2 (Ol l)) (q : ℕ) (π' : Cusp k (Fin 2)) (T₀ : Finset ℕ) (s : TotallyRealModularity.Pl k → Multiset ℂ), C < l → EllipticTateModule.SplC l k →
  LiftingRepHypotheses k ι R q → KnownFormCongruenceHypotheses ι R π' → l ∈ T₀ → q ∉ T₀ →
  (∀ P hP, Off T₀ P → Unram k P R ∧ Sph π' P ∧ UnramifiedWithFrobeniusCharpoly ι k P R (hs (GaloisComparison.qq k P) (s (pl k P hP))) ∧
    ∀ φ, IsFrob k P φ → ∃ H : (Ol l)[X], (H.map (algebraMap (Ol l) (Ql l))).map ι.toRingHom = hp2 π' P hP ∧
      H.map (residue (Ol l)) = (red R φ⁻¹).val.charpoly) →
  PotentialModularitySplitPlaces₂ k (fun v => ∀ P hP, pl k P hP = v → Off T₀ P) s
def PotentialModularityOfLiftImplication : Prop := ModularityLiftingOnePlaceBound → WeightZeroTempered → QuasiUnipotentInertia → SplitCMExtensionExists → TgL → BcL → Z.LocalParameterDetOne₂ → PotentialModularityOfLift
def DecomposedGenericPrimeAvoidsFinite : Prop := ∀ (l : ℕ) [Fact l.Prime] (k : Fld) (ρb : Rep 2 (kl l)) (q : ℕ) (B : Finset ℕ), FiniteDimensional ℚ k →
  IsHom (Gal k) ρb → (∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Gal k ⊓ Gal N, ρb g = 1) → IsDecomposedGenericPrime k ρb q →
  ∃ q', q' ∉ B ∧ IsDecomposedGenericPrime k ρb q'
def ModularityLiftingCMFieldImplication : Prop := PotentialModularityOfLift → DecomposedGenericPrimeAvoidsFinite → PotentialModularityGaloisCMField → EGc → ImIrr → TotallyRealModularity.CentralCharacterFromSatake → ModularityLiftingCMField
end ModularityOverCMFields.L
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace ModularityOverCMFields
namespace LiftingHypothesesRestriction
variable {l : ℕ} [Fact l.Prime]

theorem gal_antitone {K F : Fld} (h : K ≤ F) : Gal F ≤ Gal K := IntermediateField.fixingSubgroup_antitone h

theorem red_mul {H : Subgroup G} {R : Rep 2 (Ol l)} (hR : IsHom H R) {a b : G} (ha : a ∈ H) (hb : b ∈ H) :
    red R (a * b) = red R a * red R b := by
  simp only [red, hR a ha b hb, map_mul]

theorem red_one_of {R : Rep 2 (Ol l)} {a b : G} {H : Subgroup G} (hR : IsHom H R) (ha : a ∈ H) (hb : b ∈ H)
    (h1 : red R b = 1) : red R (a * b) = red R a := by
  rw [red_mul hR ha hb, h1, mul_one]

theorem not_mem {S : Finset ℕ} (hl : l ∉ S) {P : Ideal Zb} (hP : P.IsMaximal) (hn : ¬ Off S P) :
    (l : Zb) ∉ P := by
  intro hlP
  simp only [Off, not_forall, not_not] at hn
  obtain ⟨p, hpS, hp, hpP⟩ := hn
  have ne : p ≠ l := fun e => hl (e ▸ hpS)
  obtain ⟨u, v, h⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hp Fact.out).2 ne)
  have h' : (u : Zb) * p + v * l = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → Zb) h
  have h1 : (1 : Zb) ∈ P := h' ▸ P.add_mem (P.mul_mem_left _ hpP) (P.mul_mem_left _ hlP)
  exact hP.ne_top ((Ideal.eq_top_iff_one P).2 h1)

theorem box_of {K F : Fld} {P : Ideal Zb} {R : Rep 2 (Ol l)} (hF : FiniteDimensional ℚ F) (hK : Dec P ≤ Gal K)
    (hd : Dec P ≤ Gal F) (h : TameTaylorWilesSystems.Box 2 1 K P R) : TameTaylorWilesSystems.Box 2 1 F P R := by
  have e : AutomorphyLiftingStatement.loc F P = AutomorphyLiftingStatement.loc K P := by simp only [AutomorphyLiftingStatement.loc, inf_eq_left.2 hK, inf_eq_left.2 hd]
  have eh : ∀ j : Qb →+* Ql l, PadicHodge.localGaloisComap j F P = PadicHodge.localGaloisComap j K P := fun j => by simp only [PadicHodge.localGaloisComap, e]
  obtain ⟨⟨⟨_, hm, hl, hr⟩, hc⟩, M, ⟨_, hdr⟩, hw⟩ := h
  have hL : PadicHodge.Loc l F P R := ⟨hF, hm, hl, e ▸ hr⟩
  exact ⟨⟨hL, fun j hj => eh j ▸ hc j hj⟩, M, ⟨hL, fun j hj => eh j ▸ hdr j hj⟩, hw⟩

theorem img_of {K F Y : Fld} {R : Rep 2 (Ol l)} (hKF : K ≤ F) (hR : IsHom (Gal K) R) (hI : ImA K (red R))
    (hY : ∀ g ∈ Gal Y, red R g = 1 ∧ g ∈ Gal (cyc l)) (hD : LinearlyDisjointFromGalois K F Y) : ImA F (red R) := by
  obtain ⟨X, h1, h2⟩ := hI
  refine ⟨X, fun g hg => h1 g ⟨gal_antitone hKF hg.1, hg.2⟩, fun s hs => ?_⟩
  obtain ⟨g, ⟨hgK, hgc⟩, e⟩ := h2 s hs
  obtain ⟨h, hh, hy⟩ := hD g hgK
  have hhK := gal_antitone hKF hh
  obtain ⟨r1, rc⟩ := hY _ hy
  have hg : h * (h⁻¹ * g) = g := by group
  have ec : red R g = red R h := by
    rw [← red_one_of hR hhK ((Gal K).mul_mem ((Gal K).inv_mem hhK) hgK) r1, hg]
  have hc : h ∈ Gal (cyc l) := by
    have := (Gal (cyc l)).mul_mem hgc ((Gal (cyc l)).inv_mem rc)
    simpa using this
  exact ⟨h, ⟨hh, hc⟩, ec ▸ e⟩

end LiftingHypothesesRestriction
open LiftingHypothesesRestriction in
theorem L.liftingTargetOfGeneric_holds : L.LiftingTargetOfGeneric := by
  intro hG l _ K F X Y N ι R q S hKF hF hR hl hun hX hY hD hsl hsq huN hPX
  have hg := gal_antitone hKF
  have hoff : ∀ P : Ideal Zb, P.IsMaximal → P ∉ {P : Ideal Zb | P.IsMaximal ∧ ¬ Off S P} → Off S P :=
    fun P hP hU => by_contra fun hn => hU ⟨hP, hn⟩
  exact
    { rep := ⟨fun a ha b hb => hR.rep.1 a (hg ha) b (hg hb), hR.rep.2.mono hg⟩
      det := fun g h => hR.det g (hg h)
      unr := fun P hP hU hlP g h => hun P hP (hoff P hP hU) hlP g ⟨h.1, hg h.2⟩
      box := fun P hP hlP => box_of hF ((hsl P hP hlP).trans hg) (hsl P hP hlP) (hR.box P hP hlP)
      img := Or.inl (img_of hKF hR.rep.1 hR.img hY hD)
      gen := hG l K F (red R) q hKF hR.gq hsq
      triv := fun P hP g h => (hX g ((hPX P hP.1 hP.2).1 h))
      uni := fun P hP g h => huN P hP.1 hP.2 (not_mem hl hP.1 hP.2) g ⟨⟨h.1, hg h.2⟩, (hPX P hP.1 hP.2).2 h⟩ }
end ModularityOverCMFields
end
end
