import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.IntermediateStatements
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.Corollaries
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.ReductionDefs
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.ClassFieldTheory.AlgebraicCharacters.HodgeTateCharacters
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.FrobeniusFixedPoints
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.GoodModelTransport
import Gln.Functoriality.SmallRank.PadicGroups.TransportOfStructure.WhittakerModels
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.NormCharacters
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.TraceNormFormulas
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing NumberField Polynomial Filter
open AutomorphicRepresentationsGL (Cusp Hecke UC)
open PolarisedDeformation (pt Sph)
open AutomorphicTensorProduct (Isob CF cf satI WBC IsWeakAutomorphicInduction twI)
open CMBaseChange (IsTemperedAlmostEverywhere₃)
noncomputable section
namespace TotallyRealModularity
def tw {R : Type} [CommRing R] (A B δ : R) : WeierstrassCurve R := ⟨0, 0, 0, A * δ ^ 2, B * δ ^ 3⟩
def QuadraticTwistDescent : Prop := ∀ (k K : Type) [Field k] [Field K] [CharZero K] (i : k →+* K) (W : WeierstrassCurve K) [W.IsElliptic] (j : k),
  W.j = i j → W.j ≠ 0 → W.j ≠ 1728 → ∃ (A B : k) (δ : K) (C : WeierstrassCurve.VariableChange K), δ ≠ 0 ∧
    (tw A B 1).Δ ≠ 0 ∧ C • W = tw (i A) (i B) δ
def GoodModelsStableSplitExtension : Prop := ∀ (k K : Fld) [NumberField k] [NumberField K] (h : k ≤ K) (W : WeierstrassCurve k) P hP b,
  loc k P ≤ Gal K → q (pl k P hP) = q (pl K P hP) ∧
    (GoodM W (pl k P hP) b ↔ GoodM (W.map (AutomorphicRepresentationsGL.incl h)) (pl K P hP) b)
def QuadraticTwistAlmostAllPlaces : Prop := ∀ (K : Fld) [NumberField K], (∀ (W : WeierstrassCurve K) (C : WeierstrassCurve.VariableChange K) v b,
    GoodM (C • W) v b ↔ GoodM W v b) ∧
  ∀ (A B δ : K) (y : Qb), δ ≠ 0 → (tw A B 1).Δ ≠ 0 → y ^ 2 = δ → ∃ S : Finset ℕ, ∀ P hP, Off S P → ∀ φ, IsFrob K P φ →
    ∀ b, GoodM (tw A B 1) (pl K P hP) b → GoodM (tw A B δ) (pl K P hP) (if φ y = y then b else -b)
def TotallyRealApproximation : Prop := ∀ (K : Fld) [NumberField K] [IsCMField K] (P : Ideal Zb) (δ : Qb), P.IsMaximal → δ ∈ K → δ ≠ 0 →
  ∃ (F' : Fld) (δ₀ y : Qb), TR F' ∧ PolarisedDeformation.kp K ≤ F' ∧ loc F' P = loc K P ∧ δ₀ ∈ F' ∧ δ₀ ≠ 0 ∧ δ₀ = y ^ 2 * δ ∧
    ∀ g ∈ loc K P, g y = y
def QCh : Prop := ∀ (K : Fld) [NumberField K] [IsCMField K] (y : Qb), y ^ 2 ∈ K → y ≠ 0 → ∃ χ : Hecke K,
  ∀ A : Isob K, AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit (twI χ A) ∧ AutomorphicTensorProduct.rank (twI χ A) = AutomorphicTensorProduct.rank A ∧ (∀ w, TotallyRealFunctoriality.coI (twI χ A) w = TotallyRealFunctoriality.coI A w) ∧
    ∀ P hP, (∀ g ∈ Ine P ⊓ Gal K, g y = y) → AutomorphicTensorProduct.SphI A (pt K P hP).v → AutomorphicTensorProduct.SphI (twI χ A) (pt K P hP).v ∧
      ∀ φ, IsFrob K P φ → sI (twI χ A) P hP = (sI A P hP).map fun α => if φ y = y then α else -α
def ExS : Prop := ∀ (k K : Fld) [NumberField k] [NumberField K] (h : k ≤ K) (A : Isob k) (A' : Isob K), TotallyRealFunctoriality.IsTotallyRealOrCM₂ k → TotallyRealFunctoriality.IsTotallyRealOrCM₂ K →
  AutomorphicTensorProduct.Unit A → AutomorphicTensorProduct.Unit A' → WBC h A A' → ∀ P hP, loc k P ≤ Gal K → AutomorphicTensorProduct.SphI A' (pt K P hP).v →
    AutomorphicTensorProduct.SphI A (pt k P hP).v ∧ sI A P hP = sI A' P hP
def RealJInvariantModularity : Prop := ∀ (K : Fld) [NumberField K] [IsCMField K] (W : WeierstrassCurve K) [W.IsElliptic],
  (W.j : Qb) ∈ PolarisedDeformation.kp K → W.j ≠ 0 → W.j ≠ 1728 → ∃ A : Isob K, AutomorphicTensorProduct.Unit A ∧ AutomorphicTensorProduct.rank A = 2 ∧
    (∀ w, TotallyRealFunctoriality.coI A w = {(1, 0), (-1, 0)}) ∧ ∀ P hP, Good W (pl K P hP) →
      AutomorphicTensorProduct.SphI A (pt K P hP).v ∧ sI A P hP = sE W (pl K P hP)
def RealJInvariantModularityOfInputs : Prop := GoodModelsExist → ModularityTotallyRealSubfields → BcX → TrEq → BaseChangeInductionTraces → TotallyRealFunctoriality.WeakBaseChangeRealOrCM → QuadraticTwistDescent → GoodModelsStableSplitExtension → QuadraticTwistAlmostAllPlaces → TotallyRealApproximation → QCh → ExS → RealJInvariantModularity
def RealJOf : Prop := RamanujanSelberg.Tr → RamanujanSelberg.Mod → RamanujanSelberg.Up → GoodModelsExist → GTr → RealJInvariantModularity → RealJModularityAwayFrom0And1728
def ResidueExtensionPointCounts : Prop := ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve (𝓞 K)) (w : Pl K), W.Δ ∉ w.asIdeal →
  Good (W.baseChange K) w ∧ ∀ (κ : Type) [Field κ] [Fintype κ] (φ : 𝓞 K →+* κ) (k : ℕ), RingHom.ker φ = w.asIdeal →
    Fintype.card κ = q w ^ k → ((sE (W.baseChange K) w).map (· ^ k)).sum * (√(q w) : ℝ) ^ k =
      ((Fintype.card κ + 1 - Nat.card (W.map φ).toAffine.Point : ℤ) : ℂ)
def ResidueExtensionPointCountsOfInputs : Prop := GoodModelsExist → EllipticTateModule.T.PointMapAdditive → EllipticTateModule.T.N2 → ResidueExtensionPointCounts
def weierstrassOfCubic {R : Type} [CommRing R] (g₀ g₁ g₂ g₃ : R) : WeierstrassCurve R := ⟨0, g₂, 0, g₁ * g₃, g₀ * g₃ ^ 2⟩
def six {R : Type} [CommRing R] (d g₀ g₁ g₂ g₃ : R) : R[X] := C g₀ * (X + C d) ^ 6 + C g₁ * (X - C d) ^ 2 * (X + C d) ^ 4 +
  C g₂ * (X - C d) ^ 4 * (X + C d) ^ 2 + C g₃ * (X - C d) ^ 6
def CubicCharacterSumIdentities : Prop := ∀ (κ : Type) [Field κ] [Fintype κ], (2 : κ) ≠ 0 →
  (∀ (f : κ[X]) (n d g₀ g₁ g₂ g₃ : κ), n ≠ 0 → d ≠ 0 → (weierstrassOfCubic g₀ g₁ g₂ g₃).Δ ≠ 0 → (weierstrassOfCubic g₃ g₂ g₁ g₀).Δ ≠ 0 →
    C (n ^ 2) * f = six d g₀ g₁ g₂ g₃ → genusTwoFrobeniusTrace (RingHom.id κ) f =
      (Fintype.card κ + 1 - Nat.card (weierstrassOfCubic g₀ g₁ g₂ g₃).toAffine.Point) +
      (Fintype.card κ + 1 - Nat.card (weierstrassOfCubic g₃ g₂ g₁ g₀).toAffine.Point)) ∧
  ∀ D a b c e : κ, ¬ IsSquare D → genusTwoFrobeniusTrace (RingHom.id κ) (sextic D a b c e) = 0
def Nrm : Prop := ∃ G : Fin 4 → MvPolynomial (Fin 5) ℤ, ∀ (R : Type) [CommRing R] (d a b c e : R),
  (∀ i : Fin 4, MvPolynomial.aeval ![-d, a, b, c, e] (G i) = MvPolynomial.aeval ![d, a, b, c, e] (G i.rev)) ∧
  let g : Fin 4 → R := fun i => MvPolynomial.aeval ![d, a, b, c, e] (G i)
  C ((8 * d ^ 3) ^ 2) * sextic (d ^ 2) a b c e = six d (g 0) (g 1) (g 2) (g 3) ∧
  ∀ (K : Type) [Field K] [CharZero K] (i : R →+* K), i d ≠ 0 → Squarefree ((sextic (d ^ 2) a b c e).map i) →
    5 ≤ ((sextic (d ^ 2) a b c e).map i).natDegree →
    i (weierstrassOfCubic (g 0) (g 1) (g 2) (g 3)).Δ ≠ 0 ∧ i (weierstrassOfCubic (g 3) (g 2) (g 1) (g 0)).Δ ≠ 0
def FormOf : Prop := ∀ (K : Type) [Field K] [NumberField K] [IsTotallyReal K] (W : WeierstrassCurve K) [W.IsElliptic],
  ∃ f : RamanujanSelberg.Form K, f.n = 2 ∧ (∀ τ, RamanujanSelberg.HasInfinitesimalCharacter τ f.φ {1 / 2, -1 / 2}) ∧ ∀ v, Good W v → RamanujanSelberg.Sat v f.φ (sE W v)
def FormOfOf : Prop := RamanujanSelberg.Up → WeightTwoIffInfinitesimalCharacter → ModularityTotallyRealFields → FormOf
def Genus2Of : Prop := RamanujanSelberg.TotallyRealFunctorialityTheorem → FormOf → ResidueExtensionPointCounts → CubicCharacterSumIdentities → Nrm → ReciprocalGenusTwoModularity
end TotallyRealModularity
end
end
section
open scoped NumberField Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Polynomial
noncomputable section
namespace TotallyRealModularity
namespace WeakApproximationLemmas

theorem pow_sub {R : Type} [CommRing R] [IsDedekindDomain R] {q : Ideal R} (hq : q.IsPrime) (hq0 : q ≠ ⊥)
    {N : R} (hN : N ≠ 0) : ∃ k : ℕ, ∀ x ∈ q ^ k, ∃ a ∈ q, ∃ b ∉ q, b * x = N * a := by
  have hs : Ideal.span {N} ≠ ⊥ := by simpa using hN
  obtain ⟨n, B, hB, e⟩ := WfDvdMonoid.max_power_factor hs (Ideal.prime_of_isPrime hq0 hq).irreducible
  rw [Ideal.dvd_iff_le] at hB
  obtain ⟨b, hb, hbq⟩ := SetLike.not_le_iff_exists.1 hB
  refine ⟨n + 1, fun x hx => ?_⟩
  have m : b * x ∈ B * q ^ (n + 1) := Ideal.mul_mem_mul hb hx
  rw [show B * q ^ (n + 1) = Ideal.span {N} * q by rw [e, pow_succ]; ring] at m
  obtain ⟨a, ha, e'⟩ := Ideal.mem_span_singleton_mul.1 m
  exact ⟨a, ha, b, hbq, e'.symm⟩

theorem chineseRemainder_exists_near_one_and_near_zero {R : Type} [CommRing R] [IsDedekindDomain R] {q₁ q₂ : Ideal R} (h₁ : q₁.IsMaximal) (h₂ : q₂.IsMaximal)
    (b₁ : q₁ ≠ ⊥) (b₂ : q₂ ≠ ⊥) (hne : q₁ ≠ q₂) {N₁ N₂ : R} (n₁ : N₁ ≠ 0) (n₂ : N₂ ≠ 0) : ∃ t : R,
    (∃ a ∈ q₁, ∃ b ∉ q₁, b * (t - 1) = N₁ * a) ∧ ∃ a ∈ q₂, ∃ b ∉ q₂, b * t = N₂ * a := by
  obtain ⟨k₁, e₁⟩ := pow_sub h₁.isPrime b₁ n₁
  obtain ⟨k₂, e₂⟩ := pow_sub h₂.isPrime b₂ n₂
  have c : IsCoprime (q₁ ^ k₁) (q₂ ^ k₂) :=
    (Ideal.isCoprime_iff_sup_eq.2 (h₁.coprime_of_ne h₂ hne)).pow
  obtain ⟨y, hy, z, hz, e⟩ := Submodule.mem_sup.1 ((Ideal.isCoprime_iff_sup_eq.1 c).symm ▸ Submodule.mem_top :
    (1 : R) ∈ q₁ ^ k₁ ⊔ q₂ ^ k₂)
  refine ⟨z, e₁ _ ?_, e₂ z hz⟩
  rw [show z - 1 = -y by rw [← e]; ring]
  exact neg_mem hy

theorem root (P : Ideal Zb) [hP : P.IsPrime] {a b : Zb} (ha : a ∈ P) (hb : b ∉ P) {δ δ₀ : Qb} (hδ : δ ≠ 0)
    (h : (b : Qb) * (δ₀ - δ) = 4 * a * δ) :
    ∃ y : Qb, y ≠ 0 ∧ δ₀ = y ^ 2 * δ ∧ ∀ g ∈ Dec P, g δ = δ → g δ₀ = δ₀ → g y = y := by
  have hb0 : (b : Qb) ≠ 0 := fun e => hb (by
    rw [show b = 0 from NumberField.RingOfIntegers.ext (by simpa using e)]; exact P.zero_mem)
  set m : Qb := (a : Qb) / b with hm
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (1 + 4 * m) two_pos
  have hz : ((s - 1) / 2) ^ 2 + (s - 1) / 2 = m := by linear_combination hs / 4
  have hu : ((b : Qb) * ((s - 1) / 2)) ^ 2 + b * (b * ((s - 1) / 2)) = a * b := by
    rw [hm] at hz; field_simp at hz ⊢; linear_combination hz
  have cst : ∀ x : Zb, algebraMap Zb Qb x = (x : Qb) := fun _ => rfl
  have inj : Function.Injective (algebraMap Zb Qb) := fun x y e => NumberField.RingOfIntegers.ext e
  have iZ : Algebra.IsIntegral ℤ Zb := ⟨fun x => NumberField.RingOfIntegers.isIntegral x⟩
  have hI : IsIntegral Zb ((b : Qb) * ((s - 1) / 2)) := by
    refine ⟨X ^ 2 + C b * X - C (a * b), by monicity!, ?_⟩
    simp only [eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
    simp only [map_mul, cst]
    linear_combination hu
  let U : Zb := ⟨_, isIntegral_trans (R := ℤ) (A := Zb) _ hI⟩
  have hU : (U : Qb) = b * ((s - 1) / 2) := rfl
  have hUb : U * (U + b) = a * b := inj (by simp only [map_mul, map_add, cst]; rw [hU]; linear_combination hu)
  obtain ⟨z, hz, w, hw, ew⟩ : ∃ z : Qb, z ^ 2 + z = m ∧ ∃ w ∈ P, (w : Qb) = b * z := by
    rcases hP.mem_or_mem (hUb ▸ P.mul_mem_right b ha : U * (U + b) ∈ P) with h1 | h1
    · exact ⟨_, hz, U, h1, hU⟩
    · refine ⟨-1 - (s - 1) / 2, by linear_combination hz, -(U + b), P.neg_mem_iff.2 h1, ?_⟩
      rw [← cst]; simp only [map_neg, map_add, cst]; rw [hU]; ring
  have hmb : (b : Qb) * m = a := by rw [hm]; field_simp
  have hd : δ₀ - δ = 4 * m * δ := mul_left_cancel₀ hb0 (by linear_combination h - 4 * δ * hmb)
  refine ⟨1 + 2 * z, fun e => hb ?_, ?_, fun g hg g1 g2 => ?_⟩
  · have : b = -(2 * w) := inj (by simp only [map_neg, map_mul, map_ofNat, cst]; rw [ew]; linear_combination (b : Qb) * e)
    rw [this]; exact P.neg_mem_iff.2 (P.mul_mem_left 2 hw)
  · linear_combination hd - 4 * δ * hz
  · have hm' : m = (δ₀ - δ) / (4 * δ) := by
      rw [eq_div_iff (mul_ne_zero (by norm_num : (4 : Qb) ≠ 0) hδ)]; linear_combination (-1 : Qb) * hd
    have gm : g m = m := by rw [hm', map_div₀, map_sub, map_mul, g1, g2, map_ofNat]
    have gz : (g z) ^ 2 + g z = m := by rw [← gm, ← hz, map_add, map_pow]
    have : (g z - z) * (g z + z + 1) = 0 := by linear_combination gz - hz
    rcases mul_eq_zero.1 this with e | e
    · rw [map_add, map_mul, map_ofNat, map_one, sub_eq_zero.1 e]
    · exfalso
      have gw : g • w ∈ P := (smul_mem_iff_of_Dec hg w).2 hw
      have gb : g • b ∉ P := fun h' => hb ((smul_mem_iff_of_Dec hg b).1 h')
      have e2 : b * g • b = -(b * g • w) - g • b * w := inj (by
        simp only [map_neg, map_mul, map_sub, cst, CharactersWithLocalConditions.coe_smul]; rw [ew, map_mul]
        linear_combination ((b : Qb) * g b) * e)
      rcases hP.mem_or_mem (e2 ▸ P.sub_mem (P.neg_mem_iff.2 (P.mul_mem_left b gw)) (P.mul_mem_left _ hw) :
        b * g • b ∈ P) with h1 | h1
      · exact hb h1
      · exact gb h1


theorem dens (K' : Fld) [NumberField K'] (P Q : Ideal Zb) [P.IsMaximal] [Q.IsMaximal]
    (hne : P.under (𝓞 K') ≠ Q.under (𝓞 K')) {N₁ N₂ : 𝓞 K'} (n₁ : N₁ ≠ 0) (n₂ : N₂ ≠ 0) : ∃ t : 𝓞 K',
    (∃ a ∈ P, ∃ b ∉ P, b * (algebraMap (𝓞 K') Zb t - 1) = algebraMap (𝓞 K') Zb N₁ * a) ∧
    ∃ a ∈ Q, ∃ b ∉ Q, b * algebraMap (𝓞 K') Zb t = algebraMap (𝓞 K') Zb N₂ * a := by
  obtain ⟨t, ⟨a, ha, b, hb, e⟩, a', ha', b', hb', e'⟩ :=
    chineseRemainder_exists_near_one_and_near_zero inferInstance inferInstance (under_ne_bot K' P) (under_ne_bot K' Q) hne n₁ n₂
  exact ⟨t, ⟨_, ha, _, hb, by rw [← map_one (algebraMap (𝓞 K') Zb), ← map_sub, ← map_mul, e, map_mul]⟩,
    _, ha', _, hb', by rw [← map_mul, e', map_mul]⟩

theorem tr_mem {K E : Fld} {c : G} (hc : c ∈ Gal E) (hcK : c ∉ Gal K) (cc : c * c = 1)
    (two : ∀ g ∈ Gal E, ∀ h ∈ Gal E, g ∉ Gal K → h ∉ Gal K → g * h ∈ Gal K)
    (nor : ∀ g ∈ Gal E, ∀ h ∈ Gal K, g * h * g⁻¹ ∈ Gal K) {x : Qb} (hx : x ∈ K ⊔ E) : x + c x ∈ E := by
  have ci : c⁻¹ = c := inv_eq_of_mul_eq_one_right cc
  have key : ∀ g ∈ Gal (K ⊔ E), (c * g * c) x = x := fun g hg => by
    obtain ⟨g1, g2⟩ := mem_Gal_sup.1 hg
    have : c * g * c ∈ Gal (K ⊔ E) := mem_Gal_sup.2 ⟨by simpa [ci] using nor c hc g g1, mul_mem (mul_mem hc g2) hc⟩
    exact mem_Gal.1 this x hx
  have cc' : ∀ y, c (c y) = y := fun y => by
    change (c * c) y = y; rw [cc]; rfl
  refine mem_of_fixed fun h hh => ?_
  rw [map_add]
  by_cases hk : h ∈ Gal K
  · have hK' : h ∈ Gal (K ⊔ E) := mem_Gal_sup.2 ⟨hk, hh⟩
    have e1 : h (c x) = c ((c * h * c) x) := (cc' _).symm
    rw [mem_Gal.1 hK' x hx, e1, key h hK']
  · have g' : c * h ∈ Gal (K ⊔ E) := mem_Gal_sup.2 ⟨two c hc h hh hcK hk, mul_mem hc hh⟩
    have e1 : h x = c ((c * h) x) := (cc' _).symm
    have e2 : h (c x) = (c * (c * h) * c) x := (cc' _).symm
    rw [e1, e2, key _ g', mem_Gal.1 g' x hx, add_comm]

end WeakApproximationLemmas

theorem totallyRealApproximation_holds : TotallyRealApproximation := by
  intro K _ _ P δ hP hδK hδ
  have hFK : AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp K ≤ K := AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.maximalRealSubfield_le₃ K
  have two : ∀ g ∈ Gal (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp K), ∀ h ∈ Gal (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp K), g ∉ Gal K → h ∉ Gal K → g * h ∈ Gal K :=
    fun g hg h hh gn hn => (Subgroup.mul_mem_iff_of_index_two (H := (Gal K).subgroupOf (Gal (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp K)))
      (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.relIndex_gal_realSubfield_eq_two K) (a := ⟨g, hg⟩) (b := ⟨h, hh⟩)).2 (iff_of_false gn hn)
  have nor : ∀ g ∈ Gal (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp K), ∀ h ∈ Gal K, g * h * g⁻¹ ∈ Gal K := fun g hg h hh => by
    by_cases gk : g ∈ Gal K
    · exact mul_mem (mul_mem gk hh) (inv_mem gk)
    exact two _ (mul_mem hg (Gal_anti hFK hh)) _ (inv_mem hg)
      (fun m => gk (by simpa using mul_mem m (inv_mem hh))) (fun m => gk (by simpa using inv_mem m))
  obtain ⟨E, sE, -, lE, rE⟩ := WeilDeligneTheory.solvableExtPrescribedCompletions_of_cft_of_cheb ClassFieldsTheory.classFieldTheory_of_reciprocity ClassFieldsTheory.chebotarev_holds₂ (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp K) (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp K) inferInstance
    ⟨le_rfl, fun g hg h hh => mul_mem (mul_mem hg hh) (inv_mem hg)⟩ {placeUnderMaximalIdeal₃ (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp K) P} Finset.univ
    (fun _ => P) (fun _ => K) (fun _ => True) (fun v hv => by
      rw [Finset.mem_singleton.1 hv]
      refine ⟨hP, rfl, hFK, inferInstance, fun g hg h hh => ?_⟩
      obtain ⟨g1, g2⟩ := Subgroup.mem_inf.1 hg
      obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hh
      exact Subgroup.mem_inf.2 ⟨mul_mem (mul_mem g1 h1) (inv_mem g1), nor g g2 h h2⟩)
  have lEK : AutomorphyLiftingStatement.loc E P = AutomorphyLiftingStatement.loc K P := lE _ (Finset.mem_singleton_self _)
  have fE : FiniteDimensional ℚ E := sE.2.1
  haveI : NumberField E := { to_finiteDimensional := inferInstance }
  have conjE : ∀ (j : Qb →+* ℂ) (c : G), (∀ x, j (c x) = starRingEnd ℂ (j x)) → c ∈ Gal E := fun j c hc =>
    (rE (InfinitePlace.mk (j.comp (algebraMap (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp K) Qb))) (Finset.mem_univ _)
      (IsTotallyReal.isReal _) c ⟨j, rfl, hc⟩).2 trivial
  have trE : IsTotallyReal E := by
    refine ⟨fun w => InfinitePlace.isReal_iff.2 ?_⟩
    obtain ⟨j, hj⟩ := WeilDeligneTheory.R.ext_emb E.val.toRingHom w.embedding
    obtain ⟨c, hc⟩ := exists_conj j
    ext x
    change (starRingEnd ℂ) (w.embedding x) = w.embedding x
    rw [← hj x]
    change (starRingEnd ℂ) (j x) = j x
    rw [← hc, mem_Gal.1 (conjE j c hc) _ x.2]
  obtain ⟨j⟩ : Nonempty (Qb →+* ℂ) := ⟨(IsAlgClosed.lift (R := ℚ) : Qb →ₐ[ℚ] ℂ).toRingHom⟩
  obtain ⟨c, hc⟩ := exists_conj j
  have cE := conjE j c hc
  obtain ⟨cF, cK⟩ := WeilDeligneTheory.A.conj_mem_gal_and_not_mem (K := AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.kp K) (L := K) hc
  have cc : c * c = 1 := AlgEquiv.ext fun x => j.injective (by
    change j (c (c x)) = j x; rw [hc, hc, Complex.conj_conj])
  have cc' : ∀ y, c (c y) = y := fun y => by change (c * c) y = y; rw [cc]; rfl
  let K' : Fld := K ⊔ E
  haveI : FiniteDimensional ℚ K' := IntermediateField.finiteDimensional_sup K E
  haveI : NumberField K' := { to_finiteDimensional := inferInstance }
  haveI := WeilDeligneTheory.max_smul c hP
  have hne : P.under (𝓞 K') ≠ (c • P).under (𝓞 K') := fun e => by
    obtain ⟨g, hg, eg⟩ := trans_primes K' P (c • P) e
    obtain ⟨g1, g2⟩ := mem_Gal_sup.1 hg
    have : g⁻¹ * c ∈ AutomorphyLiftingStatement.loc K P := lEK ▸ Subgroup.mem_inf.2
      ⟨mem_Dec.2 (by rw [mul_smul, eg, inv_smul_smul]), mul_mem (inv_mem g2) cE⟩
    exact cK (by simpa using mul_mem g1 (Subgroup.mem_inf.1 this).2)
  obtain ⟨d, hd0, hdi⟩ := IsAlgebraic.exists_integral_multiple
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ Qb).2 (Algebra.IsAlgebraic.isAlgebraic δ))
  let α : Zb := ⟨(d : Qb) * δ, by rw [← zsmul_eq_mul]; exact hdi⟩
  have αK : (d : Qb) * δ ∈ K := K.mul_mem (intCast_mem K d) hδK
  have cαK : c ((d : Qb) * δ) ∈ K := by rw [AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.conj_eq K cF cK ⟨_, αK⟩]; exact Subtype.prop _
  obtain ⟨N₂, hN₂⟩ := exists_alg (k := K') (c • α) (le_sup_left (a := K) (b := E) cαK)
  have αne : α ≠ 0 := fun e => mul_ne_zero (Int.cast_ne_zero.2 hd0) hδ (congrArg (fun x : Zb => (x : Qb)) e)
  have n₂ : (4 : 𝓞 K') * N₂ ≠ 0 := mul_ne_zero (by norm_num) fun e => αne (by
    have : c • α = 0 := by rw [← hN₂, e, map_zero]
    rw [← one_smul G α, ← cc, mul_smul, this, smul_zero])
  obtain ⟨t, ⟨a1, ha1, b1, hb1, e1⟩, a2, ha2, b2, hb2, e2⟩ :=
    WeakApproximationLemmas.dens K' P (c • P) hne (by norm_num : (4 : 𝓞 K') ≠ 0) n₂
  have e1' : (b1 : Qb) * (((t : K') : Qb) - 1) = 4 * a1 := by
    have := congrArg (algebraMap Zb Qb) e1
    simp only [map_mul, map_sub, map_one, map_ofNat] at this; exact this
  rw [map_mul, map_ofNat, hN₂] at e2
  have e2' : (b2 : Qb) * ((t : K') : Qb) = 4 * c ((d : Qb) * δ) * a2 := by
    have := congrArg (algebraMap Zb Qb) e2
    simp only [map_mul, map_ofNat] at this; exact this
  have e2c := congrArg c e2'
  simp only [map_mul, map_ofNat, cc'] at e2c
  have hca2 : c • a2 ∈ P := by
    have := Ideal.smul_mem_pointwise_smul c a2 (c • P) ha2
    rwa [smul_smul, cc, one_smul] at this
  have ha : a1 * (c • b2) + b1 * (c • a2) * (c • α) ∈ P :=
    P.add_mem (P.mul_mem_right _ ha1) (P.mul_mem_right _ (P.mul_mem_left _ hca2))
  have hb : b1 * (c • b2) ∉ P := fun m => (hP.isPrime.mem_or_mem m).elim hb1 fun m' => hb2 (by
    have := Ideal.smul_mem_pointwise_smul c (c • b2) P m'
    rwa [smul_smul, cc, one_smul] at this)
  have heq : ((b1 * (c • b2) : Zb) : Qb) * (((t : K') : Qb) * δ + c (((t : K') : Qb) * δ) - δ) =
      4 * ((a1 * (c • b2) + b1 * (c • a2) * (c • α) : Zb) : Qb) * δ := by
    change (b1 : Qb) * c b2 * _ = 4 * ((a1 : Qb) * c b2 + b1 * c a2 * c ((d : Qb) * δ)) * δ
    simp only [map_mul, map_intCast]
    linear_combination (c b2 * δ) * e1' + (b1 * c δ) * e2c
  obtain ⟨y, hy0, hy, hfix⟩ := WeakApproximationLemmas.root P ha hb hδ heq
  have hE : ((t : K') : Qb) * δ + c (((t : K') : Qb) * δ) ∈ E :=
    WeakApproximationLemmas.tr_mem cE cK cc (fun g hg h hh => two g (Gal_anti sE.1 hg) h (Gal_anti sE.1 hh))
      (fun g hg h hh => nor g (Gal_anti sE.1 hg) h hh) (K'.mul_mem (t : K').2 (le_sup_left (a := K) (b := E) hδK))
  refine ⟨E, _, y, ⟨fE, trE⟩, PolarisedDeformation.kb.maximalReal_eq_maximalReal K ▸ sE.1, lEK, hE, hy ▸ mul_ne_zero (pow_ne_zero 2 hy0) hδ, hy,
    fun g hg => hfix g (Subgroup.mem_inf.1 hg).1 (mem_Gal.1 (Subgroup.mem_inf.1 hg).2 δ hδK)
      (mem_Gal.1 (Subgroup.mem_inf.1 (lEK ▸ hg : g ∈ AutomorphyLiftingStatement.loc E P)).2 _ hE)⟩

end TotallyRealModularity

end
end
section
open Polynomial
noncomputable section
namespace TotallyRealModularity.CubicSexticDiscriminant

lemma cubic_curve_discriminant {R : Type} [CommRing R] (g₀ g₁ g₂ g₃ : R) : (weierstrassOfCubic g₀ g₁ g₂ g₃).Δ = 16 * g₃ ^ 2 *
    (g₂ ^ 2 * g₁ ^ 2 - 4 * g₃ * g₁ ^ 3 - 4 * g₂ ^ 3 * g₀ - 27 * g₃ ^ 2 * g₀ ^ 2 + 18 * g₃ * g₂ * g₁ * g₀) := by
  simp only [weierstrassOfCubic, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  ring

lemma six_swap {R : Type} [CommRing R] (d g₀ g₁ g₂ g₃ : R) : six (-d) g₃ g₂ g₁ g₀ = six d g₀ g₁ g₂ g₃ := by
  simp only [six, map_neg]; ring

lemma unit_eval {L : Type} [Field L] {p : L[X]} (h : IsUnit p) (x y : L) : p.eval x = p.eval y := by
  obtain ⟨r, -, rfl⟩ := Polynomial.isUnit_iff.1 h
  simp

lemma Q_nu {L : Type} [Field L] [CharZero L] {d : L} (hd : d ≠ 0) (t : L) :
    ¬ IsUnit ((X - C d) ^ 2 - C t * (X + C d) ^ 2) := by
  intro h
  have e1 := unit_eval h d (-d)
  have e2 := unit_eval h 0 (-d)
  simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C, eval_add] at e1 e2
  have : d ^ 2 = 0 := by linear_combination (1 / 8 : L) * e1 - (1 / 2 : L) * e2
  exact hd (pow_eq_zero_iff two_ne_zero |>.1 this)

lemma lin_nu {L : Type} [Field L] [CharZero L] {d : L} (hd : d ≠ 0) : ¬ IsUnit (X + C d) := by
  intro h
  have e1 := unit_eval h d (-d)
  simp only [eval_add, eval_X, eval_C] at e1
  exact hd (by linear_combination (1 / 2 : L) * e1)

lemma core {L : Type} [Field L] [IsAlgClosed L] [CharZero L] {d : L} (g₀ g₁ g₂ g₃ : L) (hd : d ≠ 0)
    (hs : Squarefree (six d g₀ g₁ g₂ g₃)) : (weierstrassOfCubic g₀ g₁ g₂ g₃).Δ ≠ 0 := by
  have h3 : g₃ ≠ 0 := by
    rintro rfl
    refine lin_nu hd (hs _ ⟨C g₀ * (X + C d) ^ 4 + C g₁ * (X - C d) ^ 2 * (X + C d) ^ 2 + C g₂ * (X - C d) ^ 4, ?_⟩)
    simp only [six, map_zero]; ring
  rw [cubic_curve_discriminant]
  refine mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ h3)) ?_
  intro hD
  let P : Cubic L := ⟨g₃, g₂, g₁, g₀⟩
  obtain ⟨x, y, z, hr⟩ := (Cubic.splits_iff_roots_eq_three (φ := RingHom.id L) (P := P) h3).1
    (IsAlgClosed.splits _)
  have hb := Cubic.b_eq_three_roots (P := P) h3 hr
  have hc := Cubic.c_eq_three_roots (P := P) h3 hr
  have hd' := Cubic.d_eq_three_roots (P := P) h3 hr
  simp only [RingHom.id_apply, P] at hb hc hd'
  have hne : ¬ P.discr ≠ 0 := by
    simp only [Cubic.discr, P, not_not]; linear_combination hD
  rw [Cubic.discr_ne_zero_iff_roots_ne h3 hr] at hne
  let Q : L → L[X] := fun t => (X - C d) ^ 2 - C t * (X + C d) ^ 2
  have hsix : six d g₀ g₁ g₂ g₃ = C g₃ * Q x * Q y * Q z := by
    simp only [six, Q, hb, hc, hd', map_mul, map_neg, map_add]; ring
  have key : ∀ r s, Q r * Q r * (C g₃ * Q s) = six d g₀ g₁ g₂ g₃ → False := fun r s h =>
    Q_nu hd r (hs _ ⟨_, h.symm⟩)
  by_cases hxy : x = y
  · exact key x z (by rw [hsix, hxy]; ring)
  by_cases hxz : x = z
  · exact key x y (by rw [hsix, hxz]; ring)
  exact key y x (by rw [hsix, of_not_not fun h => hne ⟨hxy, hxz, h⟩]; ring)

end TotallyRealModularity.CubicSexticDiscriminant

namespace TotallyRealModularity.CubicSexticDiscriminant

def CubicCoefficientPolys : Fin 4 → MvPolynomial (Fin 5) ℤ :=
  let d := MvPolynomial.X (R := ℤ) (0 : Fin 5); let a := MvPolynomial.X (R := ℤ) (1 : Fin 5)
  let b := MvPolynomial.X (R := ℤ) (2 : Fin 5); let c := MvPolynomial.X (R := ℤ) (3 : Fin 5)
  let e := MvPolynomial.X (R := ℤ) (4 : Fin 5)
  ![2 * a * d ^ 6 + 2 * b * d ^ 5 + 2 * c * d ^ 4 + e * d ^ 3,
    30 * a * d ^ 6 + 10 * b * d ^ 5 - 2 * c * d ^ 4 - 3 * e * d ^ 3,
    30 * a * d ^ 6 - 10 * b * d ^ 5 - 2 * c * d ^ 4 + 3 * e * d ^ 3,
    2 * a * d ^ 6 - 2 * b * d ^ 5 + 2 * c * d ^ 4 - e * d ^ 3]

section
variable {R : Type} [CommRing R] (d a b c e : R)
lemma G0 : MvPolynomial.aeval ![d, a, b, c, e] (CubicCoefficientPolys 0) = 2 * a * d ^ 6 + 2 * b * d ^ 5 + 2 * c * d ^ 4 + e * d ^ 3 := by
  simp [CubicCoefficientPolys]
lemma G1 : MvPolynomial.aeval ![d, a, b, c, e] (CubicCoefficientPolys 1) = 30 * a * d ^ 6 + 10 * b * d ^ 5 - 2 * c * d ^ 4 - 3 * e * d ^ 3 := by
  simp [CubicCoefficientPolys]
lemma G2 : MvPolynomial.aeval ![d, a, b, c, e] (CubicCoefficientPolys 2) = 30 * a * d ^ 6 - 10 * b * d ^ 5 - 2 * c * d ^ 4 + 3 * e * d ^ 3 := by
  simp [CubicCoefficientPolys]
lemma G3 : MvPolynomial.aeval ![d, a, b, c, e] (CubicCoefficientPolys 3) = 2 * a * d ^ 6 - 2 * b * d ^ 5 + 2 * c * d ^ 4 - e * d ^ 3 := by
  simp [CubicCoefficientPolys]

lemma ident : C ((8 * d ^ 3) ^ 2) * sextic (d ^ 2) a b c e = six d (2 * a * d ^ 6 + 2 * b * d ^ 5 + 2 * c * d ^ 4 + e * d ^ 3)
    (30 * a * d ^ 6 + 10 * b * d ^ 5 - 2 * c * d ^ 4 - 3 * e * d ^ 3)
    (30 * a * d ^ 6 - 10 * b * d ^ 5 - 2 * c * d ^ 4 + 3 * e * d ^ 3) (2 * a * d ^ 6 - 2 * b * d ^ 5 + 2 * c * d ^ 4 - e * d ^ 3) := by
  simp only [sextic, six, map_add, map_sub, map_mul, map_pow, map_ofNat]; ring
end

lemma sq_C_mul {L : Type} [Field L] {u : L} (hu : u ≠ 0) {p : L[X]} (hp : Squarefree p) : Squarefree (C u * p) :=
  fun x hx => hp x ((isUnit_C.2 (Ne.isUnit hu)).dvd_mul_left.1 hx)

theorem nrm' : Nrm := by
  refine ⟨CubicCoefficientPolys, fun R _ d a b c e => ⟨?_, ?_, ?_⟩⟩
  · intro i; fin_cases i <;> simp only [Fin.rev] <;> simp [CubicCoefficientPolys] <;> ring
  · simp only [Fin.isValue, G0, G1, G2, G3]; exact ident d a b c e
  intro K _ _ i hd hsq _
  simp only [Fin.isValue, G0, G1, G2, G3]
  let L := AlgebraicClosure K
  have : CharZero L := (RingHom.charZero_iff (algebraMap K L).injective).1 inferInstance
  let j : R →+* L := (algebraMap K L).comp i
  have hjd : j d ≠ 0 := by simpa [j] using hd
  have hsep : ((sextic (d ^ 2) a b c e).map j).Separable := by
    rw [← Polynomial.map_map]; exact (PerfectField.separable_iff_squarefree.2 hsq).map
  have hmap := congrArg (Polynomial.map j) (ident d a b c e)
  simp only [Polynomial.map_mul, Polynomial.map_C, six, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_X] at hmap
  have hs : Squarefree (six (j d) (j (2 * a * d ^ 6 + 2 * b * d ^ 5 + 2 * c * d ^ 4 + e * d ^ 3))
      (j (30 * a * d ^ 6 + 10 * b * d ^ 5 - 2 * c * d ^ 4 - 3 * e * d ^ 3))
      (j (30 * a * d ^ 6 - 10 * b * d ^ 5 - 2 * c * d ^ 4 + 3 * e * d ^ 3))
      (j (2 * a * d ^ 6 - 2 * b * d ^ 5 + 2 * c * d ^ 4 - e * d ^ 3))) := by
    rw [six, ← hmap]
    refine sq_C_mul ?_ hsep.squarefree
    rw [map_pow, map_mul, map_pow, map_ofNat]; exact pow_ne_zero _ (mul_ne_zero (by norm_num) (pow_ne_zero _ hjd))
  have hΔ : ∀ g₀ g₁ g₂ g₃ : R, j (weierstrassOfCubic g₀ g₁ g₂ g₃).Δ = (weierstrassOfCubic (j g₀) (j g₁) (j g₂) (j g₃)).Δ := by
    intro g₀ g₁ g₂ g₃; simp only [cubic_curve_discriminant, map_mul, map_sub, map_add, map_pow, map_ofNat]
  have hinj : ∀ x : K, algebraMap K L x ≠ 0 → x ≠ 0 := fun x h hx => h (by simp [hx])
  refine ⟨hinj _ ?_, hinj _ ?_⟩
  · rw [← RingHom.comp_apply]; exact (hΔ _ _ _ _).trans_ne (core _ _ _ _ hjd hs)
  · rw [← RingHom.comp_apply]; refine (hΔ _ _ _ _).trans_ne (core _ _ _ _ (neg_ne_zero.2 hjd) ?_)
    rwa [six_swap]

end TotallyRealModularity.CubicSexticDiscriminant
end
end
section
open Polynomial
open scoped Classical
noncomputable section
namespace TotallyRealModularity.CubicSexticDiscriminant

section
variable {κ : Type} [Field κ] [Fintype κ]

def ptEquiv (W : WeierstrassCurve.Affine κ) : W.Point ≃ Option {xy : κ × κ // W.Nonsingular xy.1 xy.2} where
  toFun
    | .zero => none
    | .some x y h => some ⟨(x, y), h⟩
  invFun
    | none => .zero
    | some p => .some p.1.1 p.1.2 p.2
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by rintro (_ | ⟨⟨_, _⟩, _⟩) <;> rfl

omit [Fintype κ] in
lemma ringChar_ne_two (h2 : (2 : κ) ≠ 0) : ringChar κ ≠ 2 := by
  intro h; apply h2
  have := ringChar.Nat.cast_ringChar (R := κ); rw [h] at this; exact_mod_cast this

lemma card_pts (h2 : (2 : κ) ≠ 0) (a₂ a₄ a₆ : κ) (hΔ : (⟨0, a₂, 0, a₄, a₆⟩ : WeierstrassCurve κ).Δ ≠ 0) :
    (Nat.card (⟨0, a₂, 0, a₄, a₆⟩ : WeierstrassCurve κ).toAffine.Point : ℤ) =
      Fintype.card κ + 1 + ∑ x : κ, quadraticChar κ (x ^ 3 + a₂ * x ^ 2 + a₄ * x + a₆) := by
  classical
  set W : WeierstrassCurve κ := ⟨0, a₂, 0, a₄, a₆⟩
  have : W.IsElliptic := ⟨Ne.isUnit hΔ⟩
  have e1 : {xy : κ × κ // W.toAffine.Nonsingular xy.1 xy.2} ≃ Σ x : κ, {y : κ // y ^ 2 = x ^ 3 + a₂ * x ^ 2 + a₄ * x + a₆} :=
    (Equiv.subtypeEquivRight fun xy => by
      rw [← WeierstrassCurve.Affine.equation_iff_nonsingular, WeierstrassCurve.Affine.equation_iff]
      simp [W]).trans
    (Equiv.subtypeProdEquivSigmaSubtype fun x y => y ^ 2 = x ^ 3 + a₂ * x ^ 2 + a₄ * x + a₆)
  rw [Nat.card_congr ((ptEquiv _).trans (Equiv.optionCongr e1)), Nat.card_eq_fintype_card, Fintype.card_option,
    Fintype.card_sigma]
  push_cast
  have hc : ∀ x : κ, (Fintype.card {y : κ // y ^ 2 = x ^ 3 + a₂ * x ^ 2 + a₄ * x + a₆} : ℤ) =
      1 + quadraticChar κ (x ^ 3 + a₂ * x ^ 2 + a₄ * x + a₆) := fun x => by
    rw [Fintype.card_subtype, add_comm (1 : ℤ), ← quadraticChar_card_sqrts (ringChar_ne_two h2), Set.toFinset_ofPred]
  simp only [hc, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  ring
end

end TotallyRealModularity.CubicSexticDiscriminant

namespace TotallyRealModularity.CubicSexticDiscriminant
section
variable {κ : Type} [Field κ] [Fintype κ]

lemma chi_sq (s y : κ) (hs : s ≠ 0) : quadraticChar κ (s ^ 2 * y) = quadraticChar κ y := by
  rw [map_mul, quadraticChar_sq_one' hs, one_mul]

lemma sq_sum (h2 : (2 : κ) ≠ 0) (h : κ → ℤ) : ∑ t : κ, h (t ^ 2) = ∑ T : κ, (1 + quadraticChar κ T) * h T := by
  rw [← Finset.sum_fiberwise Finset.univ (fun t : κ => t ^ 2) (fun t => h (t ^ 2))]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.sum_congr rfl (fun t ht => by rw [(Finset.mem_filter.1 ht).2]), Finset.sum_const, nsmul_eq_mul,
    add_comm (1 : ℤ), ← quadraticChar_card_sqrts (ringChar_ne_two h2), Set.toFinset_ofPred]

lemma inv_sum (h : κ → ℤ) : ∑ S : κ, h S⁻¹ = ∑ T : κ, h T :=
  Fintype.sum_equiv (Equiv.inv κ) _ _ fun _ => rfl

lemma e_sum (g₀ g₁ g₂ g₃ : κ) (h3 : g₃ ≠ 0) :
    ∑ x : κ, quadraticChar κ (x ^ 3 + g₂ * x ^ 2 + g₁ * g₃ * x + g₀ * g₃ ^ 2) =
      ∑ T : κ, quadraticChar κ (g₀ + g₁ * T + g₂ * T ^ 2 + g₃ * T ^ 3) := by
  rw [← Equiv.sum_comp (Equiv.mulLeft₀ g₃ h3)]
  refine Finset.sum_congr rfl fun T _ => ?_
  have e : (g₃ * T) ^ 3 + g₂ * (g₃ * T) ^ 2 + g₁ * g₃ * (g₃ * T) + g₀ * g₃ ^ 2 =
      g₃ ^ 2 * (g₀ + g₁ * T + g₂ * T ^ 2 + g₃ * T ^ 3) := by ring
  rw [show (Equiv.mulLeft₀ g₃ h3) T = g₃ * T from rfl, e, chi_sq g₃ _ h3]

lemma rev_sum (g₀ g₁ g₂ g₃ : κ) : ∑ S : κ, quadraticChar κ (g₃ + g₂ * S + g₁ * S ^ 2 + g₀ * S ^ 3) =
    quadraticChar κ g₃ + ∑ T : κ, quadraticChar κ (T * (g₀ + g₁ * T + g₂ * T ^ 2 + g₃ * T ^ 3)) := by
  have pt : ∀ S : κ, quadraticChar κ (g₃ + g₂ * S + g₁ * S ^ 2 + g₀ * S ^ 3) = (if S = 0 then quadraticChar κ g₃ else 0) +
      quadraticChar κ (S⁻¹ * (g₀ + g₁ * S⁻¹ + g₂ * S⁻¹ ^ 2 + g₃ * S⁻¹ ^ 3)) := by
    intro S
    by_cases hS : S = 0
    · simp [hS]
    rw [if_neg hS, zero_add, ← chi_sq (S ^ 2) (S⁻¹ * (g₀ + g₁ * S⁻¹ + g₂ * S⁻¹ ^ 2 + g₃ * S⁻¹ ^ 3)) (pow_ne_zero 2 hS)]
    have hu : S * S⁻¹ = 1 := mul_inv_cancel₀ hS
    congr 1
    linear_combination (-(g₃ * (1 + S * S⁻¹ + S ^ 2 * S⁻¹ ^ 2 + S ^ 3 * S⁻¹ ^ 3) + g₂ * S * (1 + S * S⁻¹ + S ^ 2 * S⁻¹ ^ 2) +
      g₁ * S ^ 2 * (1 + S * S⁻¹) + g₀ * S ^ 3)) * hu
  rw [Finset.sum_congr rfl (fun S _ => pt S), Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (0 : κ),
    if_pos (Finset.mem_univ _), inv_sum (fun T => quadraticChar κ (T * (g₀ + g₁ * T + g₂ * T ^ 2 + g₃ * T ^ 3)))]

end
end TotallyRealModularity.CubicSexticDiscriminant
end
end
section
open Polynomial
open scoped Classical
noncomputable section
namespace TotallyRealModularity.CubicSexticDiscriminant
section
variable {κ : Type} [Field κ] [Fintype κ]

omit [Fintype κ] in
lemma c6 (d : κ) (i j n : ℕ) (h : i + j = n) : ((X - C d) ^ i * (X + C d) ^ j).coeff n = 1 := by
  have hm : ((X - C d) ^ i * (X + C d) ^ j).Monic := ((monic_X_sub_C d).pow i).mul ((monic_X_add_C d).pow j)
  have hn : ((X - C d) ^ i * (X + C d) ^ j).natDegree = n := by
    rw [((monic_X_sub_C d).pow i).natDegree_mul ((monic_X_add_C d).pow j), (monic_X_sub_C d).natDegree_pow,
      (monic_X_add_C d).natDegree_pow, natDegree_X_sub_C, natDegree_X_add_C, ← h]; ring
  rw [← hn]; exact hm.coeff_natDegree

omit [Fintype κ] in
lemma six_c6 (d g₀ g₁ g₂ g₃ : κ) : (six d g₀ g₁ g₂ g₃).coeff 6 = g₀ + g₁ + g₂ + g₃ := by
  have e : six d g₀ g₁ g₂ g₃ = C g₀ * ((X - C d) ^ 0 * (X + C d) ^ 6) + C g₁ * ((X - C d) ^ 2 * (X + C d) ^ 4) +
      C g₂ * ((X - C d) ^ 4 * (X + C d) ^ 2) + C g₃ * ((X - C d) ^ 6 * (X + C d) ^ 0) := by
    simp only [six, pow_zero, one_mul, mul_one]; ring
  rw [e]; simp only [coeff_add, coeff_C_mul]
  rw [c6 d 0 6 6 rfl, c6 d 2 4 6 rfl, c6 d 4 2 6 rfl, c6 d 6 0 6 rfl]; ring

lemma sum_quadraticChar_mobius_substitution (h2 : (2 : κ) ≠ 0) (d g₀ g₁ g₂ g₃ : κ) (hd : d ≠ 0) :
    ∑ x : κ, quadraticChar κ ((six d g₀ g₁ g₂ g₃).eval x) =
      ∑ t : κ, quadraticChar κ (g₀ + g₁ * t ^ 2 + g₂ * (t ^ 2) ^ 2 + g₃ * (t ^ 2) ^ 3) -
        quadraticChar κ (g₀ + g₁ + g₂ + g₃) + quadraticChar κ g₃ := by
  let μ : κ → κ := fun x => if x = -d then 1 else (x - d) / (x + d)
  let ν : κ → κ := fun t => if t = 1 then -d else d * (1 + t) / (1 - t)
  have hxd : ∀ x : κ, x ≠ -d → x + d ≠ 0 := fun x hx h => hx (eq_neg_of_add_eq_zero_left h)
  have hne : ∀ x : κ, x ≠ -d → (x - d) / (x + d) ≠ 1 := by
    intro x hx h
    rw [div_eq_one_iff_eq (hxd x hx)] at h
    apply hd
    have : (2 : κ) * d = 0 := by linear_combination -h
    exact (mul_eq_zero.1 this).resolve_left h2
  have hli : Function.LeftInverse ν μ := by
    intro x
    by_cases hx : x = -d
    · simp [μ, ν, hx]
    · have h1 := hne x hx
      have h0 := hxd x hx
      simp only [μ, ν, if_neg hx, if_neg h1]
      have h3 : 1 - (x - d) / (x + d) ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
      rw [div_eq_iff h3]; field_simp; ring
  have hbij : Function.Bijective μ := Finite.injective_iff_bijective.1 hli.injective
  rw [Fintype.sum_bijective μ hbij _ (fun t => (if t = 1 then quadraticChar κ g₃ - quadraticChar κ (g₀ + g₁ + g₂ + g₃)
      else 0) + quadraticChar κ (g₀ + g₁ * t ^ 2 + g₂ * (t ^ 2) ^ 2 + g₃ * (t ^ 2) ^ 3)) ?_]
  · rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (1 : κ), if_pos (Finset.mem_univ _)]; ring
  intro x
  by_cases hx : x = -d
  · have e : (six d g₀ g₁ g₂ g₃).eval x = ((-2 * d) ^ 3) ^ 2 * g₃ := by
      subst hx; simp only [six, eval_add, eval_mul, eval_C, eval_pow, eval_sub, eval_X]; ring
    have h8 : (-2 * d) ^ 3 ≠ 0 := pow_ne_zero 3 (mul_ne_zero (neg_ne_zero.2 h2) hd)
    simp only [μ, if_pos hx, if_true, one_pow, mul_one]
    rw [e, chi_sq _ _ h8]; ring
  · have h0 := hxd x hx
    have e : (six d g₀ g₁ g₂ g₃).eval x = ((x + d) ^ 3) ^ 2 * (g₀ + g₁ * ((x - d) / (x + d)) ^ 2 +
        g₂ * (((x - d) / (x + d)) ^ 2) ^ 2 + g₃ * (((x - d) / (x + d)) ^ 2) ^ 3) := by
      simp only [six, eval_add, eval_mul, eval_C, eval_pow, eval_sub, eval_X]; field_simp
    simp only [μ, if_neg hx, if_neg (hne x hx), zero_add]
    rw [e, chi_sq _ _ (pow_ne_zero 3 h0)]
end
end TotallyRealModularity.CubicSexticDiscriminant

namespace TotallyRealModularity.CubicSexticDiscriminant

theorem chs_holds₂ : CubicCharacterSumIdentities := by
  intro κ _ _ h2
  refine ⟨fun f n d g₀ g₁ g₂ g₃ hn hd hΔ1 hΔ2 hf => ?_, fun D a b c e hD => ?_⟩
  · have h3 : g₃ ≠ 0 := by rintro rfl; apply hΔ1; rw [cubic_curve_discriminant]; ring
    have h0 : g₀ ≠ 0 := by rintro rfl; apply hΔ2; rw [cubic_curve_discriminant]; ring
    have c1 := card_pts h2 g₂ (g₁ * g₃) (g₀ * g₃ ^ 2) hΔ1
    have c2 := card_pts h2 g₁ (g₂ * g₀) (g₃ * g₀ ^ 2) hΔ2
    rw [e_sum g₀ g₁ g₂ g₃ h3] at c1
    rw [e_sum g₃ g₂ g₁ g₀ h0, rev_sum] at c2
    have hev : ∀ x, quadraticChar κ (f.eval x) = quadraticChar κ ((six d g₀ g₁ g₂ g₃).eval x) := fun x => by
      rw [← hf, eval_mul, eval_C, chi_sq n _ hn]
    have hc6 : quadraticChar κ (f.coeff 6) = quadraticChar κ (g₀ + g₁ + g₂ + g₃) := by
      rw [← chi_sq n _ hn, ← coeff_C_mul, hf, six_c6]
    have hm := sum_quadraticChar_mobius_substitution h2 d g₀ g₁ g₂ g₃ hd
    have hs := sq_sum h2 (fun T => quadraticChar κ (g₀ + g₁ * T + g₂ * T ^ 2 + g₃ * T ^ 3))
    simp only [add_mul, one_mul, ← map_mul, Finset.sum_add_distrib] at hs
    have e2 : ∀ x : κ, f.eval₂ (RingHom.id κ) x = f.eval x := fun _ => rfl
    simp only [genusTwoFrobeniusTrace, e2, RingHom.id_apply, hev, hc6, weierstrassOfCubic]
    rw [hm]
    linarith
  · have hD0 : D ≠ 0 := fun h => hD (h ▸ IsSquare.zero)
    have hχ : quadraticChar κ D = -1 := quadraticChar_neg_one_iff_not_isSquare.2 hD
    have hev : ∀ x, (sextic D a b c e).eval x =
        a * x ^ 6 + b * x ^ 5 + c * x ^ 4 + e * x ^ 3 + c * D * x ^ 2 + b * D ^ 2 * x + a * D ^ 3 := fun x => by
      simp [sextic]
    have hc : (sextic D a b c e).coeff 6 = a := by
      simp only [sextic, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]; norm_num
    let ι : κ → κ := fun x => if x = 0 then 0 else D / x
    have hinv : Function.Involutive ι := by
      intro x; by_cases hx : x = 0
      · simp [ι, hx]
      · simp [ι, hx, hD0]
    let H : κ → ℤ := fun x => quadraticChar κ ((sextic D a b c e).eval x) -
      if x = 0 then quadraticChar κ ((sextic D a b c e).eval 0) else 0
    have hH : ∀ x, H (ι x) = -H x := by
      intro x; by_cases hx : x = 0
      · simp [H, ι, hx]
      have hDx : D / x ≠ 0 := div_ne_zero hD0 hx
      have e : (sextic D a b c e).eval (D / x) = (D / x ^ 3) ^ 2 * (D * (sextic D a b c e).eval x) := by
        rw [hev, hev]; field_simp; ring
      simp only [H, ι, if_neg hx, if_neg hDx, sub_zero]
      rw [e, chi_sq _ _ (div_ne_zero hD0 (pow_ne_zero 3 hx)), map_mul, hχ]; ring
    have hsum := Fintype.sum_bijective ι hinv.bijective (fun x => H (ι x)) H (fun _ => rfl)
    simp only [hH, Finset.sum_neg_distrib] at hsum
    have hz : ∑ x, H x = 0 := by linarith
    have hs : ∑ x, quadraticChar κ ((sextic D a b c e).eval x) = ∑ x, H x + quadraticChar κ ((sextic D a b c e).eval 0) := by
      simp only [H, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]; ring
    have h0 : quadraticChar κ ((sextic D a b c e).eval 0) = -quadraticChar κ a := by
      rw [hev]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, zero_add,
        map_mul, map_pow, hχ]; ring
    have e2 : ∀ x : κ, (sextic D a b c e).eval₂ (RingHom.id κ) x = (sextic D a b c e).eval x := fun _ => rfl
    simp only [genusTwoFrobeniusTrace, e2, RingHom.id_apply, hc]
    rw [hs, hz, h0]; ring

end TotallyRealModularity.CubicSexticDiscriminant
end
end
section
open Polynomial NumberField
open scoped Classical
noncomputable section
namespace TotallyRealModularity.SexticCubicBaseChange

variable {R S : Type} [CommRing R] [CommRing S]

theorem sextic_map (f : R →+* S) (D a b c e : R) :
    (sextic D a b c e).map f = sextic (f D) (f a) (f b) (f c) (f e) := by
  simp [sextic]

theorem six_map (f : R →+* S) (d g₀ g₁ g₂ g₃ : R) :
    (six d g₀ g₁ g₂ g₃).map f = six (f d) (f g₀) (f g₁) (f g₂) (f g₃) := by
  simp [six]

theorem cubic_map (f : R →+* S) (g₀ g₁ g₂ g₃ : R) :
    (weierstrassOfCubic g₀ g₁ g₂ g₃).map f = weierstrassOfCubic (f g₀) (f g₁) (f g₂) (f g₃) := by
  simp [weierstrassOfCubic, WeierstrassCurve.map]

theorem genusTwoFrobeniusTrace_eq_map {κ : Type} [Field κ] [Fintype κ] (φ : R →+* κ) (f : R[X]) :
    genusTwoFrobeniusTrace φ f = genusTwoFrobeniusTrace (RingHom.id κ) (f.map φ) := by
  simp [genusTwoFrobeniusTrace, eval₂_eq_eval_map, coeff_map]

theorem aeval_hom (σ : R →+* R) (x : Fin 5 → R) (P : MvPolynomial (Fin 5) ℤ) :
    σ (MvPolynomial.aeval x P) = MvPolynomial.aeval (σ ∘ x) P := by
  induction P using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]


theorem cub_reverse_point_card_identity (chs : CubicCharacterSumIdentities) {κ : Type} [Field κ] [Fintype κ] (h2 : (2 : κ) ≠ 0) (ψ : R →+* κ)
    (d a b c e g₀ g₁ g₂ g₃ : R) (h : C ((8 * d ^ 3) ^ 2) * sextic (d ^ 2) a b c e = six d g₀ g₁ g₂ g₃)
    (hd : ψ d ≠ 0) (h1 : ψ (weierstrassOfCubic g₀ g₁ g₂ g₃).Δ ≠ 0) (h1' : ψ (weierstrassOfCubic g₃ g₂ g₁ g₀).Δ ≠ 0) :
    genusTwoFrobeniusTrace ψ (sextic (d ^ 2) a b c e) =
      ((Fintype.card κ + 1 - Nat.card ((weierstrassOfCubic g₀ g₁ g₂ g₃).map ψ).toAffine.Point : ℤ) +
      (Fintype.card κ + 1 - Nat.card ((weierstrassOfCubic g₃ g₂ g₁ g₀).map ψ).toAffine.Point : ℤ)) := by
  rw [genusTwoFrobeniusTrace_eq_map, cubic_map, cubic_map]
  refine (chs κ h2).1 _ (ψ (8 * d ^ 3)) (ψ d) _ _ _ _ ?_ hd ?_ ?_ ?_
  · have e8 : (8 : κ) = 2 ^ 3 := by norm_num
    rw [map_mul, map_pow, map_ofNat, e8]; exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ hd)
  · rwa [← cubic_map, WeierstrassCurve.map_Δ]
  · rwa [← cubic_map, WeierstrassCurve.map_Δ]
  · have := congrArg (Polynomial.map ψ) h
    rw [Polynomial.map_mul, map_C, sextic_map, six_map] at this
    rw [sextic_map]
    simp only [map_pow ψ] at this ⊢
    exact this

theorem nrm_rev (d a b c e : R) (G : Fin 4 → MvPolynomial (Fin 5) ℤ)
    (hG : ∀ i : Fin 4, MvPolynomial.aeval ![-d, a, b, c, e] (G i) = MvPolynomial.aeval ![d, a, b, c, e] (G i.rev))
    (σ : R →+* R) (hd : σ d = -d) (ha : σ a = a) (hb : σ b = b) (hc : σ c = c) (he : σ e = e) (i : Fin 4) :
    σ (MvPolynomial.aeval ![d, a, b, c, e] (G i)) = MvPolynomial.aeval ![d, a, b, c, e] (G i.rev) := by
  have : σ ∘ ![d, a, b, c, e] = ![-d, a, b, c, e] := by
    funext j; fin_cases j <;> simp [hd, ha, hb, hc, he]
  rw [aeval_hom, this, hG]

theorem exists_nthRoots_two_eq_and_sq (α : ℂ) : ∃ r : ℂ, nthRoots 2 α = {r, -r} ∧ r ^ 2 = α := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq α two_pos
  refine ⟨r, ?_, hr⟩
  have e : (X ^ 2 - C α : ℂ[X]) = (X - C r) * (X - C (-r)) := by
    rw [← hr, map_pow, map_neg]; ring
  rw [nthRoots, e, roots_mul (mul_ne_zero (X_sub_C_ne_zero r) (X_sub_C_ne_zero (-r))), roots_X_sub_C,
    roots_X_sub_C]
  rfl

theorem bind_nthRoots_one (s : Multiset ℂ) : s.bind (nthRoots 1) = s := by
  have : ∀ α : ℂ, nthRoots 1 α = {α} := fun α => by simp [nthRoots, roots_X_sub_C]
  simp only [this]
  rw [Multiset.bind_singleton, Multiset.map_id']

theorem psum_odd (s : Multiset ℂ) {k : ℕ} (hk : Odd k) : ((s.bind (nthRoots 2)).map (· ^ k)).sum = 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons α s ih =>
    obtain ⟨r, hr, -⟩ := exists_nthRoots_two_eq_and_sq α
    rw [Multiset.cons_bind, Multiset.map_add, Multiset.sum_add, ih, hr]
    simp [hk.neg_pow]

theorem psum_even (s : Multiset ℂ) (m : ℕ) :
    ((s.bind (nthRoots 2)).map (· ^ (2 * m))).sum = 2 * (s.map (· ^ m)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons α s ih =>
    obtain ⟨r, hr, h2⟩ := exists_nthRoots_two_eq_and_sq α
    rw [Multiset.cons_bind, Multiset.map_add, Multiset.sum_add, ih, hr, Multiset.map_cons,
      Multiset.sum_cons]
    simp [pow_mul, h2]; ring

theorem sq_of_even {κ : Type} [Field κ] [Fintype κ] (q m : ℕ) (hq : Odd q) (hc : Fintype.card κ = q ^ (2 * m))
    (x : κ) (hx : x ^ q = x) : IsSquare x := by
  by_cases h0 : x = 0
  · exact ⟨0, by simp [h0]⟩
  obtain ⟨t, rfl⟩ := hq
  have hch : ringChar κ ≠ 2 := by
    intro h
    rw [FiniteField.even_card_iff_char_two, hc] at h
    have := (Odd.pow ⟨t, rfl⟩ : Odd ((2 * t + 1) ^ (2 * m)))
    rw [Nat.odd_iff] at this; omega
  rw [FiniteField.isSquare_iff hch h0]
  have h1 : x ^ (2 * t) = 1 := by
    have : x ^ (2 * t) * x = 1 * x := by rw [← pow_succ, hx, one_mul]
    exact mul_right_cancel₀ h0 this
  obtain ⟨j, hj⟩ := Nat.sub_dvd_pow_sub_pow ((2 * t + 1) ^ 2) 1 m
  have e1 : (2 * t + 1) ^ 2 - 1 = 2 * (2 * t) * (t + 1) := by
    have : (2 * t + 1) ^ 2 = 2 * (2 * t) * (t + 1) + 1 := by ring
    omega
  rw [one_pow, ← pow_mul, e1] at hj
  have hpos : 1 ≤ (2 * t + 1) ^ (2 * m) := Nat.one_le_pow _ _ (by omega)
  have e2 : Fintype.card κ / 2 = 2 * t * ((t + 1) * j) := by
    rw [hc]
    have : (2 * t + 1) ^ (2 * m) = 2 * (2 * t * ((t + 1) * j)) + 1 := by
      have : 2 * (2 * t) * (t + 1) * j = 2 * (2 * t * ((t + 1) * j)) := by ring
      omega
    omega
  rw [e2, pow_mul, h1, one_pow]

end TotallyRealModularity.SexticCubicBaseChange
end
end
section
open Polynomial NumberField IsDedekindDomain
open scoped Classical
set_option linter.deprecated false
set_option linter.style.haveILetI false
noncomputable section
namespace TotallyRealModularity.SexticCubicBaseChange

theorem ext_hom {A B κ : Type} [CommRing A] [CommRing B] [Field κ] [Algebra A B]
    (hinj : Function.Injective (algebraMap A B)) (σ : B →+* B) (d : B) (D : A)
    (hD : d ^ 2 = algebraMap A B D) (hσd : σ d = -d) (hσ : ∀ a, σ (algebraMap A B a) = algebraMap A B a)
    (h1 : ∀ x, ∃ u : A, algebraMap A B u = x + σ x) (h2 : ∀ x, ∃ u : A, algebraMap A B u = d * (x - σ x))
    (φ : A →+* κ) (h2κ : (2 : κ) ≠ 0) (hDκ : φ D ≠ 0) (r : κ) (hr : r ^ 2 = φ D) :
    ∃ ψ : B →+* κ, ψ.comp (algebraMap A B) = φ ∧ ψ d = r := by
  choose t1 ht1 using h1
  choose t2 ht2 using h2
  set i := algebraMap A B
  have a1 : ∀ x y, t1 (x + y) = t1 x + t1 y := fun x y => hinj (by simp only [map_add, ht1]; ring)
  have a2 : ∀ x y, t2 (x + y) = t2 x + t2 y := fun x y => hinj (by simp only [map_add, ht2]; ring)
  have m1 : ∀ x y, 2 * D * t1 (x * y) = D * t1 x * t1 y + t2 x * t2 y := fun x y => hinj (by
    simp only [map_add, map_mul, ht1, ht2, map_ofNat, ← hD]; ring)
  have m2 : ∀ x y, 2 * t2 (x * y) = t1 x * t2 y + t2 x * t1 y := fun x y => hinj (by
    simp only [map_add, map_mul, ht1, ht2, map_ofNat]; ring)
  have o1 : t1 1 = 2 := hinj (by rw [ht1, map_one, map_ofNat]; ring)
  have o2 : t2 1 = 0 := hinj (by rw [ht2, map_one, map_zero]; ring)
  have z1 : t1 0 = 0 := hinj (by rw [ht1, map_zero, map_zero]; ring)
  have z2 : t2 0 = 0 := hinj (by rw [ht2, map_zero, map_zero]; ring)
  have c1 : ∀ a, t1 (i a) = 2 * a := fun a => hinj (by rw [ht1, hσ, map_mul, map_ofNat]; ring)
  have c2 : ∀ a, t2 (i a) = 0 := fun a => hinj (by rw [ht2, hσ, map_zero]; ring)
  have d1 : t1 d = 0 := hinj (by rw [ht1, hσd, map_zero]; ring)
  have d2 : t2 d = 2 * D := hinj (by rw [ht2, hσd, map_mul, map_ofNat, ← hD]; ring)
  have h2' : φ 2 ≠ 0 := by rwa [map_ofNat]
  let ψ : B →+* κ :=
    { toFun := fun x => (φ (t1 x) + r * φ (t2 x) / φ D) / 2
      map_one' := by rw [o1, o2, map_zero, map_ofNat]; field_simp; ring
      map_zero' := by rw [z1, z2]; simp
      map_add' := fun x y => by rw [a1, a2, map_add, map_add]; ring
      map_mul' := fun x y => by
        have e1 := congrArg φ (m1 x y)
        have e2 := congrArg φ (m2 x y)
        simp only [map_add, map_mul, map_ofNat] at e1 e2
        have f1 : φ (t1 (x * y)) = (φ D * φ (t1 x) * φ (t1 y) + φ (t2 x) * φ (t2 y)) / (2 * φ D) := by
          field_simp; linear_combination e1
        have f2 : φ (t2 (x * y)) = (φ (t1 x) * φ (t2 y) + φ (t2 x) * φ (t1 y)) / 2 := by
          field_simp; linear_combination e2
        show (φ (t1 (x * y)) + r * φ (t2 (x * y)) / φ D) / 2 =
          (φ (t1 x) + r * φ (t2 x) / φ D) / 2 * ((φ (t1 y) + r * φ (t2 y) / φ D) / 2)
        rw [f1, f2]; field_simp; linear_combination (-(φ (t2 x) * φ (t2 y))) * hr }
  refine ⟨ψ, RingHom.ext fun a => ?_, ?_⟩
  · show (φ (t1 (i a)) + r * φ (t2 (i a)) / φ D) / 2 = φ a
    rw [c1, c2, map_mul, map_zero, map_ofNat]; field_simp; ring
  · show (φ (t1 d) + r * φ (t2 d) / φ D) / 2 = r
    rw [d1, d2, map_mul, map_zero, map_ofNat]; field_simp; ring

section places
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

variable (K) in
def ov (v : Pl F) : Finset (Pl K) :=
  ((IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 K)).preimage (f := HeightOneSpectrum.asIdeal)
    fun _ _ _ _ e => HeightOneSpectrum.ext e).toFinset

theorem mem_placesOver_iff₄ {v : Pl F} {w : Pl K} : w ∈ ov K v ↔ w.under (𝓞 F) = v := by
  rw [ov, Set.Finite.mem_toFinset, HeightOneSpectrum.ext_iff, HeightOneSpectrum.under_asIdeal]
  exact ⟨fun h => h.2.1.symm, fun h => ⟨w.isPrime, ⟨h.symm⟩⟩⟩

theorem lies {v : Pl F} {w : Pl K} (h : w ∈ ov K v) : w.asIdeal.LiesOver v.asIdeal :=
  ⟨(congrArg HeightOneSpectrum.asIdeal (mem_placesOver_iff₄.1 h)).symm⟩

theorem sum_f (v : Pl F) (hu : ∀ w ∈ ov K v, w.asIdeal.ramificationIdx (𝓞 F) = 1) :
    ∑ w ∈ ov K v, w.asIdeal.inertiaDeg (𝓞 F) = Module.finrank F K := by
  have s := Ideal.sum_ramification_inertia (R := 𝓞 F) (S := 𝓞 K) (K := F) (L := K) (p := v.asIdeal) v.ne_bot
  have e : IsDedekindDomain.primesOverFinset v.asIdeal (𝓞 K) = (ov K v).image HeightOneSpectrum.asIdeal := by
    ext P
    rw [IsDedekindDomain.mem_primesOverFinset_iff v.ne_bot, Finset.mem_image]
    constructor
    · rintro ⟨hP, hL⟩
      refine ⟨⟨P, hP, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩, mem_placesOver_iff₄.2 ?_, rfl⟩
      exact HeightOneSpectrum.ext hL.over.symm
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w.isPrime, lies hw⟩
  rw [e, Finset.sum_image fun a _ b _ h => HeightOneSpectrum.ext h] at s
  rw [← s]
  refine Finset.sum_congr rfl fun w hw => ?_
  haveI := lies hw
  haveI := v.isMaximal
  haveI := w.isMaximal
  rw [Ideal.ramificationIdx'_eq_ramificationIdx _ _ v.ne_bot, hu w hw, one_mul,
    Ideal.inertiaDeg'_eq_inertiaDeg v.asIdeal w.asIdeal]

theorem q_pow {v : Pl F} {w : Pl K} (h : w ∈ ov K v) : q w = q v ^ w.asIdeal.inertiaDeg (𝓞 F) := by
  haveI := lies h
  exact (Ideal.absNorm_pow_inertiaDeg v.asIdeal w.asIdeal).symm

theorem q_two {F : Type} [Field F] [NumberField F] (v : Pl F) : 2 ≤ q v := by
  have h0 : q v ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have h1 : q v ≠ 1 := fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  omega

theorem fin_quot {F : Type} [Field F] [NumberField F] (v : Pl F) : Nat.card (𝓞 F ⧸ v.asIdeal) = q v := by
  rw [q, Ideal.absNorm_apply, Submodule.cardQuot_apply]

theorem finite_quot {F : Type} [Field F] [NumberField F] (v : Pl F) : Finite (𝓞 F ⧸ v.asIdeal) :=
  Nat.finite_of_card_ne_zero (by rw [fin_quot]; have := q_two v; omega)

theorem surj_f1 {v : Pl F} {w : Pl K} (h : w ∈ ov K v) (hf : w.asIdeal.inertiaDeg (𝓞 F) = 1) (x : 𝓞 K) :
    ∃ y : 𝓞 F, x - algebraMap (𝓞 F) (𝓞 K) y ∈ w.asIdeal := by
  haveI := lies h
  haveI := v.isMaximal
  haveI := w.isMaximal
  letI := Ideal.Quotient.field v.asIdeal
  haveI := finite_quot v
  let g := Ideal.quotientMap w.asIdeal (algebraMap (𝓞 F) (𝓞 K)) (Ideal.LiesOver.over (P := w.asIdeal) (p := v.asIdeal)).le
  have hb : Function.Bijective g := g.injective.bijective_of_nat_card_le (by
    rw [fin_quot, fin_quot, q_pow h, hf, pow_one])
  obtain ⟨y, hy⟩ := hb.2 (Ideal.Quotient.mk _ x)
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨y, ?_⟩
  rw [Ideal.quotientMap_mk] at hy
  exact Ideal.Quotient.eq.1 hy.symm

theorem card_pow {κ : Type} [Field κ] [Finite κ] (ψ : 𝓞 K →+* κ) (w : Pl K) (hk : RingHom.ker ψ = w.asIdeal) :
    ∃ m, Nat.card κ = q w ^ m := by
  haveI := w.isMaximal
  letI := Ideal.Quotient.field w.asIdeal
  haveI := finite_quot w
  letI := (Ideal.Quotient.lift w.asIdeal ψ (fun a ha => by rwa [← hk] at ha)).toAlgebra
  haveI : Module.Finite (𝓞 K ⧸ w.asIdeal) κ := Module.Finite.of_finite
  exact ⟨_, by rw [Module.natCard_eq_pow_finrank (K := 𝓞 K ⧸ w.asIdeal), fin_quot]⟩

theorem pow_q {F : Type} [Field F] [NumberField F] {κ : Type} [Field κ] (φ : 𝓞 F →+* κ) (v : Pl F)
    (hk : RingHom.ker φ = v.asIdeal) (y : 𝓞 F) : φ y ^ q v = φ y := by
  haveI := v.isMaximal
  letI := Ideal.Quotient.field v.asIdeal
  haveI := finite_quot v
  letI := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)
  have := FiniteField.pow_card (Ideal.Quotient.mk v.asIdeal y)
  rw [Fintype.card_eq_nat_card, fin_quot] at this
  have := congrArg (Ideal.Quotient.lift v.asIdeal φ (fun a ha => by rwa [← hk] at ha)) this
  rw [map_pow] at this
  exact this

theorem exists_place_over_ker_eq {κ : Type} [Field κ] (φ : 𝓞 F →+* κ) (ψ : 𝓞 K →+* κ) (hc : ψ.comp (algebraMap (𝓞 F) (𝓞 K)) = φ)
    (v : Pl F) (hk : RingHom.ker φ = v.asIdeal) : ∃ w ∈ ov K v, RingHom.ker ψ = w.asIdeal := by
  have hc' : (RingHom.ker ψ).comap (algebraMap (𝓞 F) (𝓞 K)) = v.asIdeal := by rw [RingHom.comap_ker, hc, hk]
  have ne : RingHom.ker ψ ≠ ⊥ := fun h => v.ne_bot (by
    rw [← hc', h]; exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective _ _))
  refine ⟨⟨RingHom.ker ψ, RingHom.ker_isPrime ψ, ne⟩, mem_placesOver_iff₄.2 (HeightOneSpectrum.ext hc'), rfl⟩

end places

end TotallyRealModularity.SexticCubicBaseChange
end
end
section
open Polynomial NumberField IsDedekindDomain
open scoped Classical
set_option linter.style.haveILetI false
noncomputable section
namespace TotallyRealModularity.SexticCubicBaseChange

section cls
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] {v : Pl F}

theorem f_pos {w : Pl K} : 1 ≤ w.asIdeal.inertiaDeg (𝓞 F) := Ideal.inertiaDeg_pos _ _

theorem placesOver_eq_singleton_of_inert (hs : ∑ w ∈ ov K v, w.asIdeal.inertiaDeg (𝓞 F) = 2) {w : Pl K} (hw : w ∈ ov K v)
    (hf : w.asIdeal.inertiaDeg (𝓞 F) = 2) : ov K v = {w} := by
  refine Finset.eq_singleton_iff_unique_mem.2 ⟨hw, fun w' hw' => by_contra fun hne => ?_⟩
  have := Finset.sum_le_sum_of_subset (f := fun w : Pl K => w.asIdeal.inertiaDeg (𝓞 F))
    (Finset.insert_subset hw (Finset.singleton_subset_iff.2 hw'))
  rw [Finset.sum_pair (Ne.symm hne), hs, hf] at this
  have := f_pos (F := F) (w := w'); omega

theorem placesOver_eq_pair_of_split (hs : ∑ w ∈ ov K v, w.asIdeal.inertiaDeg (𝓞 F) = 2) {w w' : Pl K} (hw : w ∈ ov K v)
    (hw' : w' ∈ ov K v) (hne : w ≠ w') : ov K v = {w, w'} ∧ w.asIdeal.inertiaDeg (𝓞 F) = 1 ∧
      w'.asIdeal.inertiaDeg (𝓞 F) = 1 := by
  have h2 := Finset.sum_le_sum_of_subset (f := fun w : Pl K => w.asIdeal.inertiaDeg (𝓞 F))
    (Finset.insert_subset hw (Finset.singleton_subset_iff.2 hw'))
  rw [Finset.sum_pair hne, hs] at h2
  have a1 := f_pos (F := F) (w := w); have a2 := f_pos (F := F) (w := w')
  refine ⟨?_, by omega, by omega⟩
  refine Finset.Subset.antisymm (fun u hu => ?_) (Finset.insert_subset hw (Finset.singleton_subset_iff.2 hw'))
  by_contra hn
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  have := Finset.sum_le_sum_of_subset (f := fun w : Pl K => w.asIdeal.inertiaDeg (𝓞 F))
    (Finset.insert_subset hu (Finset.insert_subset hw (Finset.singleton_subset_iff.2 hw')))
  rw [Finset.sum_insert (by simp [hn.1, hn.2]), Finset.sum_pair hne, hs] at this
  have := f_pos (F := F) (w := u); omega

theorem fs_set (s : Finset (Pl K)) (h : ov K v = s) : {w : Pl K | w.under (𝓞 F) = v} = ↑s := by
  ext w; rw [Set.mem_ofPred_eq, Finset.mem_coe, ← h, mem_placesOver_iff₄]

end cls

section loc
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
  {D a b c e : 𝓞 F} {d : 𝓞 K} {σ : 𝓞 K →+* 𝓞 K} {g : Fin 4 → 𝓞 K}

theorem cub_map_eq_cub_rev (hrev : ∀ i, σ (g i) = g i.rev) :
    (weierstrassOfCubic (g 0) (g 1) (g 2) (g 3)).map σ = weierstrassOfCubic (g 3) (g 2) (g 1) (g 0) := by
  rw [cubic_map, hrev 0, hrev 1, hrev 2, hrev 3]; rfl

theorem tr_two (chs : CubicCharacterSumIdentities) {κ : Type} [Field κ] [Fintype κ] (φ : 𝓞 F →+* κ) (ψ : 𝓞 K →+* κ)
    (hψ : ψ.comp (algebraMap (𝓞 F) (𝓞 K)) = φ) (hd : d ^ 2 = algebraMap (𝓞 F) (𝓞 K) D)
    (hrev : ∀ i, σ (g i) = g i.rev)
    (hsix : C ((8 * d ^ 3) ^ 2) * sextic (d ^ 2) (algebraMap (𝓞 F) (𝓞 K) a) (algebraMap (𝓞 F) (𝓞 K) b)
      (algebraMap (𝓞 F) (𝓞 K) c) (algebraMap (𝓞 F) (𝓞 K) e) = six d (g 0) (g 1) (g 2) (g 3))
    (h2κ : (2 : κ) ≠ 0) (hdψ : ψ d ≠ 0) (hΔ1 : ψ (weierstrassOfCubic (g 0) (g 1) (g 2) (g 3)).Δ ≠ 0)
    (hΔ2 : (ψ.comp σ) (weierstrassOfCubic (g 0) (g 1) (g 2) (g 3)).Δ ≠ 0) :
    genusTwoFrobeniusTrace φ (sextic D a b c e) =
      ((Fintype.card κ + 1 - Nat.card ((weierstrassOfCubic (g 0) (g 1) (g 2) (g 3)).map ψ).toAffine.Point : ℤ) +
      (Fintype.card κ + 1 - Nat.card ((weierstrassOfCubic (g 0) (g 1) (g 2) (g 3)).map (ψ.comp σ)).toAffine.Point : ℤ)) := by
  have hx : ∀ x, ψ (algebraMap (𝓞 F) (𝓞 K) x) = φ x := fun x => RingHom.congr_fun hψ x
  have e : genusTwoFrobeniusTrace φ (sextic D a b c e) = genusTwoFrobeniusTrace ψ (sextic (d ^ 2) (algebraMap (𝓞 F) (𝓞 K) a)
      (algebraMap (𝓞 F) (𝓞 K) b) (algebraMap (𝓞 F) (𝓞 K) c) (algebraMap (𝓞 F) (𝓞 K) e)) := by
    rw [genusTwoFrobeniusTrace_eq_map φ, genusTwoFrobeniusTrace_eq_map ψ, sextic_map, sextic_map, hd]; simp only [hx]
  rw [e, cub_reverse_point_card_identity chs h2κ ψ d _ _ _ _ _ _ _ _ hsix hdψ hΔ1 ?_, ← cub_map_eq_cub_rev hrev, WeierstrassCurve.map_map]
  rwa [← cub_map_eq_cub_rev hrev, WeierstrassCurve.map_Δ]

theorem loc2 (residueExtensionPointCounts_of_goodModels : ResidueExtensionPointCounts) (chs : CubicCharacterSumIdentities) (hd : d ^ 2 = algebraMap (𝓞 F) (𝓞 K) D) (hσd : σ d = -d)
    (hσ : ∀ x, σ (algebraMap (𝓞 F) (𝓞 K) x) = algebraMap (𝓞 F) (𝓞 K) x)
    (h1 : ∀ x, ∃ u, algebraMap (𝓞 F) (𝓞 K) u = x + σ x) (h2 : ∀ x, ∃ u, algebraMap (𝓞 F) (𝓞 K) u = d * (x - σ x))
    (hrev : ∀ i, σ (g i) = g i.rev)
    (hsix : C ((8 * d ^ 3) ^ 2) * sextic (d ^ 2) (algebraMap (𝓞 F) (𝓞 K) a) (algebraMap (𝓞 F) (𝓞 K) b)
      (algebraMap (𝓞 F) (𝓞 K) c) (algebraMap (𝓞 F) (𝓞 K) e) = six d (g 0) (g 1) (g 2) (g 3))
    (hF : Module.finrank F K = 2) (v : Pl F) (h2v : (2 : 𝓞 F) ∉ v.asIdeal) (hDv : D ∉ v.asIdeal)
    (hu : ∀ w ∈ ov K v, w.asIdeal.ramificationIdx (𝓞 F) = 1)
    (hg : ∀ w ∈ ov K v, (weierstrassOfCubic (g 0) (g 1) (g 2) (g 3)).Δ ∉ w.asIdeal)
    (κ : Type) [Field κ] [Fintype κ] (φ : 𝓞 F →+* κ) (k : ℕ) (hk : RingHom.ker φ = v.asIdeal)
    (hc : Fintype.card κ = q v ^ k) :
    ((∑ᶠ w ∈ {w : Pl K | w.under (𝓞 F) = v}, (sE ((weierstrassOfCubic (g 0) (g 1) (g 2) (g 3)).baseChange K) w).bind
      (nthRoots (w.asIdeal.inertiaDeg (𝓞 F)))).map (· ^ k)).sum * (√(q v) : ℝ) ^ k = genusTwoFrobeniusTrace φ (sextic D a b c e) := by
  have hs : ∑ w ∈ ov K v, w.asIdeal.inertiaDeg (𝓞 F) = 2 := (sum_f v hu).trans hF
  have h2κ : (2 : κ) ≠ 0 := fun h => h2v (by rw [← hk, RingHom.mem_ker, map_ofNat]; exact h)
  have hDκ : φ D ≠ 0 := fun h => hDv (by rw [← hk]; exact h)
  have hf12 : ∀ w ∈ ov K v, w.asIdeal.inertiaDeg (𝓞 F) = 1 ∨ w.asIdeal.inertiaDeg (𝓞 F) = 2 := fun w hw => by
    have h3 : w.asIdeal.inertiaDeg (𝓞 F) ≤ 2 :=
      hs ▸ Finset.single_le_sum (f := fun w : Pl K => w.asIdeal.inertiaDeg (𝓞 F)) (fun _ _ => Nat.zero_le _) hw
    have := f_pos (F := F) (w := w); omega
  set W := weierstrassOfCubic (g 0) (g 1) (g 2) (g 3)
  by_cases hsq : IsSquare (φ D)
  · obtain ⟨r, hr⟩ := hsq
    obtain ⟨ψ, hψ, hψd⟩ := ext_hom (FaithfulSMul.algebraMap_injective _ _) σ d D hd hσd hσ h1 h2 φ h2κ hDκ r
      (by rw [hr]; ring)
    have hψ' : (ψ.comp σ).comp (algebraMap (𝓞 F) (𝓞 K)) = φ := by
      ext x; simp only [RingHom.comp_apply, hσ]; exact RingHom.congr_fun hψ x
    have hψd' : (ψ.comp σ) d = -r := by simp [hσd, hψd]
    have hr0 : r ≠ 0 := by rintro rfl; apply hDκ; rw [hr]; ring
    obtain ⟨w₁, hw₁, hk₁⟩ := exists_place_over_ker_eq φ ψ hψ v hk
    obtain ⟨w₂, hw₂, hk₂⟩ := exists_place_over_ker_eq φ (ψ.comp σ) hψ' v hk
    have hΔ1 : ψ W.Δ ≠ 0 := fun h => hg w₁ hw₁ (by rw [← hk₁]; exact h)
    have hΔ2 : (ψ.comp σ) W.Δ ≠ 0 := fun h => hg w₂ hw₂ (by rw [← hk₂]; exact h)
    rw [tr_two chs φ ψ hψ hd hrev hsix h2κ (by rw [hψd]; exact hr0) hΔ1 hΔ2]
    have P1 := fun m hm => (residueExtensionPointCounts_of_goodModels K W w₁ (hg w₁ hw₁)).2 κ ψ m hk₁ hm
    have P2 := fun m hm => (residueExtensionPointCounts_of_goodModels K W w₂ (hg w₂ hw₂)).2 κ (ψ.comp σ) m hk₂ hm
    by_cases he : w₁ = w₂
    · subst he
      rcases hf12 w₁ hw₁ with hf | hf
      · exfalso
        obtain ⟨y, hy⟩ := surj_f1 hw₁ hf d
        have a1 : ψ d = φ y := by
          have := hy; rw [← hk₁, RingHom.mem_ker, map_sub, sub_eq_zero] at this
          rw [this]; exact RingHom.congr_fun hψ y
        have a2 : (ψ.comp σ) d = φ y := by
          have := hy; rw [← hk₂, RingHom.mem_ker, map_sub, sub_eq_zero] at this
          rw [this]; exact RingHom.congr_fun hψ' y
        rw [hψd] at a1; rw [hψd', ← a1] at a2
        have : (2 : κ) * r = 0 := by linear_combination -a2
        exact hr0 ((mul_eq_zero.1 this).resolve_left h2κ)
      · rw [fs_set _ (placesOver_eq_singleton_of_inert hs hw₁ hf), Finset.coe_singleton, finsum_mem_singleton, hf]
        obtain ⟨m, hm⟩ := card_pow ψ w₁ hk₁
        rw [← Fintype.card_eq_nat_card] at hm
        have hqw : q w₁ = q v ^ 2 := by rw [q_pow hw₁, hf]
        have hkm : k = 2 * m := Nat.pow_right_injective (q_two v) (by show q v ^ k = q v ^ (2 * m); rw [← hc, hm, hqw, ← pow_mul])
        subst hkm
        rw [psum_even]
        have s1 : (√(q w₁ : ℝ)) = q v := by rw [hqw]; push_cast; exact Real.sqrt_sq (by positivity)
        have s2 : (√(q v : ℝ)) ^ (2 * m) = (q v : ℝ) ^ m := by
          rw [pow_mul, Real.sq_sqrt (by positivity)]
        have E1 := P1 m hm
        have E2 := P2 m hm
        rw [s1] at E1 E2
        rw [← Complex.ofReal_pow, s2]
        push_cast at E1 E2 ⊢
        linear_combination E1 + E2
    · obtain ⟨hov, hf1, hf2⟩ := placesOver_eq_pair_of_split hs hw₁ hw₂ he
      rw [fs_set _ hov, Finset.coe_insert, Finset.coe_singleton, finsum_mem_pair he, hf1, hf2, bind_nthRoots_one, bind_nthRoots_one, Multiset.map_add, Multiset.sum_add, add_mul]
      have q1 : q w₁ = q v := by rw [q_pow hw₁, hf1, pow_one]
      have q2 : q w₂ = q v := by rw [q_pow hw₂, hf2, pow_one]
      have E1 := P1 k (by rw [q1]; exact hc)
      have E2 := P2 k (by rw [q2]; exact hc)
      rw [q1] at E1; rw [q2] at E2
      push_cast at E1 E2 ⊢
      rw [E1, E2]
  · have hall : ∀ w ∈ ov K v, w.asIdeal.inertiaDeg (𝓞 F) = 2 := fun w hw => by
      refine (hf12 w hw).resolve_left fun hf => hsq ?_
      obtain ⟨y, hy⟩ := surj_f1 hw hf d
      have m1 : algebraMap (𝓞 F) (𝓞 K) (y ^ 2 - D) ∈ w.asIdeal := by
        have : algebraMap (𝓞 F) (𝓞 K) (y ^ 2 - D) = -((d - algebraMap (𝓞 F) (𝓞 K) y) *
            (d + algebraMap (𝓞 F) (𝓞 K) y)) := by rw [map_sub, map_pow, ← hd]; ring
        rw [this]; exact w.asIdeal.neg_mem_iff.2 (w.asIdeal.mul_mem_right _ hy)
      have m2 : y ^ 2 - D ∈ v.asIdeal := by
        rw [← congrArg HeightOneSpectrum.asIdeal (mem_placesOver_iff₄.1 hw)]; exact m1
      rw [← hk, RingHom.mem_ker, map_sub, sub_eq_zero] at m2
      exact ⟨φ y, by rw [← m2, map_pow, sq]⟩
    obtain ⟨w, hw⟩ : (ov K v).Nonempty := Finset.nonempty_of_sum_ne_zero (by rw [hs]; omega)
    rw [fs_set _ (placesOver_eq_singleton_of_inert hs hw (hall w hw)), Finset.coe_singleton, finsum_mem_singleton, hall w hw]
    have hk0 : k ≠ 0 := by
      rintro rfl; rw [pow_zero] at hc; exact (Fintype.one_lt_card (α := κ)).ne' hc
    have hodd : Odd (q v) := by
      have : ¬ ringChar κ = 2 := fun h => h2κ (by
        have := ringChar.Nat.cast_ringChar (R := κ); rw [h] at this; exact_mod_cast this)
      rw [FiniteField.even_card_iff_char_two, hc, ← Nat.even_iff] at this
      exact Nat.not_even_iff_odd.1 fun he => this (Nat.even_pow.2 ⟨he, hk0⟩)
    have hko : Odd k := by
      refine Nat.not_even_iff_odd.1 fun ⟨m, hm⟩ => hsq ?_
      exact sq_of_even (q v) m hodd (by rw [hc, hm, two_mul]) (φ D) (pow_q φ v hk D)
    rw [psum_odd _ hko, zero_mul, genusTwoFrobeniusTrace_eq_map, sextic_map, (chs κ h2κ).2 _ _ _ _ _ hsq]; simp

end loc

end TotallyRealModularity.SexticCubicBaseChange
end
end
section
open Polynomial NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
noncomputable section
namespace TotallyRealModularity.SexticCubicBaseChange

theorem card_over (F : Type) [Field F] [NumberField F] (K : Type) [Field K] [NumberField K] [Algebra F K]
    (τ : F →+* ℂ) : (Finset.univ.filter fun τ' : K →+* ℂ => τ'.comp (algebraMap F K) = τ).card =
      Module.finrank F K := by
  letI : Algebra F ℂ := τ.toAlgebra
  haveI : FiniteDimensional F K := Module.Finite.of_restrictScalars_finite ℚ F K
  rw [← AlgHom.card F K ℂ, ← Fintype.card_subtype]
  refine Fintype.card_congr
    { toFun := fun t => { t.1 with commutes' := fun r => DFunLike.congr_fun t.2 r }
      invFun := fun a => ⟨a.toRingHom, RingHom.ext fun r => a.commutes r⟩
      left_inv := fun t => Subtype.ext (RingHom.ext fun _ => rfl)
      right_inv := fun a => AlgHom.ext fun _ => rfl }

theorem inf_two {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]
    (hF : Module.finrank F K = 2) (τ : F →+* ℂ) :
    (∑ τ' : K →+* ℂ with τ'.comp (algebraMap F K) = τ, ({1 / 2, -1 / 2} : Multiset ℂ)) = {1 / 2, 1 / 2, -1 / 2, -1 / 2} := by
  rw [Finset.sum_const, card_over, hF, two_nsmul]
  simp [Multiset.insert_eq_cons, Multiset.cons_add, Multiset.cons_swap]

theorem fin_under {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] (x : 𝓞 K)
    (hx : x ≠ 0) : ∀ᶠ v : Pl F in cofinite, ∀ w ∈ ov K v, x ∉ w.asIdeal := by
  have hf := Ideal.finite_factors (I := Ideal.span {x}) (by simpa using hx)
  filter_upwards [(hf.image fun w : Pl K => w.under (𝓞 F)).compl_mem_cofinite] with v hv w hw hxw
  exact hv ⟨w, Ideal.dvd_span_singleton.2 hxw, mem_placesOver_iff₄.1 hw⟩

theorem unr_ae {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] :
    ∀ᶠ v : Pl F in cofinite, ∀ w ∈ ov K v, w.asIdeal.ramificationIdx (𝓞 F) = 1 := by
  have hf := Ideal.finite_factors (differentIdeal_ne_bot (A := 𝓞 F) (B := 𝓞 K))
  filter_upwards [(hf.image fun w : Pl K => w.under (𝓞 F)).compl_mem_cofinite] with v hv w hw
  have hn : ¬ w.asIdeal ∣ differentIdeal (𝓞 F) (𝓞 K) := fun c => hv ⟨w, c, mem_placesOver_iff₄.1 hw⟩
  exact Ideal.ramificationIdx_eq_one_iff.2 (not_dvd_differentIdeal_iff.1 hn)

theorem fin_mem {F : Type} [Field F] [NumberField F] (x : 𝓞 F) (hx : x ≠ 0) :
    ∀ᶠ v : Pl F in cofinite, x ∉ v.asIdeal := by
  have hf := Ideal.finite_factors (I := Ideal.span {x}) (by simpa using hx)
  filter_upwards [hf.compl_mem_cofinite] with v hv hxv
  exact hv (Ideal.dvd_span_singleton.2 hxv)

theorem case2 (tc : RamanujanSelberg.TotallyRealFunctorialityTheorem) (fo : FormOf) (residueExtensionPointCounts_of_goodModels : ResidueExtensionPointCounts) (chs : CubicCharacterSumIdentities) {F K : Type} [Field F] [NumberField F]
    [IsTotallyReal F] [Field K] [NumberField K] [IsTotallyReal K] [Algebra F K] (hF : Module.finrank F K = 2)
    {D a b c e : 𝓞 F} {d : 𝓞 K} {σ : 𝓞 K →+* 𝓞 K} {g : Fin 4 → 𝓞 K}
    (hd : d ^ 2 = algebraMap (𝓞 F) (𝓞 K) D) (hσd : σ d = -d)
    (hσ : ∀ x, σ (algebraMap (𝓞 F) (𝓞 K) x) = algebraMap (𝓞 F) (𝓞 K) x)
    (h1 : ∀ x, ∃ u, algebraMap (𝓞 F) (𝓞 K) u = x + σ x) (h2 : ∀ x, ∃ u, algebraMap (𝓞 F) (𝓞 K) u = d * (x - σ x))
    (hrev : ∀ i, σ (g i) = g i.rev)
    (hsix : C ((8 * d ^ 3) ^ 2) * sextic (d ^ 2) (algebraMap (𝓞 F) (𝓞 K) a) (algebraMap (𝓞 F) (𝓞 K) b)
      (algebraMap (𝓞 F) (𝓞 K) c) (algebraMap (𝓞 F) (𝓞 K) e) = six d (g 0) (g 1) (g 2) (g 3))
    (hD0 : D ≠ 0) (hΔ : algebraMap (𝓞 K) K (weierstrassOfCubic (g 0) (g 1) (g 2) (g 3)).Δ ≠ 0) :
    ∃ S : RamanujanSelberg.RealIsobaricSum F, S.rank = 4 ∧ S.Unitary ∧ (∀ τ, S.HasIsobaricInfinitesimalCharacter τ {1 / 2, 1 / 2, -1 / 2, -1 / 2}) ∧
      ∀ᶠ v in cofinite, ∃ s, S.HasIsobaricSatakeParameters v s ∧ ∀ (κ : Type) [Field κ] [Fintype κ] (φ : 𝓞 F →+* κ) (k : ℕ),
        RingHom.ker φ = v.asIdeal → Fintype.card κ = q v ^ k →
        (s.map (· ^ k)).sum * (√(q v) : ℝ) ^ k = genusTwoFrobeniusTrace φ (sextic D a b c e) := by
  set W := weierstrassOfCubic (g 0) (g 1) (g 2) (g 3)
  haveI : (W.baseChange K).IsElliptic :=
    ⟨by rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]; exact isUnit_iff_ne_zero.2 hΔ⟩
  obtain ⟨f, hn, hinf, hsat⟩ := fo K (W.baseChange K)
  obtain ⟨S, hrk, hU, hSat, hInf⟩ := (((tc F).2.2.2.2 K).2 (Or.inl inferInstance)).1 f
  refine ⟨S, by rw [hrk, hn, hF], hU, fun τ => ?_, ?_⟩
  · have := hInf τ (fun _ => {1 / 2, -1 / 2}) (fun τ' _ => hinf τ')
    rwa [inf_two hF] at this
  · have hΔ0 : W.Δ ≠ 0 := fun h => hΔ (by rw [h, map_zero])
    filter_upwards [fin_mem (2 * D) (mul_ne_zero two_ne_zero hD0), unr_ae (K := K), fin_under W.Δ hΔ0]
      with v h2D hu hg
    refine ⟨_, hSat v (fun w => sE (W.baseChange K) w) (fun w hw =>
      ⟨hu w (mem_placesOver_iff₄.2 hw), hsat w (residueExtensionPointCounts_of_goodModels K W w (hg w (mem_placesOver_iff₄.2 hw))).1⟩), ?_⟩
    intro κ _ _ φ k hk hc
    exact loc2 residueExtensionPointCounts_of_goodModels chs hd hσd hσ h1 h2 hrev hsix hF v (fun h => h2D (Ideal.mul_mem_right _ _ h))
      (fun h => h2D (Ideal.mul_mem_left _ _ h)) hu hg κ φ k hk hc

theorem case1 (fo : FormOf) (residueExtensionPointCounts_of_goodModels : ResidueExtensionPointCounts) (chs : CubicCharacterSumIdentities) {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
    {a b c e d : 𝓞 F} {g : Fin 4 → 𝓞 F}
    (hsix : C ((8 * d ^ 3) ^ 2) * sextic (d ^ 2) a b c e = six d (g 0) (g 1) (g 2) (g 3)) (hd0 : d ≠ 0)
    (hΔ1 : algebraMap (𝓞 F) F (weierstrassOfCubic (g 0) (g 1) (g 2) (g 3)).Δ ≠ 0)
    (hΔ2 : algebraMap (𝓞 F) F (weierstrassOfCubic (g 3) (g 2) (g 1) (g 0)).Δ ≠ 0) :
    ∃ S : RamanujanSelberg.RealIsobaricSum F, S.rank = 4 ∧ S.Unitary ∧ (∀ τ, S.HasIsobaricInfinitesimalCharacter τ {1 / 2, 1 / 2, -1 / 2, -1 / 2}) ∧
      ∀ᶠ v in cofinite, ∃ s, S.HasIsobaricSatakeParameters v s ∧ ∀ (κ : Type) [Field κ] [Fintype κ] (φ : 𝓞 F →+* κ) (k : ℕ),
        RingHom.ker φ = v.asIdeal → Fintype.card κ = q v ^ k →
        (s.map (· ^ k)).sum * (√(q v) : ℝ) ^ k = genusTwoFrobeniusTrace φ (sextic (d ^ 2) a b c e) := by
  set W₁ := weierstrassOfCubic (g 0) (g 1) (g 2) (g 3)
  set W₂ := weierstrassOfCubic (g 3) (g 2) (g 1) (g 0)
  haveI : (W₁.baseChange F).IsElliptic :=
    ⟨by rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]; exact isUnit_iff_ne_zero.2 hΔ1⟩
  haveI : (W₂.baseChange F).IsElliptic :=
    ⟨by rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]; exact isUnit_iff_ne_zero.2 hΔ2⟩
  obtain ⟨f₁, hn₁, hinf₁, hsat₁⟩ := fo F (W₁.baseChange F)
  obtain ⟨f₂, hn₂, hinf₂, hsat₂⟩ := fo F (W₂.baseChange F)
  refine ⟨⟨2, ![f₁, f₂], fun _ => 0⟩, by simp [RamanujanSelberg.RealIsobaricSum.rank, hn₁, hn₂], fun _ => rfl, fun τ => ?_, ?_⟩
  · refine ⟨![{1 / 2, -1 / 2}, {1 / 2, -1 / 2}], fun i => by fin_cases i; exacts [hinf₁ τ, hinf₂ τ], ?_⟩
    simp [Fin.sum_univ_two, Multiset.insert_eq_cons, Multiset.cons_add, Multiset.cons_swap]
  · have n1 : W₁.Δ ≠ 0 := fun h => hΔ1 (by rw [h, map_zero])
    have n2 : W₂.Δ ≠ 0 := fun h => hΔ2 (by rw [h, map_zero])
    filter_upwards [fin_mem (2 * d * W₁.Δ * W₂.Δ) (by simp [hd0, n1, n2])] with v hv
    have g1 : W₁.Δ ∉ v.asIdeal := fun h => hv (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h))
    have g2 : W₂.Δ ∉ v.asIdeal := fun h => hv (Ideal.mul_mem_left _ _ h)
    have gd : d ∉ v.asIdeal := fun h => hv (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _
      (Ideal.mul_mem_left _ _ h)))
    have g0 : (2 : 𝓞 F) ∉ v.asIdeal := fun h => hv (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _
      (Ideal.mul_mem_right _ _ h)))
    refine ⟨sE (W₁.baseChange F) v + sE (W₂.baseChange F) v,
      ⟨![sE (W₁.baseChange F) v, sE (W₂.baseChange F) v], fun i => by
        fin_cases i; exacts [hsat₁ v (residueExtensionPointCounts_of_goodModels F W₁ v g1).1, hsat₂ v (residueExtensionPointCounts_of_goodModels F W₂ v g2).1], by simp [Fin.sum_univ_two]⟩, ?_⟩
    intro κ _ _ φ k hk hc
    have h2κ : (2 : κ) ≠ 0 := fun h => g0 (by rw [← hk, RingHom.mem_ker, map_ofNat]; exact h)
    have m : ∀ x, x ∉ v.asIdeal → φ x ≠ 0 := fun x hx h => hx (by rw [← hk]; exact h)
    rw [cub_reverse_point_card_identity chs h2κ φ d a b c e _ _ _ _ hsix (m d gd) (m _ g1) (m _ g2), Multiset.map_add,
      Multiset.sum_add, add_mul, (residueExtensionPointCounts_of_goodModels F W₁ v g1).2 κ φ k hk hc, (residueExtensionPointCounts_of_goodModels F W₂ v g2).2 κ φ k hk hc]
    push_cast; ring

end TotallyRealModularity.SexticCubicBaseChange
end
end
section
open Polynomial NumberField IsDedekindDomain
open scoped ComplexConjugate
set_option linter.style.haveILetI false
noncomputable section
namespace TotallyRealModularity

namespace SexticCubicBaseChange

theorem real_of_sq {z : ℂ} {t : ℝ} (h : z ^ 2 = t) (ht : 0 < t) : conj z = z := by
  rw [Complex.conj_eq_iff_im]
  have h1 := congrArg Complex.im h
  have h2 := congrArg Complex.re h
  simp only [sq, Complex.mul_im, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re] at h1 h2
  have : z.re * z.im = 0 := by linarith
  rcases mul_eq_zero.1 this with h3 | h3
  · rw [h3] at h2; nlinarith
  · exact h3

theorem real_emb {F : Type} [Field F] [NumberField F] [IsTotallyReal F] (ψ : F →+* ℂ) :
    ComplexEmbedding.IsReal ψ := by
  have := IsTotallyReal.isReal (InfinitePlace.mk ψ)
  rwa [InfinitePlace.isReal_mk_iff] at this

theorem in_O {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] (y : 𝓞 K) (z : F)
    (h : (y : K) = algebraMap F K z) : ∃ u : 𝓞 F, algebraMap (𝓞 F) (𝓞 K) u = y := by
  have hz : IsIntegral ℤ z := (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ F K) (algebraMap F K).injective).1
    (by rw [IsScalarTower.coe_toAlgHom', ← h]; exact y.2)
  exact ⟨⟨z, hz⟩, RingOfIntegers.ext (by rw [h]; rfl)⟩

theorem quad_ext {F : Type} [Field F] [NumberField F] [IsTotallyReal F] (D : 𝓞 F)
    (hpos : ∀ φ : F →+* ℝ, 0 < φ D) (hns : ¬ IsSquare (D : F)) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsTotallyReal K) (_ : Algebra F K) (d : 𝓞 K)
      (σ : 𝓞 K →+* 𝓞 K), Module.finrank F K = 2 ∧ d ^ 2 = algebraMap (𝓞 F) (𝓞 K) D ∧ σ d = -d ∧
      (∀ x, σ (algebraMap (𝓞 F) (𝓞 K) x) = algebraMap (𝓞 F) (𝓞 K) x) ∧
      (∀ x, ∃ u, algebraMap (𝓞 F) (𝓞 K) u = x + σ x) ∧ (∀ x, ∃ u, algebraMap (𝓞 F) (𝓞 K) u = d * (x - σ x)) := by
  set f : F[X] := X ^ 2 - C (D : F)
  have hm : f.Monic := monic_X_pow_sub_C _ two_ne_zero
  have hdeg : f.natDegree = 2 := natDegree_X_pow_sub_C
  have hirr : Irreducible f := irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; simp)
    fun x hx => hns ⟨x, by simp [f, sub_eq_zero] at hx; rw [← hx, sq]⟩
  haveI : Fact (Irreducible f) := ⟨hirr⟩
  let pb := AdjoinRoot.powerBasis hm.ne_zero
  haveI : Module.Finite F (AdjoinRoot f) := pb.finite
  letI : NumberField (AdjoinRoot f) := NumberField.of_module_finite F (AdjoinRoot f)
  set r := AdjoinRoot.root f
  have hr : r ^ 2 = algebraMap F (AdjoinRoot f) D := by
    have := AdjoinRoot.eval₂_root f
    simp [f, sub_eq_zero] at this; rw [this]; rfl
  let σK := AdjoinRoot.liftAlgHom f (Algebra.ofId F (AdjoinRoot f)) (-r) (by
    simp only [f, eval₂_sub, eval₂_X_pow, eval₂_C, neg_sq, hr]; simp)
  have hσr : σK r = -r := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hrep : ∀ x : AdjoinRoot f, ∃ c₀ c₁ : F, x = algebraMap F _ c₁ * r + algebraMap F _ c₀ := fun x => by
    obtain ⟨p, hp, rfl⟩ := pb.exists_eq_aeval x
    rw [show pb.dim = 2 from (AdjoinRoot.powerBasis_dim _).trans hdeg] at hp
    refine ⟨p.coeff 0, p.coeff 1, ?_⟩
    rw [eq_X_add_C_of_natDegree_le_one (by omega : p.natDegree ≤ 1)]
    simp [pb, r]
  have hσx : ∀ c₀ c₁ : F, σK (algebraMap F _ c₁ * r + algebraMap F _ c₀) =
      algebraMap F _ c₁ * -r + algebraMap F _ c₀ := fun c₀ c₁ => by
    rw [map_add, map_mul, AlgHom.commutes, AlgHom.commutes, hσr]
  have hreal : IsTotallyReal (AdjoinRoot f) := ⟨fun w => by
    rw [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff]
    refine RingHom.ext fun x => ?_
    rw [ComplexEmbedding.conjugate_coe_eq]
    set φ := w.embedding
    have hF : ∀ c : F, conj (φ (algebraMap F _ c)) = φ (algebraMap F _ c) := fun c => by
      show conj (φ (algebraMap F _ c)) = φ (algebraMap F _ c)
      have h := (real_emb (φ.comp (algebraMap F _))).coe_embedding_apply c
      rw [RingHom.comp_apply] at h; rw [← h, Complex.conj_ofReal]
    have hR : conj (φ r) = φ r := by
      have h := real_emb (φ.comp (algebraMap F _))
      refine real_of_sq (t := h.embedding D) ?_ (hpos _)
      rw [← map_pow, hr, h.coe_embedding_apply, RingHom.comp_apply]
    obtain ⟨c₀, c₁, rfl⟩ := hrep x
    simp only [map_add, map_mul, hF, hR]⟩
  have hO : IsIntegral ℤ r := IsIntegral.of_pow two_pos (by
    rw [hr, ← IsScalarTower.coe_toAlgHom' ℤ F]; exact (RingOfIntegers.isIntegral_coe D).map _)
  let d : 𝓞 (AdjoinRoot f) := ⟨r, (mem_integralClosure_iff _ _).2 hO⟩
  refine ⟨AdjoinRoot f, inferInstance, inferInstance, hreal, inferInstance, d,
    RingOfIntegers.mapRingHom σK.toRingHom, ?_, RingOfIntegers.ext ?_, RingOfIntegers.ext ?_, fun x =>
      RingOfIntegers.ext ?_, fun x => ?_, fun x => ?_⟩
  · rw [pb.finrank, AdjoinRoot.powerBasis_dim, hdeg]
  · show r ^ 2 = _; rw [hr]; rfl
  · exact hσr
  · simp only [RingOfIntegers.mapRingHom_apply]; exact σK.commutes _
  · obtain ⟨c₀, c₁, hx⟩ := hrep x
    refine in_O _ (2 * c₀) ?_
    show (x : AdjoinRoot f) + σK (x : AdjoinRoot f) = _
    rw [hx, hσx, map_mul, map_ofNat]; ring
  · obtain ⟨c₀, c₁, hx⟩ := hrep x
    refine in_O _ (2 * c₁ * D) ?_
    show r * ((x : AdjoinRoot f) - σK (x : AdjoinRoot f)) = _
    rw [hx, hσx, map_mul, map_mul, map_ofNat]; linear_combination (2 * algebraMap F (AdjoinRoot f) c₁) * hr


theorem squarefree_map_of_charZero {F K : Type} [Field F] [CharZero F] [Field K] (i : F →+* K) (p : F[X]) (h : Squarefree p) :
    Squarefree (p.map i) :=
  ((PerfectField.separable_iff_squarefree.2 h).map).squarefree

theorem D_ne {F : Type} [Field F] [NumberField F] [IsTotallyReal F] (D : 𝓞 F) (hpos : ∀ φ : F →+* ℝ, 0 < φ D) :
    D ≠ 0 := by
  rintro rfl
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have := hpos (InfinitePlace.isReal_iff.1 (IsTotallyReal.isReal w)).embedding
  simp at this

end SexticCubicBaseChange

theorem genus2Of : Genus2Of := by
  intro tc fo residueExtensionPointCounts_of_goodModels chs nrm F _ _ _ D a b c e hpos hsf hdeg
  obtain ⟨G, hG⟩ := nrm
  have hD0 := SexticCubicBaseChange.D_ne D hpos
  have inj : Function.Injective (algebraMap (𝓞 F) F) := FaithfulSMul.algebraMap_injective _ _
  by_cases hs : IsSquare (D : F)
  · obtain ⟨x, hx⟩ := hs
    have hxi : IsIntegral ℤ x := IsIntegral.of_pow two_pos (by rw [sq, ← hx]; exact RingOfIntegers.isIntegral_coe D)
    let d : 𝓞 F := ⟨x, (mem_integralClosure_iff _ _).2 hxi⟩
    have hdD : d ^ 2 = D := RingOfIntegers.ext (by show x ^ 2 = _; rw [sq, hx])
    have h0 : d ≠ 0 := by rintro h; rw [h, zero_pow two_ne_zero] at hdD; exact hD0 hdD.symm
    obtain ⟨-, hsix, hΔ⟩ := hG (𝓞 F) d a b c e
    have h1 := hΔ F (algebraMap (𝓞 F) F) (fun h => h0 (inj (by rw [h, map_zero]))) (hdD ▸ hsf)
      (by rw [natDegree_map_eq_of_injective inj, hdD]; exact hdeg)
    rw [← hdD]
    exact SexticCubicBaseChange.case1 (g := fun i => MvPolynomial.aeval ![d, a, b, c, e] (G i)) fo residueExtensionPointCounts_of_goodModels chs hsix h0 h1.1 h1.2
  · obtain ⟨K, _, _, _, _, d, σ, hF, hd, hσd, hσ, h1, h2⟩ := SexticCubicBaseChange.quad_ext D hpos hs
    obtain ⟨hrev, hsix, hΔ⟩ := hG (𝓞 K) d (algebraMap (𝓞 F) (𝓞 K) a) (algebraMap (𝓞 F) (𝓞 K) b)
      (algebraMap (𝓞 F) (𝓞 K) c) (algebraMap (𝓞 F) (𝓞 K) e)
    have injK : Function.Injective (algebraMap (𝓞 K) K) := FaithfulSMul.algebraMap_injective _ _
    have hmap : (sextic (d ^ 2) (algebraMap (𝓞 F) (𝓞 K) a) (algebraMap (𝓞 F) (𝓞 K) b) (algebraMap (𝓞 F) (𝓞 K) c)
        (algebraMap (𝓞 F) (𝓞 K) e)).map (algebraMap (𝓞 K) K) =
        ((sextic D a b c e).map (algebraMap (𝓞 F) F)).map (algebraMap F K) := by
      rw [hd, SexticCubicBaseChange.sextic_map, SexticCubicBaseChange.sextic_map, SexticCubicBaseChange.sextic_map]; rfl
    have hΔ' := hΔ K (algebraMap (𝓞 K) K) (fun h => by
        have : d = 0 := injK (by rw [h, map_zero])
        rw [this, zero_pow two_ne_zero, eq_comm] at hd
        exact hD0 (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 K) (by rw [hd, map_zero])))
      (by rw [hmap]; exact SexticCubicBaseChange.squarefree_map_of_charZero _ _ hsf)
      (by rw [hmap, natDegree_map_eq_of_injective (algebraMap F K).injective,
        natDegree_map_eq_of_injective inj]; exact hdeg)
    exact SexticCubicBaseChange.case2 (g := fun i => MvPolynomial.aeval ![d, algebraMap (𝓞 F) (𝓞 K) a, algebraMap (𝓞 F) (𝓞 K) b,
      algebraMap (𝓞 F) (𝓞 K) c, algebraMap (𝓞 F) (𝓞 K) e] (G i)) tc fo residueExtensionPointCounts_of_goodModels chs hF hd hσd hσ h1 h2
      (SexticCubicBaseChange.nrm_rev d _ _ _ _ G hrev σ hσd (hσ a) (hσ b) (hσ c) (hσ e)) hsix hD0 hΔ'.1

end TotallyRealModularity

end
end
section
open WeierstrassCurve EllipticTateModule NumberField IsDedekindDomain IsLocalRing Polynomial
open scoped Classical
noncomputable section
namespace TotallyRealModularity.FrobeniusFixedPoints₃
variable {K : Type} [Field K] [NumberField K] (w : Pl K)

def rho : 𝓞 K →+* ResidueField (w.adicCompletionIntegers K) := (residue _).comp (algebraMap _ _)

lemma rho_surj : Function.Surjective (rho w) := fun y => by
  obtain ⟨x, rfl⟩ := residue_surjective y
  obtain ⟨a, ha⟩ := AutomorphyLiftingStatement.approx_int w x x.2
  refine ⟨a, sub_eq_zero.1 ?_⟩
  rw [rho, RingHom.comp_apply, ← map_sub, AutomorphyLiftingStatement.nonunit_iff]
  exact ha

lemma rho_ker : RingHom.ker (rho w) = w.asIdeal := by
  ext a
  rw [RingHom.mem_ker, rho, RingHom.comp_apply, AutomorphyLiftingStatement.nonunit_iff,
    ← HeightOneSpectrum.valuation_lt_one_iff_mem (K := K),
    ← HeightOneSpectrum.valuedAdicCompletion_eq_valuation]
  rfl

lemma roots_sum (a : ℤ) (q : ℕ) (hq : 0 < q) (k : ℕ) : ∃ α β : ℂ, α + β = (a : ℂ) ∧ α * β = ((q : ℤ) : ℂ) ∧
    ((X ^ 2 - C ((a : ℂ) / (√q : ℝ)) * X + 1 : ℂ[X]).roots.map (· ^ k)).sum * ((√q : ℝ) : ℂ) ^ k = α ^ k + β ^ k := by
  set c : ℂ := (a : ℂ) / (√q : ℝ)
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self (discrim (1 : ℂ) (-c) 1)
  obtain ⟨u, hu⟩ := exists_quadratic_eq_zero (one_ne_zero (α := ℂ)) ⟨s, hs⟩
  have huv : u * (c - u) = 1 := by linear_combination -hu
  have polarization_condition : (X ^ 2 - C c * X + 1 : ℂ[X]) = (X - C u) * (X - C (c - u)) := by
    rw [show (1 : ℂ[X]) = C u * C (c - u) by rw [← map_mul, huv, C_1], C_sub]; ring
  have hr : ((√q : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, Real.sqrt_ne_zero']; exact_mod_cast hq
  have h2 : ((√q : ℝ) : ℂ) ^ 2 = q := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; simp
  refine ⟨(√q : ℝ) * u, (√q : ℝ) * (c - u), ?_, ?_, ?_⟩
  · simp only [c]; field_simp; ring
  · push_cast; linear_combination (q : ℂ) * huv + h2 * (u * (c - u))
  · rw [polarization_condition, roots_mul (mul_ne_zero (X_sub_C_ne_zero u) (X_sub_C_ne_zero _)), roots_X_sub_C, roots_X_sub_C]
    simp only [Multiset.singleton_add, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
      Multiset.sum_singleton]
    rw [mul_pow, mul_pow]; ring

end TotallyRealModularity.FrobeniusFixedPoints₃
namespace TotallyRealModularity
open FrobeniusFixedPoints₃

theorem residueExtensionPointCounts_of_goodModels (hGM : GoodModelsExist) (hPM : EllipticTateModule.T.PointMapAdditive) (hN2 : EllipticTateModule.T.N2) : ResidueExtensionPointCounts := by
  intro K _ _ W w hΔ
  have hq0 : 0 < q w := Nat.pos_of_ne_zero (by rw [q, Ne, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot)
  have hcR : Nat.card (ResidueField (w.adicCompletionIntegers K)) = q w := AutomorphyLiftingStatement.card_res w
  have : Finite (ResidueField (w.adicCompletionIntegers K)) := Nat.finite_of_card_ne_zero (by omega)
  let _ := Fintype.ofFinite (ResidueField (w.adicCompletionIntegers K))
  have hR : Fintype.card (ResidueField (w.adicCompletionIntegers K)) = q w := by
    rw [Fintype.card_eq_nat_card, hcR]
  have hΔ0 : ∀ (L : Type) [Field L] (g : 𝓞 K →+* L), RingHom.ker g = w.asIdeal → g W.Δ ≠ 0 :=
    fun L _ g hg h => hΔ (hg ▸ RingHom.mem_ker.2 h)
  let V : WeierstrassCurve (w.adicCompletionIntegers K) := W.map (algebraMap _ _)
  have hV : IsUnit V.Δ := by
    rw [← residue_ne_zero_iff_isUnit, show V.Δ = algebraMap _ _ W.Δ from map_Δ _ _]
    exact hΔ0 _ (rho w) (rho_ker w)
  have hVr : V.map (residue _) = W.map (rho w) := by simp only [V, WeierstrassCurve.map_map]; rfl
  have hC : (1 : VariableChange (w.adicCompletion K)) • (W.baseChange K).baseChange (w.adicCompletion K) =
      V.baseChange (w.adicCompletion K) := by
    rw [one_smul]; simp only [baseChange, V, WeierstrassCurve.map_map]; rfl
  have : (W.baseChange K).IsElliptic := ⟨by
    rw [baseChange, map_Δ, isUnit_iff_ne_zero, ne_eq, FaithfulSMul.algebraMap_eq_zero_iff]
    exact fun h => hΔ (h ▸ w.asIdeal.zero_mem)⟩
  have hgood : GoodM (W.baseChange K) w (q w + 1 - Nat.card (W.map (rho w)).toAffine.Point) :=
    ⟨V, 1, hV, hC, by rw [hVr]⟩
  have hgm := (hGM K (W.baseChange K)).1 w
  refine ⟨hgm.1.2 ⟨_, hgood⟩, ?_⟩
  have ha := hgm.2 _ hgood
  intro κ _ _ φ k hker hcard
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := Nat.exists_eq_succ_of_ne_zero (by
    rintro rfl; have := Fintype.one_lt_card (α := κ); rw [hcard, pow_zero] at this; omega)
  let ψ : ResidueField (w.adicCompletionIntegers K) →+* κ := (rho w).liftOfRightInverse _
    (Function.rightInverse_surjInv (rho_surj w)) ⟨φ, by rw [rho_ker, hker]⟩
  have hψ : ∀ c, ψ (rho w c) = φ c := fun c => (rho w).liftOfRightInverse_comp_apply _ _ _ c
  let ι := algebraMap κ (AlgebraicClosure κ)
  let p := ringChar κ
  have : CharP κ p := ringChar.charP κ
  have hp : p.Prime := CharP.char_is_prime κ p
  have : Fact p.Prime := ⟨hp⟩
  have : CharP (ResidueField (w.adicCompletionIntegers K)) p := (RingHom.charP_iff ψ ψ.injective p).2 inferInstance
  have : CharP (AlgebraicClosure κ) p := charP_of_injective_ringHom ι.injective p
  obtain ⟨f, -, hqf⟩ := FiniteField.card (ResidueField (w.adicCompletionIntegers K)) p
  rw [hR] at hqf
  let F := iterateFrobenius (AlgebraicClosure κ) p f
  have hF : ∀ x, F x = x ^ q w := fun x => by rw [iterateFrobenius_def, hqf]
  let W' := (W.map φ).map ι
  have hW' : W' = (W.map (rho w)).map (ι.comp ψ) := by
    simp only [W', WeierstrassCurve.map_map]; congr 1; ext c; simp [hψ]
  have hRq : ∀ r : ResidueField (w.adicCompletionIntegers K), r ^ q w = r := fun r => by
    rw [← hR]; exact FiniteField.pow_card r
  have hmap : W'.map F = W' := by
    rw [hW', WeierstrassCurve.map_map]; congr 1; ext r; simp only [RingHom.comp_apply, hF, ← map_pow, hRq]
  have hΔ' : W'.Δ ≠ 0 := by
    simp only [W', map_Δ]; exact (map_ne_zero ι).2 (hΔ0 κ φ hker)
  have e1 := fix_card (ι.comp ψ) (W.map (rho w))
  rw [hR, ← hW'] at e1
  have htr : a (W.baseChange K) w = T.trF W' (q w) := by
    rw [← ha, e1]; rfl
  have e2 := fix_card ι (W.map φ)
  rw [hcard] at e2
  have hcnt := count hPM hN2 p f (q w) W' F hp (PNat.pos f) hqf hF hmap hΔ' j
  obtain ⟨α, β, hs, hp', he⟩ := roots_sum (a (W.baseChange K) w) (q w) hq0 (j + 1)
  unfold sE
  rw [he, alg _ _ α β hs hp' j, hcard, e2]
  rw [← htr] at hcnt
  have hcnt' : (Nat.card {P : Pt ((W.map φ).map ι) // pm ((W.map φ).map ι) ((W.map φ).map ι)
      (fun x => x ^ q w ^ (j + 1)) P = P} : ℤ) = _ := hcnt
  rw [hcnt']
  push_cast; ring

theorem residueExtensionPointCountsOfInputs_holds : ResidueExtensionPointCountsOfInputs := residueExtensionPointCounts_of_goodModels

theorem formOfOf : FormOfOf := by
  intro hUp hInf hMod K _ _ _ W _
  obtain ⟨π, hw, hπ⟩ := hMod K W
  obtain ⟨f, hn, hsat, hinf⟩ := hUp K ⟨⟨2, π⟩, two_pos, hw.1⟩
  refine ⟨f, hn, fun τ => ?_, fun v hv => ?_⟩
  · have := hinf τ
    rwa [(hInf K π hw.1).1 hw τ] at this
  · have := hsat v (hπ v hv).1
    rwa [(hπ v hv).2] at this

end TotallyRealModularity
end
end
section
open WeierstrassCurve IsLocalRing NumberField IsDedekindDomain
open CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace TotallyRealModularity.SplitPlaceGoodReduction

variable {k F : Type} [Field k] [NumberField k] [Field F] [NumberField F]

def completionIntegersEquiv {u : Pl k} {v : Pl F} (c : u.adicCompletion k ≃+* v.adicCompletion F)
    (hv : ∀ x, Valued.v (c x) = Valued.v x) : u.adicCompletionIntegers k ≃+* v.adicCompletionIntegers F :=
  have m : ∀ x, x ∈ u.adicCompletionIntegers k ↔ c x ∈ v.adicCompletionIntegers F := fun x => by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, HeightOneSpectrum.mem_adicCompletionIntegers, hv]
  { toFun := fun x => ⟨c x.1, (m _).1 x.2⟩
    invFun := fun y => ⟨c.symm y.1, (m _).2 (by simp [y.2])⟩
    left_inv := fun x => Subtype.ext (by simp)
    right_inv := fun y => Subtype.ext (by simp)
    map_mul' := fun x y => Subtype.ext (by simp)
    map_add' := fun x y => Subtype.ext (by simp) }

theorem q_eq {u : Pl k} {v : Pl F} (c : u.adicCompletion k ≃+* v.adicCompletion F)
    (hv : ∀ x, Valued.v (c x) = Valued.v x) : q u = q v := by
  have := Nat.card_congr (ResidueField.mapEquiv (completionIntegersEquiv c hv)).toEquiv
  rwa [AutomorphyLiftingStatement.card_res, AutomorphyLiftingStatement.card_res] at this

theorem good {u : Pl k} {v : Pl F} (c : u.adicCompletion k ≃+* v.adicCompletion F)
    (hv : ∀ x, Valued.v (c x) = Valued.v x) (W : WeierstrassCurve k) (W' : WeierstrassCurve F)
    (hW : (W.baseChange (u.adicCompletion k)).map (c : _ →+* _) = W'.baseChange (v.adicCompletion F))
    (b : ℤ) (hb : GoodM W u b) : GoodM W' v b := by
  obtain ⟨V, C, hV, hC, rfl⟩ := hb
  let φ := completionIntegersEquiv c hv
  let d : u.adicCompletion k →+* v.adicCompletion F := (c : _ ≃+* _)
  have e2 : (V.map φ.toRingHom).baseChange (v.adicCompletion F) =
      (V.baseChange (u.adicCompletion k)).map d := by
    simp only [baseChange, map_map]
    rfl
  refine ⟨V.map φ.toRingHom, C.map d, ?_, ?_, ?_⟩
  · rw [map_Δ]; exact hV.map _
  · rw [← hW, map_variableChange, hC, e2]
  · let r := ResidueField.mapEquiv φ
    have e3 : (V.map φ.toRingHom).map (residue (v.adicCompletionIntegers F)) =
        (V.map (residue (u.adicCompletionIntegers k))).map r.toRingHom := by
      simp only [map_map]
      rfl
    rw [e3, ← q_eq c hv]
    exact congrArg (fun n : ℕ => (q u : ℤ) + 1 - n) (Nat.card_congr (GoodModelTransport.ptEquiv r _))

theorem exists_completion_equiv_of_split {k K : Fld} [NumberField k] [NumberField K] (h : k ≤ K) {P : Ideal Zb} (hP : P.IsMaximal)
    (s : loc k P ≤ Gal K) :
    ∃ e : (pl k P hP).adicCompletion k ≃+* (pl K P hP).adicCompletion K, BaseChangeAndInduction.IsSplitCompletionIso (AutomorphicRepresentationsGL.incl h) (pl k P hP) (pl K P hP) e := by
  have l : (PolarisedDeformation.pt k P hP).IsLocalExtension (PolarisedDeformation.pt K P hP) := ⟨h, rfl⟩
  obtain ⟨f, hf, -⟩ := WeilDeligneTheory.F.ext _ _ l
  have d := (WeilDeligneTheory.locDeg l hf).trans (Subgroup.relIndex_eq_one.2 fun g hg => ⟨hg.1, s hg⟩)
  exact ⟨RingEquiv.ofBijective f ⟨f.injective, AutomorphicTensorProduct.surj_of_finrank_one f d⟩, (WeilDeligneTheory.F.isExt_iff h).1 hf⟩

end TotallyRealModularity.SplitPlaceGoodReduction
namespace TotallyRealModularity
theorem gSpl : GoodModelsStableSplitExtension := fun k K _ _ h W P hP b s => by
  obtain ⟨e, he⟩ := SplitPlaceGoodReduction.exists_completion_equiv_of_split h hP s
  have hv : ∀ x : (pl k P hP).adicCompletion k, Valued.v (e x) = Valued.v x := BaseChangeAndInduction.valuation_isSplitCompletionIso he
  have hv' : ∀ x, Valued.v (e.symm x) = Valued.v x := fun x => by
    have := hv (e.symm x)
    rw [RingEquiv.apply_symm_apply] at this
    exact this.symm
  have hW : (W.baseChange ((pl k P hP).adicCompletion k)).map (e : _ →+* _) =
      (W.map (AutomorphicRepresentationsGL.incl h)).baseChange ((pl K P hP).adicCompletion K) := by
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
    congr 1
    exact RingHom.ext he.2
  refine ⟨SplitPlaceGoodReduction.q_eq e hv, SplitPlaceGoodReduction.good e hv _ _ hW b, SplitPlaceGoodReduction.good e.symm hv' _ _ ?_ b⟩
  rw [← hW, WeierstrassCurve.map_map]
  simp
end TotallyRealModularity
end
end
