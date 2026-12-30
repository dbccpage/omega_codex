import Gln.Functoriality.SmallRank.EllipticCurves.ModularityOverCMFields.IntermediateStatements
import Gln.Functoriality.SmallRank.NumberFields.SupportProblem.KummerDescent
import Gln.Functoriality.SmallRank.EllipticCurves.HasseWeil.ReductionType
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke)
open PolarisedDeformation (pt Sph HasIwahoriFixedVector UnramifiedWithFrobeniusCharpoly Lrg kp Spl)
open AutomorphicTensorProduct (cf)
open TotallyRealModularity (hp2 pl IsEllipticCurveGaloisRep SphericalWithParameterAt sE)
noncomputable section
namespace ModularityOverCMFields.Z
section
variable {K : Fld} [NumberField K]
def tr (π : Cusp K (Fin 2)) (P : Ideal Zb) (hP : P.IsMaximal) : G → ℂ := LocalLanglandsCorrespondence.wI (pt K P hP) {cf π two_pos}
def Eig (π : Cusp K (Fin 2)) (P : Ideal Zb) (hP : P.IsMaximal) (g : G) (a : ℂ) : Prop :=
  a ≠ 0 ∧ ∀ n : ℤ, tr π P hP (g ^ n) = a ^ n + a⁻¹ ^ n
def InertiaTrivialOver (π : Cusp K (Fin 2)) (N : Fld) : Prop := ∀ P hP, ∀ τ ∈ Ine P ⊓ Gal K, τ ∈ Gal N → tr π P hP τ = 2
end
def ActsAsFrobeniusPow₂ (K : Fld) (P : Ideal Zb) (g : G) (d : ℕ) : Prop := g ∈ Gal K ∧ ∀ x : Zb, g • x - x ^ (GaloisComparison.qq K P ^ d) ∈ P
def LocalParameterDetOne₂ : Prop := ∀ (K : Fld) [NumberField K] (π : Cusp K (Fin 2)), π.IsCC (Hecke.one K) → (∀ P hP,
    (∀ g ∈ WeilDeligneTheory.WW K P, ∃ a, Eig π P hP g a) ∧
    (∀ g ∈ WeilDeligneTheory.WW K P, ∀ h ∈ WeilDeligneTheory.WW K P, tr π P hP (g * h) + tr π P hP (g⁻¹ * h) = tr π P hP g * tr π P hP h) ∧
    (∀ g d, ActsAsFrobeniusPow₂ K P g d → g ∈ WeilDeligneTheory.WW K P) ∧ Ine P ⊓ Gal K ≤ WeilDeligneTheory.WW K P) ∧
  ∃ N : Fld, FiniteDimensional ℚ N ∧ GalOver ⊥ N ∧ InertiaTrivialOver π N
def InertiaTrivialSphericalOrSteinberg : Prop := ∀ (K : Fld) [NumberField K] [IsCMField K] (π : Cusp K (Fin 2)), W0 π → ∀ P hP,
  (∀ τ ∈ Ine P ⊓ Gal K, tr π P hP τ = 2) → HasIwahoriFixedVector π P ∧ ∀ g a, IsFrob K P g → Eig π P hP g a →
    (UEig π P hP ((√(GaloisComparison.qq K P) : ℝ) * a) ∨ UEig π P hP ((√(GaloisComparison.qq K P) : ℝ) * a⁻¹)) ∧
    ((‖a‖ = 1 ∧ Sph π P ∧ AutomorphicTensorProduct.sat (π.loc (pt K P hP).v) = {a, a⁻¹}) ∨ a ^ 2 = GaloisComparison.qq K P ∨ a⁻¹ ^ 2 = GaloisComparison.qq K P)
def Many (p : ∀ (_ l : ℕ) [Fact l.Prime], Prop) : Prop := ∃ (N : Fld) (b₀ : ℕ) (B : Finset ℕ), FiniteDimensional ℚ N ∧
  GalOver ⊥ N ∧ ∀ n : ℕ, n.Prime → b₀ < n → ∀ c : ℕ, ∃ b : ℕ, ∀ (l : ℕ) [Fact l.Prime], b < l → EllipticTateModule.SplC l N →
    (∀ r ∈ B, r.Prime → ¬ r ^ c ∣ l - 1) → p n l
def od (K : Fld) (P : Ideal Zb) (d n l : ℕ) : ℕ := orderOf ((GaloisComparison.qq K P ^ d : ℕ) : ZMod (l ^ 2 * n))
def FrobeniusPowerFieldExists : Prop := AllK fun K _ W => ∀ (C : ℕ) (P : Ideal Zb) (g : G) (d : ℕ) (N₀ : Fld) (T : Finset ℕ), P.IsMaximal →
  ActsAsFrobeniusPow₂ K P g d → 0 < d → FiniteDimensional ℚ N₀ → GalOver ⊥ N₀ → (∀ P' : Ideal Zb, P'.IsMaximal → Off T P' → IsGoodAtConjugatePlaces W P') →
  Many fun n l _ => (l : Zb) ∉ P ∧ 0 < od K P d n l ∧ ∃ (F : Fld) (U : Set (Ideal Zb)) (R : Rep 2 (Ol l)), K ≤ F ∧ IsCMNumberField₃ F ∧
    IsEllipticCurveGaloisRep W R ∧ IsAdmissibleCMField F ∧ Lrg C l F ∧ IsAuxiliaryLevelPlaceSet l F U ∧ Tg₀ F U R ∧ P ∈ U ∧ (∀ P' : Ideal Zb, P'.IsMaximal → ¬ Off T P' → P' ∈ U) ∧
    (∀ P' ∈ U, Ine P' ⊓ Gal F ≤ Gal N₀) ∧ IsFrob F P (g ^ od K P d n l) ∧ GaloisComparison.qq F P = (GaloisComparison.qq K P ^ d) ^ od K P d n l
def FldZOf : Prop := TotallyRealModularity.TotallyRealFieldWithFrobeniusPower → GenericTorsionForLargePrimes → ImOf → FrobeniusPowerFieldExists
def BcZ : Prop := ∀ (l : ℕ) [Fact l.Prime] (K F : Fld) [NumberField K] [IsCMField K] [NumberField F] [IsCMField F]
  (ι : Ql l ≃+* ℂ) (W : WeierstrassCurve K) [W.IsElliptic] (π : Cusp K (Fin 2)) (R : Rep 2 (Ol l)) (U : Set (Ideal Zb))
  (N₀ : Fld), K ≤ F → W0 π → (∀ P hP, IsGoodAtConjugatePlaces W P → SphericalWithParameterAt K (sE W) π P hP) → InertiaTrivialOver π N₀ → IsEllipticCurveGaloisRep W R → Irr (Gal F) (red R) →
  (∀ P : Ideal Zb, P.IsMaximal → P ∉ U → IsGoodAtConjugatePlaces W P) → (∀ P ∈ U, P.IsMaximal ∧ Ine P ⊓ Gal F ≤ Gal N₀) →
  (∃ B : Finset ℕ, ∀ P ∈ U, ¬ Off B P) →
  ∃ (π' : Cusp F (Fin 2)) (B : Finset ℕ), Lev U π' ∧ HeckeCongruentResidual ι B U π' (red R) ∧
    ∀ P hP, ∀ g ∈ WeilDeligneTheory.WW F P, g ∈ WeilDeligneTheory.WW K P ∧ tr π' P hP g = tr π P hP g
def BaseChangeCMReduction : Prop := TotallyRealFunctoriality.WeakBaseChangeRealOrCM → TotallyRealFunctoriality.X2 → TotallyRealModularity.BaseChangeInductionTraces → TotallyRealModularity.CuspCM → TotallyRealModularity.CentralCharacterFromSatake → WeightZeroOrTowerImplication → WtC → SphericalBaseChangeExactCM → LocalParameterDetOne₂ → InertiaTrivialSphericalOrSteinberg → BcZ
def GoodPlaceCongruence : Prop := AllK fun K _ W => ∀ π : Cusp K (Fin 2), W0 π → (∀ P hP, IsGoodAtConjugatePlaces W P → SphericalWithParameterAt K (sE W) π P hP) →
  ∀ P hP, TotallyRealModularity.Good W (pl K P hP) → ∀ g d a, ActsAsFrobeniusPow₂ K P g d → 0 < d → Eig π P hP g a →
  Many fun n l _ => ¬ l ∣ GaloisComparison.qq K P ∧ 0 < od K P d n l ∧
    (‖a‖ = 1 ∨ (a ^ 2) ^ od K P d n l = (GaloisComparison.qq K P ^ d) ^ od K P d n l ∨
      (a⁻¹ ^ 2) ^ od K P d n l = (GaloisComparison.qq K P ^ d) ^ od K P d n l) ∧
    ∀ ι : Ql l ≃+* ℂ, ∃ c₀ : Ol l, (ι (c₀ : Ql l) = ((√(GaloisComparison.qq K P) : ℝ) ^ d * a) ^ od K P d n l ∨
        ι (c₀ : Ql l) = ((√(GaloisComparison.qq K P) : ℝ) ^ d * a⁻¹) ^ od K P d n l) ∧
      ∀ α β : Ol l, α + β = (TotallyRealModularity.a W (pl K P hP) : ℤ) → α * β = GaloisComparison.qq K P →
        ‖(c₀ : Ql l) - (α : Ql l) ^ (d * od K P d n l)‖ < 1 ∨ ‖(c₀ : Ql l) - (β : Ql l) ^ (d * od K P d n l)‖ < 1
def CongruenceReduction : Prop := LGp → TotallyRealModularity.GoodModelsExist → ImIrr → LocalParameterDetOne₂ → InertiaTrivialSphericalOrSteinberg → FrobeniusPowerFieldExists → BcZ → GoodPlaceCongruence
def PositiveDegreeEigenvalues₂ : Prop := AllK fun K _ W => ∀ π : Cusp K (Fin 2), W0 π → (∀ P hP, IsGoodAtConjugatePlaces W P → SphericalWithParameterAt K (sE W) π P hP) →
  ∀ P hP, TotallyRealModularity.Good W (pl K P hP) → ∀ α : ℂ, sE W (pl K P hP) = {α, α⁻¹} → ‖α‖ = 1 →
    ∀ g d a, ActsAsFrobeniusPow₂ K P g d → 0 < d → Eig π P hP g a → a = α ^ d ∨ a = α⁻¹ ^ d
def EigenvalueReduction : Prop := KummerSupportProblemTwoElements → ChebotarevBoundedPrimePart → PadicComplexIsoExists → GoodPlaceCongruence → PositiveDegreeEigenvalues₂
def FinOf : Prop := LocalParameterDetOne₂ → InertiaTrivialSphericalOrSteinberg → PositiveDegreeEigenvalues₂ → MatchingExtendsToAllGoodPlaces
end ModularityOverCMFields.Z
end
end
section
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Polynomial
noncomputable section
namespace ModularityOverCMFields.ManyPrimesSelection
open ModularityOverCMFields.Z

theorem exN (N₁ : Fld) (x y : Qb) (fd : FiniteDimensional ℚ N₁) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧ GalOver ⊥ N ∧ N₁ ≤ N ∧ x ∈ N ∧ y ∈ N := by
  have ix : IsIntegral ℚ x := (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  have iy : IsIntegral ℚ y := (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
  let A : Fld := IntermediateField.adjoin ℚ ({x, y} : Set Qb)
  have fA : FiniteDimensional ℚ A := IntermediateField.finiteDimensional_adjoin (by
    intro z hz
    rcases hz with rfl | hz
    · exact ix
    · rw [Set.mem_singleton_iff.1 hz]; exact iy)
  let M : Fld := N₁ ⊔ A
  have fM : FiniteDimensional ℚ M := IntermediateField.finiteDimensional_sup _ _
  let C : Fld := IntermediateField.normalClosure ℚ M Qb
  have le : M ≤ C := fun z hz => AlgHom.fieldRange_le_normalClosure M.val ⟨⟨z, hz⟩, rfl⟩
  have nq : Normal ℚ Qb := IsAlgClosure.normal ℚ Qb
  have nn : Normal ℚ (IntermediateField.normalClosure ℚ M Qb) := normalClosure.normal ℚ M Qb
  have fN : FiniteDimensional ℚ (IntermediateField.normalClosure ℚ M Qb) := inferInstance
  refine ⟨C, fN, ⟨bot_le, fun g _ h hh => ?_⟩, le_sup_left.trans le,
    le (le_sup_right (a := N₁) (IntermediateField.subset_adjoin ℚ _ (by simp))),
    le (le_sup_right (a := N₁) (IntermediateField.subset_adjoin ℚ _ (by simp)))⟩
  have key : ∀ (s : G) (z : Qb), z ∈ C → s z ∈ C := fun s z hz =>
    IntermediateField.normal_iff_forall_map_le.1 nn (s : Qb →ₐ[ℚ] Qb) ⟨z, hz, rfl⟩
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun z hz => ?_
  have h2 := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hh _ (key g⁻¹ z hz)
  simp only [AlgEquiv.mul_apply]
  rw [h2]
  exact AlgEquiv.apply_symm_apply g z

theorem many_ex (chb : ChebotarevBoundedPrimePart) {p : ∀ (_ l : ℕ) [Fact l.Prime], Prop} (h : Many p) :
    ∃ (n l : ℕ) (_ : Fact l.Prime), p n l := by
  obtain ⟨N, b₀, B, fd, gal, H⟩ := h
  obtain ⟨n, hn, np⟩ := Nat.exists_infinite_primes (b₀ + 1)
  obtain ⟨c, hc⟩ := chb N N 1 B gal le_rfl gal fd (one_mem _)
  obtain ⟨b, hb⟩ := H n np (by omega) c
  obtain ⟨l, lp, lb, spl, hr, -⟩ := hc b
  haveI : Fact l.Prime := ⟨lp⟩
  exact ⟨n, l, this, hb l lb spl hr⟩

section
variable {l : ℕ} [Fact l.Prime]

theorem norm_int (t : ℤ) : ‖(t : Ql l)‖ ≤ 1 := mem_padicClosureIntegers_iff_norm_le_one₂.1 (intCast_mem (Ol l) t)

theorem norm_nat (q : ℕ) : ‖(q : Ql l)‖ ≤ 1 := mem_padicClosureIntegers_iff_norm_le_one₂.1 (natCast_mem (Ol l) q)

theorem norm_unit {q : ℕ} (h : ¬ l ∣ q) : ‖(q : Ql l)‖ = 1 := by
  have e : (q : Ql l) = algebraMap ℚ_[l] (Ql l) (q : ℚ_[l]) := by simp
  rw [e, norm_algebraMap']
  have a1 : ‖(q : ℚ_[l])‖ ≤ 1 := by simpa using Padic.norm_int_le_one (p := l) (q : ℤ)
  refine le_antisymm a1 (not_lt.1 fun hlt => h ?_)
  have := (PadicInt.norm_int_lt_one_iff_dvd (p := l) (q : ℤ)).1
    (by rw [← PadicInt.padic_norm_e_of_padicInt]; simpa using hlt)
  exact_mod_cast this

theorem um (x y : Ql l) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg, ← norm_neg y]; exact IsUltrametricDist.norm_add_le_max _ _

theorem quad_le {x : Ql l} {t : ℤ} {q : ℕ} (h : x ^ 2 = t * x - q) : ‖x‖ ≤ 1 := by
  by_contra hx
  have hx : 1 < ‖x‖ := not_le.1 hx
  have h1 : ‖x‖ ^ 2 ≤ max ‖(t : Ql l) * x‖ ‖(q : Ql l)‖ := by
    rw [← norm_pow, h]; exact um _ _
  have h2 : ‖(t : Ql l) * x‖ ≤ ‖x‖ := by
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (norm_int t)
  have h3 : ‖(q : Ql l)‖ ≤ ‖x‖ := (norm_nat q).trans hx.le
  have := h1.trans (max_le h2 h3)
  nlinarith

theorem units {x y : Ql l} {t : ℤ} {q : ℕ} (hl : ¬ l ∣ q) (hs : x + y = t) (hp : x * y = q) :
    ‖x‖ = 1 ∧ ‖y‖ = 1 := by
  have a := quad_le (x := x) (t := t) (q := q) (by rw [← hs, ← hp]; ring)
  have b := quad_le (x := y) (t := t) (q := q) (by rw [← hs, ← hp]; ring)
  have c : ‖x‖ * ‖y‖ = 1 := by rw [← norm_mul, hp, norm_unit hl]
  constructor <;> nlinarith [norm_nonneg x, norm_nonneg y]

theorem norm_eq_of {x u : Ql l} (h : ‖x - u‖ < 1) (hu : ‖u‖ = 1) : ‖x‖ = 1 := by
  apply le_antisymm
  · have := IsUltrametricDist.norm_add_le_max (x - u) u
    rw [sub_add_cancel, hu] at this
    exact this.trans (max_le h.le le_rfl)
  · have := um x (x - u)
    rw [sub_sub_cancel, hu] at this
    rcases le_max_iff.1 this with h' | h'
    · exact h'
    · exact absurd h' (not_le.2 h)

theorem div_near {x y : Ql l} (hy : ‖y‖ = 1) (h : ‖x - y‖ < 1) : ‖x / y - 1‖ < 1 := by
  have y0 : y ≠ 0 := norm_ne_zero_iff.1 (by rw [hy]; exact one_ne_zero)
  rw [show x / y - 1 = (x - y) / y by field_simp, norm_div, hy, div_one]; exact h

theorem cong {u a b c : Ql l} {m : ℕ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hu : ‖u‖ = 1)
    (hc : c = u ^ m ∨ c = (a * b / u) ^ m) (h : ‖c - a ^ m‖ < 1 ∨ ‖c - b ^ m‖ < 1) :
    ‖(u / a) ^ m - 1‖ < 1 ∨ ‖(u / b) ^ m - 1‖ < 1 := by
  have a0 : a ≠ 0 := norm_ne_zero_iff.1 (by rw [ha]; exact one_ne_zero)
  have b0 : b ≠ 0 := norm_ne_zero_iff.1 (by rw [hb]; exact one_ne_zero)
  have u0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hu]; exact one_ne_zero)
  have am : ‖a ^ m‖ = 1 := by rw [norm_pow, ha, one_pow]
  have bm : ‖b ^ m‖ = 1 := by rw [norm_pow, hb, one_pow]
  have cm : ‖c‖ = 1 := by
    rcases hc with rfl | rfl
    · rw [norm_pow, hu, one_pow]
    · rw [norm_pow, norm_div, norm_mul, ha, hb, hu]; simp
  have c0 : c ≠ 0 := norm_ne_zero_iff.1 (by rw [cm]; exact one_ne_zero)
  rcases hc with e | e
  · rcases h with h | h
    · left; rw [div_pow, ← e]; exact div_near am h
    · right; rw [div_pow, ← e]; exact div_near bm h
  · rcases h with h | h
    · right
      have : (u / b) ^ m = a ^ m / c := by rw [e, ← div_pow]; congr 1; field_simp
      rw [this]; exact div_near cm (by rw [norm_sub_rev]; exact h)
    · left
      have : (u / a) ^ m = b ^ m / c := by rw [e, ← div_pow]; congr 1; field_simp
      rw [this]; exact div_near cm (by rw [norm_sub_rev]; exact h)

theorem fin1 (ι : Ql l ≃+* ℂ) {q d m : ℕ} {t : ℤ} {c c' A A' : ℂ} (hl : ¬ l ∣ q) (hm : 0 < m)
    (hs : c + c' = t) (hp : c * c' = q) (hAA : A * A' = (q : ℂ) ^ d) (c₀ : Ol l)
    (h1 : ι (c₀ : Ql l) = A ^ m ∨ ι (c₀ : Ql l) = A' ^ m)
    (h2 : ∀ α β : Ol l, α + β = (t : ℤ) → α * β = q →
      ‖(c₀ : Ql l) - (α : Ql l) ^ (d * m)‖ < 1 ∨ ‖(c₀ : Ql l) - (β : Ql l) ^ (d * m)‖ < 1) :
    ‖ι.symm A‖ = 1 ∧ ‖ι.symm c‖ = 1 ∧ ‖ι.symm c'‖ = 1 ∧
      (‖(ι.symm A / ι.symm c ^ d) ^ m - 1‖ < 1 ∨ ‖(ι.symm A / ι.symm c' ^ d) ^ m - 1‖ < 1) := by
  have es : ι.symm c + ι.symm c' = t := by rw [← map_add, hs, map_intCast]
  have ep : ι.symm c * ι.symm c' = q := by rw [← map_mul, hp, map_natCast]
  obtain ⟨n1, n2⟩ := units hl es ep
  have eB : ι.symm A * ι.symm A' = (q : Ql l) ^ d := by rw [← map_mul, hAA, map_pow, map_natCast]
  have nq : ‖ι.symm A‖ * ‖ι.symm A'‖ = 1 := by rw [← norm_mul, eB, norm_pow, norm_unit hl, one_pow]
  have g := h2 ⟨ι.symm c, mem_padicClosureIntegers_iff_norm_le_one₂.2 n1.le⟩ ⟨ι.symm c', mem_padicClosureIntegers_iff_norm_le_one₂.2 n2.le⟩
    (Subtype.ext (by push_cast; exact es)) (Subtype.ext (by push_cast; exact ep))
  simp only at g
  have nc : ‖(c₀ : Ql l)‖ = 1 := by
    rcases g with g | g
    · exact norm_eq_of g (by rw [norm_pow, n1, one_pow])
    · exact norm_eq_of g (by rw [norm_pow, n2, one_pow])
  have e1 : (c₀ : Ql l) = ι.symm A ^ m ∨ (c₀ : Ql l) = ι.symm A' ^ m := by
    rcases h1 with h | h
    · left; rw [← map_pow, ← h, RingEquiv.symm_apply_apply]
    · right; rw [← map_pow, ← h, RingEquiv.symm_apply_apply]
  have nA : ‖ι.symm A‖ = 1 := by
    rcases e1 with e | e
    · rw [e, norm_pow] at nc
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').1 nc
    · rw [e, norm_pow] at nc
      rw [(pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').1 nc, mul_one] at nq
      exact nq
  have A0 : ι.symm A ≠ 0 := norm_ne_zero_iff.1 (by rw [nA]; exact one_ne_zero)
  refine ⟨nA, n1, n2, ?_⟩
  refine cong (by rw [norm_pow, n1, one_pow]) (by rw [norm_pow, n2, one_pow]) nA (c := c₀) ?_ ?_
  · rcases e1 with e | e
    · exact Or.inl e
    · right
      rw [e, ← mul_pow, ep, ← eB]; field_simp
  · rw [← pow_mul, ← pow_mul]; exact g
end

theorem hyp (j : Qb →+* ℂ) {Q : ℕ} (hQ : 1 < Q) {a θ : ℂ} {d m : ℕ} (hd : 0 < d) (hm : 0 < m) (ha : a ≠ 0)
    (hθ : ‖θ‖ = 1) (h : ‖a‖ = 1 ∨ (a⁻¹ ^ 2) ^ m = (Q : ℂ) ^ m) (x : Fin 2 → Qb) (hx : ∀ i, x i ≠ 1)
    (h0 : j (x 0) = a * θ⁻¹ ^ d) (h1 : j (x 1) = a * θ ^ d) :
    (∀ i, x i ≠ 1 ∧ ∀ m k : ℤ, m ≠ 0 → x i ^ m = (Q : Qb) ^ k → k = 0) ∨
      ∃ k : ℕ, 0 < k ∧ ∀ i, x i ^ (2 * k) * (Q : Qb) ^ k = 1 := by
  have F : ∀ i, ∃ u : ℂ, j (x i) = a * u ∧ ‖u‖ = 1 ∧ (∀ M : ℕ, θ ^ M = 1 → u ^ M = 1) ∧
      ∀ n : ℕ, u ^ n = 1 → θ ^ (d * n) = 1 := Fin.forall_fin_two.2
    ⟨⟨θ⁻¹ ^ d, h0, by simp [hθ], fun M e => by rw [← pow_mul, mul_comm, pow_mul, inv_pow, e]; simp,
      fun n e => by rw [← pow_mul, inv_pow] at e; exact inv_eq_one.1 e⟩,
     ⟨θ ^ d, h1, by simp [hθ], fun M e => by rw [← pow_mul, mul_comm, pow_mul, e]; simp,
      fun n e => by rw [← pow_mul] at e; exact e⟩⟩
  have Qr : (1 : ℝ) < Q := by exact_mod_cast hQ
  have Q0 : (Q : ℂ) ≠ 0 := by exact_mod_cast (by omega : Q ≠ 0)
  have nQ : ∀ e : ℤ, ‖(Q : ℂ) ^ e‖ = 1 → e = 0 := fun e he => by
    rw [norm_zpow, Complex.norm_natCast] at he
    exact (zpow_eq_one_iff_right₀ (by positivity) Qr.ne').1 he
  rcases h with h | h
  · left
    intro i
    refine ⟨hx i, fun M k _ e => ?_⟩
    obtain ⟨u, hu, nu, -, -⟩ := F i
    have e' := congrArg j e
    rw [map_zpow₀, map_zpow₀, hu, map_natCast] at e'
    apply nQ k
    rw [← e', norm_zpow, norm_mul, h, nu]; simp
  have hE : a ^ (2 * m) * (Q : ℂ) ^ m = 1 := by
    rw [← h, ← pow_mul, inv_pow]; exact mul_inv_cancel₀ (pow_ne_zero _ ha)
  by_cases T : ∃ M : ℕ, 0 < M ∧ θ ^ M = 1
  · obtain ⟨M, hM, hT⟩ := T
    right
    refine ⟨m * M, by positivity, fun i => ?_⟩
    obtain ⟨u, hu, -, t1, -⟩ := F i
    apply j.injective
    rw [map_one, map_mul, map_pow, map_pow, hu, map_natCast]
    calc (a * u) ^ (2 * (m * M)) * (Q : ℂ) ^ (m * M) = (a ^ (2 * m) * (Q : ℂ) ^ m) ^ M * (u ^ M) ^ (2 * m) := by ring
      _ = 1 := by rw [hE, t1 M hT]; simp
  · left
    intro i
    refine ⟨hx i, fun M k hM e => ?_⟩
    exfalso
    obtain ⟨u, hu, nu, -, t2⟩ := F i
    have e' := congrArg j e
    rw [map_zpow₀, map_zpow₀, hu, map_natCast] at e'
    have ew : (a * u) ^ (2 * m) = ((Q : ℂ) ^ m)⁻¹ * u ^ (2 * m) := by
      rw [mul_pow, eq_inv_of_mul_eq_one_left hE]
    have h3 : ((a * u) ^ (2 * m)) ^ M = ((Q : ℂ) ^ k) ^ ((2 * m : ℕ) : ℤ) := by
      rw [← e', ← zpow_natCast (a * u), ← zpow_mul, ← zpow_mul, mul_comm ((2 * m : ℕ) : ℤ) M]
    rw [ew, mul_zpow, inv_zpow] at h3
    have h4 : (u ^ (2 * m)) ^ M = (Q : ℂ) ^ ((m : ℤ) * M + k * ((2 * m : ℕ) : ℤ)) := by
      rw [zpow_add₀ Q0, zpow_mul, zpow_mul, zpow_natCast, ← h3]
      field_simp
    have n4 : ‖(Q : ℂ) ^ ((m : ℤ) * M + k * ((2 * m : ℕ) : ℤ))‖ = 1 := by
      rw [← h4, norm_zpow, norm_pow, nu]; simp
    rw [nQ _ n4, zpow_zero] at h4
    have h5 : (u ^ (2 * m)) ^ M.natAbs = 1 := by
      rcases Int.natAbs_eq M with e5 | e5
      · rw [e5, zpow_natCast] at h4; simpa using h4
      · rw [e5, zpow_neg, zpow_natCast, inv_eq_one] at h4; simpa using h4
    have := t2 _ (by rw [pow_mul]; exact h5)
    exact T ⟨d * (2 * m * M.natAbs), by have := Int.natAbs_pos.2 hM; positivity, this⟩
end ModularityOverCMFields.ManyPrimesSelection
end
end
