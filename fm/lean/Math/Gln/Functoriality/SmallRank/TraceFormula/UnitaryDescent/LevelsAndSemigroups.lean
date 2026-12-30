import Gln.Functoriality.SmallRank.TraceFormula.UnitaryDescent.LocalData
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.InertSemigroup
import Gln.Functoriality.SmallRank.PadicGroups.UnitaryIwahori.CosetCount
import Gln.Functoriality.SmallRank.PadicGroups.HeckeJacquet.InertPlace
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryAscent.LocalComponents
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.AscentDescent
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathSymplectic.Lemmas
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryAscent.Statements
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex ixE cP Split LocalOddUnitary chosenPlaceAbove₂ uEig orb)
open AutomorphicComparison (Rp GLv)
open UnitaryTraceComparison (dc)
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.UnitaryDescentAscent
open AdelicMatching InertHeckeOperators
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] {Z : Fr E n 𝔅}
def θM (R : Type) [Group R] [StarMul R] : R →* R := MonoidHom.mk' (fun x => (star x)⁻¹) fun a b => by simp
theorem θθ {R : Type} [Group R] [StarMul R] (x : R) : θM R (θM R x) = x := by simp [θM, star_inv]
abbrev NonsplitPlace (E : Type) [Field E] [NumberField E] [IsCMField E] := {v : V E // ¬ Split v}
theorem JK_le_KH {v : V E} (e) : EntrywiseCongruenceSubgroup n v e ≤ IntegralLevelSubgroup n v := Subgroup.closure_mono fun g h => ⟨h.1, fun a b => (h.2 a b).trans (by
  rw [Pi.zero_apply, Pi.zero_apply, pow_zero]
  exact pow_le_one₀ (inv_nonneg.2 (zero_lt_one.trans UnitaryIwahoriSubgroup.q_gt).le) (inv_le_one_of_one_le₀ UnitaryIwahoriSubgroup.q_gt.le))⟩
theorem kind_le {v : V E} {J} {t : LocalInvolutionMatrixUnits n v} (h : Kind J t) : J ≤ IntegralLevelSubgroup n v := by
  rcases h with ⟨rfl, -⟩ | ⟨_, -, ⟨rfl, -⟩ | ⟨⟨j, -, rfl⟩, -⟩⟩
  exacts [le_rfl, JK_le_KH _, JK_le_KH _]
theorem exists_level_of_local (hL : InertPointwiseMatching) (hE : UnitaryLift.Unr E) (hn : 1 ≤ n) (W : UnitaryTraceComparison.Half E) (A : ∀ w : Pl E, Subgroup (LocalisedAlgebra 𝔅 w)ˣ)
    (hA : ∀ w ∈ W.W, IsOpen (A w : Set (LocalisedAlgebra 𝔅 w)ˣ) ∧ A w ≤ Z.K w) (aA : ∀ᶠ w in cofinite, w ∈ W.W → A w = Z.K w)
    (B : ∀ v : V E, Subgroup (LocalInvolutionMatrixUnits n v)) (hB : ∀ v, ¬ Split v → ∃ t, Kind (B v) t)
    (aB : ∀ᶠ w in cofinite, cP w = w → B (orb w) = IntegralLevelSubgroup n _) : ∃ L : FrameLevel₂ Z, (∀ w ∈ W.W, L.Jw w = A w) ∧ L.Jv = B := by
  let φ : ∀ w : Pl E, (LocalisedAlgebra 𝔅 w)ˣ →* (LocalisedAlgebra 𝔅 (cP w))ˣ := fun w => (prW (cP w)).comp ((θM _).comp (Z.inc w))
  have hφ : ∀ w (x : FiniteAdelicUnits₃ E 𝔅), φ w (prW w x) = (prW (cP w) (star x))⁻¹ := fun w x => by
    show prW (cP w) (star _)⁻¹ = _
    rw [map_inv, Z.star_loc w _ x (Z.inc_self w _)]
  have kφ : ∀ w y, φ w y ∈ Z.K (cP w) ↔ y ∈ Z.K w := fun w y => by
    rw [← Z.inc_self w y, hφ, inv_mem_iff]
    refine ⟨fun h => ?_, Z.K_star w _⟩
    have := Z.K_star _ _ h
    rwa [star_star, cPP] at this
  have sp : ∀ w, w ∉ W.W → cP w ≠ w → cP w ∈ W.W := fun w a b => ((W.spec w).1 b).resolve_left a
  let Jw : ∀ w : Pl E, Subgroup (LocalisedAlgebra 𝔅 w)ˣ := fun w => if w ∈ W.W then A w else if h : cP w = w then
    (B (orb w)).comap ((Z.prI (orb_inert h)).comp (Z.inc w)) else (A (cP w)).comap (φ w)
  have j1 : ∀ w ∈ W.W, Jw w = A w := fun w h => if_pos h
  have j2 : ∀ w (h : cP w = w) (x : FiniteAdelicUnits₃ E 𝔅), prW w x ∈ Jw w ↔ Z.prI (orb_inert h) x ∈ B (orb w) := fun w h x => by
    simp only [Jw, if_neg fun e => W_spl (W := W) e h, dif_pos h, Subgroup.mem_comap, MonoidHom.comp_apply]
    rw [pr_eq_of_prW_eq Z _ (y := x) fun u hu => by rw [inert_eq (orb_inert h) hu (mem_orb w), Z.inc_self]]
  have j3 : ∀ w, cP w ∈ W.W → Jw w = (A (cP w)).comap (φ w) := fun w h => by
    have a : w ∉ W.W := fun e => W.disj w e h
    have b : cP w ≠ w := fun e => a (e ▸ h)
    simp only [Jw, if_neg a, dif_neg b]
  refine ⟨⟨Jw, B, fun w => ?_, ?_, fun w x hx => ?_, fun v hv w x => ?_⟩, j1, rfl⟩
  · by_cases a : w ∈ W.W
    · rw [j1 w a]; exact hA w a
    by_cases h : cP w = w
    · obtain ⟨t, ht⟩ := hB _ (orb_inert h)
      refine ⟨?_, fun y hy => ?_⟩
      · simp only [Jw, if_neg a, dif_pos h]
        exact (hL E n _ hE (orb_inert h) hn _ t ht).1.preimage ((LocC.continuous_localProjection₂ Z _).comp (Z.inc_cont w))
      · rw [← Z.inc_self w y] at hy ⊢
        exact (K_iff Z (orb_inert h) (mem_orb w) _).2 (kind_le ht ((j2 w h _).1 hy))
    · rw [j3 w (sp w a h)]
      exact ⟨(hA _ (sp w a h)).1.preimage ((Z.cont _).comp (LocB.continuous_star_finiteAdelicUnits.comp (Z.inc_cont w)).inv),
        fun y hy => (kφ w y).1 ((hA _ (sp w a h)).2 hy)⟩
  · have c : Tendsto (cP (E := E)) cofinite cofinite := (Function.Involutive.injective cPP).tendsto_cofinite
    filter_upwards [aA, aB, c.eventually aA] with w h1 h2 h3
    by_cases a : w ∈ W.W
    · rw [j1 w a, h1 a]
    ext y
    by_cases h : cP w = w
    · rw [← Z.inc_self w y, j2 w h, h2 h, K_iff Z (orb_inert h) (mem_orb w)]
    · rw [j3 w (sp w a h), h3 (sp w a h), Subgroup.mem_comap, kφ]
  · by_cases a : w ∈ W.W
    · rw [j3 _ (by rwa [cPP]), Subgroup.mem_comap, hφ, star_star, inv_mem_iff, cPP]; exact j1 w a ▸ hx
    by_cases h : cP w = w
    · obtain ⟨t, ht⟩ := hB _ (orb_inert h)
      rw [h, j2 w h, prI_map_star]
      exact (hL E n _ hE (orb_inert h) hn _ t ht).2.2.1.1 _ ((j2 w h x).1 hx)
    · rw [j3 w (sp w a h), Subgroup.mem_comap, hφ, inv_mem_iff] at hx
      rwa [j1 _ (sp w a h)]
  · obtain ⟨w, hw⟩ := w
    obtain rfl := orb_eq hv hw
    exact j2 w (conjPlace_eq_of_inert hv hw) x
variable (Z) in
def ΛT (T : Finset (NonsplitPlace E)) : Set (FiniteAdelicUnits₃ E 𝔅) :=
  {x | x ∈ TrivialAtSplitPlaces E 𝔅 ∧ ∀ v : NonsplitPlace E, if v ∈ T then Z.prI v.2 x ∈ ΛI n v.1 else Z.prI v.2 x = 1}
variable (Z) in
def χT (T : Finset (NonsplitPlace E)) (z : NonsplitPlace E → Fin n → ℂˣ) (x : FiniteAdelicUnits₃ E 𝔅) : ℂ := ∏ v ∈ T, chT (uEig (z v)) (Z.prI v.2 x)
theorem uEig_ne (z : Fin n → ℂˣ) (i) : uEig z i ≠ 0 := by
  obtain ⟨(a | a) | a, rfl⟩ := (ixE n).surjective i <;> simp [uEig, UnitaryLift.symplecticEigenvalues]
theorem torusCharacter_ne_zero {v : V E} (z : Fin n → ℂˣ) (t : LocalInvolutionMatrixUnits n v) : chT (uEig z) t ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ =>
  zpow_ne_zero _ (mul_ne_zero (uEig_ne z i) (zpow_ne_zero _ UnitaryIwahoriSubgroup.q_ne))
theorem torusCharacter_star_inv {v : V E} (hv : ¬ Split v) (hn : 1 ≤ n) (z : Fin n → ℂˣ) {t : LocalInvolutionMatrixUnits n v} (ht : t ∈ ΛI n v) :
    chT (uEig z) (star t)⁻¹ = chT (uEig z) t := by
  obtain ⟨τ, a, -⟩ := UnitaryIwahoriSubgroup.exists_diagonal_norm_strictMono hv hn ht
  have k : ∀ b, vl (star t)⁻¹ (ixE n b) = -vl t (ixE n (ContractingHeckeOperators.sw n b)) := fun b => by
    refine UnitaryIwahoriSubgroup.diagonalValuation_eq_of_norm hv (τ := (fun a => star (τ (ContractingHeckeOperators.sw n a)))⁻¹) (by rw [ContractingHeckeOperators.eq_diagonalUnit_of_val a, ContractingHeckeOperators.star_diagonalUnit, ContractingHeckeOperators.diagonalUnit_inv₃]; rfl) ?_
    rw [Pi.inv_apply, UnitaryIwahoriSubgroup.norm_units_inv_of_not_split hv, Units.coe_star, norm_star, UnitaryIwahoriSubgroup.norm_eq_zpow_diagonalValuation hv a, ← zpow_neg]
  let μ : UnitaryLift.LocalCocharacter n v := fun _ i => vl t (ixE n (.inl (.inl i))) - vl t (ixE n (.inl (.inr i)))
  rw [UnitaryIwahoriSubgroup.torusCharacter_unitaryEigenvalues hv z t μ fun _ => rfl, UnitaryIwahoriSubgroup.torusCharacter_unitaryEigenvalues hv z _ μ fun i => by rw [k, k]; simp [μ, ContractingHeckeOperators.sw]; ring]
theorem ex_T (T : Finset (NonsplitPlace E)) (s : ∀ v : NonsplitPlace E, LocalInvolutionMatrixUnits n v.1) :
    ∃ x ∈ TrivialAtSplitPlaces E 𝔅, ∀ v : NonsplitPlace E, Z.prI v.2 x = if v ∈ T then s v else 1 := by
  induction T using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, by simp⟩
  | insert u T hu ih =>
    obtain ⟨x, hx, e⟩ := ih
    refine ⟨iH Z u.2 (s u) * x, mul_mem (iH_mem_trivialAtSplitPlaces u.2 _) hx, fun v => ?_⟩
    by_cases h : v = u
    · subst h; simp [e, hu, prI_iH_eq_self]
    · simp [e, h, cross Z u.2 v.2 fun c => h (Subtype.ext c)]
variable (hM : InertHeckeMultiplicativity) (hL : InertPointwiseMatching) (hE : UnitaryLift.Unr E) (hn : 1 ≤ n) {L : FrameLevel₂ Z} {T : Finset (NonsplitPlace E)}
  (hT : ∀ v : NonsplitPlace E, if v ∈ T then L.Jv v.1 = IwH n v.1 else Kind (L.Jv v.1) 1) (z : NonsplitPlace E → Fin n → ℂˣ)
include hT
theorem ok_of_mem_semigroup {x} (hx : x ∈ ΛT Z T) : Ok L x := ⟨hx.1, fun v hv => by
  have a := hT ⟨v, hv⟩; have b := hx.2 ⟨v, hv⟩
  split_ifs at a b
  · exact a ▸ b
  · exact b ▸ a⟩
theorem kind_ex (v) (hv : ¬ Split v) : ∃ t, Kind (L.Jv v) t := by
  have a := hT ⟨v, hv⟩
  split_ifs at a
  · rw [show L.Jv v = _ from a]
    exact ⟨_, UnitaryIwahoriSubgroup.diagonalTorus_mem_of_strictAnti hv (f := fun i => -(i : ℕ)) fun a b l => by have := Fin.lt_def.1 l; beta_reduce; omega⟩
  · exact ⟨_, a⟩
include hM hE hn
theorem sgT : Sg L (ΛT Z T) ∧ ∀ x ∈ ΛT Z T, χT Z T z x ≠ 0 ∧ χT Z T z (star x)⁻¹ = χT Z T z x ∧
    ∀ y ∈ ΛT Z T, χT Z T z (x * y) = χT Z T z x * χT Z T z y := by
  have m : ∀ x ∈ ΛT Z T, ∀ v ∈ T, Z.prI v.2 x ∈ ΛI n v.1 := fun x hx v hv => by simpa [hv] using hx.2 v
  refine ⟨⟨?_, fun x hx y hy => ⟨mul_mem hx.1 hy.1, fun v => ?_⟩, fun x hx => ⟨inv_mem (star_mem_trivialAtSplitPlaces Z hx.1), fun v => ?_⟩,
    fun x hx => mem_trivialAtSplitPlaces_iff.1 hx.1, fun x hx => (ok_of_mem_semigroup hT hx).2⟩, fun x hx => ⟨Finset.prod_ne_zero_iff.2 fun v _ => torusCharacter_ne_zero _ _,
    Finset.prod_congr rfl fun v hv => by rw [map_inv, prI_map_star, torusCharacter_star_inv v.2 hn _ (m x hx v hv)], fun y hy => ?_⟩⟩
  · obtain ⟨x, hx, e⟩ := ex_T (Z := Z) T fun v => UnitaryIwahoriSubgroup.dT fun i => -(i : ℕ)
    refine ⟨x, hx, fun v => ?_⟩
    rw [e]; split_ifs
    exacts [UnitaryIwahoriSubgroup.diagonalTorus_mem_of_strictAnti v.2 fun a b l => by have := Fin.lt_def.1 l; beta_reduce; omega, rfl]
  · have a := hx.2 v; have b := hy.2 v
    split_ifs at a b ⊢
    · rw [map_mul]; exact UnitaryIwahoriSubgroup.mul_mem_Λ v.2 hn a b
    · rw [map_mul, a, b, one_mul]
  · have a := hx.2 v
    split_ifs at a ⊢
    · rw [map_inv, prI_map_star]; exact ((hM E n v.1 hE v.2 hn).2.2.2.2.2 _ _ _ a a).2.1
    · rw [map_inv, prI_map_star, a, star_one, inv_one]
  · rw [χT, χT, χT, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v hv => by
      rw [map_mul, ((UnitaryIwahoriSubgroup.torusCharacter_mul_and_exists_coordinate v.2 hn).1 _ (m x hx v hv) _ (m y hy v hv)).2.2 _ (uEig_ne _)]
end UnitaryBaseChange.UnitaryDescentAscent
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex ixE cP Split LocalOddUnitary chosenPlaceAbove₂ uEig orb)
open AutomorphicComparison (Rp GLv)
open UnitaryTraceComparison (dc)
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.UnitaryDescentAscent
open AdelicMatching InertHeckeOperators
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] {Z : Fr E n 𝔅}
def LvT (L : FrameLevel₂ Z) (T : Finset (NonsplitPlace E)) : Prop := ∀ v : NonsplitPlace E, if v ∈ T then L.Jv v.1 = IwH n v.1 else Kind (L.Jv v.1) 1
def ForAllDescentData (P : ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (𝔅 : Type) [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
    [StarModule E 𝔅] [FiniteDimensional E 𝔅] (Z : Fr E n 𝔅) (W : UnitaryTraceComparison.Half E) (L : FrameLevel₂ Z) (T : Finset (NonsplitPlace E)),
    (NonsplitPlace E → Fin n → ℂˣ) → Prop) : Prop := Soft → InertPointwiseMatching → InertHeckeMultiplicativity →
  ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsCMField E] (n : ℕ) (𝔅 : Type) [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
    [StarModule E 𝔅] [FiniteDimensional E 𝔅] (A : Arc (E := E) 𝔅 (2 * n + 1)) (Z : Fr E n 𝔅) (W : UnitaryTraceComparison.Half E) (L : FrameLevel₂ Z)
    (T : Finset (NonsplitPlace E)) (z : NonsplitPlace E → Fin n → ℂˣ), UnitaryLift.Unr E → 1 ≤ n → LvT L T → P E n 𝔅 Z W L T z
def GlobalEigenspaceIntersection : Prop := ForAllDescentData fun E _ _ n 𝔅 _ _ _ _ _ Z W L T z =>
  (∀ (M : Rp (FiniteAdelicUnits₃ E 𝔅)) y, y ∈ gen M L.J (ΛT Z T) id (χT Z T z) ↔ y ∈ fx M L.J ∧
    ∀ v ∈ T, y ∈ restrictedGenHeckeEigenspace M (iH Z v.2) (L.Jv v.1) (ΛI n v.1) id (chT (uEig (z v)))) ∧
  ∀ (M : Rp (FiniteAdelicUnitaryGroup₃ E 𝔅)) y, y ∈ gen M L.U (ΛT Z T) nF (χT Z T z) ↔ y ∈ fx M L.U ∧
    ∀ v ∈ T, y ∈ restrictedGenHeckeEigenspace M (iG Z v.2) (UnitaryLevelPullback (L.Jv v.1)) (ΛI n v.1) nG (chT (uEig (z v)))
def GenEigenspaceDimension₂ : Prop := GlobalEigenspaceIntersection → ForAllDescentData fun E _ _ n 𝔅 _ _ _ _ _ Z W L T z => ∀ (M : Rp (FiniteAdelicUnitaryGroup₃ E 𝔅)) N, IsSmoothAdmissibleUnitarisable M → IsIrreducibleSubrepresentation M N →
  N ⊓ fx M L.U ≠ ⊥ → ∀ (S : Finset (Pl E)) (ρ : ∀ w : Pl E, Rp (LocalisedAlgebra 𝔅 w)ˣ) (σ : ∀ v : NonsplitPlace E, Rp (LocalOddUnitary n v.1)),
  (∀ w ∈ S, w ∈ W.W ∧ IsSplitLocalComponent₂ M N w (ρ w)) → (∀ v ∈ T, IsInertLocalComponent Z M N v.2 (σ v)) → ∃ m : ℕ, 1 ≤ m ∧
  Module.finrank ℂ (N ⊓ gen M L.U (ΛT Z T) nF (χT Z T z) : Submodule ℂ M.Y) =
    m * (∏ w ∈ S, Module.finrank ℂ (fx (ρ w) (L.Jw w))) *
    ∏ v ∈ T, Module.finrank ℂ (gen (σ v) (UnitaryLevelPullback (IwH n v.1)) (ΛI n v.1) nG (chT (uEig (z v))))
def TwistedTraceOnIrreducible : Prop := GlobalEigenspaceIntersection → KHs → ForAllDescentData fun E _ _ n 𝔅 _ _ _ _ _ Z W L T z => ∀ (M : Rp (FiniteAdelicUnits₃ E 𝔅)) N k, IsSmoothAdmissibleUnitarisable M → IsIrreducibleSubrepresentation M N →
  ThSt M N k → (∀ y ∈ N, k (k y) = y) → N ⊓ fx M L.J ≠ ⊥ →
  ∀ (S : Finset (Pl E)) (u : Pl E) (ρ : ∀ w : Pl E, Rp (LocalisedAlgebra 𝔅 w)ˣ), (∀ w, IsUnitsLocalComponent M N w (ρ w)) → (∀ w ∈ S, w ∈ W.W) →
  u ∈ W.W → u ∉ S → (∀ w, w ∉ insert u S → cP w ∉ insert u S → (∀ v ∈ T, w ∉ v.1.1) →
    Module.finrank ℂ (fx (ρ w) (L.Jw w)) = 1) →
  (∀ v ∈ T, ∃ π : Rp (GLv (Fin (2 * n + 1)) (chosenPlaceAbove₂ v.1).1), π.Good ∧ Neg (z v) ∧
    AutomorphicRepresentationsGL.IsIsomorphicRep (ρ (chosenPlaceAbove₂ v.1).1) (Z.pull (Z.nS v.2 _ (chosenPlaceAbove₂ v.1).2) π) ∧ AutomorphicRepresentationsGL.HeckeM π (uEig (z v)) ∧
    SimpleTraceFormula.IsUnlinkedParameter (SymplecticTransfer.qv (chosenPlaceAbove₂ v.1).1) (uEig (z v)) ∧ Module.finrank ℂ (fx π (SymplecticTransfer.IntegralGLSubgroup _ _)) = 1) →
  ∀ g : (LocalisedAlgebra 𝔅 u)ˣ, ‖trOn (N ⊓ gen M L.J (ΛT Z T) id (χT Z T z)) (k * hkL M L.J (Z.inc u g))‖ =
    ‖trOn (fx (ρ u) (L.Jw u)) (hkL (ρ u) (L.Jw u) g)‖ * (∏ w ∈ S, (Module.finrank ℂ (fx (ρ w) (L.Jw w)) : ℝ)) *
    ∏ v ∈ T, (mz (z v) : ℝ)
def FX : Prop := ForAllDescentData fun E _ _ n 𝔅 _ _ _ _ _ Z W L T z =>
  (∀ (M : Rp (FiniteAdelicUnitaryGroup₃ E 𝔅)) N, IsSmoothAdmissibleUnitarisable M → IsIrreducibleSubrepresentation M N → (∀ w ∈ W.W, ∃ ρ, IsSplitLocalComponent₂ M N w ρ ∧ fx ρ (L.Jw w) ≠ ⊥) →
    (∀ v (hv : ¬ Split v), ∃ σ, IsInertLocalComponent Z M N hv σ ∧ fx σ (UnitaryLevelPullback (L.Jv v)) ≠ ⊥) → N ⊓ fx M L.U ≠ ⊥) ∧
  (∀ (M : Rp (FiniteAdelicUnitaryGroup₃ E 𝔅)) N, IsSmoothAdmissibleUnitarisable M → IsIrreducibleSubrepresentation M N → N ⊓ fx M L.U ≠ ⊥ → (∀ w ∈ W.W, ∀ ρ, IsSplitLocalComponent₂ M N w ρ → fx ρ (L.Jw w) ≠ ⊥) ∧
    ∀ v (hv : ¬ Split v) σ, IsInertLocalComponent Z M N hv σ → fx σ (UnitaryLevelPullback (L.Jv v)) ≠ ⊥) ∧
  (∀ (M : Rp (FiniteAdelicUnits₃ E 𝔅)) N, IsSmoothAdmissibleUnitarisable M → IsIrreducibleSubrepresentation M N → (∀ w, ∃ ρ, IsUnitsLocalComponent M N w ρ ∧ fx ρ (L.Jw w) ≠ ⊥) → N ⊓ fx M L.J ≠ ⊥) ∧
  (∀ (M : Rp (FiniteAdelicUnits₃ E 𝔅)) N, IsSmoothAdmissibleUnitarisable M → IsIrreducibleSubrepresentation M N → N ⊓ fx M L.J ≠ ⊥ → ∀ w ρ, IsUnitsLocalComponent M N w ρ → fx ρ (L.Jw w) ≠ ⊥) ∧
  (∀ (M : Rp (FiniteAdelicUnits₃ E 𝔅)) N k, IsSmoothAdmissibleUnitarisable M → IsIrreducibleSubrepresentation M N → ThSt M N k → (∃ y ∈ N, k y ≠ 0) → ∀ w ρ ρ', IsUnitsLocalComponent M N w ρ →
    IsUnitsLocalComponent M N (cP w) ρ' → Module.finrank ℂ (fx ρ' (L.Jw (cP w))) = Module.finrank ℂ (fx ρ (L.Jw w))) ∧
  (∀ (M : Rp (FiniteAdelicUnitaryGroup₃ E 𝔅)) N, IsSmoothAdmissibleUnitarisable M → IsIrreducibleSubrepresentation M N → N ⊓ gen M L.U (ΛT Z T) nF (χT Z T z) ≠ ⊥ → ∀ v ∈ T, ∀ σ, IsInertLocalComponent Z M N v.2 σ →
    gen σ (UnitaryLevelPullback (IwH n v.1)) (ΛI n v.1) nG (chT (uEig (z v))) ≠ ⊥) ∧
  ∀ (M : Rp (FiniteAdelicUnits₃ E 𝔅)) N, IsSmoothAdmissibleUnitarisable M → IsIrreducibleSubrepresentation M N → N ⊓ gen M L.J (ΛT Z T) id (χT Z T z) ≠ ⊥ → ∀ v ∈ T,
    ∀ π : Rp (GLv (Fin (2 * n + 1)) (chosenPlaceAbove₂ v.1).1), IsUnitsLocalComponent M N (chosenPlaceAbove₂ v.1).1 (Z.pull (Z.nS v.2 _ (chosenPlaceAbove₂ v.1).2) π) →
    gen π (AutomorphicRepresentationsGL.Iw _ _) (ΛI n v.1) (toH (chosenPlaceAbove₂ v.1)) (chT (uEig (z v))) ≠ ⊥
def FX' : Prop := GlobalEigenspaceIntersection → FX
def IwahoriTraceNonvanishing : Prop := SimpleTraceFormula.IwahoriDoubleCosetTrace → SimpleTraceFormula.WeylConeCharacterIndependence → ∀ (E : Type) [Field E] [NumberField E] (u : Pl E) (N : ℕ), 0 < N →
  ∀ (ι : Type) (C : Finset ι) (π : ι → Rp (GLv (Fin N) u)) (m : ι → ℝ), (∀ c ∈ C, (π c).Good ∧ 0 ≤ m c) →
  (∃ c ∈ C, 0 < m c ∧ fx (π c) (AutomorphicRepresentationsGL.Iw u N) ≠ ⊥) → ∃ a : Fin N → ℤ, StrictAnti a ∧
    ∑ c ∈ C, (m c : ℂ) * trOn (fx (π c) (AutomorphicRepresentationsGL.Iw u N)) (hkL (π c) (AutomorphicRepresentationsGL.Iw u N) (SymplecticTransfer.tμ N u a)) ≠ 0
def SmallLevelFixedVectors : Prop := ForAllInertPlaces fun _ _ _ _ n v => (∀ j, 1 ≤ j → Kind (PrincipalLevelSubgroup n v j) 1) ∧
  ∀ σ : Rp (LocalOddUnitary n v), SymplecticTransfer.Smooth σ.π → ∀ y : σ.Y, ∃ j, 1 ≤ j ∧ y ∈ fx σ (UnitaryLevelPullback (PrincipalLevelSubgroup n v j))
end UnitaryBaseChange.UnitaryDescentAscent
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex ixE cP Split LocalOddUnitary chosenPlaceAbove₂ uEig orb)
open AutomorphicComparison (Rp GLv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.Up
open UnitaryDescentAscent
def InertCongruenceLevelEigenspace : Prop := GlobalEigenspaceIntersection → ForAllDescentData fun E _ _ n 𝔅 _ _ _ _ _ Z W L T z => ∀ (v : NonsplitPlace E), v ∉ T → ∀ j, 1 ≤ j → L.Jv v.1 = PrincipalLevelSubgroup n v.1 j →
  ∀ (t : LocalInvolutionMatrixUnits n v.1), Kind (PrincipalLevelSubgroup n v.1 j) t → ∀ (M : Rp (FiniteAdelicUnitaryGroup₃ E 𝔅)) N, IsSmoothAdmissibleUnitarisable M → IsIrreducibleSubrepresentation M N → ∀ σ, IsInertLocalComponent Z M N v.2 σ →
  ∀ (y : σ.Y) (χ₀ : LocalInvolutionMatrixUnits n v.1 → ℂ), y ≠ 0 → y ∈ fx σ (UnitaryLevelPullback (PrincipalLevelSubgroup n v.1 j)) →
  (∀ x ∈ Subsemigroup.closure ({t, (star t)⁻¹} : Set (LocalInvolutionMatrixUnits n v.1)), χ₀ x ≠ 0 ∧ hk σ (UnitaryLevelPullback (PrincipalLevelSubgroup n v.1 j)) (nG x) y = χ₀ x • y) →
  N ⊓ gen M L.U (ΛT Z T) nF (χT Z T z) ≠ ⊥ →
  ∃ (Λ : Set (FiniteAdelicUnits₃ E 𝔅)) (χ : FiniteAdelicUnits₃ E 𝔅 → ℂ), Sg L Λ ∧
    (∀ x ∈ Λ, χ x ≠ 0 ∧ χ (star x)⁻¹ = χ x ∧ ∀ y ∈ Λ, χ (x * y) = χ x * χ y) ∧ N ⊓ gen M L.U Λ nF χ ≠ ⊥ ∧
    ∀ (M' : Rp (FiniteAdelicUnits₃ E 𝔅)) N', IsSmoothAdmissibleUnitarisable M' → IsIrreducibleSubrepresentation M' N' → N' ⊓ gen M' L.J Λ id χ ≠ ⊥ →
      N' ⊓ gen M' L.J (ΛT Z T) id (χT Z T z) ≠ ⊥ ∧
      ∀ π : Rp (GLv (Fin (2 * n + 1)) (chosenPlaceAbove₂ v.1).1), IsUnitsLocalComponent M' N' (chosenPlaceAbove₂ v.1).1 (Z.pull (Z.nS v.2 _ (chosenPlaceAbove₂ v.1).2) π) →
        ∃ y' : π.Y, y' ≠ 0 ∧ y' ∈ fx π ((PrincipalLevelSubgroup n v.1 j).map (toH (chosenPlaceAbove₂ v.1))) ∧
          hk π ((PrincipalLevelSubgroup n v.1 j).map (toH (chosenPlaceAbove₂ v.1))) (toH (chosenPlaceAbove₂ v.1) t) y' = χ₀ t • y'
end UnitaryBaseChange.Up
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex ixE cP Split LocalOddUnitary chosenPlaceAbove₂ uEig orb)
open AutomorphicComparison (Rp GLv)
open UnitaryTraceComparison (dc)
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.UnitaryDescentAscent
open AdelicMatching InertHeckeOperators
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] {Z : Fr E n 𝔅}
structure StableSemigroupData {v : V E} (D : Subgroup (LocalInvolutionMatrixUnits n v)) (Λ : Set (LocalInvolutionMatrixUnits n v)) (χ : LocalInvolutionMatrixUnits n v → ℂ) : Prop where
  ne : Λ.Nonempty
  kind : ∀ t ∈ Λ, Kind D t
  mul : ∀ t ∈ Λ, ∀ t' ∈ Λ, t * t' ∈ Λ ∧ χ (t * t') = χ t * χ t'
  st : ∀ t ∈ Λ, (star t)⁻¹ ∈ Λ ∧ χ (star t)⁻¹ = χ t ∧ χ t ≠ 0
variable (Z) in
def ΛG (T : Finset (NonsplitPlace E)) (Λ : ∀ v : NonsplitPlace E, Set (LocalInvolutionMatrixUnits n v.1)) : Set (FiniteAdelicUnits₃ E 𝔅) :=
  {x | x ∈ TrivialAtSplitPlaces E 𝔅 ∧ ∀ v : NonsplitPlace E, if v ∈ T then Z.prI v.2 x ∈ Λ v else Z.prI v.2 x = 1}
variable (Z) in
def χG (T : Finset (NonsplitPlace E)) (χ : ∀ v : NonsplitPlace E, LocalInvolutionMatrixUnits n v.1 → ℂ) (x : FiniteAdelicUnits₃ E 𝔅) : ℂ := ∏ v ∈ T, χ v (Z.prI v.2 x)
variable {L : FrameLevel₂ Z} {T : Finset (NonsplitPlace E)} {Λ : ∀ v : NonsplitPlace E, Set (LocalInvolutionMatrixUnits n v.1)} {χ : ∀ v : NonsplitPlace E, LocalInvolutionMatrixUnits n v.1 → ℂ}
  (h1 : ∀ v ∈ T, StableSemigroupData (L.Jv v.1) (Λ v) (χ v)) (h2 : ∀ v ∉ T, Kind (L.Jv v.1) 1)
theorem ΛG_in {x} (hx : x ∈ ΛG Z T Λ) {v} (hv : v ∈ T) : Z.prI v.2 x ∈ Λ v := by simpa [hv] using hx.2 v
theorem ΛG_out {x} (hx : x ∈ ΛG Z T Λ) {v} (hv : v ∉ T) : Z.prI v.2 x = 1 := by simpa [hv] using hx.2 v
theorem ΛG_mk {x} (hx : x ∈ TrivialAtSplitPlaces E 𝔅) (a : ∀ v ∈ T, Z.prI v.2 x ∈ Λ v) (b : ∀ v ∉ T, Z.prI v.2 x = 1) : x ∈ ΛG Z T Λ :=
  ⟨hx, fun v => by split_ifs with h; exacts [a v h, b v h]⟩
theorem isClosed_finAdelicUnitary [IsTopologicalGroup (FiniteAdelicUnits₃ E 𝔅)] : IsClosed (UnitarySubgroupOfUnits (FiniteAdelicAlgebra E 𝔅) : Set (FiniteAdelicUnits₃ E 𝔅)) :=
  Sf.isClosed_unitarySubgroupOfUnits
include h1 h2
theorem ok_of_mem_levelSemigroup {x} (hx : x ∈ ΛG Z T Λ) : Ok L x := ⟨hx.1, fun v hv =>
  if h : ⟨v, hv⟩ ∈ T then (h1 _ h).kind _ (ΛG_in hx h) else (ΛG_out hx h).symm ▸ h2 _ h⟩
theorem sgG : Sg L (ΛG Z T Λ) ∧ ∀ x ∈ ΛG Z T Λ, χG Z T χ x ≠ 0 ∧ χG Z T χ (star x)⁻¹ = χG Z T χ x ∧
    ∀ y ∈ ΛG Z T Λ, χG Z T χ (x * y) = χG Z T χ x * χG Z T χ y := by
  refine ⟨⟨?_, fun x hx y hy => ΛG_mk (mul_mem hx.1 hy.1) (fun v hv => ?_) fun v hv => ?_, fun x hx =>
    ΛG_mk (inv_mem (star_mem_trivialAtSplitPlaces Z hx.1)) (fun v hv => ?_) fun v hv => ?_, fun x hx => mem_trivialAtSplitPlaces_iff.1 hx.1, fun x hx => (ok_of_mem_levelSemigroup h1 h2 hx).2⟩,
    fun x hx => ⟨Finset.prod_ne_zero_iff.2 fun v hv => ((h1 v hv).st _ (ΛG_in hx hv)).2.2,
    Finset.prod_congr rfl fun v hv => by rw [map_inv, prI_map_star, ((h1 v hv).st _ (ΛG_in hx hv)).2.1], fun y hy => ?_⟩⟩
  · obtain ⟨x, hx, e⟩ := ex_T (Z := Z) T fun v => if h : v ∈ T then (h1 v h).ne.some else 1
    exact ⟨x, ΛG_mk hx (fun v h => by rw [e, if_pos h, dif_pos h]; exact (h1 v h).ne.some_mem) fun v h => by rw [e, if_neg h]⟩
  · rw [map_mul]; exact ((h1 v hv).mul _ (ΛG_in hx hv) _ (ΛG_in hy hv)).1
  · rw [map_mul, ΛG_out hx hv, ΛG_out hy hv, one_mul]
  · rw [map_inv, prI_map_star]; exact ((h1 v hv).st _ (ΛG_in hx hv)).1
  · rw [map_inv, prI_map_star, ΛG_out hx hv, star_one, inv_one]
  · rw [χG, χG, χG, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v hv => by rw [map_mul, ((h1 v hv).mul _ (ΛG_in hx hv) _ (ΛG_in hy hv)).2]
theorem giG (hL : InertPointwiseMatching) (hM : InertHeckeMultiplicativity) (hE : UnitaryLift.Unr E) (hn : 1 ≤ n) [IsTopologicalGroup (FiniteAdelicUnits₃ E 𝔅)] [IsTopologicalGroup (FiniteAdelicUnitaryGroup₃ E 𝔅)] :
    (∀ (M : Rp (FiniteAdelicUnits₃ E 𝔅)) y, y ∈ gen M L.J (ΛG Z T Λ) id (χG Z T χ) ↔ y ∈ fx M L.J ∧
      ∀ v ∈ T, y ∈ restrictedGenHeckeEigenspace M (iH Z v.2) (L.Jv v.1) (Λ v) id (χ v)) ∧
    ∀ (M : Rp (FiniteAdelicUnitaryGroup₃ E 𝔅)) y, y ∈ gen M L.U (ΛG Z T Λ) nF (χG Z T χ) ↔ y ∈ fx M L.U ∧
      ∀ v ∈ T, y ∈ restrictedGenHeckeEigenspace M (iG Z v.2) (UnitaryLevelPullback (L.Jv v.1)) (Λ v) nG (χ v) := by
  have hcl : IsClosed (UnitarySubgroupOfUnits (FiniteAdelicAlgebra E 𝔅) : Set (FiniteAdelicUnits₃ E 𝔅)) := isClosed_finAdelicUnitary
  have sg := sgG h1 h2
  have fv := fun (v : NonsplitPlace E) (hv : v ∈ T) => finv hL hE hn v.2 ((h1 v hv).kind _ (h1 v hv).ne.some_mem)
  have cr : ∀ (u v : NonsplitPlace E) s, u ≠ v → Z.prI u.2 (iH Z v.2 s) = 1 := fun u v s e => cross Z v.2 u.2 (fun c => e (Subtype.ext c)) s
  have two : ∀ v ∈ T, ∀ s ∈ Λ v, ∃ x ∈ ΛG Z T Λ, Z.prI v.2 x = s ∧ iH Z v.2 s * x ∈ ΛG Z T Λ ∧
      χG Z T χ (iH Z v.2 s * x) = χ v s * χG Z T χ x := fun v hv s hs => by
    obtain ⟨x₀, h₀⟩ := sg.1.ne
    obtain ⟨x, hx, e⟩ := ex_T (Z := Z) T (Function.update (fun u => Z.prI u.2 x₀) v s)
    have ev : Z.prI v.2 x = s := by simp [e, hv]
    have hx' : x ∈ ΛG Z T Λ := ΛG_mk hx (fun u h => by
      by_cases q : u = v
      · subst q; rwa [ev]
      · rw [e, if_pos h, Function.update_of_ne q]; exact ΛG_in h₀ h) fun u h => by rw [e, if_neg h]
    refine ⟨x, hx', ev, ⟨mul_mem (iH_mem_trivialAtSplitPlaces v.2 _) hx, fun u => ?_⟩, ?_⟩
    · by_cases q : u = v
      · subst q; rw [if_pos hv, map_mul, prI_iH_eq_self, ev]; exact ((h1 u hv).mul _ hs _ hs).1
      · rw [map_mul, cr u v s q, one_mul]; exact hx'.2 u
    · rw [χG, χG, ← Finset.mul_prod_erase T _ hv, ← Finset.mul_prod_erase T _ hv, map_mul, prI_iH_eq_self, ev,
        ((h1 v hv).mul _ hs _ hs).2, mul_assoc]
      congr 2
      exact Finset.prod_congr rfl fun u hu => by rw [map_mul, cr u v s (Finset.ne_of_mem_erase hu), one_mul]
  have mu := fun (v : NonsplitPlace E) hv s (hs : s ∈ Λ v) =>
    (hM E n v.1 hE v.2 hn).2.2.2.2.2 _ _ _ ((h1 v hv).kind s hs) ((h1 v hv).kind s hs)
  refine ⟨fun M y => gen_iff M (finite_dc_level (L := L)) (fun v : NonsplitPlace E => placeFactor_units v.2 L) cr (TrivialAtSplitPlaces E 𝔅) (fun v s => iH_mem_trivialAtSplitPlaces v.2 s)
    (fun x hx h => BH_ext_prI Z hx (one_mem _) fun v hv => by rw [h ⟨v, hv⟩, map_one]) T (fun v h => (fv v h).1)
    (fun v x => Z.prI v.2 x) (fun x hx => ⟨hx.1, fun _ => ΛG_out hx, fun v hv => ⟨ΛG_in hx hv, rfl⟩, rfl, (sg.2 x hx).1⟩)
    fun v hv s hs => ?_, fun M y => gen_iff M (finG (L := L) hcl) (fun v : NonsplitPlace E => placeFactor_unitary v.2 L)
    (fun u v s e => inG_injective (cr u v _ e)) ((TrivialAtSplitPlaces E 𝔅).comap (UnitarySubgroupOfUnits _).subtype) (fun v s => iH_mem_trivialAtSplitPlaces v.2 _)
    (fun x hx h => Subtype.ext (BH_ext_prI Z hx (one_mem _) fun v hv => by
      exact (congrArg inG (h ⟨v, hv⟩)).trans (map_one (Z.prI hv)).symm)) T (fun v h => (fv v h).2) (fun v x => Z.prI v.2 x)
    (fun x hx => ⟨nF_mem_trivialAtSplitPlaces hM hE hn (ok_of_mem_levelSemigroup h1 h2 hx), fun v hv => ?_, fun v hv => ⟨ΛG_in hx hv,
      pG_nF_eq_nG_prI hM hE hn (ok_of_mem_levelSemigroup h1 h2 hx) v.2⟩, rfl, (sg.2 x hx).1⟩) fun v hv s hs => ?_⟩
  · obtain ⟨x, hx, ev, hx', e⟩ := two v hv s hs
    exact ⟨x, hx, _, hx', (iH Z v.2 s)⁻¹ * x, s * s, by simp [prI_iH_eq_self, ev], by simp, by simp [mul_assoc], e,
      (mu v hv s hs).2.2.2.2.1⟩
  · refine inG_injective ?_
    rw [pG_nF_eq_nG_prI hM hE hn (ok_of_mem_levelSemigroup h1 h2 hx), inG_nG hM hE hn v.2 ((ok_of_mem_levelSemigroup h1 h2 hx).2 _ v.2), ΛG_out hx hv, map_one]
    simp [twistedNorm₂]
  · obtain ⟨x, hx, ev, hx', e⟩ := two v hv s hs
    have o := ok_of_mem_levelSemigroup h1 h2 hx; have o' := ok_of_mem_levelSemigroup h1 h2 hx'
    refine ⟨x, hx, _, hx', (iG Z v.2 (nG s))⁻¹ * nF x, nG (s * s), by
      rw [map_mul, map_inv, (placeFactor_unitary v.2 L).pi, pG_nF_eq_nG_prI hM hE hn o, ev, inv_mul_cancel], by simp, ?_, e,
      (mu v hv s hs).2.2.2.2.2⟩
    rw [(mu v hv s hs).2.2.1, map_mul, mul_assoc, mul_inv_cancel_left]
    refine Subtype.ext (BH_ext_prI Z (nF_mem_trivialAtSplitPlaces hM hE hn o') (mul_mem (iH_mem_trivialAtSplitPlaces v.2 _) (nF_mem_trivialAtSplitPlaces hM hE hn o)) fun u hu => ?_)
    show inG (pG Z hu _) = inG (pG Z hu (iG Z v.2 (nG s) * nF x))
    rw [pG_nF_eq_nG_prI hM hE hn o', map_mul (pG Z hu), pG_nF_eq_nG_prI hM hE hn o, map_mul (Z.prI hu)]
    by_cases q : (⟨u, hu⟩ : NonsplitPlace E) = v
    · subst q; rw [prI_iH_eq_self, ev, (placeFactor_unitary hu L).pi, (mu _ hv s hs).2.2.1]
    · rw [cr ⟨u, hu⟩ v s q, one_mul, show pG Z hu (iG Z v.2 (nG s)) = 1 from inG_injective (cr ⟨u, hu⟩ v _ q), one_mul]
omit h1 h2 in
theorem ldI (hM : InertHeckeMultiplicativity) (hE : UnitaryLift.Unr E) (hn : 1 ≤ n) {v : V E} (hv : ¬ Split v) (z : Fin n → ℂˣ) :
    StableSemigroupData (IwH n v) (ΛI n v) (chT (uEig z)) where
  ne := ⟨_, UnitaryIwahoriSubgroup.diagonalTorus_mem_of_strictAnti hv (f := fun i => -(i : ℕ)) fun a b l => by have := Fin.lt_def.1 l; simp only; omega⟩
  kind _ h := h
  mul t h t' h' := ⟨UnitaryIwahoriSubgroup.mul_mem_Λ hv hn h h', ((UnitaryIwahoriSubgroup.torusCharacter_mul_and_exists_coordinate hv hn).1 _ h _ h').2.2 _ (uEig_ne _)⟩
  st t h := ⟨((hM E n v hE hv hn).2.2.2.2.2 _ _ _ h h).2.1, torusCharacter_star_inv hv hn z h, torusCharacter_ne_zero _ _⟩
omit h1 h2 in
theorem gi : GlobalEigenspaceIntersection := fun hS hL hM E _ _ n 𝔅 _ _ _ _ _ A Z W L T z hE hn hT => by
  obtain ⟨-, -, lH, lG, -⟩ := hS E 𝔅 _ A (by omega)
  exact giG (Λ := fun v => ΛI n v.1) (χ := fun v => chT (uEig (z v))) (fun v hv => by
    rw [show L.Jv v.1 = IwH n v.1 by simpa [hv] using hT v]; exact ldI hM hE hn v.2 _)
    (fun v hv => by simpa [hv] using hT v) hL hM hE hn
end UnitaryBaseChange.UnitaryDescentAscent
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex ixE cP Split LocalOddUnitary chosenPlaceAbove₂ uEig orb)
open AutomorphicComparison (Rp GLv)
open UnitaryTraceComparison (dc)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.UQ
open UnitaryDescentAscent
section abs
variable {Γ G : Type} [Group Γ] [Group G]
theorem schur_comp_of_surjective {ρ : Rp G} (f : Γ →* G) (hf : Function.Surjective f) (h : IsSchurIrreducible ρ) : IsSchurIrreducible (⟨ρ.Y, ρ.π.comp f⟩ : Rp Γ) :=
  ⟨⟨h.1.1, fun W hW => h.1.2 W fun g y hy => by obtain ⟨a, rfl⟩ := hf g; exact hW a y hy⟩,
    fun T hT => h.2 T fun g x => by obtain ⟨a, rfl⟩ := hf g; exact hT a x⟩
theorem eig_of_nil {Y : Type} [AddCommGroup Y] [Module ℂ Y] {V : Submodule ℂ Y} {A : Module.End ℂ Y} (s : PreservesSubmodule V A) {c : ℂ}
    (m : ℕ) : ∀ {u}, u ∈ V → u ≠ 0 → ((A - c • 1) ^ m) u = 0 → ∃ u' ∈ V, u' ≠ 0 ∧ A u' = c • u' := by
  induction m with
  | zero => intro u _ u0 h; exact (u0 (by simpa using h)).elim
  | succ m ih =>
    intro u hu u0 h
    rw [pow_succ, Module.End.mul_apply] at h
    by_cases e : (A - c • 1) u = 0
    · exact ⟨u, hu, u0, by simpa [sub_eq_zero] using e⟩
    · exact ih (by simpa using V.sub_mem (s u hu) (V.smul_mem c hu)) e h
theorem hecke_comp_of_bijective (ρ : Rp G) (f : Γ →* G) (hf : Function.Bijective f) {J : Subgroup Γ} (t : Γ) (hJ : Fin' J) {y : ρ.Y}
    (hy : y ∈ fx ρ (J.map f)) : hk (⟨ρ.Y, ρ.π.comp f⟩ : Rp Γ) J t y = hk ρ (J.map f) (f t) y := by
  have iff : ∀ a, f a ∈ J.map f ↔ a ∈ J := fun a => Subgroup.mem_map_iff_mem hf.1
  have := (hJ t).to_subtype
  have := Fintype.ofFinite (dc J t)
  rw [InertHeckeOperators.hk_eq ρ (f t) (fun c : dc J t => f c.1.out) _ _ hy, UnitaryBaseChange.hk, ← finsum_set_coe_eq_finsum_mem]
  · rfl
  · intro a b h
    simp only [QuotientGroup.eq, ← map_inv, ← map_mul, iff] at h
    exact Subtype.ext (by simpa using QuotientGroup.eq.2 h)
  · ext c; constructor
    · rintro ⟨⟨_, u, hu, rfl⟩, rfl⟩
      obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul J (u * t)
      exact ⟨f u, ⟨u, hu, rfl⟩, by simp only [hk, QuotientGroup.eq, ← map_inv, ← map_mul, iff]; simp [mul_assoc]⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul J (u * t)
      refine ⟨⟨_, u, hu, rfl⟩, ?_⟩
      simp only [hk, QuotientGroup.eq, ← map_inv, ← map_mul, iff]; simp [mul_assoc]
end abs
section ld
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
def TwistedSemigroupClosure {v : V E} (t : LocalInvolutionMatrixUnits n v) : Set (LocalInvolutionMatrixUnits n v) := (Subsemigroup.closure ({t, (star t)⁻¹} : Set (LocalInvolutionMatrixUnits n v)) : Set (LocalInvolutionMatrixUnits n v)) ∪ {1}
def χ1 {v : V E} (t : LocalInvolutionMatrixUnits n v) (χ₀ : LocalInvolutionMatrixUnits n v → ℂ) (x : LocalInvolutionMatrixUnits n v) : ℂ :=
  if x ∈ Subsemigroup.closure ({t, (star t)⁻¹} : Set (LocalInvolutionMatrixUnits n v)) then χ₀ x else 1
variable {v : V E} {D : Subgroup (LocalInvolutionMatrixUnits n v)} {t : LocalInvolutionMatrixUnits n v} {χ₀ : LocalInvolutionMatrixUnits n v → ℂ} {σ : Rp (LocalOddUnitary n v)} {y : σ.Y}
theorem ldC (hM : InertHeckeMultiplicativity) (hE : UnitaryLift.Unr E) (hv : ¬ Split v) (hn : 1 ≤ n) (ht : Kind D t) (h1 : Kind D 1) (hf : Fin' (UnitaryLevelPullback D))
    (y0 : y ≠ 0) (hy : y ∈ fx σ (UnitaryLevelPullback D)) (he : ∀ x ∈ Subsemigroup.closure ({t, (star t)⁻¹} : Set (LocalInvolutionMatrixUnits n v)),
      χ₀ x ≠ 0 ∧ hk σ (UnitaryLevelPullback D) (nG x) y = χ₀ x • y) : StableSemigroupData D (TwistedSemigroupClosure t) (χ1 t χ₀) := by
  have mu := (hM E n v hE hv hn).2.2.2.2.2
  set C := Subsemigroup.closure ({t, (star t)⁻¹} : Set (LocalInvolutionMatrixUnits n v)) with hC
  have kC : ∀ x ∈ C, Kind D x := fun x hx => by
    induction hx using Subsemigroup.closure_induction with
    | mem x h =>
      rcases h with rfl | h
      · exact ht
      · rw [Set.mem_singleton_iff.1 h]; exact (mu _ _ _ ht ht).2.1
    | mul a b _ _ ha hb => exact (mu _ _ _ ha hb).1
  have θC : ∀ x ∈ C, (star x)⁻¹ ∈ C := fun x hx => by
    induction hx using Subsemigroup.closure_induction with
    | mem x h =>
      refine Subsemigroup.subset_closure ?_
      rcases h with rfl | h
      · exact .inr rfl
      · rw [Set.mem_singleton_iff.1 h]; left; simp
    | mul a b _ _ ha hb =>
      rw [star_mul, mul_inv_rev]
      exact mul_mem ha hb
  have lin : ∀ g (c : ℂ), hk σ (UnitaryLevelPullback D) g (c • y) = c • hk σ (UnitaryLevelPullback D) g y := fun g c => by
    rw [hk_eq hf, hk_eq hf, map_smul]
  have inj : ∀ a b : ℂ, a • y = b • y → a = b := fun a b e => smul_left_injective ℂ y0 e
  have mC : ∀ x ∈ C, ∀ x' ∈ C, χ₀ (x * x') = χ₀ x * χ₀ x' := fun x hx x' hx' => inj _ _ (by
    rw [← (he _ (mul_mem hx hx')).2, ← (mu _ _ _ (kC x hx) (kC x' hx')).2.2.2.2.2 σ y hy, (he _ hx').2, lin, (he _ hx).2,
      smul_smul, mul_comm])
  have c1 : χ1 t χ₀ 1 = 1 := by
    by_cases h : (1 : LocalInvolutionMatrixUnits n v) ∈ C
    · have := mC 1 h 1 h
      rw [mul_one] at this
      rw [χ1, if_pos h]
      exact mul_left_cancel₀ (he 1 h).1 (by rw [mul_one]; exact this.symm)
    · rw [χ1, if_neg h]
  have χC : ∀ x ∈ C, χ1 t χ₀ x = χ₀ x := fun x hx => if_pos hx
  refine ⟨⟨1, .inr rfl⟩, ?_, ?_, ?_⟩
  · rintro x (h | h)
    · exact kC x h
    · rw [Set.mem_singleton_iff.1 h]; exact h1
  · rintro x (h | h) x' (h' | h')
    · exact ⟨.inl (mul_mem h h'), by rw [χC _ (mul_mem h h'), χC _ h, χC _ h', mC _ h _ h']⟩
    · obtain rfl := Set.mem_singleton_iff.1 h'
      exact ⟨by rw [mul_one]; exact .inl h, by simp [c1]⟩
    · obtain rfl := Set.mem_singleton_iff.1 h
      exact ⟨by rw [one_mul]; exact .inl h', by simp [c1]⟩
    · obtain rfl := Set.mem_singleton_iff.1 h
      obtain rfl := Set.mem_singleton_iff.1 h'
      exact ⟨.inr (by simp), by simp [c1]⟩
  · rintro x (h | h)
    · refine ⟨.inl (θC x h), ?_, ?_⟩
      · rw [χC _ (θC x h), χC _ h]
        refine inj _ _ ?_
        rw [← (he _ (θC x h)).2, ← (he _ h).2, (mu _ _ _ (kC x h) (kC x h)).2.2.2.1]
      · rw [χC _ h]; exact (he x h).1
    · obtain rfl := Set.mem_singleton_iff.1 h
      simp [c1, TwistedSemigroupClosure]
theorem ev1 (hM : InertHeckeMultiplicativity) (hE : UnitaryLift.Unr E) (hv : ¬ Split v) (hn : 1 ≤ n) (h1 : Kind D 1)
    (hy : y ∈ fx σ (UnitaryLevelPullback D)) (he : ∀ x ∈ Subsemigroup.closure ({t, (star t)⁻¹} : Set (LocalInvolutionMatrixUnits n v)),
      χ₀ x ≠ 0 ∧ hk σ (UnitaryLevelPullback D) (nG x) y = χ₀ x • y) {x} (hx : x ∈ TwistedSemigroupClosure t) : hk σ (UnitaryLevelPullback D) (nG x) y = χ1 t χ₀ x • y := by
  by_cases h : x ∈ Subsemigroup.closure ({t, (star t)⁻¹} : Set (LocalInvolutionMatrixUnits n v))
  · rw [χ1, if_pos h]; exact (he x h).2
  · obtain rfl : x = 1 := hx.resolve_left h
    have e : nG (1 : LocalInvolutionMatrixUnits n v) = 1 := InertHeckeOperators.inG_injective (by
      rw [InertHeckeOperators.inG_nG hM hE hn hv h1, map_one]; simp [twistedNorm₂])
    rw [χ1, if_neg h, e, InertHeckeOperators.heckeOperator_one₂ σ hy, one_smul]
end ld
end UnitaryBaseChange.UQ
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex ixE cP Split LocalOddUnitary chosenPlaceAbove₂ uEig orb)
open AutomorphicComparison (Rp GLv)
open UnitaryTraceComparison (dc)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.Up
open UnitaryDescentAscent InertHeckeOperators UQ AdelicMatching
theorem schur_of_admissible_irred {G : Type} [Group G] [TopologicalSpace G] {ρ : Rp G} (a : SymplecticTransfer.Admis ρ.π) (i : SymplecticTransfer.Irred ρ.π) : IsSchurIrreducible ρ :=
  ⟨i, fun T h => LocalHarmonicAnalysis.schur_adm a i T h⟩
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] {Z : Fr E n 𝔅}
def fV (Z : Fr E n 𝔅) {v : V E} (hv : ¬ Split v) : LocalInvolutionMatrixUnits n v →* (LocalisedAlgebra 𝔅 (chosenPlaceAbove₂ v).1)ˣ :=
  (Units.map (Z.ψ _ (Z.nS hv _ (chosenPlaceAbove₂ v).2)).symm.toRingEquiv.toRingHom.toMonoidHom).comp (ev' (chosenPlaceAbove₂ v))
theorem frame_inertLift_eq_toLocalGL {v : V E} (hv : ¬ Split v) (s) : Z.gl (Z.nS hv _ (chosenPlaceAbove₂ v).2) (fV Z hv s) = toH (chosenPlaceAbove₂ v) s := Units.ext (by
  show Z.ψ _ _ ((Z.ψ _ _).symm _) = _
  rw [AlgEquiv.apply_symm_apply]; rfl)
theorem gl_inj {w : Pl E} (hw : w ∉ Z.SB) : Function.Injective (Z.gl hw) := fun a b e => Units.ext
  ((Z.ψ w hw).injective (congrArg Units.val e))
theorem fV_surjective_of_bijective_toH {v : V E} (hv : ¬ Split v) (hb : Function.Bijective (toH (n := n) (chosenPlaceAbove₂ v))) :
    Function.Surjective (fV Z hv) := fun a => by
  obtain ⟨s, e⟩ := hb.2 (Z.gl (Z.nS hv _ (chosenPlaceAbove₂ v).2) a)
  exact ⟨s, gl_inj _ (by rw [frame_inertLift_eq_toLocalGL, e])⟩
abbrev sV {v : V E} (π : Rp (GLv (Fin (2 * n + 1)) (chosenPlaceAbove₂ v).1)) : Rp (LocalInvolutionMatrixUnits n v) := ⟨π.Y, π.π.comp (toH (chosenPlaceAbove₂ v))⟩
section step
variable {Γ G : Type} [Group Γ] [Group G] {M : Rp G} {J : Subgroup G} {σ : Rp Γ} {i : Γ →* G} {p : G →* Γ} {Jv : Subgroup Γ}
  {Λ₀ : Module.End ℂ σ.Y →ₗ[ℂ] Module.End ℂ M.Y}
theorem g_step (P : IsLocalProductDecomposition J Jv i p) (hJ : Fin' J) (L : Lift σ M i Λ₀) {A} (a : PreservesSubmodule (fx σ Jv) A) {y}
    (hy : y ∈ up M i (⊤ : Submodule ℂ σ.Y)) (hf : y ∈ fx M J) {c : G} (hc : p c = 1) {χ : ℂ} {m : ℕ}
    (e : ((hkL M J c - χ • 1) ^ m) y = 0) : ((hkL M J c - χ • 1) ^ m) (Λ₀ A y) = 0 := by
  have sV : PreservesSubmodule (fx M J ⊓ up M i (⊤ : Submodule ℂ σ.Y)) (hkL M J c) := fun y h =>
    ⟨hkL_stable_fx hJ c y h.1, hkL_stable_of_isInvariantSubmodule hJ (up_inv P) c y h.2⟩
  have := pow_map (Λ₀ A) sV (fun y h => L.extension_hecke_comm P hJ a hc h.2 h.1) χ m y ⟨hf, hy⟩
  rw [← this, e, map_zero]
theorem h_step {X : Type} {Λ : Set X} {s : X → Γ} {χ : X → ℂ} (L : Lift σ M i Λ₀) (hv : Fin' Jv) {y}
    (hy : y ∈ up M i (⊤ : Submodule ℂ σ.Y)) (h : y ∈ restrictedGenHeckeEigenspace M i Jv Λ s χ) (y0 : y ≠ 0) : gen σ Jv Λ s χ ≠ ⊥ := fun e => y0 (by
  have := (L.gen hv hy).2 h
  rw [e] at this
  exact (Submodule.mem_bot ℂ).1 (up_le (X := ⊥) (fun j _ u hu => by simp [(Submodule.mem_bot ℂ).1 hu]) this))
end step
theorem exists_common_genEigenvector_G {L : FrameLevel₂ Z} {T : Finset (NonsplitPlace E)} {z : NonsplitPlace E → Fin n → ℂˣ} [IsTopologicalGroup (FiniteAdelicUnits₃ E 𝔅)] [IsTopologicalGroup (FiniteAdelicUnitaryGroup₃ E 𝔅)]
    (hL : InertPointwiseMatching) (hM : InertHeckeMultiplicativity) (hE : UnitaryLift.Unr E) (hn : 1 ≤ n) (hT : LvT L T) (lg : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis (FiniteAdelicUnitaryGroup₃ E 𝔅))
    (v : NonsplitPlace E) (hvT : v ∉ T) {t : LocalInvolutionMatrixUnits n v.1} (ht : Kind (L.Jv v.1) t)
    (M : Rp (FiniteAdelicUnitaryGroup₃ E 𝔅)) N (hH : IsSmoothAdmissibleUnitarisable M) (hN : IsIrreducibleSubrepresentation M N) σ (hσ : IsInertLocalComponent Z M N v.2 σ) (hS : IsSchurIrreducible σ) (y : σ.Y) (χ₀ : LocalInvolutionMatrixUnits n v.1 → ℂ)
    (y0 : y ≠ 0) (hy : y ∈ fx σ (UnitaryLevelPullback (L.Jv v.1))) (he : ∀ x ∈ Subsemigroup.closure ({t, (star t)⁻¹} : Set (LocalInvolutionMatrixUnits n v.1)),
      χ₀ x ≠ 0 ∧ hk σ (UnitaryLevelPullback (L.Jv v.1)) (nG x) y = χ₀ x • y) {y₁} (y₁0 : y₁ ≠ 0) (y₁N : y₁ ∈ N) (y₁f : y₁ ∈ fx M L.U)
    (y₁l : ∀ u ∈ T, y₁ ∈ restrictedGenHeckeEigenspace M (iG Z u.2) (UnitaryLevelPullback (L.Jv u.1)) (ΛI n u.1) nG (chT (uEig (z u)))) :
    ∃ y₂ ∈ N, y₂ ≠ 0 ∧ y₂ ∈ fx M L.U ∧ (∀ u ∈ T, y₂ ∈ restrictedGenHeckeEigenspace M (iG Z u.2) (UnitaryLevelPullback (L.Jv u.1)) (ΛI n u.1) nG (chT (uEig (z u)))) ∧
      y₂ ∈ restrictedGenHeckeEigenspace M (iG Z v.2) (UnitaryLevelPullback (L.Jv v.1)) (TwistedSemigroupClosure t) nG (χ1 t χ₀) := by
  have hcl : IsClosed (UnitarySubgroupOfUnits (FiniteAdelicAlgebra E 𝔅) : Set (FiniteAdelicUnits₃ E 𝔅)) := isClosed_finAdelicUnitary
  have hJ : Fin' L.U := finG hcl
  have fv := (finv hL hE hn v.2 ht).2
  have P := placeFactor_unitary v.2 L
  obtain ⟨-, -, j, j0, jN, jh⟩ := (LocC.localComponent_inert_iff_occurs Z v.2 M N σ).1 hσ
  obtain ⟨Λ₀, Lf⟩ := lift (M := M) (i := iG Z v.2) hS
  have le := le_up P hN (j := j) jh j0 jN
  obtain ⟨φ, hφ⟩ := Lf.ne (le y₁N) y₁0 y0
  have stA : PreservesSubmodule (fx σ (UnitaryLevelPullback (L.Jv v.1))) (φ.smulRight y) := fun _ _ => Submodule.smul_mem _ _ hy
  have y₂f := Lf.extension_mem_fixed_of_stable P stA (le y₁N) y₁f
  refine ⟨_, Lf.st_inv (prj lg hH) hN.2.1 _ (le y₁N) y₁N, hφ, y₂f, fun u hu => ?_, ?_⟩
  · have e : u ≠ v := fun e => hvT (e ▸ hu)
    have kU : Kind (L.Jv u.1) (Classical.choose (kind_ex hT u.1 u.2)) := Classical.choose_spec (kind_ex hT u.1 u.2)
    have fu := (finv hL hE hn u.2 kU).2
    have Pu := placeFactor_unitary u.2 L
    obtain ⟨h1, h2⟩ := (mem_restrictedGenHeckeEigenspace fu).1 (y₁l u hu)
    refine (mem_restrictedGenHeckeEigenspace fu).2 ⟨fun k hk => mem_fx_iff₂.1 y₂f _ (Pu.iJ k hk), fun x hx => ?_⟩
    obtain ⟨m, em⟩ := (nil_loc M hJ Pu fu y₁f).2 (h2 x hx)
    exact (nil_loc M hJ Pu fu y₂f).1 ⟨m, g_step P hJ Lf stA (le y₁N) y₁f
      (inG_injective (cross Z u.2 v.2 (fun c => e (Subtype.ext c.symm)) _)) em⟩
  · refine (mem_restrictedGenHeckeEigenspace fv).2 ⟨fun k hk => mem_fx_iff₂.1 y₂f _ (P.iJ k hk), fun x hx => ⟨1, ?_⟩⟩
    have k1 : Kind (L.Jv v.1) 1 := by simpa [hvT] using hT v
    have ev := ev1 hM hE v.2 hn k1 hy he hx
    rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, sub_eq_zero]
    show hkL (rs M (iG Z v.2)) _ _ _ = _
    rw [← Lf.hk fv _ _ (Lf.maps (D' := ⊤) (fun _ _ => trivial) _ (le y₁N)), ← Module.End.mul_apply, ← Lf.mul,
      show hkL σ (UnitaryLevelPullback (L.Jv v.1)) (nG x) * φ.smulRight y = χ1 t χ₀ x • φ.smulRight y by
        refine LinearMap.ext fun u => ?_
        rw [Module.End.mul_apply, LinearMap.smulRight_apply, map_smul, ← hk_eq fv, ev, LinearMap.smul_apply,
          LinearMap.smulRight_apply, smul_comm], map_smul, LinearMap.smul_apply]
end UnitaryBaseChange.Up
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex ixE cP Split LocalOddUnitary chosenPlaceAbove₂ uEig orb)
open AutomorphicComparison (Rp GLv)
open UnitaryTraceComparison (dc)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.Up
open UnitaryDescentAscent InertHeckeOperators UQ AdelicMatching
section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] {Z : Fr E n 𝔅}
theorem exists_hecke_eigenvector_H {L : FrameLevel₂ Z} (hL : InertPointwiseMatching) (hM : InertHeckeMultiplicativity) (hE : UnitaryLift.Unr E) (hn : 1 ≤ n) (v : NonsplitPlace E) {t : LocalInvolutionMatrixUnits n v.1} (ht : Kind (L.Jv v.1) t)
    {χ₀ : LocalInvolutionMatrixUnits n v.1 → ℂ} (M' : Rp (FiniteAdelicUnits₃ E 𝔅)) N' (hN' : IsIrreducibleSubrepresentation M' N') (π : Rp (GLv (Fin (2 * n + 1)) (chosenPlaceAbove₂ v.1).1))
    (hπ : IsUnitsLocalComponent M' N' (chosenPlaceAbove₂ v.1).1 (Z.pull (Z.nS v.2 _ (chosenPlaceAbove₂ v.1).2) π)) (hS : IsSchurIrreducible (Z.pull (Z.nS v.2 _ (chosenPlaceAbove₂ v.1).2) π)) {y'}
    (y'N : y' ∈ N') (y'0 : y' ≠ 0) (y'g : y' ∈ restrictedGenHeckeEigenspace M' (iH Z v.2) (L.Jv v.1) (TwistedSemigroupClosure t) id (χ1 t χ₀))
    (htC : χ1 t χ₀ t = χ₀ t) : ∃ y'' : π.Y, y'' ≠ 0 ∧ y'' ∈ fx π ((L.Jv v.1).map (toH (chosenPlaceAbove₂ v.1))) ∧
      hk π ((L.Jv v.1).map (toH (chosenPlaceAbove₂ v.1))) (toH (chosenPlaceAbove₂ v.1) t) y'' = χ₀ t • y'' := by
  have hb := (hM E n v.1 hE v.2 hn).2.1
  have hfs := fV_surjective_of_bijective_toH (Z := Z) v.2 hb
  have eπ : ((Z.pull (Z.nS v.2 _ (chosenPlaceAbove₂ v.1).2) π).π).comp (fV Z v.2) = π.π.comp (toH (chosenPlaceAbove₂ v.1)) := MonoidHom.ext fun s => by
    show π.π (Z.gl _ (fV Z v.2 s)) = _
    rw [frame_inertLift_eq_toLocalGL]; rfl
  have sch : IsSchurIrreducible (sV π) := by
    have := schur_comp_of_surjective (fV Z v.2) hfs hS
    rwa [eπ] at this
  obtain ⟨-, -, j, j0, jN, jh⟩ := (LocB.localComponent_units_iff_occurs Z M' N' _ _).1 hπ
  have hj : j ∈ IntertwinersAlong (sV π) M' (iH Z v.2) := fun a y => by
    have := jh (fV Z v.2 a) y
    show j (π.π (toH _ a) y) = M'.π (Z.inc _ (fV Z v.2 a)) (j y)
    rw [← frame_inertLift_eq_toLocalGL (Z := Z)]; exact this
  have P := placeFactor_units v.2 L
  have le := le_up P hN' hj j0 jN
  obtain ⟨Λ₀, Lf⟩ := lift (M := M') (i := iH Z v.2) sch
  have fv := (finv hL hE hn v.2 ht).1
  obtain ⟨u, hu, u0⟩ := (Submodule.ne_bot_iff _).1 (h_step Lf fv (le y'N) y'g y'0)
  obtain ⟨a, b⟩ := (mem_gen fv).1 hu
  obtain ⟨m, hm⟩ := b t (.inl (Subsemigroup.subset_closure (.inl rfl)))
  obtain ⟨u', h1, h2, h3⟩ := eig_of_nil (hkL_stable_fx fv t) m a u0 hm
  have hfx : u' ∈ fx π ((L.Jv v.1).map (toH (chosenPlaceAbove₂ v.1))) := mem_fx_iff₂.2 (by
    rintro _ ⟨s, hs, rfl⟩
    exact mem_fx_iff₂.1 h1 s hs)
  refine ⟨u', h2, hfx, ?_⟩
  rw [← hecke_comp_of_bijective π (toH (chosenPlaceAbove₂ v.1)) hb t fv hfx, hk_eq fv, ← htC]
  exact h3
end
theorem inertCongruenceLevelEigenspace_holds : InertCongruenceLevelEigenspace := fun gI hS hL hM E _ _ n 𝔅 _ _ _ _ _ A Z W L T z hE hn hT v hvT j hj hJv t ht M N hH hN σ hσ y χ₀ y0 hy he hgen => by
  obtain ⟨-, -, lH, lG, aH, aG, -⟩ := hS E 𝔅 _ A (by omega)
  rw [← hJv] at ht hy he ⊢
  have k1 : Kind (L.Jv v.1) 1 := by simpa [hvT] using hT v
  have hcl : IsClosed (UnitarySubgroupOfUnits (FiniteAdelicAlgebra E 𝔅) : Set (FiniteAdelicUnits₃ E 𝔅)) := isClosed_finAdelicUnitary
  have fin := finv hL hE hn v.2 ht
  have G0 := gI hS hL hM E n 𝔅 A Z W L T z hE hn hT
  let Λ' : ∀ u : NonsplitPlace E, Set (LocalInvolutionMatrixUnits n u.1) := Function.update (fun u => ΛI n u.1) v (TwistedSemigroupClosure t)
  let χ' : ∀ u : NonsplitPlace E, LocalInvolutionMatrixUnits n u.1 → ℂ := Function.update (fun u => chT (uEig (z u))) v (χ1 t χ₀)
  have Λv : Λ' v = TwistedSemigroupClosure t := Function.update_self _ _ _
  have χv : χ' v = χ1 t χ₀ := Function.update_self _ _ _
  have Λu : ∀ u, u ≠ v → Λ' u = ΛI n u.1 := fun u e => Function.update_of_ne e _ _
  have χu : ∀ u, u ≠ v → χ' u = chT (uEig (z u)) := fun u e => Function.update_of_ne e _ _
  have h1 : ∀ u ∈ insert v T, StableSemigroupData (L.Jv u.1) (Λ' u) (χ' u) := fun u hu => by
    by_cases e : u = v
    · subst e
      rw [Λv, χv]
      exact ldC hM hE u.2 hn ht k1 fin.2 y0 hy he
    · have m : u ∈ T := Finset.mem_of_mem_insert_of_ne hu e
      rw [Λu u e, χu u e, show L.Jv u.1 = IwH n u.1 by simpa [m] using hT u]
      exact ldI hM hE hn u.2 _
  have h2 : ∀ u ∉ insert v T, Kind (L.Jv u.1) 1 := fun u hu => by
    have : u ∉ T := fun c => hu (Finset.mem_insert_of_mem c)
    simpa [this] using hT u
  have sg := sgG h1 h2
  have G := giG h1 h2 hL hM hE hn
  have glue : ∀ {M' : Rp (FiniteAdelicUnits₃ E 𝔅)} {y}, y ∈ gen M' L.J (ΛG Z (insert v T) Λ') id (χG Z (insert v T) χ') →
      y ∈ fx M' L.J ∧ (∀ u ∈ T, y ∈ restrictedGenHeckeEigenspace M' (iH Z u.2) (L.Jv u.1) (ΛI n u.1) id (chT (uEig (z u)))) ∧
      y ∈ restrictedGenHeckeEigenspace M' (iH Z v.2) (L.Jv v.1) (TwistedSemigroupClosure t) id (χ1 t χ₀) := fun {M' y} h => by
    obtain ⟨a, b⟩ := (G.1 M' y).1 h
    refine ⟨a, fun u hu => ?_, ?_⟩
    · have e : u ≠ v := fun e => hvT (e ▸ hu)
      have := b u (Finset.mem_insert_of_mem hu)
      rwa [Λu u e, χu u e] at this
    · have := b v (Finset.mem_insert_self _ _)
      rwa [Λv, χv] at this
  refine ⟨ΛG Z (insert v T) Λ', χG Z (insert v T) χ', sg.1, sg.2, ?_, ?_⟩
  · obtain ⟨y₁, ⟨y₁N, y₁g⟩, y₁0⟩ := (Submodule.ne_bot_iff _).1 hgen
    obtain ⟨f₁, l₁⟩ := (G0.2 M y₁).1 y₁g
    obtain ⟨⟨σ₀, l₀, a₀⟩, un⟩ := ((UnitaryBaseChange.loc hS E n 𝔅 A Z hE hn).1 M N hH hN).2 v.1 v.2
    have sch : IsSchurIrreducible σ := schur_of_admissible_irred (LocalHarmonicAnalysis.RestrictedProductFlath.admissible_of_rIso (un σ σ₀ hσ l₀) a₀) hσ.2.1
    obtain ⟨y₂, a, b, c, d, e⟩ := exists_common_genEigenvector_G hL hM hE hn hT aG v hvT ht M N hH hN σ hσ sch y χ₀ y0 hy he y₁0 y₁N f₁ l₁
    refine fun h => b ((Submodule.eq_bot_iff _).1 h y₂ ⟨a, (G.2 M y₂).2 ⟨c, fun u hu => ?_⟩⟩)
    by_cases q : u = v
    · subst q; rw [Λv, χv]; exact e
    · rw [Λu u q, χu u q]; exact d u (Finset.mem_of_mem_insert_of_ne hu q)
  · intro M' N' hH' hN' hg'
    obtain ⟨y', ⟨y'N, y'g⟩, y'0⟩ := (Submodule.ne_bot_iff _).1 hg'
    obtain ⟨a, b, c⟩ := glue y'g
    refine ⟨fun e => y'0 ((Submodule.eq_bot_iff _).1 e y' ⟨y'N, (G0.1 M' y').2 ⟨a, b⟩⟩), fun π hπ => ?_⟩
    obtain ⟨⟨ρ₀, l₀, a₀⟩, un⟩ := (UnitaryBaseChange.loc hS E n 𝔅 A Z hE hn).2 M' N' hH' hN' (chosenPlaceAbove₂ v.1).1
    have sch := schur_of_admissible_irred (LocalHarmonicAnalysis.RestrictedProductFlath.admissible_of_rIso (un _ ρ₀ hπ l₀) a₀) hπ.2.1
    have tC : t ∈ Subsemigroup.closure ({t, (star t)⁻¹} : Set (LocalInvolutionMatrixUnits n v.1)) := Subsemigroup.subset_closure (.inl rfl)
    exact exists_hecke_eigenvector_H hL hM hE hn v ht M' N' hN' π hπ sch y'N y'0 c (if_pos tC)
end UnitaryBaseChange.Up
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex ixE cP Split LocalOddUnitary chosenPlaceAbove₂ uEig orb)
open AutomorphicComparison (Rp GLv)
open UnitaryTraceComparison (dc)
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.UnitaryDescentAscent
open AdelicMatching InertHeckeOperators
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅] {Z : Fr E n 𝔅}
def psH (Z : Fr E n 𝔅) {w : Pl E} (hw : w ∉ Z.SB) : GLv (Fin (2 * n + 1)) w →* (LocalisedAlgebra 𝔅 w)ˣ :=
  Units.map (Z.ψ w hw).symm.toRingEquiv.toRingHom.toMonoidHom
def Acts {G : Type} [Group G] (M : Rp G) (J : Subgroup G) (V : Submodule ℂ M.Y) (Ty : Submodule ℂ M.Y → Prop)
    (op : Module.End ℂ M.Y) (c : ℂ) (g : G) : Prop := ∀ N, IsIrreducibleSubrepresentation M N → ∀ y ∈ N ⊓ V, op y = if Ty N then c • hkL M J g y else 0
def SeparationProjectorNonvanishing : Prop := Soft → AdelicMatchingOfLocalMatching → InertPointwiseMatching → InertHeckeMultiplicativity → GenEigenspaceTraceIdentity → SimpleTraceFormula.SupercuspidalCoefficients → ExistsTypeProjector → IwahoriTraceNonvanishing → SimpleTraceFormula.IwahoriDoubleCosetTrace → SimpleTraceFormula.WeylConeCharacterIndependence →
  AllId fun E _ _ _ n 𝔅 _ _ _ _ _ Z W u c MG MH I a₀ => u ∈ W.W → ∀ (hu : u ∉ Z.SB) (hu' : cP u ≠ u) (L : FrameLevel₂ Z) Λ
    (χ : FiniteAdelicUnits₃ E 𝔅 → ℂ), Sg L Λ → (∀ x ∈ Λ, χ x ≠ 0 ∧ χ (star x)⁻¹ = χ x ∧ ∀ y ∈ Λ, χ (x * y) = χ x * χ y) →
  L.Jw u = (AutomorphicRepresentationsGL.Iw u _).comap (Z.gl hu) → ∀ (S : Finset (Pl E)) (ρ : ∀ w : Pl E, Rp (LocalisedAlgebra 𝔅 w)ˣ), u ∉ S → c ⊆ S →
  (∀ w ∈ S, w ∈ W.W ∧ (ρ w).Good ∧ SymplecticTransfer.Admis (ρ w).π) →
  (∀ w ∈ c, ∃ (hw : w ∉ Z.SB) (σ : Rp (GLv (Fin (2 * n + 1)) w)), AutomorphicRepresentationsGL.SC σ ∧ AutomorphicRepresentationsGL.IsIsomorphicRep (ρ w) (Z.pull hw σ)) →
  (∀ a : Fin (2 * n + 1) → ℤ, StrictAnti a → ∃ (opG : Module.End ℂ MG.Y) (opH : Module.End ℂ MH.Y),
    Acts MG L.U (gen MG L.U Λ nF χ) (fun N => ∀ w ∈ S, IsSplitLocalComponent₂ MG N w (ρ w)) opG 1 (iS Z hu' (psH Z hu (SymplecticTransfer.tμ _ u a))) ∧
    Acts MH L.J (gen MH L.J Λ id χ) (fun N => ∀ w ∈ S, IsUnitsLocalComponent MH N w (ρ w)) opH 1 (Z.inc u (psH Z hu (SymplecticTransfer.tμ _ u a))) ∧
    a₀ * trOn (gen MG L.U Λ nF χ) opG = trOn (gen MH L.J Λ id χ) (I * opH)) ∧
  (PreservesSubmodule (gen MH L.J Λ id χ) I ∧ (∀ g, PreservesSubmodule (gen MG L.U Λ nF χ) (hkL MG L.U (iS Z hu' g))) ∧
    ∀ g, PreservesSubmodule (gen MH L.J Λ id χ) (hkL MH L.J (Z.inc u g))) ∧
  ∀ N, IsIrreducibleSubrepresentation MG N → N ⊓ gen MG L.U Λ nF χ ≠ ⊥ → (∀ w ∈ S, IsSplitLocalComponent₂ MG N w (ρ w)) → ∃ a : Fin (2 * n + 1) → ℤ, StrictAnti a ∧
    ∀ op, Acts MG L.U (gen MG L.U Λ nF χ) (fun N => ∀ w ∈ S, IsSplitLocalComponent₂ MG N w (ρ w)) op 1 (iS Z hu' (psH Z hu (SymplecticTransfer.tμ _ u a))) →
      trOn (gen MG L.U Λ nF χ) op ≠ 0
end UnitaryBaseChange.UnitaryDescentAscent
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (V SemilocalCompletion Ov OddUnitaryIndex ixE cP Split LocalOddUnitary chosenPlaceAbove₂ uEig orb)
open AutomorphicComparison (Rp GLv)
open UnitaryTraceComparison (dc)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.SeC
open InertHeckeOperators (IsLocalProductDecomposition)
open UnitaryBaseChange.UnitaryDescentAscent
theorem trOn_smul' {Y : Type} [AddCommGroup Y] [Module ℂ Y] {X : Submodule ℂ Y} (A : Module.End ℂ Y) {c : ℂ} (hc : c ≠ 0) :
    trOn X (c • A) = c * trOn X A := by
  by_cases a : PreservesSubmodule X A
  · exact trOn_smul a c
  · have b : ¬ PreservesSubmodule X (c • A) := fun b => a (by simpa [smul_smul, hc] using b.smul c⁻¹)
    rw [trOn, trOn, dif_neg (show ¬ ∀ y ∈ X, _ from b), dif_neg (show ¬ ∀ y ∈ X, _ from a), mul_zero]
variable {G Γ : Type} [Group G] [Group Γ]
theorem gen_tw {ρ : Rp G} {J : Subgroup G} (hJ : Fin' J) (θ : G →* G) (hθ : ∀ g, θ (θ g) = g) (θJ : ∀ g ∈ J, θ g ∈ J)
    {k : Module.End ℂ ρ.Y} (hk : ∀ g y, k (ρ.π g y) = ρ.π (θ g) (k y)) {Λ : Set G} {χ : G → ℂ}
    (hΛ : ∀ x ∈ Λ, θ x ∈ Λ ∧ χ (θ x) = χ x) : PreservesSubmodule (gen ρ J Λ id χ) k := fun y hy => by
  obtain ⟨s, t⟩ := hkL_twist_automorphism hJ θ hθ θJ hk
  rw [mem_gen hJ] at hy ⊢
  refine ⟨s y hy.1, fun x hx => ?_⟩
  obtain ⟨m, e⟩ := hy.2 _ (hΛ x hx).1
  refine ⟨m, ?_⟩
  have := pow_map k (V := fx ρ J) (A := hkL ρ J (θ x)) (A' := hkL ρ J x) (hkL_stable_fx hJ _)
    (fun y hy => by rw [t _ y hy, hθ]) (χ x) m y hy.1
  simp only [id] at e ⊢
  rw [← this, ← (hΛ x hx).2, e, map_zero]
theorem gnz {M : Rp G} {J : Subgroup G} {i : Γ →* G} {p : G →* Γ} {Jv : Subgroup Γ} (P : IsLocalProductDecomposition J Jv i p) (hJ : Fin' J)
    (hv : Fin' Jv) {X : Type} {Λ : Set X} {t : X → G} {χ : X → ℂ} (ht : ∀ x ∈ Λ, p (t x) = 1) (hM : IsSemisimpleRepresentation₂ M)
    [FiniteDimensional ℂ (fx M J)] {Ty : Submodule ℂ M.Y → Prop}
    (hT : ∀ N N', IsIrreducibleSubrepresentation M N → IsIrreducibleSubrepresentation M N' → Cl M N' = Cl M N → Ty N → Ty N') {Q : Rp Γ → Prop}
    (cp : ∀ N, IsIrreducibleSubrepresentation M N → ∃ σ : Rp Γ, Q σ ∧ IsSchurIrreducible σ ∧ FiniteDimensional ℂ (fx σ Jv) ∧
      ∃ j ∈ IntertwinersAlong σ M i, j ≠ 0 ∧ ∀ y, j y ∈ N)
    {N₀} (h0 : IsIrreducibleSubrepresentation M N₀) (ne : N₀ ⊓ gen M J Λ t χ ≠ ⊥) (t0 : Ty N₀) :
    ∃ (C : Finset (Submodule ℂ M.Y)) (σ : Submodule ℂ M.Y → Rp Γ) (m : Submodule ℂ M.Y → ℝ),
      (∀ c ∈ C, Q (σ c) ∧ 0 ≤ m c) ∧ (∃ c ∈ C, 0 < m c ∧ fx (σ c) Jv ≠ ⊥) ∧
      ∀ g op, Acts M J (gen M J Λ t χ) Ty op 1 (i g) →
        trOn (gen M J Λ t χ) op = ∑ c ∈ C, (m c : ℂ) * trOn (fx (σ c) Jv) (hkL (σ c) Jv g) := by
  have fd : FiniteDimensional ℂ (gen M J Λ t χ) := Submodule.finiteDimensional_of_le (gen_le hJ)
  have hV : Fn M (gen M J Λ t χ) := fn_gen hJ
  obtain ⟨C₀, a1, a2⟩ := hM.cover (gen M J Λ t χ)
  have h1 : ∀ c ∈ insert (Cl M N₀) C₀, ∃ N, IsIrreducibleSubrepresentation M N ∧ c = Cl M N := fun c hc => by
    rcases Finset.mem_insert.1 hc with e | e
    exacts [⟨_, h0, e⟩, a1 c e]
  have h2 : gen M J Λ t χ ≤ ⨆ c ∈ insert (Cl M N₀) C₀, c := a2.trans (biSup_mono fun c hc => Finset.mem_insert_of_mem hc)
  have m0 : Cl M N₀ ∈ insert (Cl M N₀) C₀ := Finset.mem_insert_self _ _
  generalize insert (Cl M N₀) C₀ = C at h1 h2 m0
  have : ∀ c, ∃ N, IsIrreducibleSubrepresentation M N ∧ (c ∈ C → c = Cl M N) := fun c => by
    by_cases hc : c ∈ C
    · exact (h1 c hc).imp fun _ h => ⟨h.1, fun _ => h.2⟩
    · exact ⟨N₀, h0, fun h => (hc h).elim⟩
  choose N iN eN using this
  choose σ q sc fσ j hj j0 jN using fun c => cp (N c) (iN c)
  have ct := fun c g => @cls_tr _ _ _ _ _ _ _ _ _ _ _ P hJ hv _ _ _ χ ht hM (iN c) (sc c) (fσ c) _ _ (hj c) (j0 c) (jN c) g
  refine ⟨C, σ, fun c => if Ty (N c) then (Module.finrank ℂ (c ⊓ gen M J Λ t χ : Submodule ℂ M.Y) : ℝ) /
    Module.finrank ℂ (fx (σ c) Jv) else 0, fun c _ => ⟨q c, by beta_reduce; split_ifs <;> positivity⟩, ⟨_, m0, ?_⟩, fun g op ho => ?_⟩
  · have n1 : Cl M N₀ ⊓ gen M J Λ t χ ≠ ⊥ := fun e => ne (le_bot_iff.1 (e ▸ inf_le_inf_right _ le_cl))
    have n2 : fx (σ (Cl M N₀)) Jv ≠ ⊥ := fun e => n1 ((congrArg (· ⊓ _) (eN _ m0)).trans ((ct _ 1).2 e))
    have := fσ (Cl M N₀)
    have : FiniteDimensional ℂ (Cl M N₀ ⊓ gen M J Λ t χ : Submodule ℂ M.Y) := Submodule.finiteDimensional_of_le inf_le_right
    refine ⟨?_, n2⟩
    beta_reduce
    rw [if_pos (hT _ _ h0 (iN _) (eN _ m0).symm t0)]
    exact div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.1 n1)))
      (Nat.cast_pos.2 (Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.1 n2)))
  · have sg := stable_genEigenspace_heckeOp (M := M) (χ := χ) P hJ hv ht g
    rw [hM.split hV (operator_stable hM hV hJ hT sg ho) (fun N hN => ⟨N, hN, fun y hy => (op_st hM hV hJ hT sg ho hN y hy).1⟩) C h1 h2]
    refine Finset.sum_congr rfl fun c hc => ?_
    obtain ⟨e1, e2⟩ := ct c g
    have e3 := op_tr hM hV hJ hT sg ho (iN c)
    rw [← eN c hc] at e1 e2 e3
    rw [e3]
    beta_reduce
    split_ifs
    · have := fσ c
      by_cases z : fx (σ c) Jv = ⊥
      · rw [e2 z, trOn_zero fun y hy => by rw [show y = 0 from hy, map_zero]]; simp
      · have d : (Module.finrank ℂ (fx (σ c) Jv) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (mt Submodule.finrank_eq_zero.1 z)
        push_cast
        field_simp
        linear_combination e1
    · simp
end UnitaryBaseChange.SeC
end
end
