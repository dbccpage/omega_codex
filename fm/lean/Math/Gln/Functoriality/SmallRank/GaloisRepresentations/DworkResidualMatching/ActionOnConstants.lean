import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkResidualMatching.Defs
import Gln.Functoriality.SmallRank.Curves.MoretBailly.PlaneModels
import Gln.Functoriality.SmallRank.EllipticCurves.TwistedModularCurve.NodalReduction
import Gln.Functoriality.SmallRank.Statements.AutomorphicRepresentations.CompatibleSystems
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Polynomial
noncomputable section
namespace DworkFamily.R
namespace N
open MoretBaillyTheory MoretBaillyTheory.SimpleRootsOfFibre

local instance isAlgClosure_algebraic_numbers (F : Fld) : IsAlgClosure F Qb := alg_sub (F := ℚ) F

def res (F : Fld) : (Qb ≃ₐ[F] Qb) →* G where
  toFun s := s.restrictScalars ℚ
  map_one' := rfl
  map_mul' _ _ := rfl

theorem res_apply (F : Fld) (s : Qb ≃ₐ[F] Qb) (x : Qb) : res F s x = s x := rfl

def up (F : Fld) (τ : G) (h : τ ∈ Gal F) : Qb ≃ₐ[F] Qb :=
  AlgEquiv.ofRingEquiv (f := (τ : Qb ≃+* Qb)) fun r =>
    (IntermediateField.mem_fixingSubgroup_iff F τ).1 h _ r.2

theorem up_apply (F : Fld) (τ : G) (h : τ ∈ Gal F) (x : Qb) : up F τ h x = τ x := rfl

theorem ex_lift (F : Fld) (a : Qb) (pl : PlaceOverPoint₂ a) (σ : Qb ≃ₐ[F] Qb) (h : σ a = a) :
    ∃ g : ArithmeticGaloisGroup F Qb, DecOn pl g.1 Set.univ σ :=
  (MoretBaillyTheory.planeModelEquation_of_statements MoretBaillyTheory.placeExtension_holds (MoretBaillyTheory.dec MoretBaillyTheory.placeExtension_holds) F Qb Empty 1 (fun e => e.elim)
    ⟨fun _ x => x.elim, fun x => x.elim⟩).2.1 a pl σ h

def sg (F : Fld) : Sg F where
  σ := (res F).comp ind
  act h x := ind_spec h x
  mem h := (IntermediateField.mem_fixingSubgroup_iff F _).2 fun x hx => (ind h).commutes ⟨x, hx⟩
  geo h := by
    rw [geo_iff]
    constructor
    · intro e
      show res F (ind h) = 1
      rw [e]; rfl
    · intro e
      ext x
      exact DFunLike.congr_fun e x
  lift a pl τ hτ ha := by
    obtain ⟨g, hg⟩ := ex_lift F a pl (up F τ hτ) ha
    refine ⟨g, hg.1, ?_⟩
    ext x
    exact ind_eq_of g (up F τ hτ) (fun c => hg.2 c trivial) x

theorem lt_one_iff {K : Type} [Field K] (A : ValuationSubring K) (x : K) :
    A.valuation x < 1 ↔ x = 0 ∨ x⁻¹ ∉ A := by
  by_cases hx : x = 0
  · simp [hx]
  · have h0 : 0 < A.valuation x := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx)
    rw [← A.valuation_le_one_iff, map_inv₀, inv_le_one₀ h0, not_le]
    simp [hx]

end N

theorem sig : ConstantActionExists := fun F => ⟨N.sg F⟩

theorem img : PlaceImageStatement := by
  intro g σ a a' pl h
  let O' : ValuationSubring Kb := pl.O.comap (g.symm : Kb →+* Kb)
  have hO : ∀ w, w ∈ O' ↔ g.symm w ∈ pl.O := fun w => Iff.rfl
  have hle : ∀ w, O'.valuation w ≤ 1 ↔ pl.O.valuation (g.symm w) ≤ 1 := fun w => by
    rw [O'.valuation_le_one_iff, pl.O.valuation_le_one_iff, hO]
  have hlt : ∀ w, O'.valuation w < 1 ↔ pl.O.valuation (g.symm w) < 1 := fun w => by
    rw [N.lt_one_iff, N.lt_one_iff, hO, map_inv₀]
    simp
  refine ⟨⟨O', fun w => σ (pl.π (g.symm w)), ⟨?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · have := (pl.rd).one
    simp [this]
  · intro x y hx hy
    have := (pl.rd).add _ _ ((hle x).1 hx) ((hle y).1 hy)
    simp only [map_add, this]
  · intro x y hx hy
    have := (pl.rd).mul _ _ ((hle x).1 hx) ((hle y).1 hy)
    simp only [map_mul, this]
  · intro x hx
    rw [hlt, ← (pl.rd).ker _ ((hle x).1 hx)]
    simp
  · intro p
    obtain ⟨q', h1, h2⟩ := h p
    have h3 : g.symm (algebraMap Qb[X] Kb p) = algebraMap Qb[X] Kb q' := by
      rw [RingEquiv.symm_apply_eq, h1]
    refine ⟨(hO _).2 (h3 ▸ (pl.pol q').1), ?_⟩
    show σ (pl.π (g.symm _)) = _
    rw [h3, (pl.pol q').2, h2]
  · intro z
    show g.symm (g z) ∈ pl.O ↔ _
    simp

section om
variable (q : ℕ) [Fact q.Prime]
namespace N
local instance neq : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩
local instance charP_residue_closure : CharP (kl q) q := AutomorphicRepresentationsGL.LB.char_kl

theorem card_q : Nat.card {x // x ∈ rootsOfUnity q Qb} = q :=
  HasEnoughRootsOfUnity.natCard_rootsOfUnity Qb q

def chi : G →* (ZMod q)ˣ :=
  (modularCyclotomicCharacter Qb (card_q q)).comp
    { toFun := fun s => (s : Qb ≃+* Qb), map_one' := rfl, map_mul' := fun _ _ => rfl }

theorem cyclotomicChar_actsOnRootsOfUnityByPow (σ : G) : DworkFamily.ActsOnRootsOfUnityByPow q σ (chi q σ : ZMod q) := by
  intro z hz
  have h0 : z ≠ 0 := fun h => by
    rw [h, zero_pow (Fact.out : q.Prime).ne_zero] at hz
    exact zero_ne_one hz
  have ht : Units.mk0 z h0 ∈ rootsOfUnity q Qb := by
    rw [mem_rootsOfUnity]
    ext
    simpa using hz
  exact modularCyclotomicCharacter.spec Qb (card_q q) (σ : Qb ≃+* Qb) ht

theorem eq_chi_of_om (σ : G) (b : ZMod q) (h : DworkFamily.ActsOnRootsOfUnityByPow q σ b) : b = chi q σ := by
  refine modularCyclotomicCharacter.unique Qb (card_q q) (σ : Qb ≃+* Qb) fun t ht => h _ ?_
  have := (mem_rootsOfUnity _ _).1 ht
  rw [← Units.val_pow_eq_pow_val, this, Units.val_one]

def residueFieldCharacter₂ : G →* (kl q)ˣ :=
  (Units.map (ZMod.castHom (dvd_refl q) (kl q)).toMonoidHom).comp (chi q)

theorem residualCyclotomicChar_val (σ : G) : ((residueFieldCharacter₂ q σ : (kl q)ˣ) : kl q) = (((chi q σ : ZMod q).val : ℕ) : kl q) := by
  rw [ZMod.natCast_val]
  rfl

def om (M : ℕ) : G →* (kl q)ˣ := (powMonoidHom M).comp (invMonoidHom.comp (residueFieldCharacter₂ q))

end N

theorem om : CyclotomicCharacterPowerExists := by
  intro q M _
  refine ⟨N.om q (M - 2), fun σ => ⟨_, N.cyclotomicChar_actsOnRootsOfUnityByPow q σ⟩, fun σ b hb => ?_⟩
  rw [N.eq_chi_of_om q σ b hb, ← N.residualCyclotomicChar_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
  show (((((N.residueFieldCharacter₂ q σ)⁻¹) ^ (M - 2)) * (N.residueFieldCharacter₂ q σ) ^ (M - 2) : (kl q)ˣ) : kl q) = 1
  rw [← mul_pow, inv_mul_cancel, one_pow, Units.val_one]
end om

end DworkFamily.R
