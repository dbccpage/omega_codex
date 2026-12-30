import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Scalars.OneField
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.AutomorphicTwists
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open Matrix Filter Topology NumberField
namespace ArtinSoluble.L.Multivectors
open Loc
open Op hiding Level
open Z.K (cob)
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK finitePlaceInclusion₂)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {𝔰 : Fam.Source B} {K : IntermediateField ℚ Qb} [NumberField K] [Algebra B.F₀ K]
  {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → PField p} [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔰.𝔈 (𝒦 v)} {N : ℕ}
  {X : Frame 𝔰.Q K 𝒦} {𝒱 : Weight N} {U : Subgroup (FiniteAdelicGeneralLinear₂ K N)} {hU : IsNeat U} {ϰ : U →* ℂ_[p]ˣ} {S : Set (RamanujanSelberg.Pl K)}
  [IsScalarTower B.F₀ K Qb] {r : Reader K 𝒦 𝒱} {Z : Zeta F N 𝔰.𝔭 X} {Λ : ∀ v, Line (𝒦 v) N} {π : ArtinSoluble.Z.Form} {C : ℝ} {g : P → GQ}
  {A : Op.Aux p K} {T : Set QPlace}

namespace Reader.Reads
variable (h : r.Reads Z S Λ π C) (hX : X.Along g)
include h hX

end Reader.Reads

variable {G : Subgroup GQ} {d : ℕ}

theorem normalizedLValue_plus_eq_prod_mul [Fam.IsIso B] {W χ k t per} (hπ : Fam.IsBasic B W π) (wt : Fam.HasWt B π.G χ k) (crit : Fam.Crit B W t k) (h : Fam.IsLev p π.G T)
    (hχ : ArtinSoluble.Z.IsChar π.G T χ) {q : Fin d → QPlace} {φ : Fin d → GQ} (inj : (QPlace.char ∘ q).Injective)
    (hq : ∀ j, q j ∉ T ∧ ArtinSoluble.Z.IsFrob π.G (q j) (φ j)) :
    Fam.NormalizedLValue B per (Fam.twist B π χ) (plus π.G T q) = (∏ j, (π.H B.ι (q j)).eval (χ (φ j))) * Fam.NormalizedLValue B per (Fam.twist B π χ) T := by
  induction d with
  | zero => simp [plus]
  | succ d ih =>
    conv_lhs => rw [← Fin.cons_self_tail q, plus_cons]
    rw [Fam.normalizedLValue_insert hπ wt crit (isLev_plus h _) (notMem_plus (q := Fin.tail q) (hq 0).1 fun j => inj.ne j.succ_ne_zero.symm),
      ih (q := Fin.tail q) (inj.comp (Fin.succ_injective _)) fun j => hq j.succ, Fin.prod_univ_succ,
      Fam.twist_H hπ.le_E wt (mt (h.2 _) (hq 0).1) (hχ.unr _ (hq 0).1) (hq 0).2]
    simp [mul_assoc, Fin.tail]

end ArtinSoluble.L.Multivectors
