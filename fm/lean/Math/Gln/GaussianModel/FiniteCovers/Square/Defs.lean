import Gln.GaussianModel.FiniteCovers.Defs
import Gln.GaussianModel.Foundations.SlidingFunctions.Curves.Covers
import Gln.GaussianModel.Foundations.Motives.Averages.Defs

noncomputable section
namespace FiniteCoverTheory
open GaussianFoundations GaussianFoundations.Rules Filter MeasureTheory Set
open Motives (FullCurve)
open Integers (PrimePlace placesOver)
open scoped ENNReal

structure Plane (L : Lin) [World L] [Sheaves L] [Places L] (Z : Flow) extends Local Z where
  lie : Z.Lie
  c : GaussianFoundations.Curve L Z
  arithmetic : c.Arithmetic
  D : PrimeDivisors L Nat.Primes
  ord_eq (p) : D.ord p =ᵐ[volume] c.ord p
  θ : PrimePlace L → Z
  stab_eq : ∀ p ∈ good, ∀ᵐ v ∂placesOver D p, c.stab v = Subgroup.zpowers (θ (p, v))
  isConj : ∀ p ∈ good, ∀ᵐ v ∂placesOver D p, IsConj (cls p) (θ (p, v))
  isPart (p) {U} : MeasurableSet U → Motives.IsPart D p {v | θ (p, v) ∈ U}
  full : ∃ M : FullCurve D Z, M.good = good ∧ M.frob = θ ∧ M.sites = (⋃ w, (c.factor w).sites) ∧ M.K = c.kernel ∧ M.energy = c.energy
  origin : ∃ (L₀ : Lin) (_ : World L₀) (_ : Integers.Large L₀) (_ : Motives.HasReadings L₀) (φ : Ext L₀ L),
    φ.Keeps ∧ ∀ (ι : Type) [Finite ι] (X : L₀.Sub ι), Neutral X → c.C (φ X)

namespace Plane
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (P : Plane L Z) {w : ℕ}

instance : Zeros.Riemann := Zeros.riemann Main.riemann
instance : Crossings.Arith P.c := Crossings.arith P.arithmetic
instance : PrimeCrossings P.c := P.arithmetic.primeCrossings

abbrev Const : Class L := P.c.C.toClass

abbrev Rat : Class L := P.c.Alg

def frame (w : ℕ) : Frame P.c := (Rules.exists_frame P.c (lt_max_of_lt_right (b := w) Nat.one_pos) countable_empty).choose

abbrev F (w : ℕ) : Factor P.c.square := P.c.factor w

theorem F_eq (w) : P.F w = (P.frame w).factor := rfl

@[simp] theorem width (h : 0 < w) : (P.F w).width = w := P.c.width_factor h

theorem frame_k (h : 0 < w) : (P.frame w).k = w := Nat.cast_injective (R := ℝ) (P.width h)

abbrev K (w : ℕ) (ψ : Z → ℝ) : L.Sub Unit := P.c.kernel w ψ

abbrev T (w : ℕ) (x : ℝ) : L.Sub Unit := (P.F w).T x

def van (w : ℕ) (J : L.Place → ℝ) : L.Sub Unit := (P.frame w).van J

def sec (w : ℕ) (F : L.Sheaf Unit) : L.Sub Unit := (P.frame w).sec F

abbrev energy (ψ : Z → ℝ) : ℝ≥0∞ := P.c.energy ψ

def sites : Set Site := ⋃ w, (P.F w).sites

theorem countable_sites : P.sites.Countable := countable_iUnion fun w => (P.F w).countable

theorem sites_le (w) : (P.F w).sites ⊆ P.sites := subset_iUnion (fun w => (P.F w).sites) w

theorem exists_full : ∃ M : FullCurve P.D Z, M.good = P.good ∧ M.frob = P.θ ∧ M.sites = P.sites ∧ M.K = P.c.kernel ∧ M.energy = P.c.energy :=
  P.full

@[simps] def M : FullCurve P.D Z := by
  refine {
    good := P.good, frob := P.θ, sites := P.sites, K := P.c.kernel, energy := P.c.energy
    eventually_good := ?_, measurable_frob := ?_, pos_frob := ?_, countable := ?_, on_K := ?_, rk_K := ?_, K_sup := ?_, energy_smul := ?_
    energy_band := ?_, energy_strip := ?_, exists_smooth := ?_, bdl_K := ?_, ht_K := ?_, slopes_K := ?_, crossing := ?_, conj_frob := ?_
    equidistributed := ?_, chain := ?_, apart := ?_, energy_clopen := ?_, crossing_all := ?_, chain_all := ?_, apart_all := ?_, one_class := ?_ }
  all_goals
    obtain ⟨⟨⟨good, _, frob, _, _, sites, _, K, _, _, _, energy⟩⟩, a, b, c, d, e⟩ := P.exists_full
    dsimp only at a b c d e
    subst a b c d e
    assumption

instance : P.M.Sharp := SlidingFunctions.Curves.sharp_quotient (c := P.c) ⟨.id Z, Function.surjective_id, fun _ => rfl⟩ P.ord_eq P.M (fun _ _ => rfl)
  fun p g => (P.stab_eq p g).mono fun _ h => (image_id _).trans (congrArg _ h)

@[fun_prop] theorem measurable_θ : Measurable P.θ := P.M.measurable_frob

@[simp] theorem pos_θ (x) : Z.pos (P.θ x) = Real.log x.1 := P.M.pos_frob x

example : LocalCrossings P.c ∧ GraphHeights P.c ∧ PurePlaces P.c ∧ P.c.square.Wide ∧ P.c.square.Flat ∧ P.c.square.Subadditive ∧
    P.c.square.OneWidth ∧ P.c.square.Sharp := ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
  inferInstance, inferInstance⟩

end Plane
end FiniteCoverTheory
