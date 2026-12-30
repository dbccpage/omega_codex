import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.SenOperator.Products
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataFromTilt.Theorems
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.SenOperator.Existence
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.TateSen.FiniteExtension


noncomputable section

namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology

theorem Od_inertiaCyclotomicChar_of_isOpen_atEveryPrime {p : ℕ} [Fact p.Prime] (hp : 2 ≤ p) (H : Subgroup (padicInertiaSubgroup p)) (o : IsOpen (H : Set (padicInertiaSubgroup p))) : TateSenOneVariable ((inertiaCyclotomicChar p).comp H.subtype) ℂ_[p] where
  one := by simp
  iso s := norm_padicAbsGalois_smul s.1.1
  con x := (continuous_padicAbsGalois_orbit x).comp (continuous_subtype_val.comp continuous_subtype_val)
  cc := inertiaCyclotomicChar_cont.comp continuous_subtype_val
  tr U N := (exists_traceOne_norm_le (inertiaCyclotomicChar p) H o (AbsoluteGrothendieck.SenDataFromTilt.Top.tateSenTraceCp_of_two_le_atEveryPrime p (by have := (Fact.out : p.Prime).two_le; omega) 1 one_pos) U N).imp fun _ h => ⟨h.1, by simpa using h.2⟩
  tb := exists_character_near_one_and_Sl padicCyclotomicChar (padicInertiaSubgroup p) H o (tb_holds₃_atEveryPrime p hp)

section
variable {p : ℕ} [Fact p.Prime] (hp : 2 ≤ p) {Γ : Type} [Group Γ] [TopologicalSpace Γ] {χ : Γ →* ℤ_[p]ˣ} (cc : Continuous fun s => (χ s : ℤ_[p]))
  {E E' F : Type} [NormedRing E] [MulSemiringAction Γ E] [NormedAlgebra ℚ_[p] E] [IsUltrametricDist E] [CompleteSpace E] [NormedRing E'] [MulSemiringAction Γ E'] [NormedAlgebra ℚ_[p] E']
  [IsUltrametricDist E'] [CompleteSpace E'] [NormedRing F] [MulSemiringAction Γ F] [NormedAlgebra ℚ_[p] F] [IsUltrametricDist F] [CompleteSpace F]
include hp cc

omit [IsUltrametricDist F] [CompleteSpace F] in
theorem senOperator_map_atEveryPrime (o : ‖(1 : E)‖ ≤ 1) (f : E →+* F) (c : Continuous f) (e : ∀ (s : Γ) x, f (s • x) = s • f x) {u : Γ → E} {P A : E} (g : OdGAtEveryPrime χ u P A) : OdGAtEveryPrime χ (fun s => f (u s)) (f P) (f A) := by
  filter_upwards [g, lo_small_atEveryPrime hp cc A (δ := ((p : ℝ)⁻¹ ^ 2)) (inv_prime_pow_two_pos)] with s a b l hl
  rw [← e, ← map_mul, a l hl, map_mul, (ey_holds₂_atEveryPrime p E hp o _ (b.2 l hl)).2 F f c, map_padic_smul_of_continuous f c]

theorem senOperator_mul_atEveryPrime (o : ‖(1 : F)‖ ≤ 1) {u v : Γ → F} {P A Q B : F} (g : OdGAtEveryPrime χ u P A) (g' : OdGAtEveryPrime χ v Q B) (c1 : ∀ s : Γ, Commute (v s) (s • P)) (c2 : Commute A Q) (c3 : Commute A B) :
    OdGAtEveryPrime χ (fun s => u s * v s) (P * Q) (A + B) := by
  have p0 : (0 : ℝ) < ((p : ℝ)⁻¹ ^ 2) := inv_prime_pow_two_pos
  filter_upwards [g, g', lo_small_atEveryPrime hp cc A p0, lo_small_atEveryPrime hp cc B p0] with s a a' b b' l hl
  rw [smul_mul', (c1 s).mul_mul_mul_comm, a l hl, a' l hl, (c2.smul_left _).exp_left.mul_mul_mul_comm, smul_add,
    ((ex_holds₂_atEveryPrime p F hp o).1 _ _ (b.2 l hl) (b'.2 l hl)).2.2 ((c3.smul_left _).smul_right _)]

end

end ProPGrothendieck.SenTheoryCharts
