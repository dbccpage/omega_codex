import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Part08
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscDivisorClasses.PoleOfParameter
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreLift.Expansions
import Gln.AnabelianGeometry.Foundations.Curves.PullbackOfPlaces.FiniteFibres
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CorrespondenceLevels.IntegerMultiples
import Gln.AnabelianGeometry.Foundations.EllipticCurves.DualSystems.TorsionPoints
import Gln.AnabelianGeometry.Foundations.EllipticCurves.DualSystems.PowerCoordinates
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ApproximateAddition.Evaluation
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreCurve.ResidueAtPlace
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreCurve.PlacesPointsBijection
import Gln.AnabelianGeometry.Foundations.EllipticCurves.DivisorPullback.LocalOrders
import Gln.AnabelianGeometry.Foundations.EllipticCurves.LegendreCurve.Negation
import Gln.AnabelianGeometry.Foundations.Curves.SeparatingChart.ReductionLinear
import Gln.AnabelianGeometry.Foundations.EllipticCurves.DualBases.Nonvanishing
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B WeierstrassCurve.Affine
open PadicSections.G.ArtinSchreierPicard (Val)
namespace IntegralElementValues
section S1
variable {l : ℕ} {κ : Type} [Field κ] {a : κ} {ε : ℤˣ}

theorem coords_zsmul_pow_eq_frobenius_pow (hS : IsSupersingularParameter l ε a) {L : Type} [Field L] [Algebra κ L] : ∀ (j : ℕ) (P : PtL a L) (x y : L), HasAffineCoordinates₂ P x y →
    HasAffineCoordinates₂ ((((ε : ℤ) * l) ^ j) • P) (x ^ l ^ (2 * j)) (y ^ l ^ (2 * j)) := by
  intro j
  induction j with
  | zero => intro P x y h; simpa using h
  | succ j ih =>
    intro P x y h
    have h1 := hS.2.2 L (P := (((ε : ℤ) * l) ^ j) • P) _ _ (ih P x y h)
    rw [pow_succ', mul_smul]
    have e : 2 * (j + 1) = 2 * j + 2 := by ring
    rw [e, pow_add, pow_mul, pow_mul]
    simpa only [← pow_mul] using h1

theorem mem_place_of_val₇ {L : Type} [Field L] [Algebra κ L] {W : HPlace κ L} {f : L} {c : κ} (h : Val W f c) : f ∈ W.1 := by
  have h1 : f - algebraMap κ L c ∈ W.1 := (W.1.valuation_le_one_iff _).1 (le_of_lt h)
  have h2 : algebraMap κ L c ∈ W.1 := W.2.1 c
  simpa using add_mem h1 h2

theorem valuation_pow_sub_le_unif_pow [Fact l.Prime] {L : Type} [Field L] [Algebra κ L] [CharP L l] {W : HPlace κ L} {f : L} {c : κ}
    (h : Val W f c) (s : L) (hs : IsUnif W s) (m : ℕ) :
    W.1.valuation (f ^ l ^ (2 * m) - algebraMap κ L (c ^ l ^ (2 * m))) ≤ W.1.valuation s ^ m := by
  have hl : l.Prime := Fact.out
  rw [map_pow, ← sub_pow_char_pow, map_pow]
  have h1 : W.1.valuation (f - algebraMap κ L c) ≤ W.1.valuation s := hs.2 _ h
  have hm : m ≤ l ^ (2 * m) :=
    le_trans (Nat.lt_pow_self hl.one_lt).le (Nat.pow_le_pow_right hl.pos (by omega))
  calc W.1.valuation (f - algebraMap κ L c) ^ l ^ (2 * m) ≤ W.1.valuation s ^ l ^ (2 * m) := pow_le_pow_left' h1 _
    _ ≤ W.1.valuation s ^ m := pow_le_pow_right_of_le_one' hs.1.le hm

theorem exists_nonsingular_pow_notMem_finite [Fact l.Prime] [IsAlgClosed κ] [CharP κ l] (ha : IsLegendreParameter a) (X : Set κ) (hX : X.Finite) (e : ℕ) :
    ∃ (x' y' : κ) (_ : (LegendreAffineCurve a).Nonsingular x' y'), y' ≠ 0 ∧ x' ^ l ^ e ∉ X := by
  have hinj : Function.Injective (fun x : κ => x ^ l ^ e) := by
    intro x y hxy
    have h0 : (x - y) ^ l ^ e = 0 := by
      rw [sub_pow_char_pow]; exact sub_eq_zero.2 hxy
    exact sub_eq_zero.1 (pow_eq_zero_iff (pow_ne_zero _ (Fact.out : l.Prime).ne_zero) |>.1 h0)
  have hbad : (({0, 1, a} : Set κ) ∪ (fun x : κ => x ^ l ^ e) ⁻¹' X).Finite :=
    (Set.toFinite _).union (hX.preimage hinj.injOn)
  obtain ⟨x, hx⟩ := Set.Finite.exists_notMem hbad
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_preimage, not_or] at hx
  obtain ⟨⟨h0, h1, h2⟩, hxX⟩ := hx
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x * (x - 1) * (x - a)) (by norm_num : 0 < 2)
  have hy0 : y ≠ 0 := by
    rintro rfl
    have : x * (x - 1) * (x - a) = 0 := by rw [← hy]; ring
    rcases mul_eq_zero.1 this with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact h0 h
      · exact h1 (sub_eq_zero.1 h)
    · exact h2 (sub_eq_zero.1 h)
  refine ⟨x, y, (PadicSections.G.LegendreNegation.legendre_nonsingular_iff a x y).2 ⟨hy, Or.inr fun h => hy0 ?_⟩, hy0, hxX⟩
  have h2y : (2 : κ) * y = 0 := by linear_combination h
  exact (mul_eq_zero.1 h2y).resolve_left ha.1

theorem constPoint_zsmul {L : Type} [Field L] [Algebra κ L] (z : ℤ) (c : Pt a) : (ct a (z • c) : PtL a L) = z • ct a c :=
  map_zsmul (AddMonoidHom.mk' (fun c : Pt a => (ct a c : PtL a L)) ct_add₂) z c
end S1

section S2
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}

theorem gaussModel_red_add₄ (M : GaussModel b F) (i : Fin M.n) {x y : F} (hx : x ∈ M.V i) (hy : y ∈ M.V i) :
    M.red i (x + y) = M.red i x + M.red i y := by
  simp only [GaussModel.red, dif_pos hx, dif_pos hy, dif_pos (add_mem hx hy)]
  rw [← map_add]; rfl

theorem gaussModel_red_const₂ (M : GaussModel b F) (i : Fin M.n) (c : b.O) :
    algebraMap Ω F c ∈ M.V i ∧ M.red i (algebraMap Ω F c) = algebraMap κ (M.Fb i) (b.r c) := by
  have hG : LiesOverGaussPoint₂ b M.t (M.V i) := (M.ff.2.2.2 (M.V i)).2 ⟨i, rfl⟩
  have hc : algebraMap Ω F c ∈ M.V i := (hG.1 c).2 c.2
  refine ⟨hc, ?_⟩
  simp only [GaussModel.red, dif_pos hc]
  exact (M.rd i).2.2.2 c hc

theorem add_const_mem_integralOverChart {u x : F} (hx : x ∈ IntegralOverChart b u) (c : b.O) : x + algebraMap Ω F c ∈ IntegralOverChart b u := by
  have hc : (algebraMap Ω F c) ∈ Subring.closure (insert u (algebraMap Ω F '' (b.O : Set Ω))) :=
    Subring.subset_closure (Set.mem_insert_of_mem _ ⟨c, c.2, rfl⟩)
  exact IsIntegral.add hx (isIntegral_algebraMap (x := (⟨_, hc⟩ : Subring.closure (insert u (algebraMap Ω F '' (b.O : Set Ω))))))
end S2
end IntegralElementValues
end PadicSections.G.LocalCurveModels
