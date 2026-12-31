import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ConstantExtension.DualBases
import Gln.AnabelianGeometry.Foundations.FieldTheory.FiniteFields.FrobeniusFixedSubfield
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B WeierstrassCurve.Affine
open PadicSections.G.ArtinSchreierPicard (Val)
namespace DualSystemBaseCase
section S
variable {l : ℕ} {κ F : Type} [Field κ] [Field F] [Algebra κ F]

theorem isConstantFieldExtension_base {K L : Type} [Field K] [Field L] [Algebra κ K] [Algebra K L] [Algebra F L] (hXt : IsConstantFieldExtension₄ l κ F K L) : IsConstantFieldExtension₄ l κ F κ F := by
  obtain ⟨h1, h2, h3, h4, -, h6, -, -, -⟩ := hXt
  refine ⟨h1, h2, h3, h4, h3, h6, h6, ⟨?_, fun s hs => hs⟩, fun c => rfl⟩
  have : Set.range (algebraMap F F) = Set.univ := Set.range_eq_univ.mpr (fun z => ⟨z, rfl⟩)
  rw [this, IntermediateField.adjoin_univ]

theorem isRationalEndomorphism_closure_and_isogeny (hT0 : T0) [IsAlgClosed κ] (a : κ) (ha : IsLegendreParameter a) :
    IsRationalEndomorphism a (Set.range (algebraMap κ κ)) 1 ∧ ∀ δ δ' : AddMonoid.End (Pt a), IsRationalEndomorphism a (Set.range (algebraMap κ κ)) δ →
      IsRationalEndomorphism a (Set.range (algebraMap κ κ)) δ' → IsRationalEndomorphism a (Set.range (algebraMap κ κ)) (δ - δ') ∧
        IsRationalEndomorphism a (Set.range (algebraMap κ κ)) (δ * δ') ∧ (δ ≠ 0 → Function.Surjective δ ∧ {P | δ P = 0}.Finite) :=
  ConstantExtensionPoints.isRationalEndomorphism_sub_mul_surjective (K := κ) hT0 a ha

theorem exists_point_pu_eq_endomorphism (hT1 : T1) (hXt : IsConstantFieldExtension₄ l κ F κ F) {ε : ℤˣ} {a : κ} (hS : IsSupersingularParameter l ε a) (u : PtL a F) :
    (∀ v : PtL a F, IsNonconstantPoint a v → ∃ r : ℕ, IsRationalEndomorphism a (Set.range (algebraMap κ κ)) (l ^ r • (pu a u).comp (pl a v))) ∧
      ∀ δ : AddMonoid.End (Pt a), IsRationalEndomorphism a (Set.range (algebraMap κ κ)) δ → ∃ u' : PtL a F, ∀ x ∈ P0 κ F, pu a u' x = δ (pu a u x) := by
  have hrt : ∀ v : PtL a F, HasCoordsIn₂ (Set.range (algebraMap F F)) v := fun v x y _ => ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩
  have h := hT1 l κ F κ F hXt a ε hS u (hrt u)
  refine ⟨fun v hv => h.1 v (hrt v) hv, fun δ hδ => ?_⟩
  obtain ⟨u', -, hu'⟩ := h.2 δ hδ
  exact ⟨u', hu'⟩

theorem eq_of_prime_pow_smul_eq_of_supersingular {ε : ℤˣ} {a : κ} (hS : IsSupersingularParameter l ε a) (r : ℕ) (P Q : Pt a) (h : (l ^ r) • P = (l ^ r) • Q) : P = Q :=
  ConstantExtensionPoints.pow_smul_injective_of_supersingular (K := κ) hS r P Q h


theorem co_pow_smul_frobenius_iterate {ε : ℤˣ} {a : κ} (hS : IsSupersingularParameter l ε a) {L : Type} [Field L] [Algebra κ L] (P : PtL a L) {x y : L} (hP : HasAffineCoordinates₂ P x y) :
    ∀ k : ℕ, HasAffineCoordinates₂ ((((ε : ℤ) * l) ^ k) • P) (x ^ l ^ (2 * k)) (y ^ l ^ (2 * k)) := by
  intro k
  induction k with
  | zero => simpa using hP
  | succ k ih =>
    have := hS.2.2 L _ _ _ ih
    have e1 : ∀ z : L, (z ^ l ^ (2 * k)) ^ l ^ 2 = z ^ l ^ (2 * (k + 1)) := fun z => by
      rw [← pow_mul, ← pow_add]; ring_nf
    rw [e1, e1] at this
    rw [pow_succ', mul_smul]; exact this

theorem torsion_exists_nsmul_eq_zero_of_supersingular [CharP κ l] (hl : l.Prime) (hFb : PadicSections.V.IsAlgebraicOverFiniteField κ) {ε : ℤˣ} {a : κ} (hS : IsSupersingularParameter l ε a) (P : Pt a) :
    ∃ n : ℕ, 0 < n ∧ n • P = 0 := by
  rcases P with _ | ⟨x, y, h⟩
  · exact ⟨1, one_pos, by simp [show (Point.zero : Pt a) = 0 from rfl]⟩
  · have : Fact l.Prime := ⟨hl⟩
    obtain ⟨M, hM1, hM⟩ := FrobeniusFixedRoots₃.cover l hFb {x, y}
    have hxM : x ^ l ^ (2 * M) = x := by rw [two_mul, pow_add, pow_mul, hM x (by simp), hM x (by simp)]
    have hyM : y ^ l ^ (2 * M) = y := by rw [two_mul, pow_add, pow_mul, hM y (by simp), hM y (by simp)]
    have hit := co_pow_smul_frobenius_iterate (L := κ) hS (.some x y h : PtL a κ) ⟨h, rfl⟩ M
    rw [hxM, hyM] at hit
    obtain ⟨h', e⟩ := hit
    set z : ℤ := ((ε : ℤ) * l) ^ M with hz
    have hzP : (z - 1) • (Point.some x y h : Pt a) = 0 := by
      rw [sub_smul, one_smul]; exact sub_eq_zero.mpr e
    have hl2 : 2 ≤ l := hl.two_le
    have hnz : z.natAbs = l ^ M := by
      rw [hz, Int.natAbs_pow, Int.natAbs_mul, Int.isUnit_iff_natAbs_eq.mp ε.isUnit, one_mul, Int.natAbs_natCast]
    have hz1 : z - 1 ≠ 0 := by
      intro e1; have : z = 1 := by linarith
      rw [this] at hnz; simp at hnz
      have : 2 ≤ l ^ M := le_trans hl2 (Nat.le_self_pow (by omega) l)
      omega
    refine ⟨(z - 1).natAbs, Int.natAbs_pos.mpr hz1, ?_⟩
    rcases Int.natAbs_eq (z - 1) with e2 | e2
    · rw [← natCast_zsmul, ← e2]; exact hzP
    · rw [← natCast_zsmul, show ((z - 1).natAbs : ℤ) = -(z - 1) by omega, neg_smul, hzP, neg_zero]

end S
end DualSystemBaseCase
end PadicSections.G.LocalCurveModels
