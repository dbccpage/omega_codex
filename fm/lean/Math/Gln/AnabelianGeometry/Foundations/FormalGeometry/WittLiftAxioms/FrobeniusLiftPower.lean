import Mathlib
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftAxioms.FrobeniusCongruence
import Gln.AnabelianGeometry.Foundations.FormalGeometry.WittLiftAxioms.Reduction

noncomputable section

namespace PadicSections
namespace G
namespace GeoOfAxSiHb

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel GeoOfAxPl GeoOfAxSiHa Classical

theorem liftAlgebra_prime_pow_eq_zero {p : ℕ} [Fact p.Prime] {k : Type} [Field k] (om : TeichmullerMapData k p) (q κ : ℕ)
    (Fs : Finset k) (Fb : Polynomial (Polynomial k)) : (p : LevelAdjoinRootRing om q κ Fs Fb) ^ κ = 0 := by
  have h : ((p : WittLevelRing om q κ)) ^ κ = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : ConstructionWittRing om q) ^ κ})), ← map_pow,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  rw [← map_natCast (algebraMap (WittLevelRing om q κ) (LevelAdjoinRootRing om q κ Fs Fb)), ← map_pow, h, map_zero]

theorem alg_eq {p : ℕ} [Fact p.Prime] {k : Type} [Field k] (om : TeichmullerMapData k p) (q κ : ℕ)
    (Fs : Finset k) (Fb : Polynomial (Polynomial k)) (a : WittLevelRing om q κ) :
    AdjoinRoot.of (LevelPolynomialLift om q κ Fs Fb) (algebraMap (WittLevelRing om q κ)[X] (A0k om q κ Fs) (C a)) =
      algebraMap (WittLevelRing om q κ) (LevelAdjoinRootRing om q κ Fs Fb) a := rfl

theorem cg_zero {A : Type} [CommRing A] (p f : ℕ) (hp : p.Prime) (si : A →+* A) : IsFrobeniusCongruentModP p f si (0 : A) :=
  ⟨0, by rw [map_zero, zero_pow (pow_ne_zero _ hp.ne_zero)]; simp⟩

section lem
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] (om : TeichmullerMapData k p) {q : ℕ} [NeZero q]
  {Fs : Finset k} {Fb : Polynomial (Polynomial k)} (hf : Facts om q Fs Fb) (κ n : ℕ)

theorem l_const [Finite k] (hq : q = Nat.card k) (hqf : q = p ^ n) (a : k) :
    IsFrobeniusCongruentModP p n (LevelFrobeniusLiftData om hf κ).si (algebraMap (WittLevelRing om q κ) (LevelAdjoinRootRing om q κ Fs Fb)
      (Ideal.Quotient.mk (Ideal.span {(p : ConstructionWittRing om q) ^ κ}) (tk om q a))) := by
  apply cg_fix
  · exact Dk_si_algebraMap om hf κ _
  · have ht : tk om q a ^ (p ^ n) = tk om q a := (congrArg (tk om q a ^ ·) hqf).symm.trans
      (TeichmullerLiftPowers.tk_pow_card_eq_self om q hq a)
    rw [← map_pow (algebraMap (WittLevelRing om q κ) (LevelAdjoinRootRing om q κ Fs Fb)),
      ← map_pow (Ideal.Quotient.mk (Ideal.span {(p : ConstructionWittRing om q) ^ κ})), ht]

theorem l_y (hqf : q = p ^ n) : IsFrobeniusCongruentModP p n (LevelFrobeniusLiftData om hf κ).si (yk om q κ Fs Fb) := by
  have h : (LevelFrobeniusLiftData om hf κ).si (yk om q κ Fs Fb) = yk om q κ Fs Fb ^ q :=
    (Classical.choose_spec (hf.1 κ)).1.2.1
  exact ⟨0, by rw [h, congrArg (yk om q κ Fs Fb ^ ·) hqf]; simp⟩

theorem l_th (hqf : q = p ^ n) : IsFrobeniusCongruentModP p n (LevelFrobeniusLiftData om hf κ).si (levelAdjoinedRoot om q κ Fs Fb) := by
  obtain ⟨b, hb⟩ := (Classical.choose_spec (hf.1 κ)).1.2.2
  exact ⟨b, by rw [← congrArg (levelAdjoinedRoot om q κ Fs Fb ^ ·) hqf]; exact hb⟩

theorem l_E [Finite k] (hq : q = Nat.card k) (hqf : q = p ^ n) (hn : 1 ≤ n) :
    IsFrobeniusCongruentModP p n (LevelFrobeniusLiftData om hf κ).si (AdjoinRoot.of (LevelPolynomialLift om q κ Fs Fb)
      (algebraMap (WittLevelRing om q κ)[X] (A0k om q κ Fs) (X * ∏ a ∈ TeichmullerLiftedPoints om q κ Fs, (X - C a)))) := by
  have hpp : p.Prime := Fact.out
  rw [map_mul, map_mul, map_prod, map_prod]
  refine cg_mul p n _ (l_y om hf κ n hqf) (Finset.prod_induction _ _ (fun a b ha hb => cg_mul p n _ ha hb)
    (cg_one p n _) (fun a ha => ?_))
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp ha
  rw [map_sub, map_sub, alg_eq, sub_eq_add_neg]
  exact cg_add p n _ hpp (l_y om hf κ n hqf) (cg_neg p n _ hpp hn (l_const om hf κ n hq hqf b))

theorem latticeNeighbourCongruence_inverseProduct [Finite k] (hq : q = Nat.card k) (hqf : q = p ^ n) (hn : 1 ≤ n) :
    IsFrobeniusCongruentModP p n (LevelFrobeniusLiftData om hf κ).si (Eik om q κ Fs Fb) := by
  refine cg_inv p n _ (l_E om hf κ n hq hqf hn) ?_
  unfold Eik
  have hinv := IsLocalization.Away.mul_invSelf (S := A0k om q κ Fs) (X * ∏ a ∈ TeichmullerLiftedPoints om q κ Fs, (X - C a))
  rw [← map_mul]
  exact (congrArg (AdjoinRoot.of _) ((mul_comm _ _).trans hinv)).trans (map_one _)

theorem l_h [Finite k] (hq : q = Nat.card k) (hqf : q = p ^ n) (hn : 1 ≤ n) (P : MvPolynomial (Fin 3) k) :
    IsFrobeniusCongruentModP p n (LevelFrobeniusLiftData om hf κ).si (hk om q κ Fs Fb P) := by
  have hpp : p.Prime := Fact.out
  unfold hk
  exact Finset.sum_induction _ _ (fun a b ha hb => cg_add p n _ hpp ha hb) (cg_zero p n hpp _)
    (fun s _ => cg_mul p n _ (l_const om hf κ n hq hqf _) (cg_mul p n _ (cg_mul p n _
      (cg_pow p n _ (l_y om hf κ n hqf) _) (cg_pow p n _ (latticeNeighbourCongruence_inverseProduct om hf κ n hq hqf hn) _))
      (cg_pow p n _ (l_th om hf κ n hqf) _)))

end lem

theorem frobeniusLiftPower_holds : SiH := by
  intro p _ k _ _ _ om q _ hq Fs Fb hf κ P
  rcases Nat.eq_zero_or_pos κ with h0 | hpos
  · subst h0
    have := GeoOfAxGl.sub_zero_ring om q Fs Fb
    exact Subsingleton.elim _ _
  have hpp : p.Prime := Fact.out
  have := Fintype.ofFinite k
  obtain ⟨n, -, hcard⟩ := FiniteField.card k p
  have hqf : q = p ^ (n : ℕ) := by rw [hq, Nat.card_eq_fintype_card, hcard]
  have hf1 : 1 ≤ (n : ℕ) := n.pos
  obtain ⟨c, hc⟩ := l_h om hf κ n hq hqf hf1 P
  obtain ⟨c', hc'⟩ := PowerCongruence.power_congruence_holds (LevelAdjoinRootRing om q κ Fs Fb) p hpp
    ((LevelFrobeniusLiftData om hf κ).si (hk om q κ Fs Fb P)) (hk om q κ Fs Fb P ^ (p ^ (n : ℕ))) ⟨c, hc⟩
    ((n : ℕ) * (κ - 1) + 1) (by omega)
  have hle : κ - 1 ≤ (n : ℕ) * (κ - 1) := Nat.le_mul_of_pos_left _ hf1
  have hz : (p : LevelAdjoinRootRing om q κ Fs Fb) ^ ((n : ℕ) * (κ - 1) + 1) = 0 :=
    pow_eq_zero_of_le (by omega) (liftAlgebra_prime_pow_eq_zero om q κ Fs Fb)
  rw [hz, zero_mul, sub_eq_zero, Nat.add_sub_cancel, pow_mul, ← hqf] at hc'
  rw [map_pow, hc', ← pow_mul, ← pow_mul, Nat.mul_comm q]

end GeoOfAxSiHb
end G
end PadicSections
