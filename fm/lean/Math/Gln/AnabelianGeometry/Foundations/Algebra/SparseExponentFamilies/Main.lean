import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.KummerClasses.Structure
import Gln.AnabelianGeometry.Foundations.Algebra.SparseExponentFamilies.GroupingExponents
import Gln.AnabelianGeometry.Foundations.Algebra.SparseExponentFamilies.MaximalIndependent
import Gln.AnabelianGeometry.Foundations.Algebra.SparseExponentFamilies.CommonMultiple

namespace PadicSections
namespace G
namespace AdaptedBasisExistence

open LevelCasts SparseExponentFamily

theorem reindex {R : Type} [AddCommMonoid R] {r : ℕ} (T : Finset (Fin r)) (g : Fin r → R)
    (hg : ∀ i, i ∉ T → g i = 0) :
    ∑ i, g i = ∑ k : Fin T.card, g (T.equivFin.symm k : Fin r) := by
  rw [(Finset.sum_subset (Finset.subset_univ T) (fun i _ hi => hg i hi)).symm,
    ← Finset.sum_coe_sort T]
  exact (Equiv.sum_comp T.equivFin.symm (fun x => g x)).symm

theorem existsAdaptedBasis_gen {p q : ℕ} (hp : p.Prime) (hq : 1 ≤ q) (hpq : p ∣ q) (r : ℕ)
    (e : Fin r → Fin 3 → (n : ℕ) → ZMod (q ^ n - 1))
    (he : ∀ i w m n, 1 ≤ n → m ∣ n → ZMod.cast (e i w n) = e i w m) :
    ∃ A : KummerReductionSourceData.AdaptedBasisData q r, KummerReductionSourceData.IsAdaptedBasis p q e A := by
  classical
  obtain ⟨T, hT, hrel⟩ := MaximalIndependentRelation.max_rel q e
  obtain ⟨N', hN', hpN', m, B, hBs, hBm⟩ := RelationPPartDivision.div_all hp hq hpq e T hrel
  have hG : (fun (x : Fin r × Fin 3) n => (N' : ZMod (q ^ n - 1)) * e x.1 x.2 n -
      ∑ i, (B x.1 i : ZMod (q ^ n - 1)) * (PowModPowSubOne q n (-(m : ZMod n)) * e i x.2 n)) ∈
      SparseExponentFamilies q (Fin r × Fin 3) := by
    have hsum := AddSubgroup.sum_mem (SparseExponentFamilies q (Fin r × Fin 3))
      (t := Finset.univ) (fun i0 _ => single_mem i0 (hBm i0))
    refine congr_mem (fun n _ x => ?_) hsum
    simp only [Finset.sum_apply, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  obtain ⟨M, cc, mu, hmu, hGe⟩ := hG
  obtain ⟨J, la, C, hla, hFar, hJ⟩ := ExponentsModuloIntegers.far_merge hq M cc mu hmu
  refine ⟨⟨N', J, T.card, la,
    fun k w n => PowModPowSubOne q n (-(m : ZMod n)) * e (T.equivFin.symm k : Fin r) w n,
    fun j w i0 => C j (i0, w), fun k i0 => B i0 (T.equivFin.symm k : Fin r)⟩,
    hN', hpN', fun j a b hb hab => hla j a b hb hab, ?_, hFar, ?_, ?_⟩
  · intro k w a b hb hab
    show (ZMod.cast (PowModPowSubOne q b (-(m : ZMod b)) * e _ w b) : ZMod (q ^ a - 1)) = _
    rw [cast_mul_levels hab, cast_QP_of_dvd hq hb hab, cpt_neg_natCast m a b hb hab, he _ w a b hb hab]
  · intro kk hkk N₁ hN₁ M2 cc2 mu2 hmu2 hrel2
    let KK : Fin r → ℤ := fun i => if h : i ∈ T then kk (T.equivFin ⟨i, h⟩) else 0
    have hKKs : ∀ i, i ∉ T → KK i = 0 := by intro i hi; simp [KK, hi]
    have hKKe : ∀ k, KK (T.equivFin.symm k : Fin r) = kk k := by intro k; simp [KK]
    have hKKne : KK ≠ 0 := by
      intro h0; apply hkk; funext k; rw [← hKKe k, h0]; rfl
    apply hT KK hKKs hKKne N₁ hN₁
    have hmem0 : (fun w n => (N₁ : ZMod (q ^ n - 1)) * ∑ k, (kk k : ZMod (q ^ n - 1)) *
        (PowModPowSubOne q n (-(m : ZMod n)) * e (T.equivFin.symm k : Fin r) w n)) ∈ SparseExponentFamilies q (Fin 3) :=
      ⟨M2, cc2, mu2, hmu2, fun n hn w => hrel2 n hn w⟩
    refine congr_mem (fun n hn w => ?_) (pow_mul_mem_Sp hq m hmem0)
    have hu := QP_neg_mul_pow_eq_one hq hn m
    rw [reindex T (fun i => (KK i : ZMod (q ^ n - 1)) * e i w n)
      (fun i hi => by simp [hKKs i hi])]
    simp only [hKKe, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    linear_combination ((N₁ : ZMod (q ^ n - 1)) * (kk k : ZMod (q ^ n - 1)) *
      e (T.equivFin.symm k : Fin r) w n) * hu
  · intro n hn w i0
    have h1 := hGe n hn (i0, w)
    rw [hJ n hn (i0, w)] at h1
    simp only at h1
    rw [← h1, reindex T (fun i => (B i0 i : ZMod (q ^ n - 1)) * (PowModPowSubOne q n (-(m : ZMod n)) * e i w n))
      (fun i hi => by simp [hBs i0 i hi])]
    ring

end AdaptedBasisExistence

namespace KummerReductionSourceData

theorem existsAdaptedBasis_proof : ExistsAdaptedBasis := by
  intro p hp k _ _ _ r e he
  have : Fact p.Prime := ⟨hp⟩
  have hq : 1 ≤ Nat.card k := Nat.card_pos
  have hpq : p ∣ Nat.card k := by
    letI := Fintype.ofFinite k
    obtain ⟨n, _, hn⟩ := FiniteField.card k p
    rw [Nat.card_eq_fintype_card, hn]
    exact dvd_pow_self p (PNat.ne_zero n)
  exact AdaptedBasisExistence.existsAdaptedBasis_gen hp hq hpq r e he

end KummerReductionSourceData
end G
end PadicSections
