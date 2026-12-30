import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.GenericPoint
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.PolarDivisors.PullbackExistence
import Gln.AnabelianGeometry.Foundations.EllipticCurves.JacobianHomomorphisms.ComapPlace
noncomputable section
open Classical
namespace PadicSections.G.SupersingularCorrespondenceTorsion
open PadicSections.B PadicSections.G.LocalCurveModels PadicSections.G.ComapPlaceValuation

section Tor
variable {l : ℕ} {κ : Type} [Field κ] {a : κ} {ε : ℤˣ}

theorem eq_zero_of_prime_smul_eq_zero_of_supersingular (hSs : IsSupersingularParameter l ε a) (P : Pt a) (hP : l • P = 0) : P = 0 := by
  cases P with
  | zero => rfl
  | some x y h =>
    exfalso
    have hCo : HasAffineCoordinates₂ (WeierstrassCurve.Affine.Point.some x y h : PtL a κ) x y := ⟨h, rfl⟩
    obtain ⟨h', e'⟩ := hSs.2.2 κ _ x y hCo
    have h0 : (((ε : ℤ) * l) • (WeierstrassCurve.Affine.Point.some x y h : Pt a)) = 0 := by
      rw [mul_zsmul, natCast_zsmul, hP, zsmul_zero]
    exact WeierstrassCurve.Affine.Point.some_ne_zero h' (e'.symm.trans h0)

theorem eq_zero_of_prime_pow_smul_eq_zero_of_supersingular (hSs : IsSupersingularParameter l ε a) : ∀ (r : ℕ) (P : Pt a), l ^ r • P = 0 → P = 0 := by
  intro r
  induction r with
  | zero => intro P h; simpa using h
  | succ r ih =>
    intro P h
    apply eq_zero_of_prime_smul_eq_zero_of_supersingular hSs
    apply ih
    rw [smul_smul, ← pow_succ]; exact h

end Tor

theorem inv_mod {l p : ℕ} (hl : l.Prime) (hp : p.Prime) (hpl : p ≠ l) (r n : ℕ) :
    ∃ m : ℤ, ∀ {G : Type} [AddCommGroup G] (Y : G), p ^ n • Y = 0 → (m * l ^ r : ℤ) • Y = Y := by
  have hcop : Nat.Coprime (l ^ r) (p ^ n) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hl hp).2 (Ne.symm hpl))
  have hb := Nat.gcd_eq_gcd_ab (l ^ r) (p ^ n)
  rw [hcop] at hb
  refine ⟨Nat.gcdA (l ^ r) (p ^ n), fun Y hY => ?_⟩
  have e1 : (Nat.gcdA (l ^ r) (p ^ n) * l ^ r : ℤ) = 1 - (p ^ n : ℕ) * Nat.gcdB (l ^ r) (p ^ n) := by
    push_cast at hb ⊢; linarith
  rw [e1, sub_zsmul, one_zsmul, mul_comm, mul_zsmul, natCast_zsmul, hY, zsmul_zero]; simp

theorem z4 (hTR : H.SupersingularPointTraceStatement) (hE2 : E2) (hIz : H.PointMapFibreStatement) (hBase : PadicSections.V.CurveBasicProperties.{0})
    {l p n : ℕ} [Fact p.Prime] {κ F L : Type} [Field κ] [IsAlgClosed κ] [Field F] [Field L] [Algebra κ F] [Algebra κ L]
    {a : κ} {ε : ℤˣ} (hl : l.Prime) (hch : CharP κ l) (hpl : p ≠ l) (hFF : IsFunField κ F) (hFL : IsFunField κ L)
    (hSs : IsSupersingularParameter l ε a) (u0 : PtL a L) (X : L) (hX : X ∉ Set.range (algebraMap κ L))
    (hpupl : ∀ P, pu a u0 (pl a u0 P) = P)
    (φ : AddCommGroup.primaryComponent (Pic κ F) p →+ Pt a)
    (hZK : ∃ (r : ℕ) (E : Fin r → Type) (_ : ∀ i, Field (E i)) (_ : ∀ i, Algebra κ (E i)),
        (∀ i, IsFunField κ (E i)) ∧ ∃ (a' : ∀ i, F →ₐ[κ] E i) (b : ∀ i, L →ₐ[κ] E i) (c : Fin r → ℤ),
          ∀ (x : AddCommGroup.primaryComponent (Pic κ F) p) (D : HDiv κ F) (D' : ∀ i, HDiv κ (E i))
            (D'' : Fin r → HDiv κ L), p ^ n • x = 0 → x.1 = QuotientAddGroup.mk D →
            (∀ i, ZarhinThetaJacobians.IsDivisorPullback₂ (a' i) D (D' i) ∧ ZarhinThetaJacobians.IsDivisorPushforward (b i) (D' i) (D'' i)) →
            ((pl a u0).comp φ) x = QuotientAddGroup.mk (∑ i, c i • D'' i)) :
    ∃ u : PtL a F, ∀ x : AddCommGroup.primaryComponent (Pic κ F) p, p ^ n • x = 0 → φ x = pu a u x.1 := by
  have hp : p.Prime := Fact.out
  have hOk : IsLegendreParameter a := hSs.1
  obtain ⟨r, E, hfE, haE, hEF, a', b, c, hmain⟩ := hZK
  letI : ∀ i, Field (E i) := hfE
  letI : ∀ i, Algebra κ (E i) := haE
  choose R W hW using fun i => hTR l κ F (E i) a ε (a' i) (H.mp a (b i) u0) hl hch hFF (hEF i) hSs
  choose M hM using fun i => inv_mod hl hp hpl (R i) n
  refine ⟨∑ i, (c i * M i) • W i, fun x hx => ?_⟩
  have hadd : ∀ u v : PtL a F, pu a (u + v) = pu a u + pu a v := fun u v => (hE2 κ F a hFF hOk u).2.1 v
  let Hpu : PtL a F →+ (Pic κ F →+ Pt a) := AddMonoidHom.mk' (pu a) hadd
  have hPuF : ∀ w : PtL a F, LocalCurveModels.IsPointPushforward a w (pu a w) := fun w => (hE2 κ F a hFF hOk w).1
  have hPuL : LocalCurveModels.IsPointPushforward a u0 (pu a u0) := (hE2 κ L a hFL hOk u0).1
  have hPuE : ∀ i, LocalCurveModels.IsPointPushforward a (H.mp a (b i) u0) (pu a (H.mp a (b i) u0)) := fun i =>
    (hE2 κ (E i) a (hEF i) hOk (H.mp a (b i) u0)).1
  obtain ⟨D, hD⟩ := QuotientAddGroup.mk_surjective x.1
  choose P hP using fun i (V : HPlace κ F) => ZarhinThetaJacobians.exists_divisor_pullback κ F (E i) hFF (hEF i) (a' i) (Finsupp.single V 1)
  let D' : ∀ i, HDiv κ (E i) := fun i => D.sum fun V n => n • P i V
  have hD' : ∀ i, ZarhinThetaJacobians.IsDivisorPullback₂ (a' i) D (D' i) := fun i => pu_finsupp_sum_of_single (P i) (hP i) D
  have hdeg : ∀ i (Wp : HPlace κ (E i)), Wp.deg = 1 := fun i => (hBase κ (E i) (hEF i)).2.2.2.2.2.1
  let π : ∀ i, HPlace κ (E i) → HPlace κ L := fun i Wp =>
    ⟨Wp.1.comap (b i).toRingHom, fun c' => by
        change (b i) (algebraMap κ L c') ∈ Wp.1
        rw [AlgHom.commutes]; exact Wp.2.1 c',
      comap_ne_top (b i) Wp (hdeg i Wp) X hX⟩
  let D'' : Fin r → HDiv κ L := fun i => (D' i).sum fun Wp n => Finsupp.single (π i Wp) n
  have hPh : ∀ i, ZarhinThetaJacobians.IsDivisorPushforward (b i) (D' i) (D'' i) := by
    intro i V
    simp only [D'', Finsupp.sum, Finsupp.finsetSum_apply, Finsupp.single_apply]
    refine Finset.sum_congr rfl fun Wp _ => ?_
    have : (π i Wp = V) ↔ Wp.1.comap (b i).toRingHom = V.1 := Subtype.ext_iff
    by_cases h : π i Wp = V
    · rw [if_pos h, if_pos (this.1 h)]
    · rw [if_neg h, if_neg (fun h' => h (this.2 h'))]
  have hmk := hmain x D D' D'' hx hD.symm (fun i => ⟨hD' i, hPh i⟩)
  have hφ : φ x = ∑ i, c i • pu a u0 (QuotientAddGroup.mk (D'' i)) := by
    rw [← hpupl (φ x)]
    change pu a u0 (((pl a u0).comp φ) x) = _
    rw [hmk, QuotientAddGroup.mk_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [QuotientAddGroup.mk_zsmul, map_zsmul]
  have hY : ∀ i, pu a u0 (QuotientAddGroup.mk (D'' i)) = pu a (H.mp a (b i) u0) (QuotientAddGroup.mk (D' i)) := by
    intro i
    rw [pu_mk_eq_sum_smul_vp hPuL, pu_mk_eq_sum_smul_vp (hPuE i)]
    simp only [D'']
    rw [Finsupp.sum_sum_index (h := fun Q (n : ℤ) => n • vp a u0 Q) (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
    refine Finsupp.sum_congr fun Wp _ => ?_
    rw [Finsupp.sum_single_index (h := fun Q (n : ℤ) => n • vp a u0 Q) (zero_smul _ _)]
    congr 1
    exact ((hIz κ L a hFL hOk u0).2.2 (E i) (b i)).2 (π i Wp) Wp rfl |>.symm
  have hlY : ∀ i, l ^ R i • pu a (H.mp a (b i) u0) (QuotientAddGroup.mk (D' i)) = pu a (W i) x.1 := by
    intro i
    rw [← hD, pu_mk_eq_sum_smul_vp (hPuF (W i))]
    have hG : ∀ Z : HDiv κ (E i), pu a (H.mp a (b i) u0) (QuotientAddGroup.mk Z) =
        ((pu a (H.mp a (b i) u0)).comp (QuotientAddGroup.mk' (Prin κ (E i)))) Z := fun Z => rfl
    show l ^ R i • pu a (H.mp a (b i) u0) (QuotientAddGroup.mk (D.sum fun V n => n • P i V)) = _
    rw [hG, map_finsuppSum, Finsupp.smul_sum]
    refine Finsupp.sum_congr fun V _ => ?_
    rw [map_zsmul, hW i V (P i V) (hP i V), smul_comm]
    rfl
  have hxv : p ^ n • x.1 = 0 := by
    have := congrArg Subtype.val hx
    simpa using this
  have htor : ∀ i, p ^ n • pu a (W i) x.1 = 0 := by
    intro i
    rw [← map_nsmul, hxv, map_zero]
  have hYt : ∀ i, p ^ n • pu a u0 (QuotientAddGroup.mk (D'' i)) = 0 := by
    intro i
    apply eq_zero_of_prime_pow_smul_eq_zero_of_supersingular hSs (R i)
    rw [smul_comm, hY i, hlY i, htor i]
  have hsum : pu a (∑ i, (c i * M i) • W i) = ∑ i, (c i * M i) • pu a (W i) := by
    change Hpu (∑ i, (c i * M i) • W i) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul]; rfl
  rw [hφ, hsum, AddMonoidHom.finset_sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [AddMonoidHom.smul_apply, ← hlY i, ← hY i, mul_zsmul]
  congr 1
  have key := hM i (pu a u0 (QuotientAddGroup.mk (D'' i))) (hYt i)
  conv_lhs => rw [← key]
  rw [mul_zsmul, ← Nat.cast_pow, natCast_zsmul]

end PadicSections.G.SupersingularCorrespondenceTorsion
