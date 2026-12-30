import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.FibreFrobeniusTrace.PointPairs

noncomputable section

namespace PadicSections
namespace G
namespace FibPtsChi2

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel GeoOfTrD GeoOfTrT FibPtsW FibPtsW2 FibPtsW3 FibPtsFib
  TeichmuellerIterate AlgebraMapIterate FibPtsChi Classical

section Mu
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Finite k] [CharP k p]
  (om : TeichmullerMapData k p) (hadd : IsAdditiveModMaximalIdeal om) (q : ℕ) (hq : q = Nat.card k) (n : ℕ)
  (F2 : ℕ) (hQ2 : q ^ (2 * n) = p ^ F2) (κ : ℕ) (hκ : 1 ≤ κ)

theorem pow2 (x : AlgebraicClosure k) (hx : x ^ (q ^ n) = x) : x ^ (q ^ (2 * n)) = x := by
  rw [show q ^ (2 * n) = q ^ n * q ^ n by rw [two_mul, pow_add], pow_mul, hx, hx]

theorem mu_spec (hQ : 2 ≤ q ^ n) (z : WittLevelRing om (q ^ (2 * n)) κ) (hz : z ∈ mu om q n κ) :
    truncatedWittResidueMap₂ om hadd (q ^ (2 * n)) F2 hQ2 κ hκ z ^ (q ^ n) = truncatedWittResidueMap₂ om hadd (q ^ (2 * n)) F2 hQ2 κ hκ z ∧
      z = Ideal.Quotient.mk _ (tQ om (q ^ (2 * n)) (truncatedWittResidueMap₂ om hadd (q ^ (2 * n)) F2 hQ2 κ hκ z)) := by
  obtain ⟨x0, hx0, rfl⟩ := Finset.mem_image.1 hz
  rw [Multiset.mem_toFinset, mem_nthRoots (by omega)] at hx0
  have hxq : x0 ^ (q ^ n) = x0 := by
    rw [show q ^ n = (q ^ n - 1) + 1 by omega, pow_succ, hx0, one_mul]
  rw [res_teichmullerLift_of_pow_eq_self om hadd q (2 * n) F2 hQ2 κ hκ x0 (pow2 q n x0 hxq)]
  exact ⟨hxq, rfl⟩

theorem mu_mem (hQ : 2 ≤ q ^ n) (x0 : AlgebraicClosure k) (h0 : x0 ≠ 0)
    (hx : x0 ^ (q ^ n) = x0) :
    (Ideal.Quotient.mk _ (tQ om (q ^ (2 * n)) x0) : WittLevelRing om (q ^ (2 * n)) κ) ∈ mu om q n κ := by
  refine Finset.mem_image.2 ⟨x0, ?_, rfl⟩
  rw [Multiset.mem_toFinset, mem_nthRoots (by omega)]
  apply mul_left_cancel₀ h0
  rw [← pow_succ', show q ^ n - 1 + 1 = q ^ n by omega, hx, mul_one]

include hq hadd hQ2 hκ in
theorem not_Y (Fs : Finset k) (x0 : AlgebraicClosure k) (hx0 : x0 ^ (q ^ n) = x0)
    (hF : ∀ a ∈ Fs, x0 ≠ algebraMap k _ a) :
    (Ideal.Quotient.mk _ (tQ om (q ^ (2 * n)) x0) : WittLevelRing om (q ^ (2 * n)) κ) ∉
      TeichmullerLiftedPoints om (q ^ (2 * n)) κ Fs := by
  intro h
  obtain ⟨a, ha, hza⟩ := Finset.mem_image.1 h
  have h1 := congrArg (truncatedWittResidueMap₂ om hadd (q ^ (2 * n)) F2 hQ2 κ hκ) hza
  rw [res_teichmullerLift om hadd q hq (2 * n) F2 hQ2 κ hκ a,
    res_teichmullerLift_of_pow_eq_self om hadd q (2 * n) F2 hQ2 κ hκ x0 (pow2 q n x0 hx0)] at h1
  exact hF a ha h1.symm

theorem ker_pow (hF2 : 1 ≤ F2) :
    (RingHom.ker (truncatedWittResidueMap₂ om hadd (q ^ (2 * n)) F2 hQ2 κ hκ)) ^ κ = ⊥ := by
  have e : RingHom.ker (truncatedWittResidueMap₂ om hadd (q ^ (2 * n)) F2 hQ2 κ hκ) =
      Ideal.span {(p : WittLevelRing om (q ^ (2 * n)) κ)} := by
    ext r
    rw [RingHom.mem_ker, truncatedWittResidueMap_eq_zero_iff_mem_span om hadd _ F2 hQ2 κ hF2 hκ]
  rw [e, Ideal.span_singleton_pow, truncatedWitt_prime_pow_eq_zero, Ideal.span_singleton_eq_bot.2 rfl]

end Mu

section Pair
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Finite k] [CharP k p]
  (om : TeichmullerMapData k p) (hadd : IsAdditiveModMaximalIdeal om) (q : ℕ) (hq : q = Nat.card k) (n : ℕ)
  (F2 : ℕ) (hQ2 : q ^ (2 * n) = p ^ F2) (κ : ℕ) (hκ : 1 ≤ κ) (Fs : Finset k)
  (Fb : Polynomial (Polynomial k))

def HS (Q : ℕ) : Set (LevelAdjoinRootRing om q κ Fs Fb →+* AlgebraicClosure k) :=
  {χ | (∀ a : k, χ (algebraMap (WittLevelRing om q κ) _ (Ideal.Quotient.mk _ (tk om q a))) =
      algebraMap k (AlgebraicClosure k) a) ∧
    χ (yk om q κ Fs Fb) ^ Q = χ (yk om q κ Fs Fb) ∧ χ (levelAdjoinedRoot om q κ Fs Fb) ^ Q = χ (levelAdjoinedRoot om q κ Fs Fb)}

def Psi (ev : A0k om (q ^ (2 * n)) κ Fs →+* WittLevelRing om (q ^ (2 * n)) κ)
    (x : AdjoinRoot ((LevelPolynomialLift om q κ Fs Fb).map (ev.comp (i0 om q (2 * n) κ Fs))) →ₐ[WittLevelRing om (q ^ (2 * n)) κ]
      WittLevelRing om (q ^ (2 * n)) κ) : LevelAdjoinRootRing om q κ Fs Fb →+* AlgebraicClosure k :=
  ((truncatedWittResidueMap₂ om hadd (q ^ (2 * n)) F2 hQ2 κ hκ).comp (x : _ →+* _)).comp
    (fibreSpecialization (ev.comp (i0 om q (2 * n) κ Fs)) (LevelPolynomialLift om q κ Fs Fb))

variable (ev : A0k om (q ^ (2 * n)) κ Fs →+* WittLevelRing om (q ^ (2 * n)) κ) (z : WittLevelRing om (q ^ (2 * n)) κ)
  (hz1 : ev (yA _ _) = z) (hz2 : ∀ r, ev (algebraMap _ (A0k om (q ^ (2 * n)) κ Fs) (C r)) = r)

include hz1 in
theorem Psi_y (x : AdjoinRoot ((LevelPolynomialLift om q κ Fs Fb).map (ev.comp (i0 om q (2 * n) κ Fs))) →ₐ[WittLevelRing om (q ^ (2 * n)) κ]
      WittLevelRing om (q ^ (2 * n)) κ) :
    Psi om hadd q n F2 hQ2 κ hκ Fs Fb ev x (yk om q κ Fs Fb) = truncatedWittResidueMap₂ om hadd (q ^ (2 * n)) F2 hQ2 κ hκ z := by
  unfold Psi
  rw [RingHom.comp_apply, RingHom.comp_apply]
  exact congrArg _ (pair_y om q κ (2 * n) Fs Fb ev z hz1 x)

theorem Psi_th (x : AdjoinRoot ((LevelPolynomialLift om q κ Fs Fb).map (ev.comp (i0 om q (2 * n) κ Fs))) →ₐ[WittLevelRing om (q ^ (2 * n)) κ]
      WittLevelRing om (q ^ (2 * n)) κ) :
    Psi om hadd q n F2 hQ2 κ hκ Fs Fb ev x (levelAdjoinedRoot om q κ Fs Fb) =
      truncatedWittResidueMap₂ om hadd (q ^ (2 * n)) F2 hQ2 κ hκ (x (AdjoinRoot.root _)) := by
  unfold Psi
  rw [RingHom.comp_apply, RingHom.comp_apply]
  exact congrArg (fun t => truncatedWittResidueMap₂ om hadd (q ^ (2 * n)) F2 hQ2 κ hκ (x t)) (fibreSpecialization_root _ _)

include hq hz1 hz2 in
theorem Psi_std (x : AdjoinRoot ((LevelPolynomialLift om q κ Fs Fb).map (ev.comp (i0 om q (2 * n) κ Fs))) →ₐ[WittLevelRing om (q ^ (2 * n)) κ]
      WittLevelRing om (q ^ (2 * n)) κ) (a : k) :
    Psi om hadd q n F2 hQ2 κ hκ Fs Fb ev x (algebraMap (WittLevelRing om q κ) _ (Ideal.Quotient.mk _ (tk om q a))) =
      algebraMap k _ a :=
  pair_std om hadd q hq κ hκ (2 * n) F2 hQ2 Fs Fb ev z hz1 hz2 x a

end Pair

section Main
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Finite k] [CharP k p]
  (om : TeichmullerMapData k p) (hadd : IsAdditiveModMaximalIdeal om) (q : ℕ) (hq : q = Nat.card k) (n : ℕ)
  (F2 : ℕ) (hQ2 : q ^ (2 * n) = p ^ F2) (κ : ℕ) (hκ : 1 ≤ κ) (Fs : Finset k)
  (Fb : Polynomial (Polynomial k))

theorem res_p : truncatedWittResidueMap₂ om hadd (q ^ (2 * n)) F2 hQ2 κ hκ (p : WittLevelRing om (q ^ (2 * n)) κ) = 0 := by
  have := charP_cl (p := p) (k := k)
  rw [map_natCast]
  exact CharP.cast_eq_zero _ p

variable (ev : A0k om (q ^ (2 * n)) κ Fs →+* WittLevelRing om (q ^ (2 * n)) κ) (z : WittLevelRing om (q ^ (2 * n)) κ)
  (hz1 : ev (yA _ _) = z) (hz2 : ∀ r, ev (algebraMap _ (A0k om (q ^ (2 * n)) κ Fs) (C r)) = r)
  (φz : AdjoinRoot ((LevelPolynomialLift om q κ Fs Fb).map (ev.comp (i0 om q (2 * n) κ Fs))) ≃ₐ[WittLevelRing om (q ^ (2 * n)) κ]
    AdjoinRoot ((LevelPolynomialLift om q κ Fs Fb).map (ev.comp (i0 om q (2 * n) κ Fs))))

theorem hc_alg (N : ℕ) (hc : ∃ c, φz (AdjoinRoot.root _) - AdjoinRoot.root _ ^ N =
      ((p : ℕ) : AdjoinRoot ((LevelPolynomialLift om q κ Fs Fb).map (ev.comp (i0 om q (2 * n) κ Fs)))) * c) :
    ∃ c, φz (AdjoinRoot.root _) - AdjoinRoot.root _ ^ N =
      algebraMap (WittLevelRing om (q ^ (2 * n)) κ) _ (p : WittLevelRing om (q ^ (2 * n)) κ) * c := by
  obtain ⟨c, hc⟩ := hc
  exact ⟨c, by rw [map_natCast]; exact hc⟩

include hq hz1 hz2 in
theorem Psi_mem (f : ℕ) (hQf : q ^ n = p ^ f) (hQ : 2 ≤ q ^ n) (hzmu : z ∈ mu om q n κ)
    (hc : ∃ c, φz (AdjoinRoot.root _) - AdjoinRoot.root _ ^ (p ^ f) =
      ((p : ℕ) : AdjoinRoot ((LevelPolynomialLift om q κ Fs Fb).map (ev.comp (i0 om q (2 * n) κ Fs)))) * c)
    (x : AdjoinRoot ((LevelPolynomialLift om q κ Fs Fb).map (ev.comp (i0 om q (2 * n) κ Fs))) →ₐ[WittLevelRing om (q ^ (2 * n)) κ]
      WittLevelRing om (q ^ (2 * n)) κ) (hx : x.comp φz.toAlgHom = x) :
    Psi om hadd q n F2 hQ2 κ hκ Fs Fb ev x ∈ HS om q κ Fs Fb (q ^ n) := by
  refine ⟨Psi_std om hadd q hq n F2 hQ2 κ hκ Fs Fb ev z hz1 hz2 x, ?_, ?_⟩
  · rw [Psi_y om hadd q n F2 hQ2 κ hκ Fs Fb ev z hz1 x]
    exact (mu_spec om hadd q n F2 hQ2 κ hκ hQ z hzmu).1
  · rw [Psi_th, hQf]
    exact FibPtsFix.fix_val (truncatedWittResidueMap₂ om hadd (q ^ (2 * n)) F2 hQ2 κ hκ) _ (p ^ f)
      (p : WittLevelRing om (q ^ (2 * n)) κ) (res_p om hadd q n F2 hQ2 κ hκ) φz
      (hc_alg om q n κ Fs Fb ev φz _ hc) x hx

theorem Psi_inj (hF2 : 1 ≤ F2)
    (hG' : IsUnit (aeval (AdjoinRoot.root ((LevelPolynomialLift om q κ Fs Fb).map (ev.comp (i0 om q (2 * n) κ Fs))))
      (derivative ((LevelPolynomialLift om q κ Fs Fb).map (ev.comp (i0 om q (2 * n) κ Fs))))))
    (x x' : AdjoinRoot ((LevelPolynomialLift om q κ Fs Fb).map (ev.comp (i0 om q (2 * n) κ Fs))) →ₐ[WittLevelRing om (q ^ (2 * n)) κ]
      WittLevelRing om (q ^ (2 * n)) κ)
    (h : Psi om hadd q n F2 hQ2 κ hκ Fs Fb ev x = Psi om hadd q n F2 hQ2 κ hκ Fs Fb ev x') :
    x = x' := by
  refine FibPtsFix.fix_inj (truncatedWittResidueMap₂ om hadd (q ^ (2 * n)) F2 hQ2 κ hκ) κ
    (ker_pow om hadd q n F2 hQ2 κ hκ hF2) _ hG' x x' ?_
  rw [← Psi_th, ← Psi_th, h]

end Main

section Surj
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Finite k] [CharP k p]
  (om : TeichmullerMapData k p) (hadd : IsAdditiveModMaximalIdeal om) (q : ℕ) (hq : q = Nat.card k) (n : ℕ)
  (F2 : ℕ) (hQ2 : q ^ (2 * n) = p ^ F2) (κ : ℕ) (hκ : 1 ≤ κ) (Fs : Finset k)
  (Fb : Polynomial (Polynomial k))

include hq in
theorem surj_z (hQ : 2 ≤ q ^ n) (χ : LevelAdjoinRootRing om q κ Fs Fb →+* AlgebraicClosure k)
    (hχ : χ ∈ HS om q κ Fs Fb (q ^ n)) :
    (Ideal.Quotient.mk _ (tQ om (q ^ (2 * n)) (χ (yk om q κ Fs Fb))) : WittLevelRing om (q ^ (2 * n)) κ) ∈
        mu om q n κ \ TeichmullerLiftedPoints om (q ^ (2 * n)) κ Fs ∧
      truncatedWittResidueMap₂ om hadd (q ^ (2 * n)) F2 hQ2 κ hκ
        (Ideal.Quotient.mk _ (tQ om (q ^ (2 * n)) (χ (yk om q κ Fs Fb)))) = χ (yk om q κ Fs Fb) := by
  refine ⟨Finset.mem_sdiff.2 ⟨mu_mem om q n κ hQ _ (map_yk_ne_zero om q κ Fs Fb χ) hχ.2.1,
    not_Y om hadd q hq n F2 hQ2 κ hκ Fs _ hχ.2.1 (fun a ha h => ?_)⟩, ?_⟩
  · apply map_yk_sub_tk_ne_zero om q κ Fs Fb χ a ha
    rw [hχ.1 a, h, sub_self]
  · exact res_teichmullerLift_of_pow_eq_self om hadd q (2 * n) F2 hQ2 κ hκ _ (pow2 q n _ hχ.2.1)

variable (ev : A0k om (q ^ (2 * n)) κ Fs →+* WittLevelRing om (q ^ (2 * n)) κ) (z : WittLevelRing om (q ^ (2 * n)) κ)
  (hz1 : ev (yA _ _) = z) (hz2 : ∀ r, ev (algebraMap _ (A0k om (q ^ (2 * n)) κ Fs) (C r)) = r)
  (φz : AdjoinRoot ((LevelPolynomialLift om q κ Fs Fb).map (ev.comp (i0 om q (2 * n) κ Fs))) ≃ₐ[WittLevelRing om (q ^ (2 * n)) κ]
    AdjoinRoot ((LevelPolynomialLift om q κ Fs Fb).map (ev.comp (i0 om q (2 * n) κ Fs))))

include hq hz1 hz2 in
theorem surj_x (hF2 : 1 ≤ F2) (hmon : (LevelPolynomialLift om q κ Fs Fb).Monic)
    (hder : IsUnit (aeval (AdjoinRoot.root (LevelPolynomialLift om q κ Fs Fb)) (derivative (LevelPolynomialLift om q κ Fs Fb))))
    (hG' : IsUnit (aeval (AdjoinRoot.root ((LevelPolynomialLift om q κ Fs Fb).map (ev.comp (i0 om q (2 * n) κ Fs))))
      (derivative ((LevelPolynomialLift om q κ Fs Fb).map (ev.comp (i0 om q (2 * n) κ Fs))))))
    (f : ℕ) (hQf : q ^ n = p ^ f)
    (hc : ∃ c, φz (AdjoinRoot.root _) - AdjoinRoot.root _ ^ (p ^ f) =
      ((p : ℕ) : AdjoinRoot ((LevelPolynomialLift om q κ Fs Fb).map (ev.comp (i0 om q (2 * n) κ Fs)))) * c)
    (χ : LevelAdjoinRootRing om q κ Fs Fb →+* AlgebraicClosure k) (hχ : χ ∈ HS om q κ Fs Fb (q ^ n))
    (hzres : truncatedWittResidueMap₂ om hadd (q ^ (2 * n)) F2 hQ2 κ hκ z = χ (yk om q κ Fs Fb)) :
    ∃ x : AdjoinRoot ((LevelPolynomialLift om q κ Fs Fb).map (ev.comp (i0 om q (2 * n) κ Fs))) →ₐ[WittLevelRing om (q ^ (2 * n)) κ]
        WittLevelRing om (q ^ (2 * n)) κ,
      x.comp φz.toAlgHom = x ∧ Psi om hadd q n F2 hQ2 κ hκ Fs Fb ev x = χ := by
  have hkey := eta_res om hadd q hq κ hκ (2 * n) F2 hQ2 Fs Fb ev z hz1 hz2 χ hχ.1 hzres.symm
  have hθ2 := pow2 q n _ hχ.2.2
  have hres0 := res_teichmullerLift_of_pow_eq_self om hadd q (2 * n) F2 hQ2 κ hκ _ hθ2
  set a0 : WittLevelRing om (q ^ (2 * n)) κ := Ideal.Quotient.mk _ (tQ om (q ^ (2 * n)) (χ (levelAdjoinedRoot om q κ Fs Fb)))
  have hthk : levelAdjoinedRoot om q κ Fs Fb = AdjoinRoot.root (LevelPolynomialLift om q κ Fs Fb) := rfl
  have hev : ∀ P : (A0k om q κ Fs)[X], truncatedWittResidueMap₂ om hadd (q ^ (2 * n)) F2 hQ2 κ hκ
      ((P.map (ev.comp (i0 om q (2 * n) κ Fs))).eval a0) =
        χ (P.eval₂ (AdjoinRoot.of _) (AdjoinRoot.root (LevelPolynomialLift om q κ Fs Fb))) := by
    intro P
    rw [eval_map, hom_eval₂, hkey, hres0, hom_eval₂, hthk]
  have h0 : truncatedWittResidueMap₂ om hadd (q ^ (2 * n)) F2 hQ2 κ hκ
      (((LevelPolynomialLift om q κ Fs Fb).map (ev.comp (i0 om q (2 * n) κ Fs))).eval a0) = 0 := by
    rw [hev, AdjoinRoot.eval₂_root, map_zero]
  have hd : truncatedWittResidueMap₂ om hadd (q ^ (2 * n)) F2 hQ2 κ hκ
      ((derivative ((LevelPolynomialLift om q κ Fs Fb).map (ev.comp (i0 om q (2 * n) κ Fs)))).eval a0) ≠ 0 := by
    rw [derivative_map, hev]
    have := hder.map χ
    rw [aeval_def, AdjoinRoot.algebraMap_eq] at this
    exact this.ne_zero
  have hN : truncatedWittResidueMap₂ om hadd (q ^ (2 * n)) F2 hQ2 κ hκ a0 ^ (p ^ f) =
      truncatedWittResidueMap₂ om hadd (q ^ (2 * n)) F2 hQ2 κ hκ a0 := by
    rw [hres0, ← hQf]
    exact hχ.2.2
  obtain ⟨x, hx, hxr⟩ := FibPtsFix.fix_exists (truncatedWittResidueMap₂ om hadd (q ^ (2 * n)) F2 hQ2 κ hκ) κ
    (ker_pow om hadd q n F2 hQ2 κ hκ hF2) _ hG' (p ^ f) (p : WittLevelRing om (q ^ (2 * n)) κ)
    (res_p om hadd q n F2 hQ2 κ hκ) φz (hc_alg om q n κ Fs Fb ev φz _ hc)
    (unit_of om hadd (q ^ (2 * n)) F2 hQ2 κ hF2 hκ) (hmon.map _) a0 h0 hN hd
  refine ⟨x, hx, ?_⟩
  have hc2 := charP_cl (p := p) (k := k)
  have hw := TeichmullerRingExtensionProof.teichmullerRingExtension_holds p k om q κ hq (AlgebraicClosure k) (CharP.cast_eq_zero _ p)
    ((Psi om hadd q n F2 hQ2 κ hκ Fs Fb ev x).comp (algebraMap (WittLevelRing om q κ) (LevelAdjoinRootRing om q κ Fs Fb)))
    (χ.comp (algebraMap (WittLevelRing om q κ) (LevelAdjoinRootRing om q κ Fs Fb))) (fun a => by
      rw [RingHom.comp_apply, RingHom.comp_apply,
        Psi_std om hadd q hq n F2 hQ2 κ hκ Fs Fb ev z hz1 hz2 x a, hχ.1 a])
  refine LiftedRingHomExtProof.akext_holds p k om q κ Fs Fb (AlgebraicClosure k) _ _
    (fun c => congrArg (fun g => g c) hw) ?_ ?_
  · rw [Psi_y om hadd q n F2 hQ2 κ hκ Fs Fb ev z hz1 x, hzres]
  · rw [Psi_th, hxr, hres0]

end Surj

end FibPtsChi2
end G
end PadicSections
