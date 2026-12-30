import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.FibreFrobeniusTrace.TeichmuellerValue

noncomputable section

namespace PadicSections
namespace G
namespace FibPtsSum

open Polynomial KummerReductionSourceData TruncatedWittModel StableImageTrace WittFunctionFieldModel GeoOfTrD GeoOfTrT FibPtsW FibPtsW2 FibPtsW3 FibPtsFib
  FibPtsFib2 TeichmuellerIterate AlgebraMapIterate FibPtsChi FibPtsChi2 FibPtsVal Classical

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [Finite k] [CharP k p]
  (om : TeichmullerMapData k p) (hadd : IsAdditiveModMaximalIdeal om) (q : ℕ) [NeZero q] (hq : q = Nat.card k) (n : ℕ)
  (F2 : ℕ) (hQ2 : q ^ (2 * n) = p ^ F2) (κ : ℕ) (hκ : 1 ≤ κ) (Fs : Finset k)
  (Fb : Polynomial (Polynomial k)) {I : Type} [Fintype I] (hP : I → MvPolynomial (Fin 3) k)
  (hf : Facts om q Fs Fb) (w : List (I → Fin q))

def TeichmullerValueOfRingHom (χ : LevelAdjoinRootRing om q κ Fs Fb →+* AlgebraicClosure k) : WittLevelRing om (q ^ (2 * n)) κ :=
  Ideal.Quotient.mk _ (tQ om (q ^ (2 * n))
    ((χ (hk om q κ Fs Fb (∏ i, hP i ^ ModelConstruction.xw w i))) ^ (q ^ (κ - 1))))

theorem finite_hom (ev : A0k om (q ^ (2 * n)) κ Fs →+* WittLevelRing om (q ^ (2 * n)) κ)
    (hmon : (LevelPolynomialLift om q κ Fs Fb).Monic) (hQ22 : 2 ≤ q ^ (2 * n)) :
    Finite (AdjoinRoot ((LevelPolynomialLift om q κ Fs Fb).map (ev.comp (i0 om q (2 * n) κ Fs))) →ₐ[WittLevelRing om (q ^ (2 * n)) κ]
      WittLevelRing om (q ^ (2 * n)) κ) := by
  have h1 : Finite (WittLevelRing om (q ^ (2 * n)) κ) := TeichmullerFiniteGenerators.finite_teichmullerRing_truncation om (q ^ (2 * n)) hQ22 κ
  have h2 := finite_B (ev.comp (i0 om q (2 * n) κ Fs)) (LevelPolynomialLift om q κ Fs Fb) hmon
  exact Finite.of_injective _ DFunLike.coe_injective

variable (ev : A0k om (q ^ (2 * n)) κ Fs →+* WittLevelRing om (q ^ (2 * n)) κ) (z : WittLevelRing om (q ^ (2 * n)) κ)
  (hz1 : ev (yA _ _) = z) (hz2 : ∀ r, ev (algebraMap _ (A0k om (q ^ (2 * n)) κ Fs) (C r)) = r)
  (φz : AdjoinRoot ((LevelPolynomialLift om q κ Fs Fb).map (ev.comp (i0 om q (2 * n) κ Fs))) ≃ₐ[WittLevelRing om (q ^ (2 * n)) κ]
    AdjoinRoot ((LevelPolynomialLift om q κ Fs Fb).map (ev.comp (i0 om q (2 * n) κ Fs))))

include hq hz1 hz2 in
theorem bij_z (hF2 : 1 ≤ F2) (hmon : (LevelPolynomialLift om q κ Fs Fb).Monic)
    (hder : IsUnit (aeval (AdjoinRoot.root (LevelPolynomialLift om q κ Fs Fb)) (derivative (LevelPolynomialLift om q κ Fs Fb))))
    (hG' : IsUnit (aeval (AdjoinRoot.root ((LevelPolynomialLift om q κ Fs Fb).map (ev.comp (i0 om q (2 * n) κ Fs))))
      (derivative ((LevelPolynomialLift om q κ Fs Fb).map (ev.comp (i0 om q (2 * n) κ Fs))))))
    (f : ℕ) (hQf : q ^ n = p ^ f) (hQ : 2 ≤ q ^ n) (hzmu : z ∈ mu om q n κ)
    (hc : ∃ c, φz (AdjoinRoot.root _) - AdjoinRoot.root _ ^ (p ^ f) =
      ((p : ℕ) : AdjoinRoot ((LevelPolynomialLift om q κ Fs Fb).map (ev.comp (i0 om q (2 * n) κ Fs)))) * c) :
    Set.BijOn (Psi om hadd q n F2 hQ2 κ hκ Fs Fb ev)
      {x | x.comp φz.toAlgHom = x}
      {χ | χ ∈ HS om q κ Fs Fb (q ^ n) ∧
        χ (yk om q κ Fs Fb) = truncatedWittResidueMap₂ om hadd (q ^ (2 * n)) F2 hQ2 κ hκ z} := by
  refine ⟨fun x hx => ⟨Psi_mem om hadd q hq n F2 hQ2 κ hκ Fs Fb ev z hz1 hz2 φz f hQf hQ hzmu hc x hx,
    Psi_y om hadd q n F2 hQ2 κ hκ Fs Fb ev z hz1 x⟩, fun x _ x' _ h =>
    Psi_inj om hadd q n F2 hQ2 κ hκ Fs Fb ev hF2 hG' x x' h, fun χ hχ => ?_⟩
  obtain ⟨x, hx, hxχ⟩ := surj_x om hadd q hq n F2 hQ2 κ hκ Fs Fb ev z hz1 hz2 φz hF2 hmon hder hG' f hQf
    hc χ hχ.1 hχ.2.symm
  exact ⟨x, hx, hxχ⟩

include hq hz1 hz2 in
theorem sum_z (hF2 : 1 ≤ F2) (hmon : (LevelPolynomialLift om q κ Fs Fb).Monic)
    (hder : IsUnit (aeval (AdjoinRoot.root (LevelPolynomialLift om q κ Fs Fb)) (derivative (LevelPolynomialLift om q κ Fs Fb))))
    (hG' : IsUnit (aeval (AdjoinRoot.root ((LevelPolynomialLift om q κ Fs Fb).map (ev.comp (i0 om q (2 * n) κ Fs))))
      (derivative ((LevelPolynomialLift om q κ Fs Fb).map (ev.comp (i0 om q (2 * n) κ Fs))))))
    (f : ℕ) (hQf : q ^ n = p ^ f) (hQ : 2 ≤ q ^ n) (hzmu : z ∈ mu om q n κ)
    (hc : ∃ c, φz (AdjoinRoot.root _) - AdjoinRoot.root _ ^ (p ^ f) =
      ((p : ℕ) : AdjoinRoot ((LevelPolynomialLift om q κ Fs Fb).map (ev.comp (i0 om q (2 * n) κ Fs)))) * c) :
    ∑ᶠ x ∈ {x : AdjoinRoot ((LevelPolynomialLift om q κ Fs Fb).map (ev.comp (i0 om q (2 * n) κ Fs))) →ₐ[WittLevelRing om (q ^ (2 * n)) κ]
        WittLevelRing om (q ^ (2 * n)) κ | x.comp φz.toAlgHom = x},
      x (fibreSpecialization (ev.comp (i0 om q (2 * n) κ Fs)) (LevelPolynomialLift om q κ Fs Fb) (bw hP hf κ w)) =
    ∑ᶠ χ ∈ {χ | χ ∈ HS om q κ Fs Fb (q ^ n) ∧
        χ (yk om q κ Fs Fb) = truncatedWittResidueMap₂ om hadd (q ^ (2 * n)) F2 hQ2 κ hκ z},
      TeichmullerValueOfRingHom om q n κ Fs Fb hP w χ :=
  finsum_mem_eq_of_bijOn _ (bij_z om hadd q hq n F2 hQ2 κ hκ Fs Fb ev z hz1 hz2 φz hF2 hmon hder hG'
    f hQf hQ hzmu hc)
    (fun x _ => val_eq om hadd q hq n F2 hQ2 κ hκ Fs Fb ev z hz1 hz2 hF2 hP hf w x)


include hq hadd hQ2 hκ in
theorem sum_all (hF2 : 1 ≤ F2) (hmon : (LevelPolynomialLift om q κ Fs Fb).Monic)
    (hder : IsUnit (aeval (AdjoinRoot.root (LevelPolynomialLift om q κ Fs Fb)) (derivative (LevelPolynomialLift om q κ Fs Fb))))
    (f : ℕ) (hQf : q ^ n = p ^ f) (hQ : 2 ≤ q ^ n) (hQ22 : 2 ≤ q ^ (2 * n))
    (ev : WittLevelRing om (q ^ (2 * n)) κ → (A0k om (q ^ (2 * n)) κ Fs →+* WittLevelRing om (q ^ (2 * n)) κ))
    (hev : ∀ z ∈ mu om q n κ \ TeichmullerLiftedPoints om (q ^ (2 * n)) κ Fs,
      ev z (yA _ _) = z ∧ ∀ r, ev z (algebraMap _ (A0k om (q ^ (2 * n)) κ Fs) (C r)) = r)
    (φ : ∀ z, AdjoinRoot ((LevelPolynomialLift om q κ Fs Fb).map ((ev z).comp (i0 om q (2 * n) κ Fs))) ≃ₐ[WittLevelRing om (q ^ (2 * n)) κ]
      AdjoinRoot ((LevelPolynomialLift om q κ Fs Fb).map ((ev z).comp (i0 om q (2 * n) κ Fs))))
    (hG' : ∀ z ∈ mu om q n κ \ TeichmullerLiftedPoints om (q ^ (2 * n)) κ Fs,
      IsUnit (aeval (AdjoinRoot.root ((LevelPolynomialLift om q κ Fs Fb).map ((ev z).comp (i0 om q (2 * n) κ Fs))))
      (derivative ((LevelPolynomialLift om q κ Fs Fb).map ((ev z).comp (i0 om q (2 * n) κ Fs))))))
    (hc : ∀ z ∈ mu om q n κ \ TeichmullerLiftedPoints om (q ^ (2 * n)) κ Fs,
      ∃ c, φ z (AdjoinRoot.root _) - AdjoinRoot.root _ ^ (p ^ f) =
        ((p : ℕ) : AdjoinRoot ((LevelPolynomialLift om q κ Fs Fb).map ((ev z).comp (i0 om q (2 * n) κ Fs)))) * c) :
    ∑ z ∈ mu om q n κ \ TeichmullerLiftedPoints om (q ^ (2 * n)) κ Fs,
      ∑ᶠ x ∈ {x : AdjoinRoot ((LevelPolynomialLift om q κ Fs Fb).map ((ev z).comp (i0 om q (2 * n) κ Fs))) →ₐ[WittLevelRing om (q ^ (2 * n)) κ]
          WittLevelRing om (q ^ (2 * n)) κ | x.comp (φ z).toAlgHom = x},
        x (fibreSpecialization ((ev z).comp (i0 om q (2 * n) κ Fs)) (LevelPolynomialLift om q κ Fs Fb) (bw hP hf κ w)) =
    ∑ᶠ χ ∈ HS om q κ Fs Fb (q ^ n), TeichmullerValueOfRingHom om q n κ Fs Fb hP w χ := by
  set S := mu om q n κ \ TeichmullerLiftedPoints om (q ^ (2 * n)) κ Fs with hS
  let T : WittLevelRing om (q ^ (2 * n)) κ → Set (LevelAdjoinRootRing om q κ Fs Fb →+* AlgebraicClosure k) := fun z =>
    {χ | χ ∈ HS om q κ Fs Fb (q ^ n) ∧ χ (yk om q κ Fs Fb) = truncatedWittResidueMap₂ om hadd (q ^ (2 * n)) F2 hQ2 κ hκ z}
  have hmu : ∀ z ∈ S, z ∈ mu om q n κ := fun z hz => (Finset.mem_sdiff.1 hz).1
  rw [Finset.sum_congr rfl (fun z hz => sum_z om hadd q hq n F2 hQ2 κ hκ Fs Fb hP hf w (ev z) z
    (hev z hz).1 (hev z hz).2 (φ z) hF2 hmon hder (hG' z hz) f hQf hQ (hmu z hz) (hc z hz))]
  have hfin : ∀ z ∈ (S : Set _), (T z).Finite := by
    intro z hz
    have hb := bij_z om hadd q hq n F2 hQ2 κ hκ Fs Fb (ev z) z (hev z hz).1 (hev z hz).2 (φ z) hF2
      hmon hder (hG' z hz) f hQf hQ (hmu z hz) (hc z hz)
    have := finite_hom om q n κ Fs Fb (ev z) hmon hQ22
    have h3 := (Set.toFinite {x : AdjoinRoot ((LevelPolynomialLift om q κ Fs Fb).map ((ev z).comp (i0 om q (2 * n) κ Fs))) →ₐ[WittLevelRing om (q ^ (2 * n)) κ]
          WittLevelRing om (q ^ (2 * n)) κ | x.comp (φ z).toAlgHom = x}).image
      (Psi om hadd q n F2 hQ2 κ hκ Fs Fb (ev z))
    rw [hb.image_eq] at h3
    exact h3
  have hdisj : (S : Set (WittLevelRing om (q ^ (2 * n)) κ)).PairwiseDisjoint T := by
    intro z hz z' hz' hne
    refine Set.disjoint_left.2 (fun χ h1 h2 => hne ?_)
    have e : truncatedWittResidueMap₂ om hadd (q ^ (2 * n)) F2 hQ2 κ hκ z = truncatedWittResidueMap₂ om hadd (q ^ (2 * n)) F2 hQ2 κ hκ z' := by
      rw [← h1.2, h2.2]
    rw [(mu_spec om hadd q n F2 hQ2 κ hκ hQ z (hmu z hz)).2,
      (mu_spec om hadd q n F2 hQ2 κ hκ hQ z' (hmu z' hz')).2, e]
  have hU : (⋃ z ∈ (S : Set (WittLevelRing om (q ^ (2 * n)) κ)), T z) = HS om q κ Fs Fb (q ^ n) := by
    ext χ
    simp only [Set.mem_iUnion, Finset.mem_coe]
    constructor
    · rintro ⟨z, _, h⟩
      exact h.1
    · intro hχ
      obtain ⟨h1, h2⟩ := surj_z om hadd q hq n F2 hQ2 κ hκ Fs Fb hQ χ hχ
      exact ⟨_, h1, hχ, h2.symm⟩
  rw [← finsum_mem_coe_finset]
  conv_rhs => rw [← hU]
  rw [finsum_mem_biUnion hdisj S.finite_toSet hfin]

end FibPtsSum
end G
end PadicSections
