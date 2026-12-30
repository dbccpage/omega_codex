import Gln.ArtinConjecture.GaloisFields.Families.DescentComponent.Statement
import Gln.ArtinConjecture.GaloisFields.Families.FormBaseChange.PlacesBelow
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.FormPredicates
import Gln.ArtinConjecture.GaloisFields.Families.SolubleDescent.PowerRootsTransitivity
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Filter Polynomial
noncomputable section
namespace ArtinGaloisProofs.FamilyInductionStep
open ArtinGalois.Fam ArtinGalois.Fam.SubfieldDescentStep
open DworkFamily.St (Fld Ql AbsGaloisRat Gal)

theorem mid_place {K1 K2 K : Fld} [NumberField K1] [NumberField K2] [NumberField K] (h12 : K1 ≤ K2) (h2 : K2 ≤ K)
    {w' : RamanujanSelberg.Pl K} {w : RamanujanSelberg.Pl K1} {f : ℕ} (hd : LiesOverWithResidueDegree w' w f) :
    ∃ f1 f2, f = f1 * f2 ∧ LiesOverWithResidueDegree (AutomorphicTensorProduct.und h2 w') w f1 ∧ LiesOverWithResidueDegree w' (AutomorphicTensorProduct.und h2 w') f2 := by
  obtain ⟨f2, hf2⟩ := ArtinGaloisProofs.F8T_form.exists_liesOverWithResidueDegree_below h2 w'
  obtain ⟨P, hP, hP1, hP2⟩ := hd.1
  have hov : PlaceLiesAbove (AutomorphicTensorProduct.und h2 w') w := ⟨P, hP, AutomorphicTensorProduct.under_eq_placeUnder_of_under hP1, hP2⟩
  obtain ⟨f1, hf1⟩ := ArtinGaloisProofs.F8T_form.exists_liesOverWithResidueDegree_below h12 (AutomorphicTensorProduct.und h2 w')
  have hw : w = AutomorphicTensorProduct.und h12 (AutomorphicTensorProduct.und h2 w') := ArtinGaloisProofs.F8T_form.eq_placeBelow_of_liesOver h12 hov
  rw [← hw] at hf1
  refine ⟨f1, f2, ?_, hf1, hf2⟩
  have e : Ideal.absNorm w.asIdeal ^ f = Ideal.absNorm w.asIdeal ^ (f1 * f2) := by
    rw [← hd.2, hf2.2, hf1.2, pow_mul]
  have h2' : 2 ≤ Ideal.absNorm w.asIdeal := ArtinGaloisProofs.FamilyInductionBase.one_lt_norm w
  exact Nat.pow_right_injective h2' e

theorem mid_seq [CanP] {B : Base} {D : Datum B} {K1 K2 : Fld} [NumberField K1] [NumberField K2] (h1 : D.kF ≤ K1)
    (h12 : K1 ≤ K2) (h2 : K2 ≤ D.K) {w' : ℕ → RamanujanSelberg.Pl D.K} {w : ℕ → RamanujanSelberg.Pl K1} {f : ℕ} (hoff : Off D w')
    (hd : ∀ᶠ n in NatHyperfilter₂, LiesOverWithResidueDegree (w' n) (w n) f) :
    ∃ f1 f2, f = f1 * f2 ∧ Off (D.sub K2 (h1.trans h12) h2) (fun n => AutomorphicTensorProduct.und h2 (w' n)) ∧
      (∀ᶠ n in NatHyperfilter₂, LiesOverWithResidueDegree (AutomorphicTensorProduct.und h2 (w' n)) (w n) f1) ∧ ∀ᶠ n in NatHyperfilter₂, LiesOverWithResidueDegree (w' n) (AutomorphicTensorProduct.und h2 (w' n)) f2 := by
  have hS : ContainsBadPlacesAbove (D.sub K2 (h1.trans h12) h2) D := fun v' v hov hv => by
    obtain rfl := ArtinGaloisProofs.FamilyInductionBase.eq_of_over_same_field hov
    exact hv
  have hoff2 : Off (D.sub K2 (h1.trans h12) h2) (fun n => AutomorphicTensorProduct.und h2 (w' n)) := by
    filter_upwards [hoff] with n hn
    refine ArtinGaloisProofs.F8T_form.out_of (D := D.sub K2 (h1.trans h12) h2) (D' := D) hS h2 n ?_ (w' n) hn
    intro _ i v' hv'
    exact ⟨i, ArtinGaloisProofs.FamilyInductionBase.eq_of_over_same_field hv'⟩
  have hpos : ∀ᶠ n in NatHyperfilter₂, ∃ d ∈ (f.divisors : Set ℕ), LiesOverWithResidueDegree (AutomorphicTensorProduct.und h2 (w' n)) (w n) d ∧
      LiesOverWithResidueDegree (w' n) (AutomorphicTensorProduct.und h2 (w' n)) (f / d) := by
    filter_upwards [hd] with n hn
    obtain ⟨f1, f2, hf, hf1, hf2⟩ := mid_place h12 h2 hn
    have hf0 : f ≠ 0 := by
      rintro rfl
      have := hn.2
      rw [pow_zero, Ideal.absNorm_eq_one_iff] at this
      exact (w' n).isPrime.ne_top this
    refine ⟨f1, ?_, hf1, ?_⟩
    · simp only [Finset.mem_coe, Nat.mem_divisors]
      exact ⟨⟨f2, hf⟩, hf0⟩
    · have hf1' : f1 ≠ 0 := by rintro rfl; simp at hf; exact hf0 hf
      rw [hf, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hf1')]
      exact hf2
  obtain ⟨d, hdm, hdev⟩ := (Filter.hyperfilter ℕ).eventually_exists_mem_iff (Finset.finite_toSet _) |>.1 hpos
  have hdvd : d ∣ f := (Nat.mem_divisors.1 (by simpa using hdm)).1
  refine ⟨d, f / d, (Nat.mul_div_cancel' hdvd).symm, hoff2, hdev.mono fun n h => h.1, hdev.mono fun n h => h.2⟩

theorem partB2 [CanP] (hGL : GermLift) {B : Base} {D : Datum B} {c : Coef B} {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ}
    (𝓕 : FamilyThroughAnchor 𝔊 φ0) {K1 K2 : Fld} [NumberField K1] [NumberField K2] (h1 : D.kF ≤ K1) (h12 : K1 ≤ K2) (h2 : K2 ≤ D.K)
    (T2 : Cmp (D.sub K2 (h1.trans h12) h2) c) (x2 : T2.A →+* Ql B.p)
    (T : Cmp (D.sub K1 h1 (h12.trans h2)) c) (x1 : T.A →+* Ql B.p) (j : T2.A →+* T.A)
    (hfin2 : Module.Finite (WeightDiamondIwasawaAlgebra (D.sub K2 (h1.trans h12) h2) c) T2.A)
    (hinjT : Function.Injective (algebraMap (WeightDiamondIwasawaAlgebra (D.sub K1 h1 (h12.trans h2)) c) T.A))
    (hetT : ∀ (Q : Ideal T.A) [Q.IsPrime], Q = RingHom.ker x1 → Algebra.IsEtaleAt (WeightDiamondIwasawaAlgebra (D.sub K1 h1 (h12.trans h2)) c) Q)
    (hx1O : ∀ a, x1 a ∈ Oof B c.Ep)
    (hjalg : ∀ s : WeightDiamondIwasawaAlgebra D c, j (algebraMap (WeightDiamondIwasawaAlgebra (D.sub K2 (h1.trans h12) h2) c) T2.A s) =
      algebraMap (WeightDiamondIwasawaAlgebra (D.sub K1 h1 (h12.trans h2)) c) T.A s)
    (hjx : x1.comp j = x2)
    (hjpow : ∀ (w2 : ℕ → RamanujanSelberg.Pl K2) (w : ℕ → RamanujanSelberg.Pl K1) (f : ℕ), Off (D.sub K2 (h1.trans h12) h2) w2 →
      (∀ᶠ n in NatHyperfilter₂, LiesOverWithResidueDegree (w2 n) (w n) f) → PowRoots D.N f (T.H w) ((T2.H w2).map j))
    (e2 : 𝓕.A →+* T2.A) (heTwoInjective : Function.Injective e2) (he2x : x2.comp e2 = 𝓕.x0)
    (heTwoAlgebraMap : ∀ s : WeightDiamondIwasawaAlgebra D c, e2 (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.A s) = algebraMap (WeightDiamondIwasawaAlgebra (D.sub K2 (h1.trans h12) h2) c) T2.A s)
    (heTwoPow : ∀ (w' : ℕ → RamanujanSelberg.Pl D.K) (w : ℕ → RamanujanSelberg.Pl K2) (f : ℕ), Off D w' → (∀ᶠ n in NatHyperfilter₂, LiesOverWithResidueDegree (w' n) (w n) f) →
      PowRoots D.N f (T2.H w) ((𝓕.H w').map e2))
    (g2 : T2.A →+* Germ D c) (hg2 : ToGerm (D := D.sub K2 (h1.trans h12) h2) x2 g2) :
    ∃ e : 𝓕.A →+* T.A, Function.Injective e ∧ x1.comp e = 𝓕.x0 ∧
      (∀ s : WeightDiamondIwasawaAlgebra D c, e (algebraMap _ _ s) = algebraMap (WeightDiamondIwasawaAlgebra (D.sub K1 h1 (h12.trans h2)) c) _ s) ∧
      (∀ (w' : ℕ → RamanujanSelberg.Pl D.K) (w : ℕ → RamanujanSelberg.Pl K1) (f : ℕ), Off D w' → (∀ᶠ n in NatHyperfilter₂, LiesOverWithResidueDegree (w' n) (w n) f) →
        PowRoots D.N f (T.H w) ((𝓕.H w').map e)) ∧
      ∃ g1 : T.A →+* Germ D c, ToGerm (D := D.sub K1 h1 (h12.trans h2)) x1 g1 ∧ ToGerm 𝓕.x0 (g1.comp e) := by
  have hjinj : Function.Injective j := by
    have : Algebra.IsIntegral (WeightDiamondIwasawaAlgebra (D.sub K2 (h1.trans h12) h2) c) T2.A := Algebra.IsIntegral.of_finite _ _
    have := RingHom.ker_isPrime j
    have : Nontrivial (WeightDiamondIwasawaAlgebra (D.sub K2 (h1.trans h12) h2) c) := ⟨0, 1, fun h => by
      have e := congrArg (algebraMap (WeightDiamondIwasawaAlgebra (D.sub K1 h1 (h12.trans h2)) c) T.A) h
      exact zero_ne_one ((map_zero (algebraMap (WeightDiamondIwasawaAlgebra (D.sub K1 h1 (h12.trans h2)) c) T.A)).symm.trans
        (e.trans (map_one _)))⟩
    have hc : (RingHom.ker j).comap (algebraMap (WeightDiamondIwasawaAlgebra (D.sub K2 (h1.trans h12) h2) c) T2.A) = ⊥ := by
      ext s
      simp only [Ideal.mem_comap, RingHom.mem_ker, Ideal.mem_bot]
      constructor
      · intro h
        have := hjalg s
        rw [h] at this
        exact hinjT (this.symm.trans (map_zero _).symm)
      · rintro rfl; simp
    have hb := Ideal.eq_bot_of_comap_eq_bot hc
    exact (injective_iff_map_eq_zero j).2 fun a ha => by
      have : a ∈ RingHom.ker j := ha
      rw [hb] at this
      exact this
  have hx1j : ∀ a, x1 (j a) = x2 a := fun a => RingHom.congr_fun hjx a
  have hEalg : ∀ s : WeightDiamondIwasawaAlgebra D c, j (e2 (algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.A s)) =
      algebraMap (WeightDiamondIwasawaAlgebra (D.sub K1 h1 (h12.trans h2)) c) T.A s := fun s => by rw [heTwoAlgebraMap, hjalg]
  refine ⟨j.comp e2, hjinj.comp heTwoInjective, ?_, fun s => hEalg s, ?_, ?_⟩
  · rw [← RingHom.comp_assoc, hjx, he2x]
  · intro w' w f hoff hd
    obtain ⟨f1, f2, rfl, hoff2, hd1, hd2⟩ := mid_seq h1 h12 h2 hoff hd
    have := powRoots_trans j (hjpow _ w f1 hoff2 hd1) (heTwoPow w' _ f2 hoff hd2)
    rwa [Polynomial.map_map] at this
  ·
    have hmem : ∀ a, x1 a ∈ c.Ep := fun a => (Subring.mem_inf.1 (hx1O a)).1
    let x1' : T.A →+* c.Ep := x1.codRestrict c.Ep hmem
    have hx1' : ∀ a, ((x1' a : c.Ep) : Ql B.p) = x1 a := fun _ => rfl
    have hker : RingHom.ker x1' = RingHom.ker x1 := by
      ext a; simp only [RingHom.mem_ker]
      constructor
      · intro h; rw [← hx1' a, h]; rfl
      · intro h; exact Subtype.ext (by rw [hx1' a, h]; rfl)
    let s0 : WeightDiamondIwasawaAlgebra (D.sub K1 h1 (h12.trans h2)) c →+* Germ D c := g2.comp (algebraMap (WeightDiamondIwasawaAlgebra (D.sub K2 (h1.trans h12) h2) c) T2.A)
    have hs0 : ∀ r, MvPowerSeries.constantCoeff (s0 r) = x1' (algebraMap (WeightDiamondIwasawaAlgebra (D.sub K1 h1 (h12.trans h2)) c) T.A r) := by
      intro r
      apply Subtype.ext
      rw [hx1']
      show ((MvPowerSeries.constantCoeff (g2 (algebraMap (WeightDiamondIwasawaAlgebra (D.sub K2 (h1.trans h12) h2) c) T2.A r)) : c.Ep) : Ql B.p) = _
      rw [hg2.2.2.2, ← hx1j]
      exact congrArg x1 (hjalg r)
    have := RingHom.ker_isPrime x1'
    have het : Algebra.IsEtaleAt (WeightDiamondIwasawaAlgebra (D.sub K1 h1 (h12.trans h2)) c) (RingHom.ker x1') := hetT _ hker
    obtain ⟨g, hg, hgc⟩ := hGL (WeightDiamondIwasawaAlgebra (D.sub K1 h1 (h12.trans h2)) c) T.A c.Ep (Fin D.r) x1' s0 hs0 het
    have hgs : ∀ r, g (algebraMap (WeightDiamondIwasawaAlgebra (D.sub K1 h1 (h12.trans h2)) c) T.A r) =
        g2 (algebraMap (WeightDiamondIwasawaAlgebra (D.sub K2 (h1.trans h12) h2) c) T2.A r) :=
      fun r => RingHom.congr_fun hg r
    refine ⟨g, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
    · intro o; exact (hgs _).trans (hg2.1 o)
    · intro w; exact (hgs _).trans (hg2.2.1 w)
    · intro i; exact (hgs _).trans (hg2.2.2.1 i)
    · intro t; rw [hgc t]; rfl
    · intro o; exact ((congrArg g (hEalg _)).trans (hgs _)).trans (hg2.1 o)
    · intro w; exact ((congrArg g (hEalg _)).trans (hgs _)).trans (hg2.2.1 w)
    · intro i; exact ((congrArg g (hEalg _)).trans (hgs _)).trans (hg2.2.2.1 i)
    · intro t
      rw [RingHom.comp_apply, RingHom.comp_apply, hgc, hx1', hx1j]
      exact RingHom.congr_fun he2x t
end ArtinGaloisProofs.FamilyInductionStep
