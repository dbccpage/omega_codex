import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.UnramifiedSelfTwist.RootsOfUnityExtension
set_option autoImplicit false
open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory
noncomputable section
namespace ArtinGaloisProofs.a5_e2d

theorem withZero_pow_left_injective {n : ℕ} (hn : 0 < n) {s t : WithZero (Multiplicative ℤ)} (hs : s ≠ 0) (ht : t ≠ 0)
    (h : s ^ n = t ^ n) : s = t := by
  obtain ⟨s', rfl⟩ := WithZero.ne_zero_iff_exists.1 hs
  obtain ⟨t', rfl⟩ := WithZero.ne_zero_iff_exists.1 ht
  rw [← WithZero.coe_pow, ← WithZero.coe_pow, WithZero.coe_inj] at h
  have h2 := congrArg Multiplicative.toAdd h
  rw [toAdd_pow, toAdd_pow, nsmul_eq_mul, nsmul_eq_mul] at h2
  have h3 : Multiplicative.toAdd s' = Multiplicative.toAdd t' :=
    mul_left_cancel₀ (by exact_mod_cast hn.ne') h2
  rw [WithZero.coe_inj]; exact h3

theorem val_ext {x y : Pt} {n : ℕ} (hn : 0 < n) (le : x.IsLocalExtension y) (yx : y.W ≤ x.W)
    (hd : ∀ g ∈ y.W, deg x.k x.P g = n * deg y.k y.P g) {f : x.K →+* y.K} (hf : x.IsExt y f)
    (hfin : (letI := f.toAlgebra; Module.finrank x.K y.K) = n) (a : x.K) : Valued.v (f a) = Valued.v a := by
  have R := LocalCoefficients.Loc.WeilGroupRankOne.rc
  have hnm : ∀ b : y.K, b ≠ 0 → Valued.v (x.nm y b) = Valued.v b ^ n := by
    intro b hb
    obtain ⟨w', hw'⟩ := R.surj y (Units.mk0 b hb)
    have e1 := R.norm x y le ⟨w', yx w'.2⟩ w' rfl
    have e2 : (weilReciprocityMap y w' : y.K) = b := by rw [hw']; rfl
    rw [e2] at e1
    rw [← e1, R.val, ← e2, R.val, hd _ w'.2, ← WithZero.exp_nsmul, nsmul_eq_mul]
  have hnmf : x.nm y (f a) = a ^ n := by
    have ex : ∃ f, x.IsExt y f := ⟨f, hf⟩
    have hc : ex.choose = f := (R.ext x y le).unique ex.choose_spec hf
    unfold Pt.nm
    rw [dif_pos ex]
    rw [hc]
    let _ := f.toAlgebra
    rw [← hfin]
    exact Algebra.norm_algebraMap a
  rcases eq_or_ne a 0 with ha | ha
  · subst ha; simp
  have hfa : f a ≠ 0 := (map_ne_zero f).2 ha
  refine withZero_pow_left_injective hn ((Valuation.ne_zero_iff _).2 hfa) ((Valuation.ne_zero_iff _).2 ha) ?_
  rw [← hnm _ hfa, hnmf, map_pow]

theorem relIdx (x y : Pt) {n : ℕ}
    (mem : ∀ g ∈ x.W, g ∈ y.W ↔ (n : ℤ) ∣ deg x.k x.P g) : y.W.relIndex x.W = n := by
  have W := LocalCoefficients.Loc.WeilGroupRankOne.weil
  let D : x.W →* Multiplicative ℤ :=
    { toFun := fun g => Multiplicative.ofAdd (deg x.k x.P g)
      map_one' := by
        have h := W.mul x 1 (one_mem _) 1 (one_mem _)
        rw [mul_one] at h
        show Multiplicative.ofAdd (deg x.k x.P 1) = 1
        rw [show deg x.k x.P 1 = 0 by linarith]; rfl
      map_mul' := fun a b => by
        show Multiplicative.ofAdd (deg x.k x.P (a * b)) = _
        rw [W.mul x a a.2 b b.2, ofAdd_add] }
  have hs : Function.Surjective D := by
    intro t
    obtain ⟨p1, p2, -⟩ := W.phi x
    refine ⟨⟨Phi x.k x.P, p1⟩ ^ (-(Multiplicative.toAdd t)), ?_⟩
    rw [map_zpow]
    show Multiplicative.ofAdd (deg x.k x.P (Phi x.k x.P)) ^ _ = t
    rw [p2, ← ofAdd_zsmul]; simp
  let K : Subgroup (Multiplicative ℤ) := AddSubgroup.toSubgroup (AddSubgroup.zmultiples (n : ℤ))
  have e : y.W.subgroupOf x.W = K.comap D := by
    ext g
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_comap, mem g g.2]
    show _ ↔ Multiplicative.toAdd (D g) ∈ AddSubgroup.zmultiples (n : ℤ)
    rw [Int.mem_zmultiples_iff]; rfl
  rw [Subgroup.relIndex, e, Subgroup.index_comap_of_surjective K hs]
  show (AddSubgroup.toSubgroup (AddSubgroup.zmultiples (n : ℤ))).index = n
  rw [AddSubgroup.index_toSubgroup, Int.index_zmultiples]; simp

end ArtinGaloisProofs.a5_e2d
