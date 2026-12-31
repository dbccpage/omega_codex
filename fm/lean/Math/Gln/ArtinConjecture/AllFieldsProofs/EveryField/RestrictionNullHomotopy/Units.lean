import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Patching
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.ConeNullhomotopicModP

theorem isUnit_natCast {R : Type} [CommRing R] {p q : ℕ} (co : Nat.Coprime q p) (nil : IsNilpotent (p : R)) : IsUnit (q : R) := by
  obtain ⟨a, b, h⟩ := (Nat.isCoprime_iff_coprime.2 co).map (Int.castRingHom R)
  simp only [eq_intCast, Int.cast_natCast] at h
  refine isUnit_of_mul_isUnit_right (x := a) ?_
  rw [show a * (q : R) = 1 - b * p by linear_combination h]
  exact ((Commute.all b (p : R)).isNilpotent_mul_left nil).isUnit_one_sub

theorem isNilpotent_prod_sub_one {R ι : Type} [CommRing R] (s : Finset ι) (f : ι → R) (h : ∀ i ∈ s, IsNilpotent (f i - 1)) :
    IsNilpotent (∏ i ∈ s, f i - 1) := by
  refine Finset.prod_induction f (fun a => IsNilpotent (a - 1)) (fun a b ha hb => ?_) (by simp) h
  rw [show a * b - 1 = a * (b - 1) + (a - 1) by ring]
  exact (Commute.all _ _).isNilpotent_add ((Commute.all a _).isNilpotent_mul_left hb) ha

theorem isUnit_geom {R : Type} [CommRing R] {p q : ℕ} (co : Nat.Coprime q p) (nil : IsNilpotent (p : R)) {z : R} (hz : IsNilpotent (z - 1)) :
    IsUnit (∑ j ∈ Finset.range q, z ^ j) := by
  have : IsNilpotent (∑ j ∈ Finset.range q, (z ^ j - 1)) := isNilpotent_sum fun j _ => by
    rw [← mul_geom_sum]; exact (Commute.all (z - 1) _).isNilpotent_mul_right hz
  rw [show ∑ j ∈ Finset.range q, z ^ j = (q : R) + ∑ j ∈ Finset.range q, (z ^ j - 1) by simp]
  exact this.isUnit_add_left_of_commute (isUnit_natCast co nil) (Commute.all _ _)

theorem isUnit_pow_sub_one {p : ℕ} [hP : Fact p.Prime] {I : Type} {R : I → Type} [∀ i, CommRing (R i)] {κ : Type} [CommRing κ]
    (g : (∀ i, R i) →+* κ) (hp : (p : κ) = 0) (nil : ∀ i, IsNilpotent (p : R i)) (χ : ∀ i, R i) (small : ∀ i, IsNilpotent (χ i - 1))
    (u : IsUnit (g χ - 1)) {n : ℕ} (hn : 0 < n) : IsUnit (g (χ ^ n - 1)) := by
  obtain ⟨k, q, hq, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hP.out.ne_one
  have co : Nat.Coprime q p := Nat.Coprime.symm (hP.out.coprime_iff_not_dvd.2 hq)
  rw [pow_mul, ← mul_geom_sum, map_mul]
  refine IsUnit.mul ?_ ((Pi.isUnit_iff.2 fun i => ?_).map g)
  · obtain ⟨r, hr⟩ := (Commute.all (g χ - 1) 1).exists_add_pow_prime_pow_eq hP.out k
    rw [hp, sub_add_cancel, one_pow] at hr
    rw [map_sub, map_pow, map_one, hr]
    simpa using u.pow (p ^ k)
  · rw [Finset.sum_apply]
    refine isUnit_geom co (nil i) ?_
    simp only [Pi.pow_apply]
    rw [← mul_geom_sum]
    exact (Commute.all (χ i - 1) _).isNilpotent_mul_right (small i)

theorem eventually_snd {P : ℕ → Prop} (h : ∀ᶠ m in ArtinSoluble.NatHyperfilter, P m) : ∀ᶠ i : ArtinAllFields.EF.Sh.StageIndex₂ in ArtinAllFields.EF.Sh.StageUltrafilter₃, P i.2 :=
  Filter.eventually_bind.2 (Filter.Eventually.of_forall fun _ => h)

end ArtinAllFieldsProofs.ConeNullhomotopicModP
