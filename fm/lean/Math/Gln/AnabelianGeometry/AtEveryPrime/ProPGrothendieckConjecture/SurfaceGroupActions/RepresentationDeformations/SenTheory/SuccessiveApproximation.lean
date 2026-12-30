import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SenTheory.SuccessiveApproximation


noncomputable section

namespace ProPGrothendieck.SurfaceGroupOuterActions.C
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter NormedSpace Polynomial
open scoped Topology
variable {p : ℕ} [hp : Fact p.Prime]

theorem exists_cyclotomicChar_eq_one_add_atEveryPrime (T : Subgroup (padicInertiaSubgroup p)) (h : ¬ p ∣ T.index) : ∃ γ : T, (cH γ : ℤ_[p]) = 1 + p ^ 2 := by
  have hd := Subgroup.index_map_dvd T (f := inertiaCyclotomicChar p) (AbsoluteGrothendieck.FreeProPHodgeTateWeights.inertiaCyclotomicChar_surjective p)
  set e := (T.map (inertiaCyclotomicChar p)).index with he
  have h1 : ‖(e : ℤ_[p])‖ = 1 := PadicInt.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd hp.out).2 fun h' => h (h'.trans hd))
  have e0 : e ≠ 0 := by rintro h'; simp [h'] at h1
  let F : ℤ_[p][X] := (Polynomial.X : ℤ_[p][X]) ^ e - Polynomial.C (1 + p ^ 2 : ℤ_[p])
  have F1 : ∀ z : ℤ_[p], aeval z F = z ^ e - (1 + p ^ 2) := fun z => by rw [map_sub, map_pow, aeval_X, aeval_C]; rfl
  have F2 : ‖aeval (1 : ℤ_[p]) F.derivative‖ = 1 := by
    rw [derivative_sub, derivative_C, derivative_X_pow, sub_zero, map_mul, map_pow, aeval_X, aeval_C, one_pow, mul_one]; exact h1
  obtain ⟨z, hz, hz1, -⟩ := hensels_lemma (p := p) (F := F) (a := 1) (by
    rw [F1, F2]
    simpa using inv_lt_one_of_one_lt₀ (one_lt_pow₀ (show (1 : ℝ) < p by exact_mod_cast hp.out.one_lt) two_ne_zero))
  have hz' : z ^ e = 1 + p ^ 2 := sub_eq_zero.1 ((F1 z).symm.trans hz)
  have hu : IsUnit z := by
    rw [PadicInt.isUnit_iff]
    have : ‖z - 1‖ < 1 := F2 ▸ hz1
    have h2 := PadicInt.norm_add_eq_max_of_ne (q := z - 1) (r := 1) (by simpa using this.ne)
    simpa [this.le] using h2
  obtain ⟨s, hs, e⟩ := (T.map (inertiaCyclotomicChar p)).pow_index_mem hu.unit
  exact ⟨⟨s, hs⟩, by simp [cH, e, ← he, hz']⟩

end ProPGrothendieck.SurfaceGroupOuterActions.C
