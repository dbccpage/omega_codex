import Gln.GaussianModel.Cohomology.Variety.Smooth
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.SerreTheorems
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.FlatBaseChange

namespace RamanujanBound.Variety
open Filter

variable {k : Type} [CommRing k] {X : Variety k} {h : X.G}

theorem Polarises.eventually_veryAmple [X.Projective] (hh : X.Polarises h) : ∀ᶠ n : ℕ in atTop, X.VeryAmple (n • h) := by
  filter_upwards [hh.eventually_pow_deg, eventually_forall_ge_atTop.2 (hh.eventually_good X.O 0), eventually_ne_atTop 0] with n a b c
  exact ⟨hh.nsmul c, fun p => (a _ p.ne').symm, fun {m} p => by simpa [mul_smul] using b (m * n) (Nat.le_mul_of_pos_left _ p)⟩

variable (X) in
theorem exists_veryAmple [X.Projective] : ∃ h, X.VeryAmple h :=
  have ⟨_, hh⟩ := Projective.exists_polarises (X := X)
  ⟨_, hh.eventually_veryAmple.exists.choose_spec⟩

namespace VeryAmple

theorem nsmul (hh : X.VeryAmple h) {n : ℕ} (hn : 0 < n) : X.VeryAmple (n • h) :=
  ⟨hh.polarises.nsmul hn.ne', fun p => by rw [smul_smul, hh.deg_eq (Nat.mul_pos p hn), hh.deg_eq hn, pow_mul'],
    fun p => by rw [smul_smul]; exact hh.good (Nat.mul_pos p hn)⟩

theorem add_self (hh : X.VeryAmple h) : X.VeryAmple (h + h) := two_nsmul h ▸ hh.nsmul two_pos

theorem generated (hh : X.VeryAmple h) : X.Generated h := fun x => by
  obtain ⟨n, g, p⟩ := (hh.polarises.ample.generated.and (eventually_gt_atTop 0)).exists
  obtain ⟨a, m, ha⟩ := g x
  by_contra c
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  rw [hh.deg_eq p, pow_succ] at m
  exact ha ((Submodule.mul_le (P := x.ideal.restrictScalars k)).2 (fun _ _ b hb => x.ideal.mul_mem_left _ (by_contra fun n => c ⟨b, hb, n⟩)) m)

theorem extend (hh : X.VeryAmple h) (K : Type) [CommRing K] [Algebra k K] [Module.Flat k K] : (X.extend K).VeryAmple h := by
  refine ⟨hh.polarises.extend K, fun {n} p => ?_, fun p => (X.extends_O K).good (hh.good p)⟩
  change (X.deg (n • h)).baseChange K = (X.deg h).baseChange K ^ n
  have e (S : Submodule k X.A) : S.baseChange K = .span K (Algebra.TensorProduct.includeRight (R := k) (A := K) '' S) := S.baseChange_eq_span K
  rw [hh.deg_eq p, Submodule.pow_eq_span_pow_set, Submodule.baseChange_span, e, Submodule.span_pow, ← Set.image_pow]
  rfl

end VeryAmple

variable (X) in
theorem exists_span_deg [X.Projective] (g : X.G) : ∃ (n : ℕ) (s : Fin n → X.A), Submodule.span k (.range s) = X.deg g :=
  Submodule.fg_iff_exists_fin_generating_family.1 (X.fg_deg g)

end RamanujanBound.Variety
