import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Equidistribution.DominantRestriction
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CliffordTheory.IrreducibleSubrepresentation
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CliffordTheory.CyclicExtension
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
open CompactMatrixGroups in
theorem clifford_holds : Cli := by
  intro E G _ _ _ _ H hH F d ρ hi ht hd hρ
  obtain ⟨e, σ, P₀, hσ, p0, p1⟩ := exists_irreducible_intertwiner hd (ρ.comp H.subtype)
  let κ := MulAut.conjNormal (H := H)
  let S : Subgroup G := ⟨⟨⟨{g | ∀ x, (σ (κ g x)).trace = (σ x).trace}, fun a b x => by rw [map_mul, MulAut.mul_apply, a, b]⟩, by simp⟩,
    fun {g} a x => by rw [← a]; simp⟩
  have l : H ≤ S := fun g hg x => by
    rw [show κ g x = ⟨g, hg⟩ * x * ⟨g, hg⟩⁻¹ from rfl, map_mul, trace_mul_comm, ← map_mul, inv_mul_cancel_left]
  obtain ⟨c, c1, c2, c3, c4, hS⟩ := exists_dvd_index_sup_zpowers_eq H S F hi ht l
  obtain ⟨P, h0, h, hK⟩ := exists_intertwiner_stable_sup_zpowers hσ p0 p1 (F ^ c) (c3.le (Subgroup.mem_sup_right (Subgroup.mem_zpowers _)))
  obtain ⟨P', q, h'⟩ := exists_leftInverse_intertwiner hσ hρ h0 h
  rw [c3] at hK
  have s : ∀ x : H, P' * ρ x * P = σ x := fun x => by rw [h', Matrix.mul_assoc, q, mul_one]
  have Z : ∀ g ∉ S, P' * ρ g * P = 0 := fun g hg => by
    by_contra n
    have a : ∀ x, σ (κ g x) * (P' * ρ g * P) = P' * ρ g * P * σ x := fun x => by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← h', Matrix.mul_assoc _ P, ← h, ← Matrix.mul_assoc, Matrix.mul_assoc P', Matrix.mul_assoc P' (ρ g), ← map_mul, ← map_mul]
      simp [κ]
    obtain ⟨Y, hY⟩ := exists_left_inverse_of_mulVec_injective (eq_zero_of_intertwiner_mulVec_eq_zero hσ n _ a)
    refine hg fun x => ?_
    rw [← mul_one (σ (κ g x)), ← mul_eq_one_comm.1 hY, ← mul_assoc, a, trace_mul_comm, ← mul_assoc, hY, one_mul]
  have u : ∀ i < c, ∀ j < c, F ^ i * (F ^ j)⁻¹ ∈ S → i = j := fun i a j b m => by
    rw [← zpow_natCast, ← zpow_natCast, ← _root_.zpow_sub, c2] at m
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs m (by omega)
    omega
  have π : ∑ i ∈ Finset.range c, ρ (F ^ i)⁻¹ * P * (P' * ρ (F ^ i)) = 1 := by
    refine sub_eq_zero.1 ((eq_zero_or_eq_zero_of_forall_mul_mul_eq_zero hρ ?_).resolve_right h0)
    rintro _ ⟨g, rfl⟩
    obtain ⟨j, hj, m⟩ := c4 g
    obtain ⟨τ, hτ⟩ := hK _ m
    have r : ∀ i, ρ (F ^ i)⁻¹ * P * (P' * ρ (F ^ i)) * ρ g * P = ρ (F ^ i)⁻¹ * P * (P' * ρ (F ^ i * g) * P) := fun i => by
      simp only [map_mul, Matrix.mul_assoc]
    rw [sub_mul, Matrix.sub_mul, Finset.sum_mul, Matrix.sum_mul, Finset.sum_eq_single j (fun i a n => ?_) (by simp [hj]), r, Matrix.mul_assoc P', hτ,
      ← Matrix.mul_assoc P', q, one_mul, one_mul, Matrix.mul_assoc, ← hτ, ← Matrix.mul_assoc, ← map_mul, inv_mul_cancel_left, sub_self]
    rw [r, Z _ fun m' => n (u i (Finset.mem_range.1 a) j hj (by simpa [mul_assoc] using mul_mem m' (inv_mem m))), Matrix.mul_zero]
  have tr : ∀ g, (ρ g).trace = ∑ i ∈ Finset.range c, (P' * ρ (F ^ i * g * (F ^ i)⁻¹) * P).trace := fun g => by
    rw [← one_mul (ρ g), ← π, Finset.sum_mul, trace_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_assoc, trace_mul_comm]
    simp only [map_mul, Matrix.mul_assoc]
  refine ⟨c, e, P, P', c1, ?_, q, fun g hg => ⟨?_, tr g⟩, fun g hg => ?_, ?_, fun i j hij => Fin.ext (u _ i.2 _ j.2 fun x => ?_)⟩
  · have := tr 1
    simp [q] at this
    exact_mod_cast this.symm
  · obtain ⟨τ, hτ⟩ := hK g (c3.le hg)
    rw [Matrix.mul_assoc, hτ, ← Matrix.mul_assoc P', q, one_mul]
  · rw [tr]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Z _ fun m => hg (c3.ge (by simpa [mul_assoc] using hS.conj_mem' _ m (F ^ i))), trace_zero]
  · rw [eq_top_iff, ← hσ]
    refine Submodule.span_mono ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨x, x.2, s x⟩
  · have := congrFun hij (κ (F ^ j.1)⁻¹ x)
    rw [← s, ← s]
    simpa only [κ, MulAut.conjNormal_apply, mul_assoc, inv_inv, _root_.mul_inv_rev, mul_inv_cancel_left, mul_inv_cancel, mul_one] using this
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution
