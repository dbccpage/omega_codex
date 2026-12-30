import Gln.ArtinConjecture.GaloisFields.LieTheory.WeylIntegrationSymplectic.LaplacianMonomials
import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.CompactGroupPolynomials.LocalCoordinate
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.SymplecticWeylMoments

open AddMonoidAlgebra Finset MeasureTheory ArtinGalois.AW

variable {n : ℕ}

def WeightFiltrationSpan (n d : ℕ) : Submodule ℂ (grp n False → ℂ) :=
  Submodule.span ℂ {F | ∃ s : Multiset ℕ, s.sum ≤ d ∧ F = mono s}

lemma mono_mem {d : ℕ} (s : Multiset ℕ) (h : s.sum ≤ d) : mono s ∈ WeightFiltrationSpan n d := Submodule.subset_span ⟨s, h, rfl⟩

lemma Vd_le_Vd_of_le {d d' : ℕ} (h : d ≤ d') : WeightFiltrationSpan n d ≤ WeightFiltrationSpan n d' :=
  Submodule.span_mono fun _ ⟨s, hs, e⟩ => ⟨s, hs.trans h, e⟩

lemma qn_mul_mem_Vd_add {d : ℕ} (m : ℕ) {F : grp n False → ℂ} (hF : F ∈ WeightFiltrationSpan n d) :
    (fun g => qn g m) * F ∈ WeightFiltrationSpan n (d + m) := by
  induction hF using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, hs, rfl⟩ := hx
    rw [← mono_cons]; exact mono_mem _ (by simp; omega)
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx

lemma monomial_mul_qn_mem_weightFiltration {d : ℕ} (t : Multiset ℕ) (k : ℕ) (h : t.sum + k ≤ d) :
    mono t * (fun g => qn g k) ∈ WeightFiltrationSpan n d := by
  rw [show (mono t * fun g : grp n False => qn g k) = (fun g : grp n False => qn g k) * mono t from mul_comm _ _,
    ← mono_cons]
  exact mono_mem _ (by simp; omega)

lemma Gam_mono_mem (m : ℕ) (s : Multiset ℕ) : Gam (fun g => qn g m) (mono s) ∈ WeightFiltrationSpan n (m + s.sum) := by
  induction s using Multiset.induction_on with
  | empty => rw [mono_zero, Gam_const_right]; exact zero_mem _
  | cons l t ih =>
    rw [mono_cons, Gam_mul_right (smooth_symplecticPowerSum l) (smooth_mono t)]
    refine add_mem ?_ ?_
    · exact Vd_le_Vd_of_le (by simp; omega) (qn_mul_mem_Vd_add l ih)
    · rw [carreDuChamp_symplecticPowerSum]
      have e : (mono t * fun g : grp n False => -((m : ℂ) * l / 2) * (qn g (m + l) - qn g (Int.natAbs ((l : ℤ) - m)))) =
          (-((m : ℂ) * l / 2)) • (mono t * (fun g : grp n False => qn g (m + l)) -
            mono t * fun g : grp n False => qn g (Int.natAbs ((l : ℤ) - m))) := by
        funext g; simp only [Pi.mul_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
      rw [e]
      refine Submodule.smul_mem _ _ (sub_mem (monomial_mul_qn_mem_weightFiltration t _ (by simp; omega)) (monomial_mul_qn_mem_weightFiltration t _ (by simp; omega)))

lemma Lap_mono_mem (s : Multiset ℕ) : Lap (mono s) ∈ WeightFiltrationSpan n s.sum := by
  induction s using Multiset.induction_on with
  | empty => rw [mono_zero, Smooth.Lap_const]; exact zero_mem _
  | cons m t ih =>
    rw [mono_cons, (smooth_symplecticPowerSum m).Lap_mul (smooth_mono t)]
    refine add_mem (add_mem ?_ ?_) ?_
    · rw [laplacian_symplecticPowerSum]
      have e : ((fun g : grp n False => -((m : ℂ) / 2) * ∑ k ∈ range m, (qn g k * qn g (m - k) +
          qn g (Int.natAbs (((m - k : ℕ) : ℤ) - k)))) * mono t) =
          (-((m : ℂ) / 2)) • ∑ k ∈ range m, (mono (n := n) ((k : ℕ) ::ₘ (m - k : ℕ) ::ₘ t) +
            mono (Int.natAbs (((m - k : ℕ) : ℤ) - k) ::ₘ t)) := by
        funext g; simp only [Pi.mul_apply, Pi.smul_apply, Finset.sum_apply, Pi.add_apply, smul_eq_mul, mono,
          Multiset.map_cons, Multiset.prod_cons]
        rw [mul_assoc, Finset.sum_mul]
        exact congrArg _ (Finset.sum_congr rfl fun k _ => by ring)
      rw [e]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k hk => add_mem (mono_mem _ ?_) (mono_mem _ ?_))
      · have := Finset.mem_range.1 hk; simp; omega
      · have := Finset.mem_range.1 hk; simp; omega
    · exact Vd_le_Vd_of_le (by simp; omega) (qn_mul_mem_Vd_add m ih)
    · have := Gam_mono_mem (n := n) m t
      have h2 : (2 : grp n False → ℂ) * Gam (fun g => qn g m) (mono t) = (2 : ℂ) • Gam (fun g => qn g m) (mono t) := by
        funext g; simp
      rw [h2]; exact Submodule.smul_mem _ _ (Vd_le_Vd_of_le (by simp) this)

lemma smooth_of_mem {d : ℕ} {F : grp n False → ℂ} (hF : F ∈ WeightFiltrationSpan n d) : Smooth F := by
  induction hF using Submodule.span_induction with
  | mem x hx => obtain ⟨s, _, rfl⟩ := hx; exact smooth_mono s
  | zero =>
    have e : (0 : grp n False → ℂ) = fun _ => (0 : ℂ) := rfl
    rw [e]; exact Smooth.const 0
  | add x y _ _ hx hy => exact hx.add hy
  | smul c x _ hx => exact hx.smul c

lemma Lap_mem {d : ℕ} {F : grp n False → ℂ} (hF : F ∈ WeightFiltrationSpan n d) : Lap F ∈ WeightFiltrationSpan n d := by
  induction hF using Submodule.span_induction with
  | mem x hx => obtain ⟨s, hs, rfl⟩ := hx; exact Vd_le_Vd_of_le hs (Lap_mono_mem s)
  | zero =>
    have := Smooth.Lap_const (n := n) 0
    have e : (0 : grp n False → ℂ) = fun _ => 0 := rfl
    rw [e, this]; exact zero_mem _
  | add x y hx' hy' hx hy => rw [(smooth_of_mem hx').Lap_add (smooth_of_mem hy')]; exact add_mem hx hy
  | smul c x hx' hx => rw [(smooth_of_mem hx').Lap_smul c]; exact Submodule.smul_mem _ c hx

end ArtinGaloisProofs.SymplecticWeylMoments
