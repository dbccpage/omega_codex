import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.PlaneSpectralNorm.BaseField
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.LeafRestriction.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.ComponentLemmas

namespace AbsoluteGrothendieck.ConstantClassPlane.Norm
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.ConstantClassPlane.Rho AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA
noncomputable section

section Gen
variable {p : ℕ} [Fact p.Prime] {K : Type} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] [CharZero K]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G K] (S : W4Base p K G)

theorem exists_normalForm_of_mem_levelRing (F : Subfield K) (hF : ∀ t i, S.lin t i ∈ F) (n : ℕ) (Z : Finset (padicRationalSpace p S.h))
    (hZ : ∀ a ∈ S.lat n, ∃ c ∈ Z, a - c ∈ S.T) {x : S.Ainf} (hx : x ∈ S.A n F) :
    ∃ u : padicRationalSpace p S.h → S.PS, (∀ a, u a ∈ S.PolydiscTateAlgebra F) ∧ x = ∑ a ∈ Z, S.mono a (u a) := by
  classical
  obtain ⟨t, f, ht, hf, rfl⟩ := exists_eq_sum_finset_mono S n F hx
  clear hx
  induction t using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, fun _ => zero_mem _, by simp [mono_zero₂]⟩
  | insert a t ha ih =>
    obtain ⟨u, hu, heq⟩ := ih fun c hc => ht c (Finset.mem_insert_of_mem hc)
    obtain ⟨c, hc, hac⟩ := hZ a (ht a (Finset.mem_insert_self a t))
    have he : S.expLin (S.lin (a - c)) ∈ S.PolydiscTateAlgebra F := by
      refine Subring.mem_inf.2 ⟨exp_restricted S
        (aedeca_closure_le S (AddSubgroup.subset_closure hac)), fun I => ?_⟩
      rw [aedeca_coeff_expLin]
      exact prod_mem fun i _ => div_mem (pow_mem (hF _ i) _) (natCast_mem F _)
    have hm : S.mono a (f a) = S.mono c (f a * S.expLin (S.lin (a - c))) := by
      have := mono_add_T S hac c (f a)
      rwa [add_sub_cancel] at this
    refine ⟨fun b => (if b = c then f a * S.expLin (S.lin (a - c)) else 0) + u b, fun b => ?_, ?_⟩
    · refine add_mem ?_ (hu b)
      split_ifs
      · exact mul_mem (hf a) he
      · exact zero_mem _
    · rw [Finset.sum_insert ha, heq, hm]
      simp only [mono_add₂, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single c]
      · rw [if_pos rfl]
      · intro b _ hb
        rw [if_neg hb, mono_zero₂]
      · intro h; exact absurd hc h

theorem gnorm_eq_norm_mul_norm (hD : S.sDom) (a : padicRationalSpace p S.h) : S.gnorm a = ‖S.vr‖ * ‖S.be a‖ := by
  apply le_antisymm
  · refine gnorm_le_of_forall_le S fun i => ?_
    refine Fin.cases le_rfl (fun l => hD a l) i
  · exact gnorm_term_le S a 0
end Gen

variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {M : Mod X} {z : Pt M} (s : Src z) (n : ℕ)

theorem lin_mem_baseGaussField (t : padicRationalSpace p s.S.h) (i : Fin s.S.g) : s.S.lin t i ∈ baseGaussField s := by
  refine Fin.cases ?_ (fun l => mem_baseGaussField_of_mem_leafConstants s (s.S.up_mem l t)) i
  show s.S.be t ∈ baseGaussField s
  exact sum_mem fun j _ => mul_mem (mem_baseGaussField_of_mem_leafConstants s (s.S.c_mem j t)) (ta_mem_baseGaussField s j)

theorem scaledLatticeVector_sub₃ (a b : M.B) : scaledLatticeVector₄ s n (a - b) = scaledLatticeVector₄ s n a - scaledLatticeVector₄ s n b := by
  ext i
  simp [scaledLatticeVector₄, toV, mul_sub]

theorem scaledLatticeVector_zero : scaledLatticeVector₄ s n 0 = 0 := by
  ext i
  simp [scaledLatticeVector₄, toV]

theorem scaledLatticeVector_mem_lattice₃ (b : M.B) : scaledLatticeVector₄ s n b ∈ s.S.lat n := by
  intro i
  show ‖((p ^ n : ℕ) : ℚ_[p])⁻¹ * ((b (Fin.cast s.O.hh i) : ℤ_[p]) : ℚ_[p])‖ ≤ _
  rw [norm_mul, norm_inv, Nat.cast_pow, norm_pow, Padic.norm_p, inv_pow, inv_inv]
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)

theorem scaledLatticeVector_mem_iff_levelSublattice (H : Subgroup s.Γ) (bp : s.BaseProperties₂ H) (b : M.B) :
    scaledLatticeVector₄ s n b ∈ s.S.T ↔ (s.pb H bp).InLevelSublattice n b := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have ht : ‖firstGaussVariable₂ s‖ = 1 := norm_gaussVariable_eq_one₃ s _
  show s.S.gnorm _ < _ ↔ (p : ℝ) ^ n * ‖s.S.vr‖ * ‖s.β b‖ < _
  rw [gnorm_eq_norm_mul_norm s.S s.hD, beta_eq_scaledLatticeVector₂ s n, norm_mul, norm_mul, norm_pow, s.G.norm_p, ht]
  have : (p : ℝ) ^ n * ‖s.S.vr‖ * ((p : ℝ)⁻¹ ^ n * 1 * ‖s.S.be (scaledLatticeVector₄ s n b)‖) =
      ‖s.S.vr‖ * ‖s.S.be (scaledLatticeVector₄ s n b)‖ := by
    rw [inv_pow]; field_simp
  rw [this]

end
end AbsoluteGrothendieck.ConstantClassPlane.Norm
