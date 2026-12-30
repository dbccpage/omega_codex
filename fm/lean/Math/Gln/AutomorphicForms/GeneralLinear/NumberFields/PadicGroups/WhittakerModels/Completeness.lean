import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorrespondence.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.WhittakerModels.InvariantInnerProduct
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.WhittakerModels.CuspFormFamily
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.WhittakerModels.CuspidalApproximation
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField Filter Complex RamanujanSelberg Matrix
open scoped Topology

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.Local GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant)
open GeneralLinearForms.Deligne (Weil IsArtinMap Constants)

namespace WhittakerModelCompleteness
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.Pairs
open scoped Classical

theorem shorten {X : Type} (x : X) (f : X →₀ ℂ) (h : f x = 1) : ∃ η : ℂ, ((Finsupp.single x (1 : ℂ) + η • f).sum fun _ z => ‖z‖ ^ 2) < 1 := by
  have hx : x ∈ f.support := Finsupp.mem_support_iff.2 (h.trans_ne one_ne_zero)
  have r0 : 0 ≤ ∑ y ∈ f.support.erase x, ‖f y‖ ^ 2 := by positivity
  generalize hr : ∑ y ∈ f.support.erase x, ‖f y‖ ^ 2 = r at r0
  refine ⟨(-(1 + r)⁻¹ : ℝ), ?_⟩
  rw [Finsupp.sum_of_support_subset _ (Finsupp.support_add.trans (Finset.union_subset (Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 hx)) Finsupp.support_smul)) _ (by simp),
    ← Finset.add_sum_erase _ _ hx, Finset.sum_congr rfl fun y hy => by
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hy), zero_add, Finsupp.smul_apply, norm_smul, mul_pow],
    ← Finset.mul_sum, hr, Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.smul_apply, h, smul_eq_mul, mul_one, ← ofReal_one, ← ofReal_add]
  simp only [norm_real, Real.norm_eq_abs, sq_abs]
  rw [show (1 + -(1 + r)⁻¹) ^ 2 + (-(1 + r)⁻¹) ^ 2 * r = 1 - (1 + r)⁻¹ by field_simp; ring]
  exact sub_lt_self _ (by positivity)

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {L : Place v} {n : ℕ}
theorem howe (L : Place v) (n : ℕ) {t : kv v} (ht : t ≠ 0) : ∃ ν : GLv v n →₀ ℂ, (∀ w, Left L.ψ w → IsCongruenceRightInvariant v t w → act ν w 1 = w 1) ∧
    ∀ A : Space L n, A.Regular → ∀ w ∈ A.W, IsCongruenceRightInvariant v t w → w 1 = 0 → act ν w = 0 := by
  obtain ⟨ε, ε0, hε⟩ := s_howe K v L n t ht
  obtain ⟨c, e, sc, he⟩ := L.exists_scale ε0
  obtain ⟨ν, hν⟩ := hε c e sc he
  refine ⟨ν, fun w a b => (hν w a b).1, fun A hA w hw b w1 => (s_form L).kirillov n A hA _ (A.move w hw ν) fun g hg => by_contra fun h0 => ?_⟩
  obtain ⟨h1, h2⟩ := hν w (A.whittaker w hw).1.1 b
  have M := (Main.Top.reductionTheory_matrix_holds (kv v) n).qs (n - 1)
  have hc : RankinSelbergDefinitions.IsUnipotentFromRow (n - 1) (torus n c) := fun i j hi _ => by
    simp only [torus, dg, diagonal_apply, Nat.sub_eq_zero_of_le hi, pow_zero, Units.val_one]
  have h3 : act ν w (torus n c * ((torus n c)⁻¹ * g * torus n c) * (torus n c)⁻¹) ≠ 0 := by simpa [mul_assoc] using h0
  obtain ⟨u, hu, k, hk, e⟩ := (s_mirabolic K v L n c e _ sc h2).1 _ (Or.inl (M.2.1 _ _ (M.2.1 _ _ (M.2.2 _ hc) hg) hc)) h3
  refine h3 (e ▸ (h2.right _ k hk).trans (mul_eq_zero_of_right _ ((h2.left u 1 hu).trans ?_)))
  simp only [mul_one, mul_inv_cancel, h1, w1, mul_zero]
end WhittakerModelCompleteness

open GeneralLinearForms.Pairs in
theorem s_complete [Footing] {K : Type} [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Pairs.Place v} {R : Family} (H : Setting t L R) : St_complete t L R := by
  intro n hn e ν hν w hw hs
  obtain ⟨s, s0, hl⟩ := exists_smoothOfLevel_act ν e.2.1
  obtain ⟨μ, keep, kill⟩ := WhittakerModelCompleteness.howe L n s0
  obtain ⟨ρ, hρ⟩ := act_act' μ ν
  rw [← keep _ (hw.act ν) (hl w hs), ← hρ]
  let U := congr v n e.1
  have h0 : ρ.mapDomain (QuotientGroup.mk (s := U)) = 0 := by
    refine Finsupp.ext fun y => by_contra fun hy => ?_
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    let α := (ρ.mapDomain (QuotientGroup.mk (s := U)) g)⁻¹ • ρ.mapDomain (g⁻¹ * ·)
    obtain ⟨η, hη⟩ := WhittakerModelCompleteness.shorten ((1 : GLv v n) : _ ⧸ U) (α.mapDomain QuotientGroup.mk) (by
      rw [Finsupp.mapDomain_smul, Finsupp.smul_apply, ← Finsupp.mapDomain_comp, show QuotientGroup.mk (s := U) ∘ (g⁻¹ * ·) = (g⁻¹ • ·) ∘ QuotientGroup.mk from rfl, Finsupp.mapDomain_comp,
        ← inv_mul_cancel g]
      exact (congrArg _ (Finsupp.mapDomain_apply_of_injective (MulAction.injective g⁻¹) _ (g : _ ⧸ U))).trans (inv_mul_cancel₀ hy))
    obtain ⟨M, hM, x, hx, xs, x1, x2⟩ := s_near H n hn e {Finsupp.single 1 1 + η • α} 1 ⟨U, Finsupp.single (1 : GLv v n) 1, rfl, fun κ hκ y => by
      have : κ • ((1 : GLv v n) : _ ⧸ U) = (1 : GLv v n) := QuotientGroup.eq.2 (by simpa using hκ)
      rw [← Finsupp.single_apply_left (MulAction.injective κ) _ y, this], by
      rw [Finset.sum_singleton, Finsupp.sum_single_index (by simp), norm_one, one_pow, one_mul]
      refine lt_of_eq_of_lt (congrArg (Finsupp.sum · _) ?_) hη
      rw [← Finsupp.mapDomain_smul, ← Finsupp.mapDomain_single (f := QuotientGroup.mk) (a := 1) (b := 1), ← Finsupp.mapDomain_add]
      exact Finsupp.sum_congr fun g _ => by simp⟩
    obtain ⟨β, c, a, -, eq⟩ := (s_cusp H).1 n n le_rfl M hM M hM
    have z := (hρ x).trans (kill M.toSpace ⟨β, c, a, eq⟩ _ (M.move x hx ν) (hl x xs) (hν M hM x hx xs))
    have : act (Finsupp.single 1 1 + η • α) x = x := funext fun h => by
      have : act (ρ.mapDomain (g⁻¹ * ·)) x h = 0 := by simp only [act_mapDomain, ← mul_assoc]; exact congrFun z (h * g⁻¹)
      simp [α, act_add, act_smul, act_single, this]
    rw [Finset.sum_singleton, this, x1] at x2
    exact x2.false
  have := Finsupp.sum_mapDomain_index (f := QuotientGroup.mk (s := U)) (s := ρ) (h := fun y a => a * w y.out) (by simp) (by simp [add_mul])
  rw [h0, Finsupp.sum_zero_index] at this
  refine (Finsupp.sum_congr fun g _ => ?_).trans this.symm
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul U g
  rw [hk, one_mul, smoothOfLevel_iff.1 hs k k.2]

end GeneralLinearForms.LocalBijection
