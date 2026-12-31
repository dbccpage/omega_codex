import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.QuadraticFormVanishing.FunctionalFamilies

namespace AbsoluteGrothendieck.DepthThreeToAllJets.QuadraticFormVanishing
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MagnusFoxCusps
open AbsoluteGrothendieck.SenOperatorOnFunctions (IsSen ac PP Pol TotalDegreeBelow TotalAndWeightOneDegreeBelow dy xt)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves (ClosedNormalSubgroupData FactorsThroughCuspQuotient KillsInterCuspSubgroup CuspQuotientBidegreeFunctionals BidegreeSpan Mon)
open AbsoluteGrothendieck.InnerNilpotentPart (HomsKillingCusps WeightHomSpan IsSurfaceGroupQuotient Bas cj)
open AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.InductionSteps (st_M)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [ClosedNormalSubgroupData F] {H0 : Subgroup (padicInertiaSubgroup p)}
  {ρ : H0 →* MulAut F} {V : Subgroup F}
variable {g : ℕ} {α β : Fin g → V}

def kl_G {ι : Type} [DecidableEq ι] (r s : ι) (e d : ι → ℂ_[p]) (n : ℕ) (t : ι) (x : ℂ_[p]) : ℂ_[p] :=
  (if t = r then e s * ((x + d s) ^ n - x ^ n) else 0) - if t = s then e r * ((x + d r) ^ n - x ^ n) else 0

theorem kl_G_add {ι : Type} [DecidableEq ι] (r s : ι) (e d : ι → ℂ_[p]) (n : ℕ) (t : ι) (x y : ℂ_[p]) :
    kl_G r s e d n t (x + y) = ∑ i ∈ Finset.range (n + 1), (n.choose i : ℂ_[p]) * x ^ i * kl_G r s e d (n - i) t y := by
  have h : ∀ c a : ℂ_[p], c * ((x + y + a) ^ n - (x + y) ^ n) =
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℂ_[p]) * x ^ i * (c * ((y + a) ^ (n - i) - y ^ (n - i))) := by
    intro c a
    rw [add_assoc, add_pow, add_pow x y, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  unfold kl_G
  split_ifs <;> simp [h, mul_sub (_ * x ^ _), Finset.sum_sub_distrib]

theorem kl_G_sum {ι : Type} [DecidableEq ι] [Fintype ι] (r s : ι) (e d : ι → ℂ_[p]) (n : ℕ) (x : ℂ_[p]) :
    ∑ t, e t * (kl_G r s e d n t (x + d t) - kl_G r s e d n t x) = 0 := by
  simp only [kl_G, mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [add_right_comm x (d r) (d s)]
  ring

omit [TopologicalSpace F] [IsTopologicalGroup F] [ClosedNormalSubgroupData F] in
theorem surface_generator_mem (r : Fin g × Bool) : gn α β r ∈ V := by
  unfold gn
  split_ifs
  exacts [(β _).2, (α _).2]

omit [IsTopologicalGroup F] in
theorem relatorPrefix_mem_abelianisationKernel (i : ℕ) : pf α β i ∈ AbelianisationKernel p V := by
  have : ∀ l : List F, (∀ x ∈ l, x ∈ AbelianisationKernel p V) → l.prod ∈ AbelianisationKernel p V := fun l => by
    induction l with
    | nil => exact fun _ => ⟨V.one_mem, fun φ hφ => padicHom_map_one₂ p hφ⟩
    | cons a l ih =>
      exact fun h => mul_mem_abelianisationKernel p (h a (by simp)) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))
  refine this _ fun x hx => ?_
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (List.mem_of_mem_take hx)
  exact commutator_mem_abelianisationKernel p (α j).2 (β j).2

theorem kl_ex (hV : IsOpenNormalOverN V) (hG : Gen p ρ V g α β) {ψ : F → ℂ_[p]} (hψ : (fun v : V => ψ v) ∈ WeightHomSpan p ρ V 0)
    (r s : Fin g × Bool) (hrs : r.1 ≠ s.1) : ∃ Φ : ℕ → F → ℂ_[p], kl_Fam ρ V ψ Φ ∧
      Φ 1 (gn α β (s.1, !s.2)) = 0 ∧ ‖Φ 1 (gn α β r)‖ = ‖ψ (gn α β (s.1, !s.2))‖ ∧
      ((∀ v ∈ V, ‖ψ v‖ ≤ 1) → ∀ n y, ‖Φ n y‖ ≤ 1) := by
  classical
  have hH := mem_hom_of_mem_weightSpace hψ
  have ha : ∀ u ∈ V, ∀ v ∈ V, ψ (u * v) = ψ u + ψ v := fun u hu v hv => hH.1.2 ⟨u, hu⟩ ⟨v, hv⟩
  have hK : ∀ u ∈ V, ∀ z ∈ AbelianisationKernel p V, ψ (u * z) = ψ u := fun u hu z hz => by
    rw [ha u hu z hz.1, show ψ z = 0 from hz.2 _ hH, add_zero]
  have hi : ∀ u ∈ V, ψ u⁻¹ = -ψ u := fun u hu => padicHom_map_inv₂ p hH ⟨u, hu⟩
  have h1 : ψ 1 = 0 := padicHom_map_one₂ p hH
  have hc : ContinuousOn ψ V := continuousOn_iff_continuous_domRestrict.2 hH.1.1
  let e : Fin g × Bool → ℂ_[p] := fun t => if t.2 then 1 else -1
  let d : Fin g × Bool → ℂ_[p] := fun t => ψ (gn α β (t.1, !t.2))
  have he : ∀ t, ‖e t‖ = 1 := fun t => by simp only [e]; split_ifs <;> simp
  choose Φ c1 c2 c3 c4 c5 c6 using fun n => hG.cr (fun t w => kl_G r s e d n t (ψ w))
    (fun t => (show Continuous (kl_G r s e d n t) by unfold kl_G; split_ifs <;> fun_prop).comp_continuousOn hc)
    (fun t w hw m hm => by rw [hK w hw m (mem_abelianisationKernel_of_mem_N p hV.2.2 hm)]) fun w hw => by
      rw [← kl_G_sum r s e d n (ψ w), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      have p1 := V.mul_mem hw (relatorPrefix_mem_abelianisationKernel (p := p) (α := α) (β := β) i).1
      have q1 := hK w hw _ (relatorPrefix_mem_abelianisationKernel (α := α) (β := β) i)
      have p2 := V.mul_mem p1 (α i).2
      beta_reduce
      rw [hK _ p1 _ (commutator_mem_abelianisationKernel p (α i).2 (β i).2), ha _ (V.mul_mem p2 (β i).2) _ (V.inv_mem (α i).2),
        ha _ p2 _ (β i).2, ha _ p1 _ (α i).2, hi _ (α i).2, q1,
        show ψ w + ψ (α i) + ψ (β i) + -ψ (α i) = ψ w + ψ (β i) by ring]
      simp [e, d, gn]
      ring
  have hcl : IsClosed (V : Set F) := V.isClosed_of_isOpen hV.2.1
  have z0 : ∀ y ∈ V, Φ 0 y = 0 := fun y hy =>
    (hG.den {y | y ∈ V ∧ Φ 0 y = 0} (hcl.inter (isClosed_eq (c1 0) continuous_const)) ⟨V.one_mem, c2 0⟩
      (fun w hw t => ⟨V.mul_mem hw.1 (surface_generator_mem t), by simpa [kl_G, hw.2] using c4 0 t w hw.1⟩)
      (fun w hw n hn => ⟨V.mul_mem hw.1 (hV.2.2 hn), (c3 0 w n hn).trans hw.2⟩) y hy).2
  have ex : ∀ n, ∀ w ∈ V, ∀ y ∈ V, Φ n (w * y) - Φ n w =
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℂ_[p]) * ψ w ^ i * Φ (n - i) y := fun n w hw y hy =>
    (hG.den {y | y ∈ V ∧ Φ n (w * y) - Φ n w =
        ∑ i ∈ Finset.range (n + 1), (n.choose i : ℂ_[p]) * ψ w ^ i * Φ (n - i) y}
      (hcl.inter (isClosed_eq (((c1 n).comp (continuous_const.mul continuous_id)).sub continuous_const)
        (continuous_finsetSum _ fun i _ => continuous_const.mul (c1 _)))) ⟨V.one_mem, by simp [c2]⟩
      (fun y hy t => ⟨V.mul_mem hy.1 (surface_generator_mem t), by
        have a1 := c4 n t _ (V.mul_mem hw hy.1)
        have a2 : ∀ m, Φ m (y * gn α β t) = Φ m y + kl_G r s e d m t (ψ y) := fun m => by
          linear_combination c4 m t y hy.1
        rw [ha w hw y hy.1, kl_G_add] at a1
        simp only [a2, mul_add, Finset.sum_add_distrib, ← mul_assoc]
        linear_combination a1 + hy.2⟩)
      (fun y hy m hm => ⟨V.mul_mem hy.1 (hV.2.2 hm), by
        simpa only [← mul_assoc, c3 _ _ m hm] using hy.2⟩) y hy).2
  have v1 : ∀ t, Φ 1 (gn α β t) = kl_G r s e d 1 t 0 := fun t => by simpa [c2, h1] using c4 1 t 1 V.one_mem
  refine ⟨Φ, ⟨hψ, fun n => ⟨⟨c1 n, c2 n, fun y => ?_⟩, c3 n⟩, z0, ex⟩, ?_, ?_, fun hb n => c6 n 1 zero_le_one ?_⟩
  · obtain ⟨v0, hv0, e0⟩ := c5 n y
    have : dy p V (Φ n) y = ∑ i ∈ Finset.range n, ((n.choose i : ℂ_[p]) * Φ (n - i) v0) • (fun v : V => ψ v) ^ i := by
      funext v
      simp only [dy, e0 v v.2, ex n v v.2 v0 hv0, Finset.sum_range_succ, Nat.sub_self, z0 v0 hv0, mul_zero, add_zero,
        Finset.sum_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (kl_mono (by
      rintro _ rfl
      exact ⟨by simpa using hi, by simp⟩) (kl_pow hψ i))
  · have n1 : (s.1, !s.2) ≠ r := fun h => hrs (congrArg Prod.fst h).symm
    have n2 : (s.1, !s.2) ≠ s := fun h => by simpa using congrArg Prod.snd h
    rw [v1, kl_G, if_neg n1, if_neg n2, sub_zero]
  · rw [v1, kl_G, if_pos rfl, if_neg fun h => hrs (congrArg Prod.fst h)]
    simp [he, d]
  · intro t w hw
    have hs : ∀ a b : ℂ_[p], ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ‖a - b‖ ≤ 1 := fun a b h h' => by
      rw [sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h (by rwa [norm_neg]))
    have hq : ∀ t, ‖e t * ((ψ w + d t) ^ n - ψ w ^ n)‖ ≤ 1 := fun t => by
      rw [norm_mul, he, one_mul, ← ha w hw _ (surface_generator_mem _)]
      refine hs _ _ ?_ ?_ <;> rw [norm_pow]
      exacts [pow_le_one₀ (norm_nonneg _) (hb _ (V.mul_mem hw (surface_generator_mem _))), pow_le_one₀ (norm_nonneg _) (hb _ hw)]
    refine hs _ _ ?_ ?_ <;> split_ifs <;> simp only [hq, norm_zero, zero_le_one]
end
end AbsoluteGrothendieck.DepthThreeToAllJets.QuadraticFormVanishing
