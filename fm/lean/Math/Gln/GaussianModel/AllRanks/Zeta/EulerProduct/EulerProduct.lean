import Gln.GaussianModel.AllRanks.Zeta.EulerProduct.TestFunctions
import Gln.GaussianModel.AllRanks.Zeta.EulerProduct.NearIdentity
import Gln.GaussianModel.AllRanks.Zeta.EulerProduct.ZetaOperator
import Gln.GaussianModel.SteinbergForms.Automorphic.StandardLFunction.Tamagawa
import Gln.GaussianModel.SteinbergForms.Automorphic.StandardLFunction.UnitaryEulerProduct

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Grand.Jacquet
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat IsRapid IsBruhat hat power norm_power continuous_power)
open SteinbergForms.Analysis.Standard (Satake Inverts euler hasProd_euler)
open scoped Classical
variable {E : Type} [Field E] [NumberField E]
variable {n : ℕ} {S : Finset (Place E)} {α : Place E → Fin n → ℂ} {F : Mat n n E → ℂ} {f : GA n E → ℂ} {z : ℂ} {v : Place E}

def factor (v : Place E) (α : Fin n → ℂ) (z : ℂ) : ℂ := ∏ i, (1 - α i * (pnorm v : ℂ) ^ (-(z - (n - 1) / 2)))

def bad (S : Finset (Place E)) (F : Mat n n E → ℂ) (f : GA n E → ℂ) (z : ℂ) : ℂ := ∫ x in unitsOff n S, power z x * F x.1 * f x ∂.haar

theorem pnorm_ne_zero (v : Place E) : (pnorm v : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (one_lt_pnorm v).ne_bot

@[fun_prop] theorem differentiable_factor (v : Place E) (α : Fin n → ℂ) : Differentiable ℂ (factor v α) :=
  .fun_finsetProd fun _ _ => (((differentiable_id.sub_const _).neg.const_cpow (.inl (pnorm_ne_zero v))).const_mul _).const_sub 1

theorem factor_ne_zero {α : Fin n → ℂ} (h : ∀ i, ‖α i‖ = 1) (l : (n - 1) / 2 < z.re) : factor v α z ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => sub_ne_zero.2 <| ne_of_apply_ne norm <| by
    rw [norm_mul, h, one_mul, norm_one, Complex.norm_natCast_cpow_of_pos (one_lt_pnorm v).pos]
    exact (Real.rpow_lt_one_of_one_lt_of_neg (one_lt_pnorm' v) (by simpa)).ne'

theorem inverts_factor [NeZero n] (v : Place E) (α : Fin n → ℂ) (z) :
    Inverts (v := v) {g | ∀ i j, ‖g.1 i j‖ ≤ 1} ((pnorm v : ℂ) ^ (-z) * α ·) (factor v α z) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 (NeZero.pos n)
  convert SteinbergForms.Analysis.Standard.inverts (v := v) ((pnorm v : ℂ) ^ (-z) * α ·) using 1
  · simp only [SteinbergForms.Analysis.Standard.mem_whole]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← mul_assoc, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity), ← Complex.cpow_nat_mul, Complex.ofReal_natCast,
    ← Complex.cpow_add _ _ (pnorm_ne_zero v), mul_comm]
  congr 3; push_cast; ring

theorem satake_power {α : Fin n → ℂ} (s : HasSatake v f α) (z x g) :
    Satake (fun a => power z (g * matrixAt v a) * f (x * (g * matrixAt v a))) ((pnorm v : ℂ) ^ (-z) * α ·) := by
  have : Satake (fun a => f (x * g * matrixAt v a)) α := ⟨fun a k m => by rw [map_mul, ← mul_assoc, s.1 k m],
    fun j a => by simpa only [map_mul, ← mul_assoc] using! congrFun ((hasSatake_iff.1 s).2 j) (x * g * matrixAt v a)⟩
  convert this.twist (z := (pnorm v : ℂ) ^ (-z)) ⟨⟨fun a => (‖a.1‖ : ℂ) ^ z, by simp⟩, by simp [Complex.mul_cpow_ofReal_nonneg]⟩ (fun ϖ u => ?_) (power z g) using 2
  · rw [power_mul, power_eq _ (matrixAt v _), detNorm_matrixAt, mul_assoc x]; rfl
  · show (‖ϖ.1‖ : ℂ) ^ z = _
    rw [norm_eq_zpow u, _root_.zpow_neg_one, Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg (by positivity), Complex.cpow_neg]; rfl

theorem ev_mul (X : Mat n n E) (g : GA n E) (i j) : ev v ((X * g.1) i j) = (X.map (ev v) * (comp v g).1) i j := RingHom.map_matrix_mul ..
theorem arch_mul (X : Mat n n E) (g : GA n E) (i j) : arch ((X * g.1) i j) = (X.map arch * (compArch g).1) i j := RingHom.map_matrix_mul ..

theorem IsUsual.mul_matrixAt (u : IsUsual S F) (o : v ∉ S) (g a) (e : comp v g = 1) :
    F (g * matrixAt v a).1 = if ∀ i j, ‖a.1 i j‖ ≤ 1 then F g.1 else 0 := by
  have (i j : Fin n) : ev v ((g * matrixAt v a).1 i j) = a.1 i j := by rw [← RamanujanBound.Cusp.comp_apply, map_mul, e, one_mul, comp_matrixAt]
  split_ifs with k
  · refine u.eq_of (fun i j => by rw [← compArch_apply, map_mul, compArch_matrixAt, mul_one, compArch_apply]) fun w => ?_
    obtain rfl | ne := eq_or_ne w v
    · exact .inr ⟨o, iff_of_true (by simpa only [this]) (mem_compact_iff.1 (e ▸ one_mem _)).1⟩
    · exact .inl fun i j => by rw [← RamanujanBound.Cusp.comp_apply, map_mul, comp_matrixAt_ne ne, mul_one, RamanujanBound.Cusp.comp_apply]
  · exact not_not.1 fun z => k (by simpa only [this] using u.whole z v o)

theorem measurableSet_compact (v) : MeasurableSet (comp v ⁻¹' maximalCompact n v : Set (GA n E)) :=
  (Bounded.isOpen_maximalCompact.preimage continuous_comp).measurableSet

variable [NeZero n] (c : IsForm S α f) (r : IsRapid F) (u : IsUsual S F) (l : n < z.re)
include c r u l

theorem integral_factor (o : v ∉ S) {U : Set (GA n E)} (m : MeasurableSet U) (inv : ∀ g a, g * matrixAt v a ∈ U ↔ g ∈ U) (g) :
    ∫ x in comp v ⁻¹' maximalCompact n v ∩ U, power z x * F x.1 * f (g * x) ∂.haar = factor v (α v) z * ∫ x in U, power z x * F x.1 * f (g * x) ∂.haar := by
  have e (U : Set (GA n E)) (m : MeasurableSet U) :
      ∫ x in U, power z x * F x.1 * f (g * x) ∂.haar = ∫ x, U.indicator (F ·.1) x * (power z x * f (g * x)) ∂.haar := by
    rw [← integral_indicator m]
    exact congrArg _ (funext fun x => by unfold Set.indicator; split_ifs <;> ring)
  rw [e _ m, e _ ((measurableSet_compact v).inter m), ← Set.indicator_indicator]
  refine (inverts_factor v (α v) z).integral comp_matrixAt (satake_power (c.satake v o) z g) (fun x a e => ?_) fun y =>
    (((c.1.integrable (integrable_power r l) ((measurable_mul_const y).const_mul g)).indicator m).mul_const (power z y)).congr (.of_forall fun x => ?_)
  · simp only [Set.indicator, inv, u.mul_matrixAt o x a e, Set.mem_ofPred_eq]
    split_ifs <;> rfl
  · simp only [Set.indicator, power_mul]
    split_ifs <;> ring

theorem integral_euler (t : ∀ v ∉ S, ∀ i, ‖α v i‖ = 1) (g) :
    ∫ x, power z x * F x.1 * f (g * x) ∂.haar = euler S α (z - (n - 1) / 2) * bad S F (fun x => f (g * x)) z := by
  have : Countable (Place E) := Set.countable_univ_iff.1 <| (Set.countable_iUnion fun k : ℕ =>
    ((Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 E) k).preimage (f := fun v : Place E => v.asIdeal) fun _ _ _ _ => IsDedekindDomain.HeightOneSpectrum.ext).countable).mono
    fun v _ => by simp
  let U (T : Finset {v // v ∉ S}) : Set (GA n E) := ⋂ v ∈ T, comp v.1 ⁻¹' maximalCompact n v.1
  have m (T) : MeasurableSet (U T) := T.measurableSet_biInter fun _ _ => measurableSet_compact _
  have e (T) : ∫ x in U T, power z x * F x.1 * f (g * x) ∂.haar = (∏ v ∈ T, factor v.1 (α v) z) * ∫ x, power z x * F x.1 * f (g * x) ∂.haar := by
    induction T using Finset.induction with
    | empty => simp [U]
    | insert v T ne ih =>
      rw [Finset.prod_insert ne, mul_assoc, ← ih, ← integral_factor c r u l v.2 (m T)]
      · simp only [U, Finset.set_biInter_insert]
      · simp only [U, Set.mem_iInter, Set.mem_preimage]
        exact fun x a => forall₂_congr fun w t => by rw [map_mul, comp_matrixAt_ne (Subtype.coe_ne_coe.2 (ne_of_mem_of_not_mem t ne)), mul_one]
  have := tendsto_setIntegral_of_antitone m (fun _ _ l => Set.biInter_subset_biInter_left l)
    ⟨∅, (c.1.integrable (integrable_power r l) (measurable_const_mul g)).integrableOn⟩
  rw [show ⋂ T, U T = unitsOff n S by rw [← Set.iInter_eq_iInter_finset]; ext; simp [mem_unitsOff]] at this
  have o : (1 : ℝ) ≤ n := Nat.one_le_cast.2 (NeZero.pos n)
  have p := Tendsto.inv₀ (hasProd_euler t (s := z - (n - 1) / 2) (by simp; linarith)) (Complex.exp_ne_zero _)
  simp only [e, Finset.prod_inv_distrib, inv_inv] at this p
  exact (inv_mul_eq_iff_eq_mul₀ (Complex.exp_ne_zero _)).1 (tendsto_nhds_unique (p.mul_const _) this)

end Grand.Jacquet
