import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.RootMultiplicityStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Growth.NaturalOperators

noncomputable section
namespace ProPGrothendieck.SO.A.B
open PadicInt ProPGrothendieck.SO.C Multiplicative
theorem j2_lc {p : ℕ} [hp : Fact p.Prime] (j : ℕ) : IsLocallyConstant (toZModPow (p := p) j) := (IsLocallyConstant.iff_eventually_eq _).2 fun x =>
  Filter.mem_of_superset (Metric.closedBall_mem_nhds x (zpow_pos (Nat.cast_pos.2 hp.1.pos) (-j))) fun y m => (RingHom.sub_mem_ker_iff _).1 (by rw [ker_toZModPow, ← norm_le_pow_iff_mem_span_pow, ← dist_eq_norm]; exact m)
theorem j2_sh {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {V : Subgroup G} [V.Normal] (o : IsOpen (V : Set G)) {l f : G → ℤ_[p]} (cl : Continuous l) (hl : ∀ y ∈ V, ∀ z ∈ V, l (y * z) = l y + l z) (cf : Continuous f) (hf : ∀ y z, f (y * z) = f y + f z) {j : ℕ} (fV : ∀ v ∈ V, (p : ℤ_[p]) ^ j ∣ f v) (tr : ∀ n ∈ V, ∑ᶠ x : G ⧸ V, l (x.out⁻¹ * n * x.out) = 0) :
    ∃ Φ : G → ZMod (p ^ j), IsLocallyConstant Φ ∧ (∀ y z, Φ (y * z) = Φ y + Φ z) ∧ ∀ n ∈ V, Φ n = PadicInt.toZModPow j (∑ᶠ x : G ⧸ V, l (x.out⁻¹ * n * x.out) * f x.out) := by
  have := V.quotient_finite_of_isOpen o
  have := Fintype.ofFinite (G ⧸ V)
  have := QuotientGroup.discreteTopology o
  simp only [finsum_eq_sum_of_fintype] at tr ⊢
  obtain ⟨k, hk⟩ : ∃ k : G → G ⧸ V → G, ∀ g q, k g q = q.out⁻¹ * g * ((g : G ⧸ V)⁻¹ * q).out := ⟨_, fun _ _ => rfl⟩
  have kV : ∀ g q, k g q ∈ V := fun g q => (QuotientGroup.eq_one_iff _).1 (by simp [hk])
  have km : ∀ g h q, l (k (g * h) q) = l (k g q) + l (k h ((g : G ⧸ V)⁻¹ * q)) := fun g h q => by rw [← hl _ (kV _ _) _ (kV _ _)]; simp [hk, mul_assoc]
  have k1 : ∀ n ∈ V, ∀ q, k n q = q.out⁻¹ * n * q.out := fun n m q => by rw [hk, (QuotientGroup.eq_one_iff n).2 m, inv_one, one_mul]
  have z : ∀ g, ∑ q, l (k g q) = 0 := fun g => by
    let T : G →* Multiplicative ℤ_[p] := .mk' (fun g => ofAdd (∑ q, l (k g q))) fun g h => congrArg ofAdd (by
      simp only [km, Finset.sum_add_distrib]; exact congrArg _ (Equiv.sum_comp (Equiv.mulLeft (g : G ⧸ V)⁻¹) fun q => l (k h q)))
    exact (pow_eq_one_iff_left V.index_ne_zero_of_finite).1 ((map_pow T g _).symm.trans ((Finset.sum_congr rfl fun q _ => congrArg l (k1 _ (V.pow_index_mem g) q)).trans (tr _ (V.pow_index_mem g))))
  refine ⟨fun g => toZModPow j (∑ q, l (k g q) * f q.out), (j2_lc j).comp_continuous (continuous_finsetSum _ fun q _ => (cl.comp ?_).mul continuous_const), fun g h => ?_, fun n m => by simp only [k1 n m]⟩
  · simp only [hk]
    exact (continuous_const.mul continuous_id).mul ((continuous_of_discreteTopology (f := fun r : G ⧸ V => (r⁻¹ * q).out)).comp QuotientGroup.continuous_mk)
  beta_reduce
  rw [← map_add, ← RingHom.sub_mem_ker_iff, ker_toZModPow, Ideal.mem_span_singleton, ← Equiv.sum_comp (Equiv.mulLeft (g : G ⧸ V)⁻¹) fun q => l (k h q) * f q.out, ← sub_zero (_ - _), ← zero_mul (f g), ← z h,
    ← Equiv.sum_comp (Equiv.mulLeft (g : G ⧸ V)⁻¹) fun q => l (k h q), Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun q _ => ((fV _ (kV g q)).mul_left (-l (k h ((g : G ⧸ V)⁻¹ * q)))).trans (dvd_of_eq ?_)
  have := (hf q.out (k g q)).symm.trans ((congrArg f (by rw [hk, mul_assoc, mul_inv_cancel_left])).trans (hf g ((g : G ⧸ V)⁻¹ * q).out))
  rw [km, Equiv.coe_mulLeft]
  linear_combination -l (k h ((g : G ⧸ V)⁻¹ * q)) * this
theorem j2_lift {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {O : Subgroup Y.Q} (o : IsOpen (O : Set Y.Q)) {j : ℕ} {Φ : O → ZMod (p ^ j)} (c : IsLocallyConstant Φ) (h : ∀ y z, Φ (y * z) = Φ y + Φ z) :
    ∃ m : Y.Q → ℤ_[p], SurfaceGroupOuterActions.C.IsZeroExtendedHom O m ∧ ∀ y : O, Φ y = PadicInt.toZModPow j (m y) := by
  obtain ⟨g, x, l, s, b⟩ := exists_surface_generators_dual_basis Y o
  have : NeZero (p ^ j) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hm := Ho_of_mem_span (U := O) (sum_mem (t := Finset.univ) fun i _ => Submodule.smul_mem _ ((Φ (x i)).val : ℤ_[p]) (Submodule.subset_span (b.1 i).1))
  have e : ∀ i, toZModPow j ((∑ i, ((Φ (x i)).val : ℤ_[p]) • l i) (x i)) = Φ (x i) := fun i => by simp [show ∀ k, l k (x i) = _ from fun k => (b.1 k).2.2 i]
  refine ⟨_, hm, fun y => congrArg toAdd (DFunLike.congr_fun ((s.2.2 (Multiplicative (ZMod (p ^ j))) (.of_card (n := j) (by simp)) (fun i => ofAdd (Φ (x (.inl i)))) (fun i => ofAdd (Φ (x (.inr i)))) (by simp [rel])).unique (y₁ := .mk' (fun y => ofAdd (Φ y)) h) ⟨c, rfl, rfl⟩
    (y₂ := .mk' (fun y : O => ofAdd (toZModPow j ((∑ i, ((Φ (x i)).val : ℤ_[p]) • l i) y))) fun a d => congrArg ofAdd ((congrArg (toZModPow j) (hm.2.2 _ a.2 _ d.2)).trans (map_add _ _ _))) ⟨(j2_lc j).comp_continuous (hm.1.comp continuous_subtype_val), funext fun i => e _, funext fun i => e _⟩) y)⟩
end ProPGrothendieck.SO.A.B
