import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Layers.GoodLayers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PolynomialFunctions.FirstOrderApproximation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Assembly.Part01

noncomputable section
namespace ProPGrothendieck.IR
open Filter Matrix IsUltrametricDist ProPGrothendieck.SurfaceGroupOuterActions.C
open ProPGrothendieck.SurfaceGroupOuterActions (Fr ActionLogarithm an_holds₂ cb)
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {G : Subgroup X.E} {O : Subgroup X.Q}
variable (O) in
def continuousEvPTwo : Submodule ℂ_[p] C(X.Q, ℂ_[p]) := (SurfaceGroupOuterActions.evP O 2).comap (ContinuousMap.coeFnLinearMap ℂ_[p])
variable (s : IsOpenActionStableSubgroup O)
def actionOnContinuousEvPTwo : X.E →* (continuousEvPTwo O →L[ℂ_[p]] continuousEvPTwo O) where
  toFun e := LinearMap.mkContinuous ⟨⟨fun f => ⟨f.1.comp ⟨X.κ e⁻¹, continuous_kappa_apply₅ _⟩, show SurfaceGroupOuterActions.IsKilledByAugmentationPower O 2 (f.1 ∘ X.κ e⁻¹) from ⟨f.1.continuous.comp (continuous_kappa_apply₅ _), fun l u v => by
    rw [iteratedDifference_comp_mulAut, (show SurfaceGroupOuterActions.IsKilledByAugmentationPower O 2 f.1 from f.2).2 _ (by simpa using u) (List.forall_mem_map.2 fun x m => s.2 _ x (v x m))]; rfl⟩⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩ 1 fun f => by
    rw [one_mul]; exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun q => f.1.norm_coe_le_norm _
  map_one' := by ext f q; simp
  map_mul' a b := by ext f q; simp
theorem actionOnContinuousEvPTwo_apply {e} (f : continuousEvPTwo O) (q) : (actionOnContinuousEvPTwo s e f).1 q = f.1 (X.κ e⁻¹ q) := rfl
theorem norm_action_prod_sub_linear_le {j : ℕ} {r : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ 1) (g : Fin j → G) (a : ∀ i, p * ‖actionOnContinuousEvPTwo s (g i) - 1‖ ≤ r) (t t' : Fin j → ℕ) (w : continuousEvPTwo O) (q) :
    ‖w.1 (X.κ (((List.finRange j).map fun i => g i ^ t i).prod⁻¹ : G) q) - w.1 (X.κ (((List.finRange j).map fun i => g i ^ t' i).prod⁻¹ : G) q) -
      ∑ i, ((t i : ℂ_[p]) - t' i) * (w.1 (X.κ ((g i)⁻¹ : G) q) - w.1 q)‖ ≤ ‖fun i => (t i : ℂ_[p]) - t' i‖ * r ^ 2 * ‖w‖ := by
  have b := norm_rep_prod_pow_sub_first_order_le ((actionOnContinuousEvPTwo s).comp G.subtype) r0 r1 g a t t' w
  rw [← Submodule.norm_coe] at b
  refine le_of_eq_of_le (congrArg _ ?_) ((ContinuousMap.norm_coe_le_norm _ q).trans b)
  simp only [Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul, ContinuousMap.sub_apply, ContinuousMap.sum_apply, ContinuousMap.smul_apply]
  rfl
include s in
theorem finiteDimensional_continuousEvPTwo : FiniteDimensional ℂ_[p] (continuousEvPTwo O) := by
  obtain ⟨d, ρ, φ, t, -, a, -⟩ := ((an_holds₂ p X).2 O 2 s.1).2.2
  let g : Fin d → C(X.Q, ℂ_[p]) := fun i => ⟨fun q => φ i q • 1, (t.2 i).1.smul continuous_const⟩
  have := FiniteDimensional.span_of_finite ℂ_[p] (Set.finite_range g)
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ_[p] (Set.range g)) fun f h => ?_
  obtain ⟨x, e⟩ := a _ h
  refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨x, ContinuousMap.ext fun q => .trans ?_ (congrFun e q).symm⟩
  simp [g, cb]
theorem norm_action_prime_power_sub_one_le (e : X.E) : ∃ B ≥ 0, ∀ᶠ k in atTop, ‖actionOnContinuousEvPTwo s (e ^ p ^ k)⁻¹ - 1‖ ≤ B * (p : ℝ)⁻¹ ^ k := by
  have := finiteDimensional_continuousEvPTwo s
  let b := Module.finBasis ℂ_[p] (continuousEvPTwo O)
  obtain ⟨C, C0, hC⟩ := b.exists_opNorm_le (F := continuousEvPTwo O)
  choose B B0 hB using fun i => (action_pow_pow_sub_norm_bound an_holds₂ s.1 (b i).2 e).2.2
  have s : 0 ≤ ∑ i, B i := Finset.sum_nonneg fun i _ => B0 i
  refine ⟨C * ∑ i, B i, by positivity, (eventually_all.2 hB).mono fun k h => ?_⟩
  rw [mul_assoc]
  refine hC (by positivity) fun i => (ContinuousMap.norm_le _ (by positivity)).2 fun q => le_trans (le_of_eq ?_) ((h i q).trans ?_)
  · simp [actionOnContinuousEvPTwo_apply]
  · gcongr; exact Finset.single_le_sum (fun i _ => B0 i) (Finset.mem_univ i)
include s in
theorem norm_sub_vecMul_log_matrix_le {j} (u : Fin j → G) (f : Fin j → X.F) (h : ∀ i, SurfaceGroupOuterActions.IsKilledByAugmentationPower O 2 (f i)) {η : ℝ} (n : 0 < η) : ∃ (k : ℕ) (v : (Fin j → ℕ) → G), ∀ t t' q i,
    ‖((p : ℂ_[p]) ^ k)⁻¹ * (f i (X.κ (v t) q) - f i (X.κ (v t') q)) - ((fun a => (t a : ℂ_[p]) - t' a) ᵥ* of fun a i => ActionLogarithm (u a).1 (f i) q) i‖ ≤
      ‖fun a => (t a : ℂ_[p]) - t' a‖ * η := by
  choose B B0 hB using fun a => norm_action_prime_power_sub_one_le s (u a).1
  let F : Fin j → continuousEvPTwo O := fun i => ⟨⟨f i, (h i).1⟩, h i⟩
  have s0 : 0 ≤ ∑ i, B i := Finset.sum_nonneg fun i _ => B0 i
  obtain ⟨k, k1, k2, k3, k4⟩ := ((eventually_all.2 hB).and ((eventually_all.2 fun x : Fin j × Fin j => (action_pow_pow_sub_norm_bound an_holds₂ s.1 (h x.2) (u x.1).1).2.1 η n).and
    ((eventually_mul_inv_pow_lt (p := p) (p * ∑ i, B i) one_pos).and (eventually_mul_inv_pow_lt (p := p) ((p * ∑ i, B i) ^ 2 * ‖F‖) n)))).exists
  refine ⟨k, fun t => ((List.finRange j).map fun a => (u a ^ p ^ k)⁻¹ ^ t a).prod⁻¹, fun t t' q i => ?_⟩
  have b := (norm_action_prod_sub_linear_le s (by positivity) k3.le (fun a => (u a ^ p ^ k)⁻¹) (fun a => by
    rw [mul_assoc]; gcongr; exact (k1 a).trans (by gcongr; exact Finset.single_le_sum (fun i _ => B0 i) (Finset.mem_univ a))) t t' (F i) q).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm F i) (by positivity))
  simp only [inv_inv, Subgroup.coe_pow, show ∀ q, (F i).1 q = f i q from fun _ => rfl] at b
  have p0 : (0 : ℝ) < (p : ℝ)⁻¹ ^ k := pow_pos (inv_pos.2 (Nat.cast_pos.2 (Fact.out : p.Prime).pos)) _
  have d := norm_sum_le_of_forall_le_of_nonneg (s := Finset.univ) (mul_nonneg (norm_nonneg _) n.le) fun a _ =>
    norm_mul_le_of_le_of_mul_le (norm_le_pi_norm (fun a => (t a : ℂ_[p]) - t' a) a) (k2 (a, i) q) le_rfl
  refine le_of_eq_of_le (congrArg _ ?_) (ultrametric_norm_add_le_of_le₉ (norm_mul_le_of_le_of_mul_le (x := ((p : ℂ_[p]) ^ k)⁻¹) le_rfl b ?_) d)
  · simp only [vecMul, dotProduct, of_apply, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_left_comm _ ((p : ℂ_[p]) ^ k)⁻¹]
    ring
  · rw [norm_inv, norm_pow, norm_prime_padicComplex₁₂, mul_assoc, mul_left_comm]
    gcongr
    refine le_of_eq_of_le ?_ k4.le
    field_simp
theorem pow_dvd_pow_card_mul_index {G T : Type} [Group G] [Finite T] (S : Subgroup G) (h : ∀ u : G, ∃ k, ∀ b, b * u ^ p ^ k * b⁻¹ ∈ S) (j n : ℕ) (v : (Fin j → ℕ) → G) (y : (Fin j → ℕ) → T)
    (hv : ∀ t t', (v t : G ⧸ S) = v t' → y t = y t' → ‖fun i => (t i : ℂ_[p]) - t' i‖ ≤ ((p : ℝ) ^ n)⁻¹) : p ^ (j * n) ∣ p ^ Nat.card T * S.index := by
  have hp := (Fact.out : p.Prime)
  by_cases z : S.index = 0
  · simp [z]
  have : S.FiniteIndex := ⟨z⟩
  have g : IsPGroup p (G ⧸ S.normalCore) := fun x => by
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨k, hk⟩ := h u
    exact ⟨k, by rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hk⟩
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.1 g
  obtain ⟨e, -, he⟩ := (Nat.dvd_prime_pow hp).1 (show S.index ∣ p ^ a from ha ▸ Subgroup.index_dvd_of_le S.normalCore_le)
  have i : Function.Injective fun t : Fin j → Fin (p ^ n) => (y fun i => t i, (v fun i => t i : G ⧸ S)) := fun t t' e => funext fun i => by
    have := (norm_intCast_le_inv_pow_iff_dvd (p := p) ((t i : ℕ) - (t' i : ℕ)) n).1 (by
      push_cast; exact (norm_le_pi_norm (fun i => ((t i : ℕ) : ℂ_[p]) - (t' i : ℕ)) i).trans (hv _ _ (congrArg Prod.snd e) (congrArg Prod.fst e)))
    exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt (m := p ^ n) (Nat.modEq_iff_dvd.2 (by exact_mod_cast this)).symm (t i).2 (t' i).2)
  have := Nat.card_le_card_of_injective _ i
  rw [Nat.card_prod, ← Subgroup.index, he] at this
  rw [he, ← pow_add]
  refine pow_dvd_pow _ ((Nat.pow_le_pow_iff_right hp.one_lt).1 ?_)
  rw [pow_add]
  refine le_trans ?_ (Nat.mul_le_mul_right _ (Nat.lt_pow_self hp.one_lt).le)
  simpa [← pow_mul, mul_comm j] using this
end ProPGrothendieck.IR
