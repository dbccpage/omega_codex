import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Boundary.IsometryExtension
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing
namespace ArtinAllFields.EF.ParallelLoci
open ArtinSoluble ArtinSoluble.P.Bdry.Closure IsLocalRing Filter Topology
variable {p : ℕ} [hp : Fact p.Prime] {R W V C F : Type} [CommRing R] [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [CharZero W]
  [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [CharZero V] [NormedField C] [NormedField F]

theorem norm_unit {f : R →+* C} (h : ∀ a, ‖f a‖ ≤ 1) (u : Rˣ) : ‖f u‖ = 1 := (h _).antisymm <| by
  have := mul_le_of_le_one_right (norm_nonneg (f u)) (h ↑u⁻¹)
  rwa [← norm_mul, ← map_mul, u.mul_inv, map_one, norm_one] at this

theorem norm_eq {f : W →+* C} {g : W →+* F} (hf : ∀ a, ‖f a‖ ≤ 1) (hg : ∀ a, ‖g a‖ ≤ 1) {x} (ne : x ≠ 0) (nu : ¬ IsUnit x) (e : ‖f x‖ = ‖g x‖) (a) :
    ‖f a‖ = ‖g a‖ := by
  obtain rfl | a0 := eq_or_ne a 0; · simp
  obtain ⟨π, i⟩ := IsDiscreteValuationRing.exists_irreducible W
  obtain ⟨k, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ne i
  obtain ⟨l, v, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible a0 i
  simp only [map_mul, map_pow, norm_mul, norm_pow, norm_unit hf, norm_unit hg, one_mul] at e ⊢
  rw [(pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by rintro rfl; simp at nu)).1 e]

theorem norm_p : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by rw [← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap']; exact Padic.norm_p
theorem norm_p_lt : ‖(p : ℂ_[p])‖ < 1 := norm_p.trans_lt (inv_lt_one_of_one_lt₀ (mod_cast hp.out.one_lt))

theorem exists_normed (m : ¬ IsUnit (p : V)) : ∃ (K : Type) (_ : NormedField K) (f : V →+* K),
    CharZero K ∧ IsUltrametricDist K ∧ (∀ a, ‖f a‖ ≤ 1) ∧ ‖f p‖ = (p : ℝ)⁻¹ := by
  obtain ⟨K, _, a, fr⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra V K), IsFractionRing V K := ⟨FractionRing V, inferInstance, inferInstance, inferInstance⟩
  obtain ⟨π, i⟩ := IsDiscreteValuationRing.exists_irreducible V
  obtain ⟨k, u, e⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (NeZero.ne (p : V)) i
  have k0 : k ≠ 0 := by rintro rfl; simp [e] at m
  obtain ⟨b, eb⟩ : ∃ b : NNReal, b ^ k = p := ⟨_, NNReal.rpow_inv_natCast_pow _ k0⟩
  have hb : 1 < b := lt_of_pow_lt_pow_left₀ k b.2 (by rw [eb, one_pow]; exact_mod_cast hp.out.one_lt)
  let v := IsDiscreteValuationRing.maximalIdeal V
  let n := (v.adicAbv (K := K) hb).toNormedField
  have le : ∀ a, ‖algebraMap V K a‖ ≤ 1 := v.adicAbv_coe_le_one hb
  have : ‖algebraMap V K π‖ = (b : ℝ)⁻¹ := by
    refine (v.adicAbv_of_algebraMap (K := K) hb π).trans ?_
    change ((WithZeroMulInt.toNNReal (ne_zero_of_lt hb) (v.intValuation π) : NNReal) : ℝ) = _
    rw [v.intValuation_singleton i.ne_zero i.maximalIdeal_eq, WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
    change ((b ^ (-1 : ℤ) : NNReal) : ℝ) = _
    simp
  refine ⟨K, n, algebraMap V K, charZero_of_injective_algebraMap (IsFractionRing.injective V K),
    IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm (v.isNonarchimedean_adicAbv hb), le, ?_⟩
  rw [e, map_mul, map_pow, norm_mul, norm_pow, norm_unit le, this, one_mul, inv_pow, ← NNReal.coe_pow, eb]; rfl

theorem exists_field (e : W →+* ℂ_[p]) (inj : Function.Injective e) (le : ∀ a, ‖e a‖ ≤ 1) (zp : ∀ a : ℤ_[p], ∃ w, e w = algebraMap ℚ_[p] _ a)
    (c : W →+* V) (m : ¬ IsUnit (p : V)) : ∃ (C : Type) (_ : NormedField C) (_ : NormedAlgebra ℂ_[p] C) (_ : NormedAlgebra (PadicAlgCl p) C) (ι : V →+* C),
      IsScalarTower (PadicAlgCl p) ℂ_[p] C ∧ CompleteSpace C ∧ IsUltrametricDist C ∧ IsAlgClosed C ∧ (∀ a, ‖ι a‖ ≤ 1) ∧ ∀ a, ι (c a) = algebraMap _ C (e a) := by
  obtain ⟨K, _, f, _, _, lf, np⟩ := exists_normed m
  rw [← norm_p] at np
  obtain ⟨C, _, _, _, _, -⟩ := exists_closure K ⟨f p, by simp [hp.out.ne_zero], np ▸ norm_p_lt.ne⟩
  have l a : ‖(algebraMap K C).comp f a‖ ≤ 1 := (norm_algebraMap' C _).trans_le (lf a)
  obtain ⟨g, ng, eq⟩ := extend e (((algebraMap K C).comp f).comp c) inj (norm_eq (fun _ => l _) le (NeZero.ne (p : W))
      (fun u => m (by simpa using u.map c)) ((norm_algebraMap' C _).trans (by simpa using np))) p (by simp [hp.out.ne_zero])
      (by simpa using (norm_p_lt (p := p)).ne) <| Dense.mono (by
    rintro _ ⟨x, rfl⟩
    obtain ⟨P, ne, z⟩ := (IsFractionRing.isAlgebraic_iff ℤ_[p] ℚ_[p] (PadicAlgCl p)).2 (Algebra.IsAlgebraic.isAlgebraic x)
    refine algs_subset_of_range_subset (i := (algebraMap (PadicAlgCl p) ℂ_[p]).comp (algebraMap ℤ_[p] _)) zp ⟨P, (Polynomial.map_ne_zero_iff ?_).2 ne, ?_⟩
    · exact (algebraMap ℚ_[p] ℂ_[p]).injective.comp Subtype.val_injective
    rw [Polynomial.eval_map]
    exact (Polynomial.hom_eval₂ P _ (algebraMap _ ℂ_[p]) x).symm.trans ((congrArg _ z).trans (map_zero _))) UniformSpace.Completion.denseRange_coe
  let _ := normedAlgebraOfIsometry g ng
  let _ := normedAlgebraOfIsometry (g.comp (algebraMap (PadicAlgCl p) _)) fun x => (ng _).trans (UniformSpace.Completion.norm_coe x)
  have t : IsScalarTower (PadicAlgCl p) ℂ_[p] C := .of_algebraMap_eq' rfl
  exact ⟨C, _, _, _, (algebraMap K C).comp f, t, ‹_›, .of_normedAlgebra K, ‹_›, l, fun a => (eq a).symm⟩

theorem isPoint_of [IsLocalRing R] [IsUltrametricDist C] {f : R →+* C} {M} (bd : ∀ a, ‖f a‖ ≤ M) {q N} (h : maximalIdeal R ^ N ≤ .span {q}) (lt : ‖f q‖ < 1) :
    L.IsPoint f := by
  have le a : ‖f a‖ ≤ 1 := le_of_not_gt fun l => (pow_unbounded_of_one_lt M l).elim fun n h => h.not_ge (by simpa using bd (a ^ n))
  obtain ⟨ρ, nn, e⟩ : ∃ ρ ≥ 0, ρ ^ (N + 1) = ‖f q‖ := ⟨_, Real.rpow_nonneg (norm_nonneg _) _, Real.rpow_inv_natCast_pow (norm_nonneg _) N.succ_ne_zero⟩
  have one a (m : a ∈ maximalIdeal R) : ‖f a‖ ≤ ρ := le_of_pow_le_pow_left₀ N.succ_ne_zero nn <| by
    obtain ⟨b, eb⟩ := (Ideal.mem_span_singleton.1 (h (Ideal.pow_mem_pow m N))).mul_right a
    rw [e, ← norm_pow, ← map_pow, pow_succ, eb, map_mul, norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (le b)
  refine ⟨1, ρ, nn, lt_of_pow_lt_pow_left₀ (N + 1) zero_le_one (by rwa [e, one_pow]), fun k => ?_⟩
  rw [one_mul]
  induction k with
  | zero => simpa using le
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact fun a m => Submodule.mul_induction_on (C := fun a => ‖f a‖ ≤ ρ ^ k * ρ) m
      (fun x a y b => by rw [map_mul]; exact norm_mul_le_of_le (ih x a) (one y b))
      fun x y a b => by rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)

theorem mem_range [IsAdicComplete (maximalIdeal W) W] {e : W →+* ℂ_[p]} (inj : Function.Injective e) (pt : L.IsPoint e)
    (lt : ∀ a, ‖e a‖ < 1 ↔ a ∈ maximalIdeal W) {x} (le : ‖x‖ ≤ 1) (m : x ∈ closure (Subfield.closure (e.range : Set ℂ_[p]) : Set ℂ_[p])) : ∃ a, e a = x := by
  have dv {a b} (l : ‖e a‖ ≤ ‖e b‖) : b ∣ a := (ValuationRing.dvd_total b a).elim id <| by
    rintro ⟨c, rfl⟩
    obtain rfl | ne := eq_or_ne a 0; · simp
    rw [map_mul, norm_mul, le_mul_iff_one_le_right (norm_pos_iff.2 ((map_ne_zero_iff _ inj).2 ne)), ← not_lt, lt] at l
    exact (not_not.1 l).mul_right_dvd.2 dvd_rfl
  have tri {x y z : ℂ_[p]} {r} (a : dist x y ≤ r) (b : dist x z ≤ r) : ‖y - z‖ ≤ r := by
    rw [← dist_eq_norm]; exact (dist_triangle_max y x z).trans (max_le (dist_comm x y ▸ a) b)
  have (n : ℕ) : ∃ a, dist x (e a) ≤ ‖(p : ℂ_[p])‖ ^ n := by
    obtain ⟨y, my, d⟩ := Metric.mem_closure_iff.1 m _ (pow_pos (norm_pos_iff.2 (NeZero.ne (p : ℂ_[p]))) n)
    rw [SetLike.mem_coe, Subfield.mem_closure_iff, Subring.closure_eq] at my
    obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩ := my
    by_cases z : e b = 0; · exact ⟨0, by simpa [z] using d.le⟩
    have := tri (z := 0) (d.le.trans (pow_le_one₀ (norm_nonneg _) norm_p_lt.le)) (by simpa using le)
    rw [sub_zero, norm_div, div_le_one (norm_pos_iff.2 z)] at this
    obtain ⟨c, rfl⟩ := dv this
    exact ⟨c, by simpa [z] using d.le⟩
  choose a h using this
  obtain ⟨l, hl⟩ := IsPrecomplete.prec' (I := maximalIdeal W) a fun {i j} ij => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    exact Ideal.mem_of_dvd _ (dv (by simpa using tri (h i) ((h j).trans (pow_le_pow_of_le_one (norm_nonneg _) norm_p_lt.le ij))))
      (Ideal.pow_mem_pow ((lt p).1 (by simpa using norm_p_lt)) i)
  obtain ⟨M, ρ, r0, r1, bd⟩ := pt
  simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at hl
  refine ⟨l, tendsto_nhds_unique (l := atTop) (f := e ∘ a) ?_ ?_⟩ <;> rw [tendsto_iff_dist_tendsto_zero]
  · exact squeeze_zero (g := fun n => M * ρ ^ n) (fun _ => dist_nonneg) (fun n => by simpa [dist_eq_norm] using bd n _ (hl n))
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one r0 r1).const_mul M)
  · exact squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_comm _ _).trans_le (h n)) (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) norm_p_lt)

end ArtinAllFields.EF.ParallelLoci
