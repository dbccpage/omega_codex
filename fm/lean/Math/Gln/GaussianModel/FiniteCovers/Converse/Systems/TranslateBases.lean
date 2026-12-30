import Gln.GaussianModel.FiniteCovers.Companions.Representations.InducedTrace
import Gln.GaussianModel.Foundations.SlidingFunctions.Systems.Calculus
import Gln.GaussianModel.Foundations.SlidingFunctions.Systems.Levels
import Mathlib.RingTheory.LocalRing.Module

noncomputable section
namespace FiniteCoverTheory.Converse.Sides
open GaussianFoundations GaussianFoundations.SlidingFunctions Systems Filter Topology Module Submodule Set

variable {I X Y G K : Type} [Group G] [Field K] {s m : ℕ} {Z : Flow}

theorem translates_top (f : G → K) : translates ⊤ f = span K (range fun g σ => f (σ * g)) := by simp [translates]

theorem finite_translates (ι : K →+* ℂ) {f : G → K} (h : IsChar ⊤ (along ι f)) : FiniteDimensional K (translates ⊤ f) := by
  have := (Characters.finrank_translates h le_top (relIndex_ne_zero _ _)).1
  rwa [FiniteDimensional, ← rank_lt_aleph0_iff, translates_along, rank_along, span_eq, rank_lt_aleph0_iff] at this

theorem span_summands [Fintype I] (ι : K →+* ℂ) {f : I → G → K} {c : K} (ne : c ≠ 0) (h : ∀ i, IsChar ⊤ (along ι (c • f i))) :
    span K (range fun (x : I × G) σ => f x.1 (σ * x.2)) = translates ⊤ (∑ i, c • f i) := by
  refine le_antisymm (span_le.2 (range_subset_iff.2 fun ⟨i, g⟩ => translate_mem_of_mem ((smul_mem_iff _ ne).1 ?_) trivial))
    (translates_le.2 fun g _ => ?_)
  · have sum := IsChar.sum (s := .univ) fun i _ => h i
    rw [← span_eq (translates ..), ← along_mem_span ι, ← translates_along, map_sum, ← (h i).sum_pieces]
    exact multiset_sum_mem _ fun u m => sum.mem_translates (by rw [pieces_sum fun i _ => h i]; exact Multiset.mem_sum.2 ⟨i, by simp, m⟩)
  · convert sum_smul_mem (t := .univ) (span K (range fun (x : I × G) σ => f x.1 (σ * x.2))) (fun _ => c) fun i _ => subset_span ⟨(i, g), rfl⟩ using 1
    ext; simp

theorem exists_basis_field (v : I → X → K) [FiniteDimensional K (span K (range v))] (e : finrank K (span K (range v)) = s) :
    ∃ a : Fin s → I, LinearIndependent K (v ∘ a) ∧ span K (range (v ∘ a)) = span K (range v) := by
  subst e
  obtain ⟨f, m, e, i⟩ := exists_fun_fin_finrank_span_eq K (range v)
  choose a h using m
  exact ⟨a, by rw [show v ∘ a = f from funext h]; exact ⟨i, e⟩⟩

theorem exists_points {v : Fin s → X → K} (h : LinearIndependent K v) : ∃ x : Fin s → X, LinearIndependent K (flip v ∘ x) :=
  (exists_basis_field (flip v) (by rw [span_flip_eq_top_iff_linearIndependent.2 h]; simp)).imp fun _ => And.left

def rational : (X → ℤ_[2]) →ₗ[ℤ_[2]] X → ℚ_[2] := (Algebra.linearMap ℤ_[2] ℚ_[2]).compLeft X

@[simp] theorem rational_apply (f : X → ℤ_[2]) (x) : rational f x = f x := rfl

theorem independent_rational {v : I → X → ℤ_[2]} : LinearIndependent ℚ_[2] (rational ∘ v) ↔ LinearIndependent ℤ_[2] v :=
  (LinearIndependent.iff_fractionRing ℤ_[2] ℚ_[2]).symm.trans (rational.linearIndependent_iff_of_injOn Subtype.val_injective.comp_left.injOn)

theorem exists_basis_adic (v : I → X → ℤ_[2]) [FiniteDimensional ℚ_[2] (span ℚ_[2] (range (rational ∘ v)))]
    (e : finrank ℚ_[2] (span ℚ_[2] (range (rational ∘ v))) = s) :
    ∃ a : Fin s → I, LinearIndependent ℤ_[2] (v ∘ a) ∧ span ℤ_[2] (range (v ∘ a)) = span ℤ_[2] (range v) := by
  have image {J : Type} (v : J → X → ℤ_[2]) : span ℚ_[2] ((span ℤ_[2] (range v)).map rational) = span ℚ_[2] (range (rational ∘ v)) := by
    rw [map_span, span_span_of_tower, range_comp]
  obtain ⟨F, l⟩ := Finset.exists_inf_le fun x => (LinearMap.proj x ∘ₗ (span ℚ_[2] (range (rational ∘ v))).subtype).ker
  have : Module.Finite ℤ_[2] (span ℤ_[2] (range v)) := .of_injective (LinearMap.funLeft ℤ_[2] ℤ_[2] ((↑) : F → X) ∘ₗ Submodule.subtype _) <|
    (injective_iff_map_eq_zero _).2 fun f z => Subtype.ext <| funext fun x => Subtype.ext <|
      @l x ⟨rational f.1, (image v).le (subset_span ⟨f, f.2, rfl⟩)⟩ (mem_finsetInf.2 fun y m => congrArg Subtype.val (congrFun z ⟨y, m⟩))
  have := finitePresentation_of_finite ℤ_[2] (span ℤ_[2] (range v))
  obtain ⟨J, a, B, eq⟩ := exists_basis_of_span_of_flat (R := ℤ_[2]) (fun i => (⟨v i, subset_span ⟨i, rfl⟩⟩ : span ℤ_[2] (range v)))
    ((span_range_subtype_eq_top_iff ..).2 rfl)
  replace eq : Submodule.subtype _ ∘ B = v ∘ a := funext fun j => congrArg Subtype.val (eq j)
  have ind : LinearIndependent ℤ_[2] (v ∘ a) := eq ▸ B.linearIndependent.map' _ (ker_subtype _)
  have all : span ℤ_[2] (range (v ∘ a)) = span ℤ_[2] (range v) := by rw [← eq, range_comp, ← map_span, B.span_eq, map_subtype_top]
  have := Module.Finite.finite_basis B
  let _ := Fintype.ofFinite J
  rw [← image, ← all, image, finrank_span_eq_card (independent_rational.2 ind)] at e
  have j := (Fintype.equivFinOfCardEq e).symm
  exact ⟨a ∘ j, ind.comp j j.injective, by rwa [← Function.comp_assoc, j.surjective.range_comp]⟩

theorem continuous_coords [TopologicalSpace Y] [TopologicalSpace K] [IsTopologicalRing K] {v : Fin s → X → K} {c : Y → Fin s → K}
    (h : LinearIndependent K v) (k : ∀ x, Continuous fun y => flip v x ⬝ᵥ c y) : Continuous c := by
  have all (x) : Continuous fun y => x ⬝ᵥ c y := by
    induction (span_flip_eq_top_iff_linearIndependent.2 h).ge (mem_top (x := x)) using span_induction with
    | mem x m => obtain ⟨x, rfl⟩ := m; exact k x
    | zero => simpa using continuous_const
    | add x y _ _ a b => simp only [add_dotProduct]; exact a.add b
    | smul r x _ a => simp only [smul_dotProduct]; exact a.const_smul r
  exact continuous_pi fun i => by simpa using all (Pi.single i 1)

theorem exists_coordinates {R : Type} [CommRing R] {v : I → X → R} {a : Fin s → I} (ind : LinearIndependent R (v ∘ a))
    (all : span R (range (v ∘ a)) = span R (range v)) :
    ∃ c : I → Fin s → R, ∀ i y, (∀ x, (fun j => v (a j) x) ⬝ᵥ y = v i x) ↔ c i = y := by
  choose c e using fun i => (mem_span_range_iff_exists_fun R).1 (all.ge (subset_span ⟨i, rfl⟩))
  have same (i y) : (∀ x, (fun j => v (a j) x) ⬝ᵥ y = v i x) ↔ ∑ j, y j • (v ∘ a) j = v i := by simp [funext_iff, dotProduct, mul_comm]
  exact ⟨c, fun i y => (same i y).trans ⟨fun h => funext (Fintype.linearIndependent_iffₛ.1 ind _ _ ((e i).trans h.symm)), fun h => h ▸ e i⟩⟩

theorem exists_level (V : System ⊥ 2) (pos : 0 < V.r) {a : GalQ → Fin s → ℤ_[2]} (h : ∀ i, rational (a · i) ∈ translates ⊤ V.f) :
    ∃ C : ℝ, ∀ n : ℕ, ∃ H, Tame (C * (n + 1)) H ∧ ∀ σ, ∀ τ ∈ H, ∀ i, (a (σ * τ) i).toZModPow n = (a σ i).toZModPow n := by
  obtain ⟨M, of, -⟩ := Links.exists_coefs pos
  have near (n : ℕ) (x y : ℤ_[2]) : x.toZModPow n = y.toZModPow n ↔ ‖(x - y : ℚ_[2])‖ ≤ (2 ^ n)⁻¹ := by
    rw [← RingHom.sub_mem_ker_iff, PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow]; simp [PadicInt.norm_def]
  have key (x) (m : x ∈ translates ⊤ V.f) : ∃ C : ℝ, ∀ n σ, ∀ τ ∈ M.level n, ‖x (σ * τ) - x σ‖ ≤ C * (2 ^ n)⁻¹ := by
    induction m using span_induction with
    | mem x m =>
      obtain ⟨g, -, rfl⟩ := m
      refine ⟨1, fun n σ τ (m : (M.act τ).map (PadicInt.toZModPow n) = 1) => ?_⟩
      have form (σ) : PadicInt.toZModPow n ∘ M.form 0 σ = Matrix.vecMul (PadicInt.toZModPow n ∘ M.type 0) ((M.act σ).map (PadicInt.toZModPow n)) :=
        funext (RingHom.map_vecMul _ _ _)
      simp only [one_mul, ← of _, ← near, RingHom.map_dotProduct, form, map_mul, Matrix.map_mul, m, mul_one]
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ a b =>
      obtain ⟨⟨A, a⟩, B, b⟩ := And.intro a b
      exact ⟨A + B, fun n σ τ m => by simpa only [Pi.add_apply, add_sub_add_comm, add_mul] using norm_add_le_of_le (a n σ τ m) (b n σ τ m)⟩
    | smul r x _ a =>
      obtain ⟨A, a⟩ := a
      exact ⟨‖r‖ * A, fun n σ τ m => by simpa only [Pi.smul_apply, smul_eq_mul, mul_sub, mul_assoc] using norm_mul_le_of_le le_rfl (a n σ τ m)⟩
  choose A key using fun i => key _ (h i)
  obtain ⟨c, le⟩ := (eventually_all.2 fun i => (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_ge_atTop (A i)).exists
  obtain ⟨C, -, tame⟩ := M.tame_level
  refine ⟨C * (c + 1), fun n => ⟨_, tame (c + n + 1) (by simp) _ ?_, fun σ τ m i => (near ..).2 ?_⟩⟩
  · rw [mul_assoc]; gcongr; norm_cast; nlinarith
  · refine (key i (c + n) σ τ (M.antitone_level (Nat.le_succ _) m)).trans ?_
    grw [le i, pow_add, mul_inv, mul_inv_cancel_left₀ (by positivity)]

theorem tr_real (R : Rep Z) (z t) : R.tr (z * Z.real t) = Real.exp (R.a * t / 2) * R.tr z := by
  simp only [FrobeniusIntegralMatrices.Reps.tr_eq, FrobeniusIntegralMatrices.Reps.character_real, FrobeniusIntegralMatrices.Reps.size_mul]
  simp [Join.size]; ring

@[fun_prop] theorem continuous_tr (R : Rep Z) : Continuous R.tr := by
  have := (FrobeniusIntegralMatrices.Reps.character_bounded R).1
  rw [funext (FrobeniusIntegralMatrices.Reps.tr_eq R)]; unfold Join.size; fun_prop

open Join LanglandsGroupTheory Integers in
theorem exists_quotients [Finite I] (R : I → Rep Z) : ∃ (Z' : Flow) (_ : Linear Z') (q : Z.Hom Z'), ∀ i, ∃ R', R i = Join.comap R' q := by
  choose V n h using fun i => Automorphic.Tower.exists_through (G := (R i).H.1) (R i).H.isOpen (R i).ρ (Join.lie_unitary _)
  obtain ⟨Y, f, lie, small⟩ := exists_lie_hom (iInter_mem.2 n)
  obtain ⟨Z', _, g, inj⟩ := exists_linear_of_lie lie
  exact ⟨Z', ‹_›, g.comp f, fun i => Join.exists_comap _ _ (h i _ fun z e => mem_iInter.1 (small z (inj (e.trans (map_one g).symm))) i)⟩

theorem eventually_lipschitz [Linear Z] (R : Rep Z) (le : R.a ≤ 2 * m) (c : ℝ) (z : Z) : ∀ᶠ C in atTop, ∀ ζ,
    ‖c * (R.tr (ζ * z)).re‖ ≤ C * Real.exp (m * max (Z.pos ζ) 0) ∧ ∀ u, dist u 1 ≤ 1 →
      ‖c * (R.tr (ζ * u * z)).re - c * (R.tr (ζ * z)).re‖ ≤ C * Real.exp (m * max (Z.pos ζ) 0) * dist u 1 := by
  obtain ⟨A, one, bound, lip⟩ := Linear.lipschitz_tr R
  filter_upwards [eventually_ge_atTop (|c| * (A * Real.exp (A * (|Z.pos z| + 1))))] with C big ζ
  have split (y) : R.tr (ζ * y) = Real.exp (R.a * Z.pos ζ / 2) * R.tr (Z.phase ζ * y) := by
    rw [← tr_real, ← Z.real_comm, ← mul_assoc, Z.real_mul_phase]
  have size : R.a * Z.pos ζ / 2 ≤ m * max (Z.pos ζ) 0 := by
    rify at le; nlinarith [le_max_left (Z.pos ζ) 0, le_max_right (Z.pos ζ) 0, R.a.cast_nonneg (α := ℝ)]
  have key {x : ℂ} {d : ℝ} (p : 0 ≤ d) (h : ‖x‖ ≤ A * Real.exp (A * (|Z.pos z| + 1)) * d) :
      ‖c * (Real.exp (R.a * Z.pos ζ / 2) * x).re‖ ≤ C * Real.exp (m * max (Z.pos ζ) 0) * d := by
    rw [Complex.re_ofReal_mul, Real.norm_eq_abs, abs_mul, abs_mul, Real.abs_exp]
    grw [Complex.abs_re_le_norm, h, size, ← big]
    exact le_of_eq (by ring)
  refine ⟨?_, fun u near => ?_⟩
  · rw [split, ← mul_one (C * _)]
    refine key zero_le_one ((bound _).trans ?_)
    rw [mul_one]; gcongr; simp [Z.pos_mul]
  · rw [← mul_sub, ← Complex.sub_re, mul_assoc ζ, split, split, ← mul_sub]
    have := Z.abs_pos_sub_le u 1
    refine key dist_nonneg ((lip (|Z.pos z| + 1) _ _ ?_ (by simp [Z.pos_mul])).trans_eq ?_)
    · simp only [Z.pos_mul, Z.pos_phase, zero_add, Z.pos_one, sub_zero] at this ⊢; linarith [abs_add_le (Z.pos u) (Z.pos z)]
    · rw [dist_mul_left, ← dist_mul_right u 1 z, one_mul]

theorem exists_lie (R : Fin s → Rep Z) (le : ∀ i, (R i).a ≤ 2 * m) (c : Fin s → ℝ) (z : Fin s → Z) {b : Z → Fin s → ℝ}
    (e : ∀ ζ i, b ζ i = c i * ((R i).tr (ζ * z i)).re) :
    ∃ (Z' : Flow) (_ : Linear Z') (q : Motives.Onto Z Z') (C : ℝ), ∀ ζ, ‖b ζ‖ ≤ C * Real.exp (m * max (Z.pos ζ) 0) ∧
      ∀ u, dist (q u) 1 ≤ 1 → ‖b (ζ * u) - b ζ‖ ≤ C * Real.exp (m * max (Z.pos ζ) 0) * dist (q u) 1 := by
  obtain ⟨Z', _, q, h⟩ := exists_quotients R
  choose R' h using h
  obtain rfl := funext h
  obtain ⟨C, pos, k⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 fun i => eventually_lipschitz (R' i) (le i) (c i) (q (z i)))).exists
  refine ⟨Z', ‹_›, .ofHom q, C, fun ζ => ⟨(pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_, fun u near =>
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_⟩⟩
  · simpa only [e, Join.tr_comap, map_mul, q.pos_map] using (k i (q ζ)).1
  · simpa only [e, Join.tr_comap, map_mul, q.pos_map, Pi.sub_apply] using! (k i (q ζ)).2 (q u) near

end FiniteCoverTheory.Converse.Sides
