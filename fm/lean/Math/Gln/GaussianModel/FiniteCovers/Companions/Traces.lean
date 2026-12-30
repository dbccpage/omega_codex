import Gln.GaussianModel.FiniteCovers.Companions.ExactIdentity
import Gln.GaussianModel.FiniteCovers.Companions.AdicRelations
import Gln.GaussianModel.FiniteCovers.Companions.Residues.TranslateBasis
import Gln.GaussianModel.Foundations.SlidingFunctions.RationalRelations.Automorphisms

noncomputable section
namespace FiniteCoverTheory.FrobeniusIntegralMatrices.Box
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions Filter Topology Matrix MeasureTheory Set Real
open Integers (HoldsForMostPlaces window placesOver PrimePlace)
open SlidingFunctions.Cells (Nearly onBand)
open GaussianFoundations.SlidingFunctions.Box

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {T : SlidingFunctions.Tower D Z} {ℓ : ℕ} [Fact ℓ.Prime]
  (B : Box T ℓ) {E : Subfield ℝ} {r a : ℕ} {f : Z → ℝ}

theorem exists_form_le (E : Subfield ℝ) [NumberField E] (φ : ℝ →+ ℚ) : ∃ C : ℝ, ∀ H g, Rigid.Small E H g → |(φ g : ℝ)| ≤ C * H := by
  obtain ⟨b, e⟩ := ((Algebra.traceForm ℚ E).toDual (traceForm_nondegenerate ℚ E)).surjective (φ.comp E.subtype.toAddMonoidHom).toRatLinearMap
  refine ⟨∑ σ : E →ₐ[ℚ] ℂ, ‖σ b‖, fun H g s => ?_⟩
  have t : Algebra.trace ℚ E (b * ⟨g, s.mem⟩) = φ g := congr($e ⟨g, s.mem⟩)
  rw [← Complex.norm_ratCast, ← t, ← eq_ratCast (algebraMap ℚ ℂ), trace_eq_sum_embeddings, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun σ _ => ?_
  obtain ⟨τ, h⟩ := Relations.exists_automorphism_root (z := (Complex.ofRealHom.comp E.subtype).toRatAlgHom ⟨g, s.mem⟩) (z' := σ ⟨g, s.mem⟩) (by
    rw [minpoly.algHom_eq _ (RingHom.injective _), Polynomial.mem_aroots]
    exact ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral _), minpoly.aeval_algHom ..⟩)
  rw [map_mul, ← h]; exact norm_mul_le_of_le le_rfl (s.le τ)

theorem exists_box [HasReadings L] (h : IsWeilFunction T E r a f) {φ : ℝ →+ ℚ} (int : ∀ {g}, g ∈ E → IsIntegral ℤ g → ∃ b : ℤ, φ g = b) {χ : GalQ → ℚ_[ℓ]}
    (res : IsResidue T (φ ∘ f) χ) : ∃ B : Box T ℓ, B.M.val B.x = f ∧ B.φ = φ := by
  obtain ⟨R⟩ := nonempty_digits L ℓ
  obtain ⟨M, β, inj, mem, basis⟩ := Rigid.exists_frame (f := fun _ : Unit => f) (a / 2) (fun _ => h.continuous) (fun _ => h.weight) fun _ => h.finite
  obtain ⟨x, rfl⟩ := mem ()
  obtain ⟨s, g, act, form, y, eq, basis', faithful⟩ := exists_module res.continuous res.finite <| T.surjective.forall.2 fun z => le_of_not_gt fun big => by
    have := res.continuous
    obtain ⟨e, p, heavy⟩ := exists_weight T (U := {z | Z.pos z ∈ Ioo 0 (0 + 1) ∧ 1 < ‖χ (T.galois z)‖})
      ((isOpen_Ioo.preimage (by fun_prop)).and (isOpen_lt continuous_const (by fun_prop))) ⟨z * Z.real (2⁻¹ - Z.pos z), by norm_num, by simpa⟩
      fun _ m => Ioo_subset_Ico_self m.1
    obtain ⟨P, l, k⟩ := (heavy.and (nearly_of_most ((Integers.most_iff.1 (res.near 1 one_pos)).and (Packets.most_of_cofiniteFrobeniusFilter (T := T) (Q := fun z => ∃ b : ℤ, φ (M.val x z) = b)
      (Packets.eventually_frobs.2 (h.small.mono fun _ h z i => by simpa using int (h z i 1 one_pos).mem (h z i 1 one_pos).integral)))) p)).exists
    refine l.not_ge (le_trans (measureReal_mono ?_) k)
    rintro ω m ⟨near, b, e⟩
    refine m.2.not_ge ?_
    simpa [e] using (IsUltrametricDist.norm_add_le_max _ _).trans (max_le near (Padic.norm_int_le_one b))
  exact ⟨⟨R, Classical.arbitrary _, M, x, E, r, a, s, h, β, inj, fun l => (basis l).elim fun _ ⟨g, e⟩ => ⟨g⁻¹, inj <| funext fun ζ => by
    rw [M.val_mulVec, ← e]; simp [Rigid.Frame.val]⟩, act, form, y, fun i => ⟨_, basis' i⟩, faithful, φ, int, by simpa only [eq, Function.comp] using res.near⟩, rfl, rfl⟩

variable [Values T] [HasLieCurves T] (un : ∀ᶠ p : Nat.Primes in cofinite, ∀ τ ∈ inertia p, B.act τ = 1)
include un

theorem val_eq : ∀ᶠ p : Nat.Primes in cofinite, ∀ z, T.InClass p z → ∀ F, IsFrobMod p F → ∀ m : ℕ, (B.val B.y (F ^ m) : ℚ_[ℓ]) = B.φ (B.M.val B.x (z ^ m)) := by
  filter_upwards [un, B.eventually_good, B.obeys, B.weil.small, B.weil.poly, eventually_primes_iff.2 ((eventually_ne_atTop ℓ).mono fun _ h _ => h)]
    with p un good obeys small ⟨Q, weil, rel⟩ ne z i F frob m
  have into (u) (m : u ∈ T.inertia p) := un _ (T.galois_inertia p u m)
  have real (z) (i : T.InClass p z) : B.M.val B.x (z ^ m) = B.M.val B.x (T.cls p ^ m) := i.elim fun g k => by
    rw [← B.weil.conj g (T.cls p ^ m), ← conj_pow, ← mul_inv_cancel_left (g * T.cls p * g⁻¹) z]
    simp only [Rigid.Frame.val, Rigid.Frame.row, map_pow]; rw [map_mul, good _ k, mul_one]
  let U := {y | (B.val B.y (T.galois y ^ m) : ℚ_[ℓ]) ≠ B.φ (B.M.val B.x (T.cls p ^ m))}
  have o : IsOpen U := isOpen_ne_fun (continuous_subtype_val.comp ((B.continuous_val _).comp (by fun_prop))) continuous_const
  have null := (T.law p o.measurableSet fun y h u k => by simpa [U, val, into u k] using h).symm.trans <| ae_iff.1 <| by
    filter_upwards [B.exact (fun u k => ⟨good u k, into u k⟩) (weil.not_dvd p.2 Fact.out ne), Packets.ae_inClass T p] with v h i
    rw [← real _ i, h (small _ i) (rel _ i) (obeys un Q weil.natDegree_le rel _ (Packets.isFrobMod_of_inClass i)), map_pow]
  obtain ⟨g, e⟩ := T.surjective.exists.1 ((Packets.isFrobMod_of_inClass (T := T) (p := p) (z := T.cls p) ⟨1, by simp⟩).exists_conj p.2 frob)
  have same := congrArg B.act (mul_inv_cancel_left (T.galois g * T.galois (T.cls p) * (T.galois g)⁻¹) F)
  rw [map_mul, un _ e, mul_one] at same
  by_contra ne
  exact (((isOpen_Ioo (a := 0) (b := 0 + 1)).preimage (f := Z.pos) (by fun_prop)).inter (o.preimage (f := fun g => g * T.cls p * g⁻¹) (by fun_prop))).measure_ne_zero volume
    ⟨g * Z.real (2⁻¹ - Z.pos g), by norm_num, by simpa [U, val, ← same, real z i] using ne⟩ 
    (measure_mono_null (by exact fun _ k => ⟨Ioo_subset_Ico_self k.1, k.2⟩) null)

theorem isVirtual : IsVirtual B.r B.a fun σ => (B.val B.y σ : ℚ_[ℓ]) where
  continuous := continuous_subtype_val.comp (B.continuous_val _)
  finite := by
    let b (i) (σ) : ℚ_[ℓ] := (B.form ᵥ* B.act σ) i
    refine Submodule.finiteDimensional_of_le (S₂ := (Fintype.linearCombination ℚ_[ℓ] b).range) (Submodule.span_le.2 (range_subset_iff.2 fun g =>
      ⟨fun i => (B.act g *ᵥ B.y) i, funext fun σ => ?_⟩))
    refine .trans ?_ (congrArg ((↑) : ℤ_[ℓ] → ℚ_[ℓ]) ((dotProduct_comm (α := ℤ_[ℓ]) ..).trans ((dotProduct_mulVec ..).symm.trans (B.val_act B.y σ g))))
    simp [Fintype.linearCombination_apply, dotProduct, b]
  unramified := un.mono fun _ h τ m σ => by simp [val, h τ m]
  int := by
    have := B.weil.field
    obtain ⟨C, bound⟩ := exists_form_le B.E B.φ
    refine ⟨C * B.r, ?_⟩
    filter_upwards [B.val_eq un, B.weil.small] with p eq small n pos
    have i : T.InClass p (T.cls p) := ⟨1, by simp⟩
    have s := small _ i n pos
    obtain ⟨b, e⟩ := B.int s.mem s.integral
    exact ⟨b, by simpa [e, mul_assoc] using bound _ _ s, fun F f => by simp [eq _ i F f.mod, e]⟩
  poly := by
    filter_upwards [un, B.obeys, B.weil.poly] with p un obeys ⟨Q, weil, rel⟩
    exact ⟨Q, weil, fun F f x => by simpa [coe_ringHom] using congrArg PadicInt.Coe.ringHom (obeys un Q weil.natDegree_le rel F f.mod x)⟩

end FiniteCoverTheory.FrobeniusIntegralMatrices.Box
