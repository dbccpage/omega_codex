import Gln.GaussianModel.FiniteCovers.Companions.Defs
import Gln.GaussianModel.FiniteCovers.Companions.Residues.OverlappingIntervals
import Gln.GaussianModel.FiniteCovers.Rigidity.Frames
import Gln.GaussianModel.FiniteCovers.Rigidity.Superrigidity.Main
import Gln.GaussianModel.Foundations.SlidingFunctions.Packets.Frobenius
import Gln.GaussianModel.Foundations.Motives.Arithmetic.Defs

namespace FiniteCoverTheory.FrobeniusIntegralMatrices
open GaussianFoundations GaussianFoundations.Motives Filter Topology Rigid Rigid.Purity

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {S : Stage L Z} {E : Subfield ℝ} {r a : ℕ} {f : Z → ℝ}

namespace Residues
variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

theorem isFractional : IsFractional (frac : ℚ_[ℓ] →+ _) where
  norm_le x := by
    obtain l | l := le_total ‖x‖ 1
    · simp [frac_eq_zero l]
    · exact (AddCircle.norm_le_half_period 1 one_ne_zero).trans (le_trans (by norm_num) l)
  dense := by
    have := AddSubgroup.dense_of_not_isolated_zero ((frac : ℚ_[ℓ] →+ _).range.comap (QuotientAddGroup.mk' _)) fun ε p =>
      let ⟨n, l⟩ := exists_pow_lt_of_lt_one p (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 hℓ.out.one_lt))
      ⟨_, ⟨_, frac_inv_pow n⟩, by have := hℓ.out.pos; positivity, by simpa using l⟩
    exact QuotientAddGroup.mk_surjective.denseRange.dense_of_mapsTo continuous_quot_mk this fun _ => id
  base := ⟨ℓ, mod_cast hℓ.out.ne_zero, Padic.norm_p_lt_one.ne⟩

theorem exists_factor (ex : S.Existence) (Φ : C(Z, ℚ_[ℓ])) : ∃ χ : C(GalQ, ℚ_[ℓ]), ∀ z, χ (S.T.galois z) = Φ z := by
  unfold Stage.Existence at ex
  generalize S.T = T at *
  have real (t z) : Φ (Z.real t * z) = Φ z := by
    simpa using TotallyDisconnectedSpace.eq_of_continuous (fun t => Φ (Z.real t * z)) (by fun_prop) t 0
  have fix (z u) (e : T.galois u = 1) : Φ (z * u) = Φ z := eq_of_forall_dist_le fun ε p => by
    let H : Subgroup Z :=
      { carrier := {u | ∀ z, dist (Φ (z * u)) (Φ z) ≤ ε}
        one_mem' := by simp [p.le]
        mul_mem' {u v} h k z := mul_assoc z u v ▸ (dist_triangle_max ..).trans (max_le (k _) (h z))
        inv_mem' {u} h z := by simpa [dist_comm] using h (z * u⁻¹) }
    refine ex ⟨H, H.isOpen_of_mem_nhds (g := 1) ?_⟩ u e z
    filter_upwards [Z.isCompact_ker.eventually_forall_of_forall_eventually (x₀ := 1) (P := fun u z => dist (Φ (z * u)) (Φ z) ≤ ε) fun z _ =>
      (Continuous.tendsto' (by fun_prop) _ 0 (by simp)).eventually_le_const p] with u h z
    simpa [Z.phase_apply, mul_assoc, real] using h _ (Z.pos_phase z)
  choose s hs using T.surjective
  have e (z) : Φ (s (T.galois z)) = Φ z := by simpa using fix z (z⁻¹ * s (T.galois z)) (by simp [hs])
  have c : Continuous fun z : Z.ker => T.galois z := by fun_prop
  exact ⟨⟨Φ ∘ s, (c.isClosedMap.isQuotientMap c fun σ => ⟨⟨_, Z.pos_phase (s σ)⟩, by simp [hs]⟩).continuous_iff.2
    ((Φ.continuous.comp continuous_subtype_val).congr fun z => (e z).symm)⟩, e⟩

end Residues

theorem IsWeilFunction.isIntegralIn {D : PrimeDivisors L Nat.Primes} {T : SlidingFunctions.Tower D Z} (h : IsWeilFunction T E r a f) : IsIntegralIn T E f := by
  refine ⟨h.field, a + 1, ?_⟩
  filter_upwards [h.small, (Nat.cofinite_eq_atTop ▸ Nat.Primes.coe_nat_injective.tendsto_cofinite).eventually_ge_atTop r] with p s l
  filter_upwards [SlidingFunctions.Packets.ae_inClass T p] with v m
  refine (pow_one (T.θ _) ▸ s _ m 1 one_pos).mono ?_
  rw [mul_one, pow_succ']
  gcongr
  exacts [l, Real.sqrt_le_iff.2 ⟨by positivity, mod_cast Nat.le_self_pow two_ne_zero _⟩]

theorem IsWeilFunction.exists_residue (ex : S.Existence) (h : IsWeilFunction S.T E r a f) (φ : ℝ →+ ℚ) (ℓ : ℕ) [Fact ℓ.Prime] :
    ∃ χ : GalQ → ℚ_[ℓ], IsResidue S.T (φ ∘ f) χ := by
  borelize ℚ_[ℓ]
  obtain ⟨M, -, -, val, row⟩ := exists_frame (f := fun _ : Unit => f) _ (fun _ => h.continuous) (fun _ => h.weight) fun _ => h.finite
  obtain ⟨x, rfl⟩ := val ()
  have int := h.isIntegralIn
  obtain ⟨𝒮, _, stable, rigid⟩ := S.superrigid (M := M) (fun l => let ⟨_, g, e⟩ := row l; ⟨E, g, by simpa only [e]⟩) (Residues.isFractional (ℓ := ℓ))
  let pull := (ContinuousMap.compRightAlgHom ℚ_[ℓ] ℚ_[ℓ] (S.T.galois : C(Z, GalQ))).toLinearMap
  have : FiniteDimensional ℚ_[ℓ] (𝒮.comap pull) := .of_injective (pull.restrict (q := 𝒮) fun _ => id) fun _ _ e =>
    Subtype.ext ((ContinuousMap.cancel_right S.T.surjective).1 (congrArg Subtype.val e))
  let ψ := (E : Set ℝ).indicator fun g => (φ g : ℚ_[ℓ])
  have hψ {g} (m : g ∈ E) : ψ g = φ g := Set.indicator_of_mem m _
  obtain ⟨_, C, small⟩ := id int
  have meas : Measurable ψ := (measurable_const (a := 0)).measurable_of_countable_ne <|
    (Set.countable_coe_iff.1 (Finsupp.Countable.of_moduleFinite (R := ℚ) (M := E))).mono fun _ n => Set.mem_of_indicator_ne_zero (Ne.symm n)
  obtain ⟨χ, k⟩ := Residues.exists_most S.T (𝒮.comap pull) (fun ω => ψ (M.val x (S.T.θ ω))) fun ξ t => by
    obtain ⟨J, _, w, _, -, co⟩ := exists_coordinates E
    have bound {H g} (s : Small E H g) : ‖ψ g‖ ≤ ∑ j, ‖(φ (w j) : ℚ_[ℓ])‖ := by
      obtain ⟨m, e, -⟩ := co H g s
      rw [hψ s.mem, e, map_sum, Rat.cast_sum]
      refine norm_sum_le_of_le _ fun j _ => ?_
      rw [← zsmul_eq_mul, map_zsmul]
      simpa using mul_le_of_le_one_left (norm_nonneg (φ (w j) : ℚ_[ℓ])) (Padic.norm_int_le_one (p := ℓ) (m j))
    obtain ⟨Φ, m, e, mono, lim⟩ := rigid ξ (fun _ z => ψ (M.val x z)) ⟨t, fun _ => meas.comp h.continuous.measurable, fun B => ⟨_, rarely_iff.2 <|
      (usual_of_primes (P := fun ω => Small E (ω.1 ^ C) (M.val x (S.T.θ ω))) t small).mono fun _ s => (bound s).not_gt⟩⟩ fun u =>
        int.reaches t (fun _ => .mk' (fun g => frac (u * (φ g : ℚ_[ℓ]))) (by simp [mul_add])) fun _ z m _ => by simp [hψ m]
    obtain ⟨χ, k⟩ := Residues.exists_factor ex Φ
    exact ⟨⟨χ, show pull χ ∈ 𝒮 from (ContinuousMap.ext k : pull χ = Φ) ▸ m⟩, e, mono, by
      simpa only [ConvergesTo, ← k, map_mul, map_inv, SlidingFunctions.Packets.galois_real, inv_one, mul_one] using! lim⟩
  refine ⟨χ.1, χ.1.2, Submodule.finiteDimensional_of_le (S₂ := (𝒮.comap pull).map (ContinuousMap.coeFnLinearMap _)) ?_, fun ε p => Integers.most_iff.2 ?_⟩
  · refine Submodule.span_le.2 (Set.range_subset_iff.2 (S.T.surjective.forall.2 fun g => ⟨χ.1.comp (.mulRight (S.T.galois g)), show pull _ ∈ 𝒮 from ?_, rfl⟩))
    convert stable _ χ.2 g using 1
    ext z; exact congrArg χ.1 (map_mul S.T.galois z g).symm
  · filter_upwards [Integers.most_iff.1 (k ε p),
      Integers.most_le_likely (Integers.likely_of_ae (Q := fun ω => Small E (ω.1 ^ C) (M.val x (S.T.θ ω))) small)] with ω l s
    rwa [hψ s.mem, dist_eq_norm'] at l

end FiniteCoverTheory.FrobeniusIntegralMatrices
