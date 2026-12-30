import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFieldSteps

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Subgroup Multiplicative
theorem exists_finite_fixing_roots (l5 : L5) {p : ℕ} [Fact p.Prime] (H : Subgroup (G0 p)) (o : IsOpen (H : Set (G0 p))) (m : ∀ g ∈ H, ∀ z : Qb p, z ^ p = 1 → g z = z) :
    ∃ T : Set (Qb p), T.Finite ∧ ∀ g ∈ H, (∀ β ∈ T, g β = β) → ∀ α : Qb p, IsFixedBySubgroup₅ H (α ^ p) → g α = α := by
  have hp : p.Prime := Fact.out
  let K := IntermediateField.fixedField H
  have : FiniteDimensional ℚ_[p] K.toSubmodule := (InfiniteGalois.isOpen_iff_finite K).1 (Subgroup.isOpen_mono ((IntermediateField.le_iff_le H K).1 le_rfl) o)
  have := FiniteDimensional.proper ℚ_[p] K.toSubmodule
  have e : ‖(p : Qb p)‖ = ‖(p : ℚ_[p])‖ := by rw [← map_natCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap']
  have r0 : 0 < ‖(p : ℚ_[p])‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 hp.ne_zero)
  have r1 : ‖(p : ℚ_[p])‖ < 1 := Padic.norm_p_lt_one
  obtain ⟨T, -, fT, hT⟩ := finite_cover_balls_of_compact (isCompact_closedBall (0 : K.toSubmodule) 1) (mul_pos (pow_pos r0 3) (pow_pos r0 p))
  choose s hs using fun u : Qb p => IsAlgClosed.exists_pow_nat_eq u hp.pos
  refine ⟨_, fT.image fun t : K.toSubmodule => s t.1, fun g k q α f => ?_⟩
  rcases eq_or_ne α 0 with rfl | a0
  · exact map_zero g
  obtain ⟨d, d0, d1, d2, -⟩ := rescale_to_shell (c := (p : ℚ_[p])⁻¹) (by rw [norm_inv]; exact (one_lt_inv₀ r0).2 r1) one_pos a0
  have ms : ∀ (g : G0 p) (d : ℚ_[p]) (x : Qb p), g (d • x) = d • g x := fun g d x => by rw [Algebra.smul_def, Algebra.smul_def, map_mul, g.commutes]
  refine smul_right_injective _ d0 ((ms g d α).symm.trans ?_)
  replace f : IsFixedBySubgroup₅ H ((d • α) ^ p) := fun g k => by rw [smul_pow, ms, f g k]
  rw [norm_inv, div_inv_eq_mul, one_mul] at d2
  beta_reduce
  generalize d • α = γ at *
  have c0 : γ ≠ 0 := norm_pos_iff.1 (r0.trans_le d2)
  obtain ⟨t, t1, t2⟩ := Set.mem_iUnion₂.1 (hT (a := ⟨γ ^ p, (IntermediateField.mem_fixedField_iff H _).2 f⟩) (mem_closedBall_zero_iff.2 ((norm_pow γ p).trans_le (pow_le_one₀ (norm_nonneg _) d1.le))))
  replace t2 : ‖t.1 - γ ^ p‖ < _ := mem_ball_iff_norm'.1 t2
  obtain ⟨y, y1, y2, y3⟩ := l5 p 1 1 (t.1 / γ ^ p) hp.not_dvd_one (by
    rw [div_sub_one (pow_ne_zero _ c0), norm_div, div_le_iff₀ (norm_pos_iff.2 (pow_ne_zero _ c0)), e, norm_pow]
    exact t2.le.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ r0.le d2 p) (pow_pos r0 3).le))
  have y0 : y ≠ 0 := by
    rintro rfl
    exact (pow_lt_one₀ r0.le r1 two_ne_zero).not_ge (by simpa [e] using y2)
  rw [one_mul, pow_one, eq_div_iff (pow_ne_zero _ c0), ← mul_pow, ← hs t] at y1
  have s0 : s t ≠ 0 := fun z => pow_ne_zero p (mul_ne_zero y0 c0) (by rw [y1, z, zero_pow hp.ne_zero])
  have b : g (s t) = s t := q _ ⟨t, t1, rfl⟩
  have := m g k (y * γ / s t) (by rw [div_pow, y1, div_self (pow_ne_zero _ s0)])
  rwa [map_div₀, map_mul, b, y3 g (by rw [map_div₀, f g k, show g t.1 = t.1 from by rw [← hs t.1, map_pow, b]]), div_left_inj' s0, mul_right_inj' y0] at this
theorem characterKernelOpen_of_coboundaries (_l2 : L2) (l5 : L5) (ku : CrossedMapsAreCoboundaries) : CharacterKernelOpen := by
  intro p _ G o
  have hp : p.Prime := Fact.out
  obtain ⟨ζ, z⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) p
  obtain ⟨ζ, rfl⟩ := z.isUnit hp.ne_zero
  have st := fun x : Qb p => stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) x
  let H := G ⊓ MulAction.stabilizer (G0 p) ζ.1
  have oH : IsOpen (H : Set (G0 p)) := o.inter (st _)
  have pw : ∀ g ∈ H, ∀ i : ℕ, g (ζ ^ i) = ζ ^ i := fun g k i => by rw [map_pow, show g ζ = ζ from k.2]
  obtain ⟨T, fT, hT⟩ := exists_finite_fixing_roots l5 H oH fun g k x e => by
    obtain ⟨i, -, rfl⟩ := z.eq_pow_of_pow_eq_one e
    exact pw g k i
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset ((oH.inter (fT.isOpen_biInter fun x _ => st x)).mem_nhds ⟨one_mem H, Set.mem_iInter₂.2 fun x _ => one_mem _⟩) ?_)
  rintro g ⟨k, q⟩
  refine ⟨⟨g, k.1⟩, mem_iInf.2 fun ⟨f, c⟩ => ?_, rfl⟩
  have z' := IsPrimitiveRoot.coe_units_iff.1 z
  let χ := AddChar.zmodChar p z'.pow_eq_one
  obtain ⟨α, a⟩ := ku p H (H.isClosed_of_isOpen oH) (fun h => χ (f (inclusion inf_le_left h)).toAdd) ⟨(c.comp_continuous (continuous_subtype_val.subtype_mk _)).comp fun x => χ x.toAdd, fun x y => by
    beta_reduce
    rw [map_mul, map_mul, toAdd_mul, AddChar.map_add_eq_mul]
    exact congrArg _ (Units.ext (pw x x.2 _).symm)⟩
  replace a : ∀ h : H, h.1 α = ζ ^ (f (inclusion inf_le_left h)).toAdd.val * α := fun h => congrArg Units.val (div_eq_iff_eq_mul.1 (a h).symm)
  have := (a ⟨g, k⟩).symm.trans (hT g k (Set.mem_iInter₂.1 q) α fun h m => by rw [map_pow, a ⟨h, m⟩, mul_pow, pow_right_comm, z.pow_eq_one, one_pow, one_mul])
  rw [mul_eq_right₀ α.ne_zero, z.pow_eq_one_iff_dvd, ← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val] at this
  exact this
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
