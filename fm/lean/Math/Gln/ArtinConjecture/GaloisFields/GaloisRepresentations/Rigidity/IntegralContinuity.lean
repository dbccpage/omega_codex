import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.Rigidity.SocleLine
import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.InductiveLift.CongruenceKernel

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open scoped Matrix
open IsLocalRing LocalLiftingRing CharactersWithLocalConditions AutomorphyLiftingStatement ArtinGalois.Lift
noncomputable section
namespace ArtinGaloisProofs.SquareZeroLineRigidity

section cont
variable {p : ℕ} [Fact p.Prime] {E : Cf p}

theorem mem_integers_iff_norm_le_one₃ {x : Ql p} : x ∈ OE E ↔ x ∈ E ∧ ‖x‖ ≤ 1 :=
  Subring.mem_inf.trans (and_congr Iff.rfl (mem_Ol' x))

theorem isCompact_coeffIntegers (fd : FiniteDimensional ℚ_[p] E) : IsCompact (OE E : Set (Ql p)) := by
  let V : Submodule ℚ_[p] (Ql p) := E.toSubalgebra.toSubmodule
  have : FiniteDimensional ℚ_[p] V := fd
  have := FiniteDimensional.proper ℚ_[p] V
  convert (isCompact_closedBall (0 : V) 1).image continuous_subtype_val using 1
  ext x
  simp only [SetLike.mem_coe, mem_integers_iff_norm_le_one₃, Set.mem_image, mem_closedBall_zero_iff]
  exact ⟨fun h => ⟨⟨x, h.1⟩, h.2, rfl⟩, fun ⟨y, h, e⟩ => e ▸ ⟨y.2, h⟩⟩

theorem net' (fd : FiniteDimensional ℚ_[p] E) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (OE E), ∀ o : OE E, ∃ t ∈ T, ‖((o - t : OE E) : Ql p)‖ < ε := by
  have : CompactSpace (OE E) := isCompact_iff_compactSpace.1 (isCompact_coeffIntegers fd)
  obtain ⟨T, -, h1, h2⟩ := finite_cover_balls_of_compact (isCompact_univ (X := OE E)) hε
  refine ⟨h1.toFinset, fun o => ?_⟩
  simpa [Subtype.dist_eq, dist_eq_norm] using h2 (Set.mem_univ o)

theorem norm_add_lt_of_lt₄ {x y : Ql p} {c : ℝ} (hx : ‖x‖ < c) (hy : ‖y‖ < c) : ‖x + y‖ < c :=
  lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max x y) (max_lt hx hy)

theorem p_ne' : (p : Ql p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero

theorem bound (fd : FiniteDimensional ℚ_[p] E) :
    ∃ c : ℝ, c < 1 ∧ ∀ o : OE E, ‖(o : Ql p)‖ < 1 → ‖(o : Ql p)‖ ≤ c := by
  classical
  obtain ⟨T, hT⟩ := net' fd (norm_pos_iff.2 (p_ne' (p := p)))
  have hp1 : ‖((p : OE E) : Ql p)‖ < 1 := by simpa using norm_p' (p := p)
  obtain ⟨ϖ, h1, h2⟩ := Finset.exists_max_image ((insert (p : OE E) T).filter
    fun o : OE E => ‖(o : Ql p)‖ < 1) (fun o : OE E => ‖(o : Ql p)‖) ⟨p, by simpa using hp1⟩
  have h3 : ‖(p : Ql p)‖ ≤ ‖(ϖ : Ql p)‖ := by simpa using h2 p (by simpa using hp1)
  refine ⟨‖(ϖ : Ql p)‖, (Finset.mem_filter.1 h1).2, fun o ho => ?_⟩
  obtain ⟨t, ht, h5⟩ := hT o
  have h6 : ‖(t : Ql p)‖ < 1 := by
    have := norm_add_lt_of_lt₄ ho ((norm_neg _).trans_lt (h5.trans (norm_p' (p := p))))
    simpa using this
  have h7 := h2 t (by simp [ht, h6])
  have := IsUltrametricDist.norm_add_le_max ((o - t : OE E) : Ql p) t
  simpa using this.trans (max_le (h5.le.trans h3) h7)

theorem jac_norm {x : OE E} (hx : x ∈ Ring.jacobson (OE E)) : ‖(x : Ql p)‖ < 1 := by
  by_contra h
  have h1 : ‖(x : Ql p)‖ = 1 := le_antisymm (norm_coe_integer_le_one₁₁ x) (not_lt.1 h)
  have hx0 : (x : Ql p) ≠ 0 := fun e => by simp [e] at h1
  have hu : IsUnit x := by
    refine ⟨⟨x, ⟨(x : Ql p)⁻¹, mem_integers_iff_norm_le_one₃.2 ⟨E.inv_mem (mem_integers_iff_norm_le_one₃.1 x.2).1, by rw [norm_inv, h1, inv_one]⟩⟩, ?_, ?_⟩, rfl⟩
    · exact Subtype.ext (by push_cast; exact mul_inv_cancel₀ hx0)
    · exact Subtype.ext (by push_cast; exact inv_mul_cancel₀ hx0)
  exact (Ring.jacobson_lt_top (R := OE E)).ne (Ideal.eq_top_of_isUnit_mem _ hx hu)

theorem pow_bound {c : ℝ} (hc0 : 0 ≤ c) (hJ : ∀ x ∈ Ring.jacobson (OE E), ‖(x : Ql p)‖ ≤ c) :
    ∀ N : ℕ, ∀ x ∈ (Ring.jacobson (OE E)) ^ N, ‖(x : Ql p)‖ ≤ c ^ N := by
  intro N
  induction N with
  | zero => intro x _; simpa using norm_coe_integer_le_one₁₁ x
  | succ N ih =>
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun a b ha hb => ?_)
    · push_cast
      rw [norm_mul, pow_succ]
      exact mul_le_mul (ih a ha) (hJ b hb) (norm_nonneg _) (pow_nonneg hc0 _)
    · push_cast
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)

theorem contOn (fd : FiniteDimensional ℚ_[p] E) {H : Subgroup G} {η : G → ℤˣ} {r : Rep p (OE E)}
    (hom : IsTwistedGroupHom η H r) (hc : LocalLiftingRing.Cont H (Ring.jacobson (OE E)) r) :
    ContinuousOn (fun g => (r g).val.map fun o : OE E => (o : Ql p)) H := by
  obtain ⟨c, hc1, hcb⟩ := bound fd
  have hc0 : 0 ≤ c := le_trans (norm_nonneg _) (hcb (p : OE E) (by simpa using norm_p' (p := p)))
  have hJ : ∀ x ∈ Ring.jacobson (OE E), ‖(x : Ql p)‖ ≤ c := fun x hx => hcb x (jac_norm hx)
  intro b hb
  refine continuousWithinAt_pi.2 fun i => continuousWithinAt_pi.2 fun j => ?_
  rw [Metric.continuousWithinAt_iff']
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε hc1
  obtain ⟨U, hU, hUp⟩ := (ArtinGaloisProofs.LiftingIterationStep.cont_th hc (fun _ => η b)) N
  have ht : Filter.Tendsto (fun g : G => b⁻¹ * g) (nhds b) (nhds 1) := by
    have := (continuous_mul_left b⁻¹).tendsto b
    rwa [inv_mul_cancel] at this
  filter_upwards [nhdsWithin_le_nhds (ht hU), self_mem_nhdsWithin] with g hgU hgH
  have hbg : b⁻¹ * g ∈ H := H.mul_mem (H.inv_mem hb) hgH
  have e := hom b hb (b⁻¹ * g) hbg
  rw [mul_inv_cancel_left] at e
  have hD := hUp (b⁻¹ * g) hgU hbg
  have key : ((r g).val - (r b).val) i j ∈ (Ring.jacobson (OE E)) ^ N := by
    have e2 : (r g).val - (r b).val = (r b).val * ((th (η b) (r (b⁻¹ * g))).val - 1) := by
      rw [e, Units.val_mul, Matrix.mul_sub, Matrix.mul_one]
    rw [e2, Matrix.mul_apply]
    exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (hD k j)
  have hk := pow_bound hc0 hJ N _ key
  rw [dist_eq_norm]
  simp only [Matrix.map_apply]
  have : ((r g).val i j : Ql p) - ((r b).val i j : Ql p) = ((((r g).val - (r b).val) i j : OE E) : Ql p) := by
    simp [Matrix.sub_apply]
  rw [this]
  exact hk.trans_lt hN

end cont
end ArtinGaloisProofs.SquareZeroLineRigidity
