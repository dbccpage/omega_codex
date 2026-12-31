import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.IntermediateStatements

namespace AbsoluteGrothendieck.ProLQuotientsDensityOne.DensityOneEigenforms
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal
noncomputable section

variable {p : ℕ} [Fact p.Prime] {U : Type} [Group U] [TopologicalSpace U] [IsTopologicalGroup U]

omit [TopologicalSpace U] [IsTopologicalGroup U] in
theorem ad_pow {w : U → ℂ_[p]} (ha : ∀ u v : U, w (u * v) = w u + w v) (u : U) (n : ℕ) : w (u ^ n) = n * w u := by
  induction n with
  | zero =>
    have h := ha 1 1
    rw [one_mul] at h
    simpa using left_eq_add.1 h
  | succ n ih => rw [pow_succ, ha, ih]; push_cast; ring

theorem ad_kill [CompactSpace U] {w : U → ℂ_[p]} (hc : Continuous w) (ha : ∀ u v : U, w (u * v) = w u + w v) (u : U)
    (hu : ∀ V : Subgroup U, V.Normal → IsOpen (V : Set U) → (∃ a : ℕ, V.index = p ^ a) → u ∈ V) : w u = 0 := by
  have h1 : w 1 = 0 := by simpa using ad_pow ha 1 0
  have hi : ∀ v : U, w v⁻¹ = - w v := fun v => by
    have h := ha v v⁻¹
    rw [mul_inv_cancel, h1] at h
    exact (neg_eq_of_add_eq_zero_right h.symm).symm
  obtain ⟨C, hC⟩ := (isCompact_range hc).isBounded.exists_norm_le
  have hp : ‖(p : ℂ_[p])‖ < 1 := by
    have h : (p : ℂ_[p]) = ((algebraMap ℚ_[p] (PadicAlgCl p) (p : ℚ_[p]) : PadicAlgCl p) : ℂ_[p]) := by
      rw [map_natCast]; exact (map_natCast (algebraMap (PadicAlgCl p) ℂ_[p]) p).symm
    rw [h, PadicComplex.norm_extends']
    exact Padic.norm_p_lt_one
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun r hr => ?_)
  rw [zero_add]
  let V : Subgroup U :=
    { carrier := {v | ‖w v‖ < r}
      one_mem' := by simpa [h1] using hr
      mul_mem' := fun {a b} h h' => by
        show ‖w (a * b)‖ < r
        rw [ha]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h h')
      inv_mem' := fun {a} h => by
        show ‖w a⁻¹‖ < r
        rw [hi, norm_neg]
        exact h }
  have hN : V.Normal := ⟨fun a h g => by
    show ‖w (g * a * g⁻¹)‖ < r
    rw [ha, ha, hi, show w g + w a + - w g = w a by ring]
    exact h⟩
  have hO : IsOpen (V : Set U) := isOpen_lt hc.norm continuous_const
  have : Finite (U ⧸ V) := Subgroup.quotient_finite_of_isOpen V hO
  have ht : Filter.Tendsto (fun n : ℕ => ‖(p : ℂ_[p])‖ ^ n * C) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hp).mul_const C
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hr)).exists
  have hP : IsPGroup p (U ⧸ V) := fun z => by
    obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective z
    refine ⟨n, ?_⟩
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    show ‖w (v ^ p ^ n)‖ < r
    rw [ad_pow ha, norm_mul, Nat.cast_pow, norm_pow]
    exact (mul_le_mul_of_nonneg_left (hC _ ⟨v, rfl⟩) (by positivity)).trans_lt hn
  exact le_of_lt (hu V hN hO (IsPGroup.iff_card.1 hP))

theorem ad_lift {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] {V : Subgroup F}
    {F1 : Type} [Group F1] [TopologicalSpace F1] [T2Space F1] {q : V →* F1} (hO : IsOpen (V : Set F)) (hq : Up p V q)
    {w1 : F → ℂ_[p]} (hc : ContinuousOn w1 (V : Set F)) (ha : ∀ u ∈ V, ∀ v ∈ V, w1 (u * v) = w1 u + w1 v) :
    ∃ w : F1 → ℂ_[p], Continuous w ∧ (∀ v v' : F1, w (v * v') = w v + w v') ∧ ∀ u : V, w (q u) = w1 u := by
  have : CompactSpace V := isCompact_iff_compactSpace.1 (V.isClosed_of_isOpen hO).isCompact
  have c1 : Continuous fun u : V => w1 u := continuousOn_iff_continuous_restrict.1 hc
  have a1 : ∀ u v : V, w1 (u * v : V) = w1 u + w1 v := fun u v => ha _ u.2 _ v.2
  have h : ∀ u : V, w1 ((Function.surjInv hq.2.1 (q u) : V) : F) = w1 u := fun u => by
    have h0 := ad_kill c1 a1 (Function.surjInv hq.2.1 (q u) * u⁻¹) ((hq.2.2 _).1 (by simp [Function.surjInv_eq]))
    have h1 := a1 (Function.surjInv hq.2.1 (q u) * u⁻¹) u
    rw [inv_mul_cancel_right, h0, zero_add] at h1
    exact h1
  refine ⟨fun v => w1 ((Function.surjInv hq.2.1 v : V) : F), ?_, fun v v' => ?_, h⟩
  · rw [(hq.1.isClosedMap.isQuotientMap hq.1 hq.2.1).continuous_iff]
    exact c1.congr fun u => (h u).symm
  · obtain ⟨u, rfl⟩ := hq.2.1 v
    obtain ⟨u', rfl⟩ := hq.2.1 v'
    rw [← map_mul]
    exact (h _).trans ((a1 u u').trans (congrArg₂ _ (h u).symm (h u').symm))

end
end AbsoluteGrothendieck.ProLQuotientsDensityOne.DensityOneEigenforms
