import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.ConstantExtension.UniformiserRootTorsor

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
  {Ω : Type} [Field Ω] [Algebra F Ω] [IsGalois F Ω] [Algebra k Ω] [IsScalarTower k F Ω]
  {O : ValuationSubring Ω} {V : Place k F} {t : F}

theorem exists_stabilises_map_root_eq (hO : O.comap (algebraMap F Ω) = V.1) (ht : IsUnif V t) {N : ℕ} (hN : 0 < N) {x w : Ω}
    (hx : x ^ N = algebraMap F Ω t) (hw : w ^ N = algebraMap F Ω t) :
    ∃ δ : Ω ≃ₐ[F] Ω, stabilisesValuationRing O δ ∧ δ w = x := by
  obtain ⟨s, e, -, hs0, he, -, hv, hj, -, -, -, hex⟩ :=
    stabiliser_action_finite_level (k := k) hO ht (FiniteGaloisIntermediateField.adjoin F {w}).toIntermediateField
  have ht0 : algebraMap F Ω t ≠ 0 := (map_ne_zero_iff _ (algebraMap F Ω).injective).2 ht.1
  have hw0 : w ≠ 0 := by
    intro h0
    rw [h0, zero_pow hN.ne'] at hw
    exact ht0 hw.symm
  have hvt1 : O.valuation (algebraMap F Ω t) < 1 := by
    have h := ht.2.1
    rw [← hO] at h
    exact (comap_valuation_lt_one_iff₆ _ _ t).1 h
  obtain ⟨j, hjx⟩ := hj w (FiniteGaloisIntermediateField.subset_adjoin F {w} rfl) hw0
  have hu00 : O.valuation s ≠ 0 := (Valuation.ne_zero_iff _).2 hs0
  have hu01 : O.valuation s < 1 := by
    by_contra h
    have h' := one_le_pow₀ (n := e) (not_lt.1 h)
    rw [← hv] at h'
    exact absurd hvt1 (not_lt.2 h')
  have hinj := zpow_right_injective₀ (lt_of_le_of_ne zero_le (Ne.symm hu00)) (ne_of_lt hu01)
  have hje : j * N = e := by
    apply hinj
    simp only
    rw [zpow_mul, ← hjx, zpow_natCast, ← map_pow, hw, zpow_natCast]
    exact hv
  have hNpos : (0 : ℤ) ≤ N := by positivity
  have hepos : (0 : ℤ) < e := by exact_mod_cast he
  have hj0 : 0 < j := by nlinarith
  obtain ⟨jn, rfl⟩ := Int.eq_ofNat_of_zero_le hj0.le
  have hjn : 0 < jn := by exact_mod_cast hj0
  have hemj : e = jn * N := by exact_mod_cast hje.symm
  obtain ⟨c0, hc0⟩ := exists_algebraMap_eq_of_pow_eq_one₂ (k := k) hN (show (x / w) ^ N = 1 by rw [div_pow, hx, hw, div_self ht0])
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq c0 hjn
  have hce : c ^ e = 1 := by
    rw [hemj, pow_mul, hc]
    apply (algebraMap k Ω).injective
    rw [map_pow, hc0, div_pow, hx, hw, div_self ht0, map_one]
  obtain ⟨δ, hδ, hA⟩ := hex c hce
  have h2 := actsByConstant_pow (algebraMap_const_mem_of_comap_eq hO) hA jn
  rw [hc] at h2
  have h3 := actsByConstant_of_valuation_eq hO ht hδ (pow_ne_zero jn hs0) (show O.valuation w = _ by rw [hjx, map_pow, zpow_natCast]) h2
  obtain ⟨c1, hc1⟩ := exists_algebraMap_eq_of_pow_eq_one₂ (k := k) hN (show (δ w / w) ^ N = 1 by
    rw [div_pow, ← map_pow, hw, δ.commutes, div_self ht0])
  unfold actsByConstant at h3
  rw [← hc1] at h3
  have h4 := eq_of_congruentToConstant_algebraMap (algebraMap_const_mem_of_comap_eq hO) h3
  refine ⟨δ, hδ, ?_⟩
  rw [h4, hc0] at hc1
  exact ((div_left_inj' hw0).1 hc1).symm

theorem exists_stabilises_map_compatible_roots_eq (hO : O.comap (algebraMap F Ω) = V.1) (ht : IsUnif V t) {x w : ℕ → Ω}
    (hx : ∀ n : ℕ, x n ^ n.factorial = algebraMap F Ω t) (hw : ∀ n : ℕ, w n ^ n.factorial = algebraMap F Ω t)
    (hx' : ∀ n : ℕ, x (n + 1) ^ (n + 1) = x n) (hw' : ∀ n : ℕ, w (n + 1) ^ (n + 1) = w n) :
    ∃ δ : Ω ≃ₐ[F] Ω, stabilisesValuationRing O δ ∧ ∀ n : ℕ, δ (w n) = x n := by
  let C : ℕ → Set (Ω ≃ₐ[F] Ω) := fun n => {δ | stabilisesValuationRing O δ ∧ δ (w n) = x n}
  have hcl : ∀ n, IsClosed (C n) := fun n =>
    (isClosed_stabilisesValuationRing O).inter (isClosed_setOf_algEquiv_apply (w n) (fun y => y = x n))
  obtain ⟨δ, hδ⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C
    (fun n δ h => ⟨h.1, by rw [← hw', map_pow, h.2, hx']⟩)
    (fun n => exists_stabilises_map_root_eq hO ht n.factorial_pos (hx n) (hw n)) (hcl 0).isCompact hcl
  exact ⟨δ, (Set.mem_iInter.1 hδ 0).1, fun n => (Set.mem_iInter.1 hδ n).2⟩

theorem exists_compatible_factorial_roots {Ω : Type} [Field Ω] [IsAlgClosed Ω] (t : Ω) :
    ∃ q : ℕ → Ω, (∀ n : ℕ, q n ^ n.factorial = t) ∧ ∀ n : ℕ, q (n + 1) ^ (n + 1) = q n := by
  choose f hf using fun (a : Ω) (n : ℕ) => IsAlgClosed.exists_pow_nat_eq a (Nat.succ_pos n)
  let q : ℕ → Ω := fun n => Nat.rec t (fun m a => f a m) n
  have h : ∀ n : ℕ, q (n + 1) ^ (n + 1) = q n := fun n => hf (q n) n
  refine ⟨q, fun n => ?_, h⟩
  induction n with
  | zero => exact pow_one t
  | succ n ih => rw [Nat.factorial_succ, pow_mul, h, ih]

end
end AbsoluteGrothendieck.CurveSurfaceGroup
