import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part06

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open AbsoluteGrothendieck.ResiduesAndForms.C.Res PowerSeries Finsupp Matrix AbsoluteGrothendieck.ClassGroupPTorsion.C
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv LL dm IsRiemannGenus)
open scoped Classical
section
variable {k : Type} [Field k]
theorem algebraMap_laurentSeries_eq_single₂ (c : k) : algebraMap k (LaurentSeries k) c = HahnSeries.single 0 c := by
  rw [HahnSeries.algebraMap_apply']; simp [← HahnSeries.C_apply]
def laurentEulerOperator (f : LaurentSeries k) : LaurentSeries k := ⟨fun j => j * f.coeff j, f.isPWO_support.mono fun _ h e => h (mul_eq_zero_of_right _ e)⟩
theorem laurentEulerOperator_mul (f g : LaurentSeries k) : laurentEulerOperator (f * g) = f * laurentEulerOperator g + g * laurentEulerOperator f := by
  ext n
  have s : ∀ f : LaurentSeries k, (laurentEulerOperator f).support ⊆ f.support := fun f _ h e => h (mul_eq_zero_of_right _ e)
  rw [mul_comm g, HahnSeries.coeff_add, HahnSeries.coeff_mul_right' g.isPWO_support (s g), HahnSeries.coeff_mul_left' f.isPWO_support (s f), ← Finset.sum_add_distrib]
  change (n : k) * (f * g).coeff n = _
  rw [HahnSeries.coeff_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [← (Finset.mem_addAntidiagonal.1 hz).2.2]
  simp only [laurentEulerOperator]
  push_cast; ring
theorem euler_algebraMap_eq_zero (c : k) : laurentEulerOperator (algebraMap k (LaurentSeries k) c) = 0 := by
  ext n
  rw [algebraMap_laurentSeries_eq_single₂]
  by_cases h : n = 0 <;> simp [laurentEulerOperator, h]
end
theorem derivation_chain_rule_algHom (hs : HS) {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [IsAlgClosed k] [CharP k p] (Y : Fn k) (d : Derivation k Y.F Y.F) (x : Y.F) (dx : d x = 1) {L : Type} [Field L] [Algebra k L] (θ : Y.F →ₐ[k] L)
    (D : L → L) (h1 : ∀ f g, D (f + g) = D f + D g) (h2 : ∀ f g, D (f * g) = f * D g + g * D f) (h3 : ∀ c, D (algebraMap k L c) = 0) (a : Y.F) : D (θ a) = θ (d a) * D (θ x) :=
  ((hs p k Y d x dx).2.2.2.1 L).2 θ (Derivation.mk' ⟨⟨D, h1⟩, fun c f => by
    simp only [Algebra.smul_def, RingHom.id_apply, h2, h3, mul_zero, add_zero]⟩ h2) a
theorem euler_chain_rule (hs : HS) {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [IsAlgClosed k] [CharP k p] (Y : Fn k) (d : Derivation k Y.F Y.F) (x : Y.F) (dx : d x = 1) (θ : Y.F →ₐ[k] LaurentSeries k) (a : Y.F) :
    laurentEulerOperator (θ a) = θ (d a) * laurentEulerOperator (θ x) :=
  derivation_chain_rule_algHom hs Y d x dx θ laurentEulerOperator (fun f g => by ext n; simp [laurentEulerOperator, mul_add]) laurentEulerOperator_mul euler_algebraMap_eq_zero a
theorem functionFieldAuxiliaryStatement_of : HS → ExpansionAtPlace → FunctionFieldAuxiliaryStatement := by
  intro hs hx p _ k _ _ _ Y d x dx V u hu
  refine ⟨?_, fun θ h a j => ?_⟩
  · have m : u ∈ V.1 := (V.1.valuation_le_one_iff _).1 hu.2.1.le
    obtain ⟨t, t1, t2, t3⟩ := hx k Y V ⟨u, m⟩ hu
    have inj : Function.Injective ((HahnSeries.ofPowerSeries ℤ k).comp t) := HahnSeries.ofPowerSeries_injective.comp ((injective_iff_map_eq_zero t).2 fun a e =>
      Subtype.ext (((t3 a ((ord V a.1).toNat + 1)).1 (e ▸ dvd_zero _)).resolve_right (by omega)))
    have l : ∀ a : V.1, IsFractionRing.lift (K := Y.F) inj a.1 = HahnSeries.ofPowerSeries ℤ k (t a) := IsFractionRing.lift_algebraMap inj
    let θ : Y.F →ₐ[k] LaurentSeries k := ⟨IsFractionRing.lift inj, fun c => (l ⟨_, V.2.1 c⟩).trans (by rw [t2, algebraMap_laurentSeries_eq_single₂]; simp [← HahnSeries.C_apply])⟩
    have e : θ u = HahnSeries.single 1 1 := (l ⟨u, m⟩).trans (by rw [t1, HahnSeries.ofPowerSeries_X])
    refine ⟨θ, hu, e, fun a n => ?_⟩
    rcases eq_or_ne a 0 with rfl | a0
    · simp [OrderAtPlaceBound]
    obtain ⟨N, M, h1, h2⟩ : ∃ N M : ℕ, 0 ≤ ord V a + N ∧ n + N = M := ⟨(-ord V a).toNat + (-n).toNat, (n + ((-ord V a).toNat + (-n).toNat : ℕ)).toNat, by omega, by omega⟩
    have b0 : a * u ^ N ≠ 0 := mul_ne_zero a0 (pow_ne_zero _ hu.1)
    have o : ord V (a * u ^ N) = ord V a + N := by rw [ord_mul V a0 (pow_ne_zero _ hu.1), ord_pow, ord_unif V hu, mul_one]
    have b : a * u ^ N ∈ V.1 := (mem_iff_ord V _).2 (o ▸ h1)
    have c : ∀ j, (θ a).coeff j = (HahnSeries.ofPowerSeries ℤ k (t ⟨_, b⟩)).coeff (j + N) := fun j => by
      rw [← l]
      change _ = (θ (a * u ^ N)).coeff _
      rw [map_mul, map_pow, e, HahnSeries.single_pow, nsmul_eq_mul, mul_one, HahnSeries.coeff_mul_single_add, one_pow, mul_one]
    have g := t3 ⟨_, b⟩ M
    simp only [OrderAtPlaceBound, b0, a0, false_or, o, X_pow_dvd_iff] at g ⊢
    rw [show n ≤ ord V a ↔ M ≤ ord V a + N by omega, ← g]
    refine ⟨fun z j l => ?_, fun z j l => ?_⟩
    · rw [c, PowerSeries.coeff_coe]
      split_ifs
      · rfl
      · exact z _ (by omega)
    · have := z (j - N) (by omega)
      rwa [c, sub_add_cancel, HahnSeries.ofPowerSeries_apply_coeff] at this
  · have e := euler_chain_rule hs Y d x dx θ u
    have s : laurentEulerOperator (HahnSeries.single 1 1 : LaurentSeries k) = HahnSeries.single 1 1 := by
      ext n
      by_cases h : n = 1 <;> simp [laurentEulerOperator, h]
    rw [h.2.1, s] at e
    have d0 : θ (d u) ≠ 0 := fun z => by simp [z] at e
    have : θ (d a / d u) * HahnSeries.single 1 1 = laurentEulerOperator (θ a) := by
      rw [euler_chain_rule hs Y d x dx, e, map_div₀]; field_simp
    have := congrArg (·.coeff (j + 1)) this
    simpa [HahnSeries.coeff_mul_single_add, laurentEulerOperator] using this
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
