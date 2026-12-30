import Gln.AbelianVarieties.PadicPeriodBound.GradedLattices.CuspedLatticeOperators
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.PeriodBound.Scales

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundGradedLattices
open AbcFoundations HCone HeightLimitLattices
universe u v
open MumfordTateTateForms MumfordTateTateForms.Q HeightLimitLattices.Sc
namespace Sc
variable {K : IntermediateField ℚ ℂ} {n : ℕ} {J : Type} [Fintype J] {j : J → ℕ}

theorem small_ex (L : Type) [Field L] [NumberField L] : ∃ η, Small L η := by
  refine ⟨∑ b, ∑ σ : L →+* ℂ, ‖σ (RingOfIntegers.basis L b)‖, RingOfIntegers.basis L, ?_, fun b σ => ?_⟩
  · have := (integralBasis L).linearIndependent
    convert this using 2 with b
    exact (integralBasis_apply L b).symm
  · refine le_trans ?_ ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    exact (Finset.single_le_sum (f := fun σ : L →+* ℂ => ‖σ (RingOfIntegers.basis L b)‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ σ)).trans (Finset.single_le_sum
        (f := fun b => ∑ σ : L →+* ℂ, ‖σ (RingOfIntegers.basis L b)‖) (fun _ _ => by positivity) (Finset.mem_univ b))

theorem large (B c : ℝ) : ∃ k : ℕ, c ≤ k ∧ 4 ≤ k ∧ B * k ^ 3 ≤ Real.exp k := by
  obtain ⟨k, a, b, d⟩ := ((tendsto_natCast_atTop_atTop.eventually_ge_atTop c).and ((eventually_ge_atTop 4).and
    (ev_poly le_rfl B 3))).exists
  refine ⟨k, a, b, d.trans ?_⟩
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (by norm_num) (by push_cast; linarith [Real.add_one_le_exp 1]) k

theorem grp (X : Type) [Fintype X] [Nonempty X] : Nonempty (Group X) :=
  haveI : NeZero (card X) := ⟨card_ne_zero⟩
  ⟨((equivFin _).trans ((ZMod.finEquiv (card X)).toEquiv.trans Multiplicative.ofAdd)).group⟩

theorem exists_places_mul_mem_and_tendsto_zero [NumberField K] (hI : Complex.I ∈ K) {A : Arith} {Δ : Cusped K n} {Cr : Carrier n j} {s : ℕ}
    (E : Big A Δ Cr s) (H : ℕ → Subgroup (ℂ ≃ₐ[K] ℂ)) (hH : ∀ i, (H i).index ≠ 0) (γ₀ : ℂ ≃ₐ[K] ℂ)
    (et r : ℕ → ℝ) (h3 : ∀ i, E.Ar.X.H₁ i ≤ et i ∧ (E.m i : ℝ) ≤ et i) (h4 : ∀ i, 1 ≤ r i)
    (h5 : Tendsto (fun i => (H i).index * et i / r i) E.S.U (𝓝 0))
    (h6 : ∀ i, (E.Ar.n i + E.Ar.X.H₁ i) * (E.Ar.X.H₁ i + Real.log (r i)) ≤ et i) :
    ∃ O : E.Eye, O.V.s.r = r ∧ O.V.s.et = et ∧ (∀ i p, O.γ i p * γ₀ ∈ H i) ∧
      O.V.s.NormalizedTendsto (fun i => et i * card ((E.Ar.X.reg.G i × E.Ar.X.reg.σ i) × B (E.Ar.X.reg.L i))) 0 := by
  choose P fP σ γ p1 p2 p3 p4 p5 using fun i =>
    places hI (E.Sp i).ι (E.Sp i).κ (E.Sp i).ι_κ (E.Sp i).ext (H i) (hH i) γ₀
  obtain ⟨V, v1, v2, v3, v4⟩ := sight E.Ar.X.reg P σ p1 (fun i => Module.finrank ℚ K * (H i).index) et r p4
    (fun i => by exact_mod_cast p5 i) (fun i => (h3 i).1) h4 (by
      simpa only [mul_zero, mul_div_assoc, mul_assoc] using h5.const_mul (Module.finrank ℚ K : ℝ))
  choose q hq using v3
  have u : ∀ i δ, IsUnit (Aff.lin (C := E.S.C i) (Cr.θ _ (Δ.r (E.S.N i) δ))) := fun i δ =>
    (((Group.isUnit δ).map (Δ.r (E.S.N i))).map _).map _
  have uo : (Cr.θ ℂ Δ.Ω).det ≠ 0 := ((isUnit_iff_isUnit_det _).1 ((Δ.Y_unit _).map (Cr.θ ℂ))).ne_zero
  have d : (hat Cr ℂ Δ.Ω).det = 1 := by
    rw [hat, det_mul, det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ _)]
    simp [uo]
  have ua := (isUnit_iff_isUnit_det _).2 (d ▸ isUnit_one : IsUnit (det _))
  exact ⟨{ V := V, fine := fun i => by rw [v1, v2]; exact h6 i
           et := fun i => by rw [v2]; exact h3 i, γ := fun i p => γ i (q i p),
           σ_eq := fun i p x => by rw [hq]; exact p2 _ _ _, k := fun i p => (u i _).unit, k_eq := fun _ _ => rfl,
           a := ua.unit, a_eq := rfl }, v1, v2, fun i p => p3 _ _, v4⟩

theorem slow {U : Filter ℕ} (le : U ≤ atTop) (n₀ nb : ℕ → ℕ) (h : Tendsto nb U atTop) :
    ∃ t : ℕ → ℕ, Tendsto t U atTop ∧ ∀ᶠ i in U, n₀ (t i) ≤ nb i :=
  ⟨fun i => Nat.findGreatest (fun t => n₀ t ≤ nb i) i, tendsto_atTop.2 fun t => by
    filter_upwards [le (eventually_ge_atTop t), h.eventually_ge_atTop (n₀ t)] with i a b using Nat.le_findGreatest a b,
    (h.eventually_ge_atTop (n₀ 0)).mono fun i a => Nat.findGreatest_spec (P := fun t => n₀ t ≤ nb i) (Nat.zero_le i) a⟩

def DepthConditions {A : Arith} {Δ : Cusped K n} {Cr : Carrier n j} {s : ℕ} (E : Big A Δ Cr s) : Prop :=
  ∀ i, 1 ≤ E.τ i ∧ 1 ≤ E.m i ∧ E.Ar.X.H i = E.τ i * E.m i ∧ E.Ar.X.H₁ i ≤ E.m i ∧
    (E.Ar.n i + E.Ar.X.H₁ i) * (E.Ar.X.H₁ i + Real.log (E.τ i ^ 2 * E.m i)) ≤ E.m i

theorem exists_deep_placeData [NumberField K] (hI : Complex.I ∈ K) {A : Arith} {Δ : Cusped K n} {Cr : Carrier n j} {s : ℕ}
    (E : Big A Δ Cr s) (h : DepthConditions E) : (∃ O : E.Eye, O.Shallow) ∧ ∀ (H : ℕ → Subgroup (ℂ ≃ₐ[K] ℂ)) (c : ℕ) γ₀,
    (∀ i, (H i).index ≠ 0) → (∀ i, (H i).index ≤ c) → ∃ O : E.Eye, O.Deep ∧ ∀ i p, O.γ i p * γ₀ ∈ H i := by
  have t1 : ∀ i, (1 : ℝ) ≤ E.τ i := fun i => by exact_mod_cast (h i).1
  have m1 : ∀ i, (1 : ℝ) ≤ E.m i := fun i => by exact_mod_cast (h i).2.1
  have tm : ∀ i, (E.m i : ℝ) ≤ E.τ i * E.m i := fun i => by nlinarith [t1 i, m1 i]
  have tm' : ∀ i, (E.τ i * E.m i : ℝ) ≤ E.τ i ^ 2 * E.m i := fun i => by nlinarith [t1 i, m1 i, tm i]
  have t0 := fun x : ℝ => ((tendsto_natCast_atTop_atTop (R := ℝ)).comp E.τ_top).const_div_atTop x
  constructor
  · obtain ⟨O, o1, -⟩ := exists_places_mul_mem_and_tendsto_zero hI E (fun _ => ⊤) (fun _ => by simp) 1 (fun i => E.m i) (fun i => E.τ i * E.m i)
      (fun i => ⟨(h i).2.2.2.1, le_rfl⟩) (fun i => (m1 i).trans (tm i)) ((t0 1).congr fun i => by
        have := t1 i; have := m1 i
        simp only [Function.comp, Subgroup.index_top, Nat.cast_one]
        field_simp) fun i => le_trans (by
        have := E.Ar.X.reg.H₀_ge i
        have := Real.log_le_log (by linarith [m1 i, tm i]) (tm' i)
        exact mul_le_mul_of_nonneg_left (by linarith) (add_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (E.Ar.X.reg.H₀_ge i))))
        (h i).2.2.2.2
    exact ⟨O, .of_forall fun i => by rw [o1]⟩
  · intro H c γ₀ a b
    obtain ⟨O, o1, o2, o3, o4⟩ := exists_places_mul_mem_and_tendsto_zero hI E H a γ₀ E.Ar.X.H (fun i => E.τ i ^ 2 * E.m i)
      (fun i => ⟨E.Ar.X.le i, (tm i).trans (h i).2.2.1.ge⟩) (fun i => (m1 i).trans ((tm i).trans (tm' i)))
      (squeeze_zero (fun i => by rw [(h i).2.2.1]; positivity) (fun i => by
        have := t1 i; have := m1 i
        have : ((H i).index : ℝ) ≤ c := by exact_mod_cast b i
        rw [(h i).2.2.1]
        calc _ = (H i).index / (E.τ i : ℝ) := by field_simp
          _ ≤ c / (E.τ i : ℝ) := by gcongr) (t0 c))
      fun i => (h i).2.2.2.2.trans ((tm i).trans (h i).2.2.1.ge)
    exact ⟨O, ⟨.of_forall fun i => by rw [o1, o2]; exact ⟨le_rfl, le_rfl⟩, o4⟩, o3⟩

theorem big {A : Arith} {Δ : Cusped K n} {Cr : Carrier n j} {s : ℕ} (X : Fix Δ Cr) (E : Low Cr s) (P : Pre E.S)
    (hX : ∀ τ, 1 ≤ τ → ∃ n₀, ∀ i, ∃ (L : Type) (_ : Field L) (_ : NumberField L) (Sp : Split Δ L (E.S.N i)) (q : ℕ), 0 < q ∧
      ∃ m₀, ∀ m ≥ m₀, ∀ nw ≥ n₀,
        Nonempty (Dat X (E.S.C i) (Fin (E.S.J i)) Sp (E.S.T i) τ m nw (Fin q × Fin m) fun p => p.2))
    (nb : Tendsto P.nb E.S.U atTop) (up : ∀ Y : Ext E.S.reg, Nonempty (Upper A Y P.src P.n)) (hy : P.y = P.Pl.pt E.D.κ)
    (hh : ∀ w i, P.h w i = word Δ Cr (E.S.C i) (X.en w)) :
    ∃ Y u τ m a b Sp nw c d, DepthConditions (⟨E, ⟨P, Y, u⟩, X, τ, m, a, b, hy, hh, Sp, nw, c, d⟩ : Big A Δ Cr s) := by
  choose n₀ h₀ using fun t => hX (t + 1) (Nat.le_add_left _ _)
  obtain ⟨t, t1, t2⟩ := slow E.S.le n₀ _ nb
  choose L fL nL Sp q q0 m₀ dat using fun i => h₀ (t i) i
  choose η hη using fun i => small_ex (L i)
  choose k k1 k2 k3 using fun i => large
    (2 * (card (E.S.G i) * card (E.S.σ i) * q i * card (B (L i))) + 2 + (t i + 1 : ℕ) ^ 2)
    (max (max (η i) (E.S.H₀ i)) (max (m₀ i) (P.n i)))
  simp only [max_le_iff, Nat.cast_le] at k1
  have k4 : ∀ i, (4 : ℝ) ≤ k i := fun i => by exact_mod_cast k2 i
  have k5 : ∀ i, k i ≤ k i ^ 3 := fun i => Nat.le_self_pow (by norm_num) _
  have k6 : ∀ i, 4 * (k i : ℝ) ^ 2 ≤ k i ^ 3 := fun i => by nlinarith [k4 i]
  have k7 : ∀ i, (k i : ℝ) ^ 3 ≤ (t i + 1 : ℕ) * (k i ^ 3 : ℕ) := fun i => by
    push_cast
    exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_left (Nat.cast_nonneg _))
  haveI : Infinite Nat.Primes := Nat.infinite_setOf_prime.to_subtype
  choose Pm hP using fun i => Infinite.exists_subset_card_eq Nat.Primes (k i * (i + 1))
  have ne : ∀ i, Nonempty (Fin (q i) × Fin (k i ^ 3)) := fun i =>
    ⟨⟨0, q0 i⟩, ⟨0, by have := k2 i; have := k5 i; omega⟩⟩
  let Y : Ext E.S.reg :=
    { L := L, μ := fun i => Fin (q i) × Fin (k i ^ 3), grp := fun i => (grp _).some, deg := fun i p => p.2
      deg_lt := fun i p => by
        rw [card_prod, card_fin, card_fin]
        exact p.2.2.trans_le (Nat.le_mul_of_pos_left _ (q0 i))
      H := fun i => (t i + 1 : ℕ) * (k i ^ 3 : ℕ), H₁ := fun i => k i, ge := fun i => (k1 i).1.2
      le := fun i => by nlinarith [k4 i, k6 i, k7 i]
      sq := fun i => by nlinarith [k4 i, k6 i, k7 i]
      small := ⟨1, .of_forall fun i => ⟨(hη i).mono (by rw [one_mul]; exact (k1 i).1.1), by
        rw [one_mul, Real.log_le_iff_le_exp (by positivity)]
        refine le_trans ?_ (k3 i)
        simp only [card_prod, card_fin]
        push_cast
        have : (1 : ℝ) ≤ k i ^ 3 := by nlinarith [k4 i, k6 i]
        nlinarith [show (0 : ℝ) ≤ (t i + 1) ^ 2 * k i ^ 3 by positivity]⟩⟩
      Pm := Pm
      Pm_ne := fun i => Finset.card_pos.1 (by rw [hP]; have := k2 i; positivity)
      many := (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left E.S.le).congr fun i => by
        have := k4 i
        rw [hP]; push_cast; field_simp }
  have k8 : ∀ i, (k i : ℝ) ≤ (k i ^ 3 : ℕ) := fun i => by exact_mod_cast k5 i
  refine ⟨Y, (up Y).some, fun i => t i + 1, fun i => k i ^ 3, tendsto_atTop_mono (fun i => Nat.le_succ _) t1,
    .of_forall fun i => ⟨rfl, k8 i⟩, Sp, fun i => max (P.nb i) (n₀ (t i)), t2.mono fun i a => max_eq_left a,
    fun i => (dat i _ ((k1 i).2.1.trans (k5 i)) _ (le_max_right _ _)).some, fun i =>
    ⟨Nat.le_add_left _ _, le_trans (by have := k2 i; omega) (k5 i), rfl, k8 i, ?_⟩⟩
  change ((P.n i : ℝ) + k i) * (k i + Real.log ((t i + 1 : ℕ) ^ 2 * (k i ^ 3 : ℕ))) ≤ (k i ^ 3 : ℕ)
  have := k4 i
  have a : Real.log ((t i + 1 : ℕ) ^ 2 * (k i ^ 3 : ℕ)) ≤ k i := by
    rw [Real.log_le_iff_le_exp (by push_cast; positivity), Nat.cast_pow]
    exact le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)) (k3 i)
  have b : (P.n i : ℝ) ≤ k i := by exact_mod_cast (k1 i).2.2
  calc _ ≤ ((P.n i : ℝ) + k i) * (k i + k i) := by gcongr
    _ ≤ ((k i : ℝ) + k i) * (k i + k i) := by gcongr
    _ ≤ _ := by push_cast; linarith [k6 i]

end Sc
end PeriodBoundGradedLattices
