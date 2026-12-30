import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.Deformation.Core
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.Cocycles.IntegralModel

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension MvPowerSeries
open scoped MvPowerSeries.WithPiTopology
def pairingCoefficients {A : Type} [CommRing A] {g : ℕ} (x : Fin g ⊕ Fin g → A) : Fin g ⊕ Fin g → A := Sum.elim (fun i => -x (.inr i)) fun i => x (.inl i)
theorem s5_mu {A : Type} [CommRing A] {g : ℕ} (x v : Fin g ⊕ Fin g → A) : ∑ i, pairingCoefficients x i * v i = mu x v := by
  simp [mu, pairingCoefficients, Fintype.sum_sum_type, neg_add_eq_sub]
variable {p : ℕ} [Fact p.Prime] {o : Subring (PadicAlgCl p)}
theorem s5_exp (h : ∀ t : ℤ_[p], algebraMap ℚ_[p] _ t ∈ o) : ∃ c : ℕ → o, c 0 = 1 ∧ c 1 = p ∧ ∀ s t : o,
    PowerSeries.mk (fun k => c k * (s + t) ^ k) = PowerSeries.mk (fun k => c k * s ^ k) * PowerSeries.mk fun k => c k * t ^ k := by
  have n : ∀ k : ℕ, ‖(p : ℚ_[p]) ^ k / k.factorial‖ ≤ 1 := fun k => by
    rw [norm_div, Padic.norm_p_pow, Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.2 k.factorial_ne_zero), Padic.valuation_natCast]
    exact div_le_one_of_le₀ (zpow_le_zpow_right₀ (Nat.one_le_cast.2 (Fact.out : p.Prime).pos) (by simpa using padicValNat_factorial_le p k)) (by positivity)
  have e : ∀ s : o, PowerSeries.map o.subtype (PowerSeries.mk fun k => ⟨_, h ⟨_, n k⟩⟩ * s ^ k) = PowerSeries.rescale (p * s.1) (PowerSeries.exp _) := fun s => PowerSeries.ext fun k => by
    simp [PowerSeries.coeff_rescale, mul_pow]; ring
  refine ⟨fun k => ⟨_, h ⟨_, n k⟩⟩, Subtype.ext (by simp), Subtype.ext (by simp), fun s t => PowerSeries.map_injective o.subtype Subtype.val_injective ?_⟩
  rw [map_mul, e, e, e, PowerSeries.exp_mul_exp_eq_exp_add, ← mul_add]; rfl
theorem s5_def (h : ∀ t : ℤ_[p], algebraMap ℚ_[p] _ t ∈ o) {O σ : Type} [Group O] [TopologicalSpace O] {θ : O →* MvPowerSeries σ o} (a : Continuous θ) {ξ : O → o} (b : Continuous ξ) (e : ∀ x y, ξ (x * y) = ξ x + ξ y) :
    ∃ η : O →* MvPowerSeries (Option σ) o, Continuous η ∧ ∀ x, (PowerSeries.constantCoeff (optionEquivLeft σ o (η x)) = θ x ∧ PowerSeries.coeff 1 (optionEquivLeft σ o (η x)) = C (p * ξ x) * θ x) ∧
      (θ x = 1 → ξ x = 0 → η x = 1) := by
  obtain ⟨c, c0, c1, c2⟩ := s5_exp h
  let f := fun x => (optionEquivLeft σ o).symm (PowerSeries.map C (PowerSeries.mk fun k => c k * ξ x ^ k) * PowerSeries.C (θ x))
  have f1 : ∀ x, θ x = 1 → ξ x = 0 → f x = 1 := fun x u v => by
    have : (PowerSeries.mk fun k => c k * 0 ^ k) = 1 := PowerSeries.ext fun k => by cases k <;> simp [c0, PowerSeries.coeff_one]
    simp [f, u, v, this]
  have g : ∀ x k, PowerSeries.coeff k (optionEquivLeft σ o (f x)) = C (c k * ξ x ^ k) * θ x := fun x k => by simp [f]
  refine ⟨⟨⟨f, f1 1 θ.map_one (by simpa using e 1 1)⟩, fun x y => by simp only [f, e, c2, map_mul]; ring⟩, continuous_pi fun d => ?_, fun x => ⟨⟨by simpa [c0] using g x 0, by simpa [c1] using g x 1⟩, f1 x⟩⟩
  have : ∀ x, f x d = c (d none) * ξ x ^ d none * θ x d.some := fun x => by
    have := coeff_coeff_optionEquivLeft (f x) (d none) d.some
    rw [g, coeff_C_mul, Finsupp.optionElim_some] at this
    exact this.symm
  exact (funext this : (fun x => f x d) = _) ▸ (continuous_const.mul (b.pow _)).mul ((WithPiTopology.continuous_coeff _ _).comp a)
variable {E : Type} [Group E] [TopologicalSpace E] [Pf E] {W : FrobeniusGroupData₂ p E} {L : ProfiniteLayer W}
theorem profiniteLayer_continuous_action (L : ProfiniteLayer W) (e) : Continuous (L.κ e) := by
  rw [(L.j.continuous.isClosedEmbedding L.inj).isInducing.continuous_iff]
  exact (show Continuous fun x => e * L.j x * e⁻¹ by fun_prop).congr fun x => (L.act e x).symm
omit [Pf E] in
theorem apply_action_eq_of_trivial_on_ker_of_mem {R : Type} [Monoid R] {ψ : L.O →* R} (h : ∀ x, L.l x = 1 → ψ x = 1) {N : Subgroup E} (f : L.FixesCocycles N 1) {u} (m : u ∈ N) (x) : ψ (L.κ u x) = ψ x := by
  have : L.l (L.κ u x) = L.l x := funext fun i => Subtype.val_injective ((algebraMap ℚ_[p] (PadicAlgCl p)).injective
    (congrFun (f u m (fun y => algebraMap ℚ_[p] _ ((L.l y).toAdd i)) ⟨(continuous_algebraMap _ _).comp (by fun_prop), by simp⟩) x))
  rw [← mul_inv_cancel_left x (L.κ u x), map_mul, h (x⁻¹ * _) (by simp [this]), mul_one]
theorem cocyclesGivenByRelationValues_pairingCoefficients (zv : CocyclesFromValues) (hp : p ≠ 2) (ax : W.Ax) (ho : IsIntegersOfFiniteExtension o) {σ : Type} [Finite σ] {θ : L.O →* MvPowerSeries σ o} (h : Continuous θ) :
    cocyclesGivenByRelationValues θ L.z (pairingCoefficients (θ ∘ L.z - 1)) ∧ ∀ x, θ x ≠ 1 → ∃ k, pairingCoefficients (θ ∘ L.z - 1) k ≠ 0 := by
  obtain ⟨a, ⟨T, b, -⟩, -⟩ := zv p E W hp ax L o σ θ θ ho h h
  refine ⟨⟨fun v => s5_mu _ v ▸ a v, T, b⟩, fun x n => not_forall.1 fun e => n (sub_eq_zero.1 ((b _ (isContinuousCocycle_sub_one₂ h) x).trans (Finset.sum_eq_zero fun k _ => mul_eq_zero_of_right _ ?_)))⟩
  cases k
  exacts [e (.inr _), neg_eq_zero.1 (e (.inl _))]
section
variable {L' : ProfiniteLayer W} {i : L'.O →ₜ* L.O} {n : ℕ} (nx : L.IsKernelModPrimePow L' i n) (Φ : UniversalCharacter₂ L o)
include nx
omit [Pf E]
theorem apply_eq_one_of_pow_dvd_coord {R : Type} [Monoid R] {ψ : L.O →* R} (h : ∀ x, ψ (i x) = 1) (x) (a : ∀ k, (p : ℤ_[p]) ^ n ∣ (L.l x).toAdd k) : ψ x = 1 := by
  obtain ⟨y, rfl⟩ := (nx.2 x).2 a
  exact h y
theorem s5_fin {ζ : o} (hζ : IsPrimitiveRoot ζ (p ^ n)) : (∀ {ψ : L.O →* MvPowerSeries (Fin L.d) o}, (∀ x, ψ (i x) = 1) → ∃ χ : L.O →* o, ψ = cs χ ∧ ∀ x, χ (i x) = 1) ∧
    {ψ : L.O →* MvPowerSeries (Fin L.d) o | ∀ x, ψ (i x) = 1}.Finite ∧ ∃ x, Φ.θ (i x) ≠ 1 := by
  classical
  have : IsDomain (MvPowerSeries (Fin L.d) o) := NoZeroDivisors.to_isDomain _
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hζ' := hζ.map_of_injective (f := (C : o →+* MvPowerSeries (Fin L.d) o)) C_injective
  have rt : ∀ {ψ : L.O →* MvPowerSeries (Fin L.d) o}, (∀ x, ψ (i x) = 1) → ∀ x, ∃ j < p ^ n, C ζ ^ j = ψ x := fun h x =>
    hζ'.eq_pow_of_pow_eq_one (by rw [← map_pow]; exact apply_eq_one_of_pow_dvd_coord nx h _ fun k => by simp)
  have cs1 : ∀ {ψ : L.O →* MvPowerSeries (Fin L.d) o}, (∀ x, ψ (i x) = 1) → ∃ χ : L.O →* o, ψ = cs χ ∧ ∀ x, χ (i x) = 1 := fun {ψ} h =>
    ⟨constantCoeff.toMonoidHom.comp ψ, MonoidHom.ext fun x => by obtain ⟨j, -, e⟩ := rt h x; simp [← e], fun x => by simp [h]⟩
  let f : L.O → Fin L.d → ZMod (p ^ n) := fun x k => PadicInt.toZModPow n ((L.l x).toAdd k)
  have fin : {ψ : L.O →* MvPowerSeries (Fin L.d) o | ∀ x, ψ (i x) = 1}.Finite := by
    have e : ∀ {ψ : L.O →* MvPowerSeries (Fin L.d) o}, (∀ x, ψ (i x) = 1) → ∀ x, ψ (f.invFun (f x)) = ψ x := fun h x => by
      rw [← mul_inv_cancel_left x (f.invFun _), map_mul, apply_eq_one_of_pow_dvd_coord nx h (x⁻¹ * _) fun k => Ideal.mem_span_singleton.1 ?_, mul_one]
      rw [← PadicInt.ker_toZModPow, RingHom.mem_ker]
      simpa [neg_add_eq_zero] using (congrFun (Function.invFun_eq ⟨x, rfl⟩ : f _ = f x) k).symm
    refine .of_injOn (f := fun ψ : L.O →* _ => ψ ∘ f.invFun) ?_ (fun ψ h ψ' h' a => MonoidHom.ext fun x => (e h x).symm.trans ((congrFun a _).trans (e h' x)))
      (.pi' fun _ => (Set.finite_Iio (p ^ n)).image (C ζ ^ ·))
    exact fun ψ h y => rt h _
  exact ⟨cs1, fin, not_forall.1 fun h => by
    let k : Fin L.d := ⟨0, by have := L.four; omega⟩
    obtain ⟨y, a⟩ := L.onto (ofAdd (Pi.single k 1))
    obtain ⟨j, -, e⟩ := rt h y
    rw [(Φ.val y).2 k a, ← map_pow] at e
    simpa [coeff_C, coeff_one, coeff_X, -map_pow] using congrArg (coeff (.single k 1)) e⟩
theorem exists_mem_extensionCocycleSpan_of_mem_cocycleSpan [Pf E] [IsDomain (MvPowerSeries (Fin L.d) o)] (zv : CocyclesFromValues) (hp : p ≠ 2) (ax : W.Ax) {χ g : L.O →* o} (b : ∀ x, χ (i x) = 1) (a : ∀ x, g (i x) = 1) {m} (zm : IsContinuousCocycle₃ (cs g) m) {x} (nt : Φ.θ (i x) ≠ 1) :
    ∀ w ∈ CocycleSpan (cs χ * Φ.θ) (ge _ o), ∃ c, (c, w) ∈ ExtensionCocycleSpan (cs χ * Φ.θ) (ge _ o) (cs g) m := by
  have c' : Continuous (cs χ * Φ.θ : _ →* _) := (WithPiTopology.continuous_C.comp (p4_lc ⟨n, apply_eq_one_of_pow_dvd_coord nx b⟩).continuous).mul Φ.ct.1
  have c'' : Continuous (cs g) := WithPiTopology.continuous_C.comp (p4_lc ⟨n, apply_eq_one_of_pow_dvd_coord nx a⟩).continuous
  obtain ⟨u, hu⟩ := (zv p E W hp ax L o _ _ _ Φ.oi c' c'').2.2 _ zm
  obtain ⟨k, hk⟩ := (cocyclesGivenByRelationValues_pairingCoefficients zv hp ax Φ.oi (θ := cs g * (cs χ * Φ.θ)) (c''.mul c')).2 (i x) (by simpa [b, a] using nt)
  exact fun w => s5_c hk fun y a v e => ((hu y a v).1 ((s5_mu _ v).symm.trans e)).imp fun _ h => ⟨h.1, h.2.1⟩
end
theorem pairing_coefficient_condition_of_ne_one (zv : CocyclesFromValues) (hp : p ≠ 2) (ax : W.Ax) (ho : IsIntegersOfFiniteExtension o) {σ : Type} [Finite σ] {θ : L.O →* MvPowerSeries σ o} (ti : Continuous θ) {η : L.O →* MvPowerSeries (Option σ) o} (ηc : Continuous η) {μ : L.O → _}
    (hη : ∀ x, PowerSeries.constantCoeff (optionEquivLeft σ o (η x)) = θ x ∧ PowerSeries.coeff 1 (optionEquivLeft σ o (η x)) = μ x * θ x) {x} (nt : θ x ≠ 1) :
    s5D (optionEquivLeft σ o).toRingEquiv.toRingHom η θ μ L.z := by
  have dd : (fun k => PowerSeries.constantCoeff ((optionEquivLeft σ o).toRingEquiv.toRingHom (pairingCoefficients (η ∘ L.z - 1) k))) = pairingCoefficients (θ ∘ L.z - 1) := funext fun k => by
    cases k <;> simp [pairingCoefficients, (hη _).1]
  refine ⟨fun k => continuous_pi fun d => (WithPiTopology.continuous_coeff _ _).congr fun y => (coeff_coeff_optionEquivLeft y k d).symm, ηc, hη,
    _, (cocyclesGivenByRelationValues_pairingCoefficients zv hp ax ho ηc).1, ?_, ((cocyclesGivenByRelationValues_pairingCoefficients zv hp ax ho ti).2 x nt).imp fun k a => (congrFun dd k).trans_ne a⟩
  rw [dd]
  exact (cocyclesGivenByRelationValues_pairingCoefficients zv hp ax ho ti).1
end ProPGrothendieck.MarkedExtensions₂.B
