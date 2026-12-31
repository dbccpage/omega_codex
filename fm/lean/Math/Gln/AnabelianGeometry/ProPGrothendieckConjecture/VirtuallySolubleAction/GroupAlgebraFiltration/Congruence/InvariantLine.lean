import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.Unipotent
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.AdditiveFunctions.Bound
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceGroups.AbelianCoordinates
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Analytic.LogarithmBound
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.FreeProPSchreier
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.QuotientExtensionGroup

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Multiplicative PadicInt
open ProPGrothendieck.SurfaceGroupOuterActions (IteratedDifference₂)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom differenceDegreeBelow)
variable {p : ℕ} [hp : Fact p.Prime]
theorem invariant_pow_prime_of_invariant_pow {N : Type} [AddCommGroup N] [Module ℤ_[p] N] (w : N →ₗ[ℤ_[p]] ℤ_[p]) (t : Module.End ℤ_[p] N) (h : ∀ m, ∃ m', t m = m + p ^ 1 • m') {e : ℕ} (e0 : e ≠ 0) (k : ∀ m, w ((t ^ e) m) = w m) (m) : w ((t ^ p) m) = w m := by
  have a : ∀ (r : ℕ) (t : Module.End ℤ_[p] N), (∀ m, ∃ m', t m = m + r • m') → ∀ i m, ∃ m', (t ^ i) m = m + r • m' := fun r t h i => by
    induction i with
    | zero => exact fun m => ⟨0, by simp⟩
    | succ i ih =>
      intro m
      obtain ⟨u, e⟩ := h m
      obtain ⟨v, f⟩ := ih (t m)
      exact ⟨u + v, by rw [pow_succ, Module.End.mul_apply, f, e, smul_add, add_assoc]⟩
  have s : ∀ (t : Module.End ℤ_[p] N) q m, ∑ i ∈ Finset.range q, (t ((t ^ i) m) - (t ^ i) m) = (t ^ q) m - m := fun t q m => by
    simpa [pow_succ'] using Finset.sum_range_sub (fun i => (t ^ i) m) q
  have b : ∀ e ≠ 0, ∀ t : Module.End ℤ_[p] N, (∀ m, ∃ m', t m = m + p ^ 2 • m') → (∀ m, w ((t ^ e) m) = w m) → ∀ m, w (t m) = w m := fun e => by
    induction e using induction_on_primes with
    | zero => simp
    | one => simp
    | prime_mul q e hq ih =>
      refine fun n t h k => ih (by rintro rfl; simp at n) t h ?_
      rw [mul_comm, pow_mul] at k
      replace h := a _ _ h e
      generalize t ^ e = t at h k
      have d : ∀ j m, (p : ℤ_[p]) ^ j ∣ w ((t - 1) m) := fun j => by
        induction j with
        | zero => simp
        | succ j ih =>
          intro m
          choose u hu using fun i => a _ _ h i m
          have := congrArg w (s t q m)
          rw [map_sub, k, sub_self, Finset.sum_congr rfl (g := fun i => (t - 1) m + p ^ 2 • (t - 1) (u i)) fun i _ => by rw [← map_nsmul, ← map_add, ← hu]; rfl, Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_const, ← map_sum (t - 1),
            map_add, add_eq_zero_iff_eq_neg, Finset.card_range, map_nsmul w, map_nsmul w, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_pow] at this
          have v : (p : ℤ_[p]) * p ^ (j + 1) ∣ q * w ((t - 1) m) := by
            rw [this, dvd_neg, pow_succ', ← mul_assoc, ← pow_two]; exact mul_dvd_mul_left _ (ih _)
          by_cases o : p = q
          · exact (mul_dvd_mul_iff_left (Nat.cast_ne_zero.2 hp.out.ne_zero)).1 (o ▸ v)
          exact (isUnit_iff.2 (norm_natCast_eq_one_iff.2 ((Nat.coprime_primes hp.out hq).2 o))).dvd_mul_left.1 (dvd_of_mul_left_dvd v)
      refine fun m => sub_eq_zero.1 ((map_sub w _ _).symm.trans (ext_of_toZModPow.1 fun j => ?_))
      rw [map_zero, ← RingHom.mem_ker, ker_toZModPow, Ideal.mem_span_singleton]
      exact d j m
  refine b e e0 _ (fun m => ?_) (fun m => ?_) m
  · obtain ⟨v, f⟩ := h m
    choose u hu using fun i => a _ _ h i v
    refine ⟨v + ∑ i ∈ Finset.range p, u i, eq_add_of_sub_eq' ?_⟩
    rw [← s, Finset.sum_congr rfl (g := fun i => p • (v + p • u i)) fun i _ => by rw [← Module.End.mul_apply, ← pow_succ', pow_succ, Module.End.mul_apply, f, map_add, map_nsmul, hu]; simp]
    simp [Finset.sum_add_distrib, pow_two, mul_smul, Finset.smul_sum]
  rw [← pow_mul, mul_comm, pow_mul]
  suffices ∀ q, w (((t ^ e) ^ q) m) = w m from this p
  intro q
  induction q with
  | zero => rfl
  | succ q ih => rw [pow_succ', Module.End.mul_apply, k, ih]
variable {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
theorem apply_pow_prime_pow_eq_of_differenceDegreeBelow (κ : MulAut Q) (c0 : Continuous κ) (f : IR.J2.fixesHomsModP p κ) {L k : ℕ} (l : L ≤ p ^ k) {h : Q → ZMod p} (c : IsLocallyConstant h) (z : differenceDegreeBelow L h) (q) : h ((κ ^ p ^ k) q) = h q := by
  let A : Module.End (ZMod p) (Q → ZMod p) := LinearMap.funLeft _ _ κ
  have a : ∀ n h, (A ^ n) h = h ∘ (κ ^ n :) := fun n => by
    induction n with
    | zero => intro h; rfl
    | succ n i => intro h; rw [pow_succ, Module.End.mul_apply, i, pow_succ']; rfl
  have b : ∀ L (h : Q → ZMod p), IsLocallyConstant h → differenceDegreeBelow L h → ((A - 1) ^ L) h = 0 := fun L => by
    induction L with
    | zero => exact fun h _ z => z [] rfl
    | succ L i => exact fun h c z => by rw [pow_succ]; exact i _ ((c.comp_continuous c0).sub c) (IR.J2.differenceDegreeBelow_comp_sub_of_fixes_homs κ f L h c z)
  have : CharP (Module.End (ZMod p) (Q → ZMod p)) p := charP_of_injective_algebraMap (algebraMap (ZMod p) _).injective p
  have d := Module.End.pow_map_zero_of_le l (b L h c z)
  rw [sub_pow_char_pow_of_commute _ _ (Commute.one_right A), one_pow, LinearMap.sub_apply, a, sub_eq_zero] at d
  exact congrFun d q
theorem pow_prime_pow_preserves_subgroup_and_homs (κ : MulAut Q) (c0 : Continuous κ) (f : IR.J2.fixesHomsModP p κ) {N U : Subgroup Q} (o : IsOpen (U : Set Q)) (l : N ≤ U) {L k : ℕ} (y : ∀ f : Q → ZMod p, (∀ y, ∀ q ∈ N, f (y * q) = f y) → differenceDegreeBelow L f) (b : L + L ≤ p ^ k) :
    (∀ q, (κ ^ p ^ k) q ∈ U ↔ q ∈ U) ∧ ∀ φ : Q → ZMod p, IsZeroExtendedHom U φ → ∀ q, φ ((κ ^ p ^ k) q) = φ q := by
  classical
  refine ⟨fun q => ?_, fun φ h => apply_pow_prime_pow_eq_of_differenceDegreeBelow κ c0 f b ((IsLocallyConstant.iff_continuous _).2 h.1) fun u n => ?_⟩
  · have := apply_pow_prime_pow_eq_of_differenceDegreeBelow κ c0 f (le_self_add.trans b) (h := Set.indicator U 1) ((IsLocallyConstant.iff_continuous _).2 (IsClopen.continuous_indicator ⟨U.isClosed_of_isOpen o, o⟩ continuous_one)) (y _ fun x q m => by
      simp [Set.indicator, U.mul_mem_cancel_right (l m)]) q
    exact (Set.indicator_eq_one_iff_mem (ZMod p)).symm.trans (this ▸ Set.indicator_eq_one_iff_mem (ZMod p))
  · rw [← List.take_append_drop L u, SurfaceGroupOuterActions.B.dl_append]
    refine y _ (fun x q m => ?_) _ (by simp [n])
    have := y ((fun v => φ (v * q)) - φ) (fun v r s => ?_) (u.drop L) (by simp [n])
    · rw [SurfaceGroupOuterActions.B.iteratedDifference_sub₅, SurfaceGroupOuterActions.B.iteratedDifference_mul_right₃] at this
      exact sub_eq_zero.1 (congrFun this x)
    simp only [Pi.sub_apply]
    by_cases t : v ∈ U
    · rw [h.2.2 _ (mul_mem t (l s)) _ (l m), h.2.2 _ t _ (l m)]; ring
    · have w : ∀ x ∉ U, ∀ z ∈ N, x * z ∉ U := fun x i z j => mt (U.mul_mem_cancel_right (l j)).1 i
      rw [h.2.1 _ (w _ (w v t r s) q m), h.2.1 _ (w v t r s), h.2.1 _ (w v t q m), h.2.1 _ t]
omit [IsTopologicalGroup Q] in
theorem homs_proportional_on_pow_prime_apply [CompactSpace Q] [T2Space Q] {U : Subgroup Q} {g K : MulAut Q} (cg : Continuous g) (ug : ∀ y, g y ∈ U ↔ y ∈ U) (cK : Continuous K) (uK : ∀ y, K y ∈ U ↔ y ∈ U) (hK : ∀ φ : Q → ZMod p, IsZeroExtendedHom U φ → ∀ q, φ (K q) = φ q)
    {e N : ℕ} (e0 : e ≠ 0) (r : K ^ e = g ^ N) {x : Q} {a : ℤ_[p]} (h : ∀ l : Q → ℤ_[p], IsZeroExtendedHom U l → l (g x) = a * l x) {l m : Q → ℤ_[p]} (hl : IsZeroExtendedHom U l) (hm : IsZeroExtendedHom U m) : l ((K ^ p) x) * m x = l x * m ((K ^ p) x) := by
  let S : Subgroup (MulAut Q) := ⟨⟨⟨{s | Continuous s ∧ ∀ y, s y ∈ U ↔ y ∈ U}, fun a b => ⟨a.1.comp b.1, fun y => (a.2 _).trans (b.2 y)⟩⟩, continuous_id, fun _ => Iff.rfl⟩,
    fun {s} a => ⟨Continuous.continuous_symm_of_equiv_compact_to_t2 (f := s.toEquiv) a.1, fun y => by rw [← a.2]; simp⟩⟩
  let H : Submodule ℤ_[p] (Q → ℤ_[p]) := ⟨⟨⟨{φ | IsZeroExtendedHom U φ}, fun a b => ⟨a.1.add b.1, fun x m => by simp [a.2.1 x m, b.2.1 x m], fun x m y n => by simp only [Pi.add_apply, a.2.2 x m y n, b.2.2 x m y n]; abel⟩⟩,
    continuous_const, by simp⟩, fun c _ a => ⟨a.1.const_smul c, fun x m => by simp [a.2.1 x m], fun x m y n => by simp [a.2.2 x m y n, mul_add]⟩⟩
  have k : ∀ s ∈ S, ∀ φ ∈ H, φ ∘ s ∈ H := fun s u φ n => ⟨n.1.comp u.1, fun z v => n.2.1 _ (mt (u.2 z).1 v), fun z v w q => by simpa using n.2.2 _ ((u.2 z).2 v) _ ((u.2 w).2 q)⟩
  let R : S →* Module.End ℤ_[p] H := ⟨⟨fun s => ⟨⟨fun φ => ⟨_, k _ (s⁻¹).2 _ φ.2⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩, rfl⟩, fun _ _ => rfl⟩
  have c : ∀ s : S, (∀ φ : Q → ZMod p, IsZeroExtendedHom U φ → ∀ q, φ (s.1⁻¹ q) = φ q) → ∀ φ, ∃ ψ, R s φ = φ + p • ψ := fun s u φ => by
    have p0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
    choose ψ b using fun y => (norm_lt_one_iff_dvd ((R s φ - φ).1 y)).1 (SurfaceGroupOuterActions.C.toZMod_eq_zero_iff_norm_lt_one.1 ((map_sub _ _ _).trans (sub_eq_zero.2 (u (toZMod ∘ φ.1)
      ⟨SurfaceGroupOuterActions.C.isLocallyConstant_toZMod₃.continuous.comp φ.2.1, fun x n => by simp [φ.2.2.1 x n], fun x i y j => by simp [φ.2.2.2 x i y j]⟩ y))))
    obtain ⟨d1, d2, d3⟩ := (R s φ - φ).2
    refine ⟨⟨ψ, continuous_induced_rng.2 (((continuous_subtype_val.comp d1).const_mul (p : ℚ_[p])⁻¹).congr fun y => show (p : ℚ_[p])⁻¹ * ((R s φ - φ).1 y : ℚ_[p]) = ψ y by rw [b]; simp [hp.out.ne_zero]), fun y n => mul_left_cancel₀ p0 (by rw [← b, d2 y n, mul_zero]),
      fun y n z o => mul_left_cancel₀ p0 (by rw [mul_add, ← b, ← b, ← b, d3 y n z o])⟩, eq_add_of_sub_eq' (Subtype.ext (funext fun y => (b y).trans (nsmul_eq_mul _ _).symm))⟩
  have i : ∀ n, ∀ φ ∈ H, φ ((g ^ n) x) = a ^ n * φ x := fun n => by
    induction n with
    | zero => simp
    | succ n ih => intro φ u; rw [pow_succ', pow_succ, mul_assoc, ← h φ u]; exact ih _ (k g ⟨cg, ug⟩ φ u)
  let s : S := ⟨K, cK, uK⟩
  let v : H →ₗ[ℤ_[p]] ℤ_[p] := ⟨⟨fun φ => φ.1 x, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have := invariant_pow_prime_of_invariant_pow ((LinearMap.mul' ℤ_[p] ℤ_[p]).comp (TensorProduct.map v v)) (TensorProduct.map (R s⁻¹) (R s)) (fun z => ?_) e0 (fun z => ?_) (⟨l, hl⟩ ⊗ₜ R (s ^ p)⁻¹ ⟨m, hm⟩)
  · rw [TensorProduct.map_pow, ← map_pow, ← map_pow, inv_pow, TensorProduct.map_tmul, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one] at this
    exact this
  · induction z with
    | zero => exact ⟨0, by simp⟩
    | add a b u v => obtain ⟨a', u⟩ := u; obtain ⟨b', v⟩ := v; exact ⟨a' + b', by rw [map_add, u, v, smul_add]; abel⟩
    | tmul a b =>
      obtain ⟨a', u⟩ := c s⁻¹ hK a
      obtain ⟨b', v⟩ := c s (fun φ n q => (hK φ n _).symm.trans (by simp [s])) b
      exact ⟨a' ⊗ₜ R s b + a ⊗ₜ b', by rw [TensorProduct.map_tmul, u, TensorProduct.add_tmul, pow_one, smul_add, ← TensorProduct.smul_tmul', ← TensorProduct.tmul_smul _ a, add_left_comm, ← TensorProduct.tmul_add, ← v, add_comm]⟩
  rw [TensorProduct.map_pow, ← map_pow, ← map_pow, inv_pow]
  induction z with
  | zero => rfl
  | add a b u v => simp only [map_add, u, v]
  | tmul φ ψ =>
    show φ.1 ((K ^ e) x) * (R (s ^ e) ψ).1 x = φ.1 x * ψ.1 x
    rw [r, i _ _ φ.2, mul_comm (a ^ N), mul_assoc, ← i _ _ (R _ ψ).2, ← r]
    exact congrArg (fun y => _ * ψ.1 y) ((K ^ e).symm_apply_apply x)
end ProPGrothendieck.VirtuallySolubleAction
