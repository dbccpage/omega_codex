import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.FiniteOrderPoints.SingleLevel
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.Monodromy.FiniteOrderPoints.Defs
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.Monodromy.FiniteOrderPoints.TracesOfPowers


noncomputable section

namespace ProPGrothendieck.MonodromyTensorLemmas.S
open ProPGrothendieck.IR
open Module LinearMap
open Function (Injective Surjective)
open scoped Classical

theorem single_level_estimate_of_ue_atEveryPrime {p n r : ℕ} [hp : Fact p.Prime] {V A : Type} [Group V] [TopologicalSpace V] [CommGroup A] [Fintype A] [Fintype (A →* ℂ_[p]ˣ)] (ex : ∀ a : A, a ^ p ^ n = 1) {x : Fin (r + 2) → V} (dn : Dense (Subgroup.closure (Set.range x) : Set V))
    {π : V →* A} (cπ : IsLocallyConstant π) (sπ : Surjective π) {k : MulAut V} (ck' : Continuous k) {c : ℤ_[p]ˣ} (u1 : HasSingleRootOnClasses 1 k (zC p c)) : let ψ := fun φ : A →* ℂ_[p]ˣ => ((Units.coeHom _).comp φ).comp π
    (∀ φ, finrank ℂ_[p] (ContinuousTwistedCocycles (ψ φ)) = if ψ φ = 1 then r + 2 else r + 1) → (∀ φ, ψ φ ∘ k = ψ φ) → (∀ φ, ∃ m ≠ 0, ∃ a, HasSingleRootOnClasses (ψ φ) ⇑(k ^ m) a) → ‖(2 * (r + 1) ^ 3 * (r + 2) ^ 2 : ℕ) * (zC p c ^ p ^ (n + (r + 2)) - 1) ^ 6‖ ≤ ‖(Nat.card A : ℂ_[p])‖ := by
  intro ψ rk fx u2
  obtain ⟨ε, ε0, ε1⟩ : ∃ ε ≥ 0, ε ^ p ^ n = ‖(p : ℂ_[p])‖ := ⟨_, by positivity, Real.rpow_inv_natCast_pow (norm_nonneg _) (NeZero.ne _)⟩
  obtain ⟨Λ, Λ2, e, Λ1, Λ3⟩ := exists_groupRing_functions_on_characters ex ε0 ε1
  choose J hJ using exists_cocycle_eq_sum_generators dn (ψ := ψ) Λ2 fun y => e _
  let ev := fun φ => (Pi.evalRingHom _ φ).comp Λ.subtype
  have hv : ∀ (z : Λ) φ, z.1 φ = ev φ z := fun _ _ => rfl
  let ι := fun φ => funLeft ℂ_[p] ℂ_[p] x ∘ₗ (ContinuousTwistedCocycles (ψ φ)).subtype
  have i : ∀ φ, Injective (ι φ) := fun φ a b q => Subtype.ext (funext fun y => (hJ y φ _ a.2).trans ((Finset.sum_congr rfl fun j _ => congrArg _ (congrFun q j)).trans (hJ y φ _ b.2).symm))
  generalize hM : (Matrix.of fun i => J (k (x i))) = M
  have eM : ∀ φ, ((ev φ).mapMatrix M).toLin' ∘ₗ ι φ = ι φ ∘ₗ lfF ck' (fx φ) := fun φ => hM ▸ LinearMap.ext fun c => funext fun j => (hJ _ φ _ c.2).symm
  generalize hC : zC p c = C at u1 ⊢
  have C1 : ‖C‖ = 1 := by rw [← hC, norm_zC₃, PadicInt.norm_units]
  have nl : IsNilpotent (((ev 1).mapMatrix M).toLin' ^ 1 - C • 1) := End.isNilpotent_iff_of_finite.2 fun v => by
    have := Module.Finite.of_injective _ (i 1)
    obtain ⟨v, rfl⟩ := (injective_iff_surjective_of_finrank_eq_finrank ((rk 1).trans ((if_pos rfl).trans (finrank_fin_fun _).symm))).1 (i 1) v
    refine (exists_pow_mem_bc_of_ue_pow ck' (fx 1) (m := 1) (a := C) (by rw [pow_one]; exact u1) v).imp fun N q => ?_
    rw [pow_sub_smul_pow_apply_intertwiner (eM 1)]
    obtain ⟨a, q⟩ := Submodule.mem_span_singleton.1 q
    exact funext fun j => (congrFun q _).symm.trans (by simp [ψ])
  let s := fun j => ((M ^ p ^ (n + (r + 2))) ^ j).trace - 1
  have es : ∀ φ j, ev φ (s j) = (((ev φ).mapMatrix M ^ p ^ (n + (r + 2))) ^ j).trace - 1 := fun φ j => by rw [← map_pow, ← map_pow, map_sub, map_one]; exact congrArg (· - 1) (AddMonoidHom.map_trace (ev φ) _)
  have := (Λ3 _ (r * ((r + 1) ^ 2 * s 3 - 3 * (r + 1) * s 1 * s 2 + 2 * s 1 ^ 3) ^ 2 - (r - 1) ^ 2 * ((r + 1) * s 2 - s 1 ^ 2) ^ 3 : Λ).2).2
  rwa [Finset.sum_eq_single 1 (fun φ _ o => ?_) (by simp), show Subtype.val (p := (· ∈ Λ)) _ 1 = (2 * (r + 1) ^ 3 * (r + 2) ^ 2 : ℕ) * (C ^ p ^ (n + (r + 2)) - 1) ^ 6 from ?_] at this
  · have q : ∀ j ≠ 0, ev 1 (s j) = (r + 2) * (C ^ p ^ (n + (r + 2))) ^ j - 1 := fun j o => by
      rw [es, ← pow_mul, ← Matrix.trace_toLin'_eq, Matrix.toLin'_pow, trace_pow_eq_finrank_mul (mul_ne_zero (NeZero.ne _) o) (a := C ^ _) fun μ m => let ⟨v, a, b⟩ := m.exists_hasEigenvector; let ⟨N, q⟩ := nl
        congrArg (· ^ _) (by simpa [sub_eq_zero] using eq_zero_of_pow_eq_zero ((smul_eq_zero_iff_left b).1 ((pow_sub_smul_pow_apply_eigenvector (a := C) (End.mem_eigenspace_iff.1 a) 1 N).symm.trans congr($q v)))), finrank_fin_fun, pow_mul]; simp
    rw [hv]
    simp only [map_sub, map_mul, map_add, map_pow, map_natCast, map_one, map_ofNat, q, ne_eq, OfNat.ofNat_ne_zero, one_ne_zero, not_false_eq_true]; push_cast; ring
  have o' : ψ φ ≠ 1 := fun q => o (MonoidHom.ext (sπ.forall.2 fun y => Units.ext congr($q y)))
  obtain ⟨m, m0, a, u⟩ := u2 φ
  obtain ⟨u, l, q⟩ := exists_trace_pow_sub_one_eq_atEveryPrime ((rk φ).trans (if_neg o')) (i φ) (eM φ) (b := ⟨fun y => ψ φ y - 1, mem_zc_iff_continuous_cocycle₂.2 ⟨(cπ.comp ((Units.coeHom _).comp φ)).continuous.sub continuous_const, fun u v => by rw [map_mul]; ring⟩⟩)
    (fun q => o' (MonoidHom.ext fun y => sub_eq_zero.1 congr($(q).1 y))) (Subtype.ext (funext fun y => congrArg (· - 1) (congrFun (fx φ) y))) m0 (fun c => (exists_pow_mem_bc_of_ue_pow ck' (fx φ) u c).imp fun N q =>
      let ⟨a, q⟩ := Submodule.mem_span_singleton.1 q; Submodule.mem_span_singleton.2 ⟨a, Subtype.ext q⟩) C1 ε0 ε1.le fun i j => by
    have w : ∀ φ, (((M - (⟨_, Λ1 c⟩ : Λ) • 1) ^ (r + 2)) i j).1 φ = (((ev φ).mapMatrix M - C • 1) ^ (r + 2)) i j := fun φ => congrFun₂ ((map_pow (ev φ).mapMatrix _ _).trans (by
      rw [map_sub, ← hC]; congr 2; exact (Matrix.map_smul' _ _ _ (ev φ).map_mul).trans (congrArg _ (Matrix.map_one _ (ev φ).map_zero (ev φ).map_one)))) i j
    have z := aeval_self_charpoly (((ev 1).mapMatrix M).toLin' ^ 1 - C • 1)
    rw [nl.charpoly_eq_X_pow_finrank, Polynomial.aeval_X_pow, finrank_fin_fun, pow_one, show _ - C • 1 = ((ev 1).mapMatrix M - C • 1).toLin' by simp [End.one_eq_id], ← Matrix.toLin'_pow, map_eq_zero_iff _ (LinearEquiv.injective _)] at z
    simpa only [w, z, Matrix.zero_apply, sub_zero] using (Λ3 _ (((M - (⟨_, Λ1 c⟩ : Λ) • 1) ^ (r + 2)) i j).2).1 φ
  rw [hv]
  simp only [map_sub, map_mul, map_add, map_pow, map_natCast, map_one, map_ofNat, es, q, ne_eq, OfNat.ofNat_ne_zero, one_ne_zero, not_false_eq_true]; ring

theorem single_level_statement_holds_atEveryPrime : LFAtEveryPrime := by
  intro p hp V _ _ _ _ h r τ x _ h13 r0 cτ su dn rk k c ck kτ u1 u2
  have zn := norm_zC₃ (p := p)
  let π := fun n => ((PadicInt.toZModPow (p := p) n).toAddMonoidHom.compLeft (Fin h)).toMultiplicative.comp τ
  have π1 : ∀ n y z, π n y = π n z ↔ ∃ t, τ y = τ t ^ p ^ n * τ z := fun n y z => ⟨fun e => by
    have : ∀ i, (p : ℤ_[p]) ^ n ∣ (τ y).toAdd i - (τ z).toAdd i := fun i => by rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow]; exact (map_sub _ _ _).trans (sub_eq_zero.2 (congrFun e i))
    choose t a using this
    obtain ⟨s, q⟩ := su (.ofAdd t)
    exact ⟨s, Multiplicative.toAdd.injective (funext fun i => by simp [q, ← a])⟩, fun ⟨t, e⟩ => Multiplicative.toAdd.injective (funext fun i => by simp [π, e, show (p : ZMod (p ^ n)) ^ n = 0 from (Nat.cast_pow p n).symm.trans (ZMod.natCast_self _)])⟩
  let ψ := fun n (φ : _ →* ℂ_[p]ˣ) => ((Units.coeHom _).comp φ).comp (π n)
  have ψ1 : ∀ n φ, ψ n φ ∈ DiscFiniteOrderPoints τ := fun n φ => ⟨n, fun y o => (congrArg ((Units.coeHom _).comp φ) (show π n y = 1 from funext fun i => (PadicInt.ker_toZModPow n).ge (Ideal.mem_span_singleton.2 (o i)))).trans (map_one _)⟩
  have : ∀ n, NeZero (Monoid.exponent (Multiplicative (Fin h → ZMod (p ^ n)))) := fun n => ⟨Monoid.exponent_ne_zero_of_finite⟩
  have := fun n => @Fintype.ofFinite _ (Nat.finite_of_card_ne_zero ((CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (Multiplicative (Fin h → ZMod (p ^ n))) ℂ_[p]).trans_ne Nat.card_pos.ne'))
  obtain ⟨t, t0, t1, t2⟩ : ∃ t ≠ 0, (∀ y, π 1 ((k ^ t) y) = π 1 y) ∧ ‖zC p c ^ t - 1‖ < ‖(p : ℂ_[p])‖ := by
    choose m m0 a u using fun φ => u2 _ (ψ1 1 φ)
    refine ⟨(p - 1) * (∏ φ, m φ) * p, mul_ne_zero (mul_ne_zero (Nat.sub_ne_zero_of_lt hp.out.one_lt) (Finset.prod_ne_zero_iff.2 fun φ _ => m0 φ)) hp.out.ne_zero, fun y => (CommGroup.forall_apply_eq_apply_iff (M := ℂ_[p]) _).1 fun φ => Units.ext ?_, ?_⟩
    · obtain ⟨s, e⟩ := ((Finset.dvd_prod_of_mem m (Finset.mem_univ φ)).mul_left (p - 1)).mul_right p
      rw [e, pow_mul]; exact congrFun (hasSingleRootOnClasses_pow (u φ) s).1 y
    rw [pow_mul]
    refine norm_pow_prime_sub_one_lt_norm_prime ?_
    obtain ⟨s, e⟩ : (p : ℤ_[p]) ∣ c ^ ((p - 1) * ∏ φ, m φ) - 1 := by
      rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_pow, pow_mul, ZMod.pow_card_sub_one_eq_one (c.isUnit.map _).ne_zero]; simp
    rw [← map_pow, ← map_one (zC p), ← map_sub, e, map_mul, map_natCast, norm_mul, zn]; exact mul_le_of_le_one_right (norm_nonneg _) s.2
  have kp : ∀ (j : ℕ) y z, τ y = τ z → τ ((k ^ j) y) = τ ((k ^ j) z) := fun j => j.rec (fun _ _ => id) fun j i y z e => by
    rw [pow_succ]; exact i _ _ (by simpa [mul_inv_eq_one] using kτ (y * z⁻¹) (by simp [e]))
  have t3 : ∀ (j : ℕ) y, π 1 ((k ^ (t * j)) y) = π 1 y := fun j => j.rec (fun _ => rfl) fun j i y => by rw [Nat.mul_succ, pow_add]; exact (i _).trans (t1 y)
  have fx : ∀ n y, π (n + 1) ((k ^ (t * p ^ n)) y) = π (n + 1) y := fun n => n.rec (t3 _) fun n i y => by
    obtain ⟨s, e⟩ := (π1 ..).1 (i y)
    have : ∀ j : ℕ, ∃ w, τ ((k ^ (t * (p ^ n * j))) y) = (τ w ^ p * τ s ^ j) ^ p ^ (n + 1) * τ y := fun j => j.rec ⟨1, by simp⟩ fun j ⟨w, q⟩ => by
      obtain ⟨v, o⟩ := (π1 ..).1 (t3 (p ^ n * j) s)
      refine ⟨w * v, ?_⟩
      rw [Nat.mul_succ, mul_add, pow_add, MulAut.mul_apply, kp _ _ (s ^ p ^ (n + 1) * y) (by simp [e])]
      simp only [map_mul, map_pow, q, o, pow_one, Nat.succ_eq_add_one, pow_succ _ j, mul_pow]; simp only [mul_comm, mul_left_comm, mul_assoc]
    obtain ⟨w, q⟩ := this p
    exact (π1 ..).2 ⟨w * s, by rw [pow_succ p n, q, ← mul_pow, ← pow_mul, ← pow_succ', map_mul]⟩
  by_contra co
  have c1 : 0 < ‖zC p c ^ t - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 fun e => co (isOfFinOrder_iff_pow_eq_one.2 ⟨t, t0.bot_lt, Units.ext (by
    rwa [← map_pow, ← map_one (zC p), ← sub_eq_zero, ← map_sub, ← norm_eq_zero, zn, norm_eq_zero, sub_eq_zero] at e)⟩))
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (x := ‖((2 * (r + 1) ^ 3 * (r + 2) ^ 2 : ℕ) : ℂ_[p])‖ * (‖(p : ℂ_[p])‖ ^ (r + 3) * ‖zC p c ^ t - 1‖) ^ 6) (mul_pos (norm_pos_iff.2 (NeZero.ne _)) (pow_pos (mul_pos (pow_pos padicComplex_norm_p_pos_lt_one.1 _) c1) _)) (padicComplex_norm_p_pos_lt_one (p := p)).2
  replace fx := fun φ => show ψ (n + 1) φ ∘ ⇑(k ^ (t * p ^ n)) = ψ _ φ from funext fun y => congrArg ((Units.coeHom _).comp φ) (fx n y)
  have cz : Continuous (PadicInt.toZModPow (p := p) (n + 1)) := ((IsLocallyConstant.iff_eventually_eq _).2 fun a => Filter.mem_of_superset (Metric.closedBall_mem_nhds a (zpow_pos (Nat.cast_pos.2 hp.out.pos) _)) fun b o =>
    sub_eq_zero.1 ((map_sub _ b a).symm.trans ((PadicInt.ker_toZModPow _).ge ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).1 (mem_closedBall_iff_norm.1 o))))).continuous
  have := single_level_estimate_of_ue_atEveryPrime (n := n + 1) (π := π (n + 1)) (fun a => Multiplicative.toAdd.injective (funext fun i => by simp [-Nat.cast_pow])) dn ((IsLocallyConstant.iff_continuous _).2 (continuous_pi fun i => cz.comp ((continuous_apply i).comp cτ)))
    ((ZMod.ringHom_surjective (PadicInt.toZModPow (p := p) (n + 1))).comp_left.comp su :) (Nat.rec (motive := fun j => Continuous ⇑(k ^ j)) continuous_id (fun j i => by rw [pow_succ]; exact i.comp ck) _) (c := c ^ (t * p ^ n)) (by rw [Units.val_pow_eq_pow_val, map_pow]; exact hasSingleRootOnClasses_pow u1 _)
    (fun φ => rk _ (ψ1 _ φ)) fx fun φ => (u2 _ (ψ1 _ φ)).imp fun m => .imp_right fun ⟨a, u⟩ => ⟨_, pow_right_comm k .. ▸ hasSingleRootOnClasses_pow u _⟩
  rw [show Nat.card _ = p ^ ((n + 1) * h) by simp [pow_mul], Nat.cast_pow, norm_pow, Units.val_pow_eq_pow_val, map_pow, pow_mul _ t, ← pow_mul _ (p ^ n), ← pow_add, show n + (n + 1 + (r + 2)) = 2 * n + (r + 3) by ring,
    norm_mul, norm_pow, norm_pow_sub_one_eq_lifting_exponent_atEveryPrime _ _ t2, Nat.cast_pow, norm_pow, pow_add, mul_assoc (_ ^ (2 * n)), mul_pow, mul_left_comm, ← pow_mul] at this
  exact ((mul_lt_mul_of_pos_left hn (pow_pos padicComplex_norm_p_pos_lt_one.1 _)).trans_le this).not_ge ((pow_le_pow_of_le_one padicComplex_norm_p_pos_lt_one.1.le padicComplex_norm_p_pos_lt_one.2.le (by nlinarith)).trans_eq (pow_add ..))

end ProPGrothendieck.MonodromyTensorLemmas.S
