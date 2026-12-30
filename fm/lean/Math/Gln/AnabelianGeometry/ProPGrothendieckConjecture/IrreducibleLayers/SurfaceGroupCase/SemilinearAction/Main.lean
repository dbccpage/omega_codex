import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.SemilinearAction.Coordinates
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SymplecticForm.Row

noncomputable section
namespace ProPGrothendieck.IR
open Matrix MvPowerSeries MvPowerSeries.WithPiTopology
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
theorem tt_x0 {I R : Type} [CommRing R] [Nontrivial R] (i : I) : (X i : MvPowerSeries I R) ≠ 0 := fun o => by simpa using congrArg (coeff (.single i 1)) o
abbrev ttR (p : ℕ) [Fact p.Prime] (h : ℕ) : Type := MvPowerSeries (Option (Fin h ⊕ Fin h)) ℤ_[p]
theorem tt_of (uv : UV) (fx : FX) (jm : SurfaceCohomologyMatrixStatement) (gi : SurfaceIrreducibleIffGram) (kl : SurfaceDirectionsInSeriesRing) (bn : EqualTracesIntertwiner) (nb : PowerSeriesNotNorm) : TT := by
  intro p _ Q _ _ _ _ _ _ g a b G hp pp sf inn hG O U l cr ir le ph ho kd
  classical
  obtain ⟨h, x, χ, u⟩ := uv p Q g a b G hp pp sf inn hG O cr.1
  obtain ⟨f1, f2, -, f4⟩ := fx p Q g a b G hp pp sf inn hG O h x χ cr u
  obtain ⟨h2, k1, -⟩ := surfaceFoxMatrixProducts_of fx p Q g a b G hp pp sf inn hG O h x χ cr u
  replace jm := jm p Q g a b G hp pp sf inn hG O h x χ cr u
  obtain ⟨kk, tt, g1, g2, g3⟩ := (gi p Q g a b G hp pp sf inn hG O h x χ cr u).1 ir
  by_contra l0
  have cc : ∀ q : Q, Continuous (MulAut.conj q) := fun q => show Continuous fun u => q * u * q⁻¹ by fun_prop
  have : O.Normal := ⟨fun y m q => cr.2 _ (cc q) y m⟩
  have ck : ∀ q : Q, Continuous (MulAut.conjNormal q : MulAut O) := fun q => ((cc q).comp continuous_subtype_val).subtype_mk _
  obtain ⟨e, ix⟩ := exists_index_openSubgroup_eq_pow_of_proP Fact.out pp ⟨O, cr.1⟩
  have c1 : ∀ y, constantCoeff (χ y) = 1 := fun y => by
    obtain ⟨α, -, k⟩ := f1 y
    simpa [sub_eq_zero] using congrArg constantCoeff k.symm
  have zs : ∀ (z : ℤ_[p]) (w : ℂ_[p]), zC p z * w = (z : ℚ_[p]) • w := fun z w => (Algebra.smul_def (z : ℚ_[p]) w).symm
  have := FiniteDimensional.span_of_finite ℚ_[p] (Set.finite_range fun i => l (x i))
  obtain ⟨Λ, m, q, b, y, cm, m1, m2, m3, m4⟩ := exists_rational_part_on_layer le ix ph ho l0 (Submodule.span ℚ_[p] (Set.range fun i => l (x i))) fun y o => by
    obtain ⟨α, k, -⟩ := f1 ⟨y, o⟩
    rw [show l y = _ from k ℂ_[p] ((zC p).comp constantCoeff) (SurfaceActionWeightCriterion.continuous_zC.comp (continuous_constantCoeff _)) (fun v => l v)
      (mem_continuousTwistedCocycles_iff₂.2 ⟨ho.1.comp continuous_subtype_val, fun v w => by simpa [c1] using ho.2.2 _ (le v.2) _ (le w.2)⟩)]
    exact sum_mem fun i _ => zs _ _ ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let i0 : Fin h ⊕ Fin h := .inl ⟨0, by omega⟩
  have r0 : 2 * h - 2 ≠ 0 := by omega
  replace kl := ((kl p Q g a _ G hp pp sf inn hG O h x χ cr u (x i0) l (by simpa [u.2.2.2] using tt_x0 i0) ⟨Continuous.if (fun v n => ((IsClopen.frontier_eq ⟨O.isClosed_of_isOpen cr.1, cr.1⟩).le n).elim) ho.1 continuous_const,
    fun v n => Set.indicator_of_notMem n _, fun v n w o => by
      rw [Set.indicator_of_mem n, Set.indicator_of_mem o, Set.indicator_of_mem (mul_mem n o), ho.2.2 _ (le n) _ (le o)]⟩).2.1).1 kd
  let K := FractionRing (ttR p h)
  have inj := IsFractionRing.injective (ttR p h) K
  obtain ⟨ι, cι, eι⟩ := exists_continuous_eval_mvPowerSeries (p := p) (fun i : Fin h ⊕ Fin h => X (some i)) (by simp)
  have kι := tt_cc cι (by simp [eι])
  obtain ⟨f, cf, ef⟩ := exists_padic_power_one_add_X (p := p) (none : Option (Fin h ⊕ Fin h))
  have P := tt_pow cf ef
  let ψ := ι.toMonoidHom.comp χ
  have cψ : Continuous ψ := cι.comp u.2.2.1
  have kψ : ∀ v, constantCoeff (ψ v) = 1 := fun v => (kι _).trans (c1 v)
  have xψ : ∀ i, ψ (x i) = 1 + X (some i) := fun i => by simp [ψ, u.2.2.2, eι]
  have kf : ∀ v, constantCoeff (f v) = 1 := fun v => by simpa [sub_eq_zero] using X_dvd_iff.1 (P v.toAdd).2.1 0 rfl
  obtain ⟨φ, ⟨cφ, eφ⟩, -⟩ := f4 _ (ψ * f.comp m) (cψ.mul (cf.comp cm)) fun v => by simp [kψ, kf]
  have xφ : ∀ i, φ (1 + X i) = (1 + X (some i)) * f (.ofAdd (m (x i)).toAdd) := fun i => by
    rw [← u.2.2.2, ← xψ]
    exact DFunLike.congr_fun eφ (x i)
  have kφ := tt_cc cφ fun i => by simpa [kf] using congrArg constantCoeff (xφ i)
  obtain ⟨s, ⟨cs, es⟩, -⟩ := f4 _ (ψ.comp (MulAut.conjNormal q⁻¹ : MulAut O).toMonoidHom) (cψ.comp (ck _)) fun v => kψ _
  have xs : ∀ i, s (X i) = ι (χ (MulAut.conjNormal q⁻¹ (x i)) - 1) := fun i => by
    rw [map_sub, map_one, eq_sub_iff_add_eq', ← map_one s, ← map_add, ← u.2.2.2]
    exact DFunLike.congr_fun es (x i)
  obtain ⟨σ, cσ, eσ⟩ := exists_continuous_eval_mvPowerSeries (p := p) (fun j : Option (Fin h ⊕ Fin h) => j.elim (X none) fun i => s (X i)) (by rintro (_ | j) <;> simp [xs, kι, c1])
  have s1 : ∀ v, σ (ψ (MulAut.conjNormal q v)) = ψ v := fun v =>
    (DFunLike.congr_fun (continuous_eval_mvPowerSeries_ext (e := σ.comp ι) (cσ.comp cι) cs fun i => by simp [eι, eσ]) _).trans ((DFunLike.congr_fun es _).trans (congrArg ψ (Subtype.ext (by simp))))
  have s2 : ∀ v, σ ((ψ * f.comp m) (MulAut.conjNormal q v)) = (ψ * f.comp m) v := fun v => by
    simp only [MonoidHom.mul_apply, map_mul, s1, MonoidHom.comp_apply, m2 v (MulAut.conjNormal q v) rfl]
    exact congrArg _ ((P _).2.2 σ cσ (eσ none))
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero (b + 1) (Fact.out : p.Prime).ne_zero)
  have gn : ∀ v, (MulAut.conjNormal q : MulAut O)^[n + 1] v = y * v * y⁻¹ := fun v => by
    have : ∀ j, ((MulAut.conjNormal q : MulAut O)^[j] v : Q) = q ^ j * v * (q ^ j)⁻¹ := fun j => by
      induction j with
      | zero => simp
      | succ j ih => rw [Function.iterate_succ_apply', MulAut.conjNormal_apply, ih]; group
    exact Subtype.ext (by simp only [this, Subgroup.coe_mul, Subgroup.coe_inv, m3, hn])
  have sn : ∀ w, σ^[n + 1] w = w := fun w => by
    have : ∀ j v, σ^[j] (ψ ((MulAut.conjNormal q : MulAut O)^[j] v)) = ψ v := fun j => by
      induction j with
      | zero => exact fun _ => rfl
      | succ j ih => exact fun v => by rw [Function.iterate_succ_apply, Function.iterate_succ_apply', s1, ih]
    rw [← RingHom.coe_pow]
    refine DFunLike.congr_fun (continuous_eval_mvPowerSeries_ext (e' := .id _) (RingHom.coe_pow σ _ ▸ cσ.iterate _) continuous_id ?_) w
    rintro (_ | i)
    · exact RingHom.coe_pow σ _ ▸ Function.iterate_fixed (eσ none) _
    · have := this (n + 1) (x i)
      rw [gn, map_mul, map_mul, mul_right_comm, ← map_mul ψ y, mul_inv_cancel, map_one, one_mul, xψ, ← RingHom.coe_pow, map_add, map_one] at this
      exact add_left_cancel this
  let σ' : (ttR p h) ≃+* (ttR p h) := .ofBijective σ ⟨Function.LeftInverse.injective (g := σ^[n]) sn, Function.RightInverse.surjective (g := σ^[n]) fun w => (Function.iterate_succ_apply' _ _ _).symm.trans (sn w)⟩
  let τ : K →+* K := (IsFractionRing.ringEquivOfRingEquiv σ').toRingHom
  have eτ : ∀ w, τ (algebraMap (ttR p h) K w) = algebraMap (ttR p h) K (σ w) := IsFractionRing.ringEquivOfRingEquiv_algebraMap σ'
  let N : Submonoid (Function.End O) :=
    { carrier := HomologyTrivialStabilizer₂ p ((↑) '' (G : Set (MulAut Q))) O
      one_mem' := ⟨⟨_, ⟨1, G.one_mem, rfl⟩, fun _ => rfl⟩, fun _ _ _ => rfl⟩
      mul_mem' := by
        rintro k k' ⟨⟨_, ⟨c, c1, rfl⟩, c2⟩, c3⟩ ⟨⟨_, ⟨d, d1, rfl⟩, d2⟩, d3⟩
        exact ⟨⟨_, ⟨c * d, mul_mem c1 d1, rfl⟩, fun v => (c2 _).trans (congrArg c (d2 v))⟩, fun l o v => (c3 l o _).trans (d3 l o v)⟩ }
  have hN : ∀ k ∈ N, Continuous k ∧ (∀ u v, k (u * v) = k u * k v) ∧ ∀ y, χ (k y) = χ y := by
    rintro k ⟨⟨_, ⟨c, c1, rfl⟩, c2⟩, c3⟩
    refine ⟨continuous_induced_rng.2 (((hG c c1).1.comp continuous_subtype_val).congr fun v => (c2 v).symm), fun v w => Subtype.ext (by simp [c2]), fun v => ?_⟩
    rw [← inv_mul_cancel_right (k v) v, map_mul, (k1 _).2.1.2 fun l o => by simp [c3 l o], one_mul]
  have rp := fun ev ce ψ e => tt_rep (K := K) u (fun y => (f1 y).imp fun _ k => k.1) N hN (ck q) cσ eτ sn gn (ev := ev) ce (ψ := ψ) e (e ▸ f2 (ttR p h) ev ce)
  obtain ⟨ρ, A, a1, a2, a3⟩ := rp ι cι ψ rfl ⟨i0, eι i0 ▸ tt_x0 _⟩ s1
  obtain ⟨ρ', A', b1, b2, b3⟩ := rp φ cφ _ eφ ⟨i0, fun o => by
    have := ((P (m (x i0)).toAdd).2.1.mul_left (1 + X (some i0)))
    rw [mul_sub, ← xφ, map_add, o, map_one] at this
    simpa using X_dvd_iff.1 this (.single (some i0) 1) (by simp)⟩ s2
  choose J t δ j using fun k : N => (jm k.1 k.2).1
  clear rp jm f1 f2 f4 k1 hG P
  have ct : ∀ k, constantCoeff (t k) = (2 * h - 2 : ℕ) ∧ constantCoeff (δ k) = 1 := fun k => by
    obtain ⟨-, j1, w, w1, -, w2, w3⟩ := j k
    constructor
    · rw [w2, map_sub, map_sub, AddMonoidHom.map_trace, j1, w1, Nat.cast_sub (by omega)]
      simp; ring
    · have := congrArg constantCoeff w3
      rwa [map_mul, w1, one_mul, RingHom.map_det, RingHom.mapMatrix_apply, j1, det_one] at this
  have nz : ∀ w : (ttR p h), constantCoeff w ≠ 0 → w ≠ 0 := fun w o z => o (by rw [z, map_zero])
  have pw : ∀ k, φ (t k) ^ (2 * h - 2) * ι (δ k) = ι (t k) ^ (2 * h - 2) * φ (δ k) := fun k => by
    obtain ⟨γ, e⟩ := (isUnit_iff_constantCoeff.2 ((ct k).2 ▸ isUnit_one)).dvd (a := t k ^ (2 * h - 2))
    rw [← map_pow, ← map_pow, e, map_mul, map_mul, tt_gam (γ := γ) cι eι cf ef cφ xφ fun d => Subtype.ext ?_]
    · ring
    have := congrArg Λ (kl k.1 k.2 _ _ _ γ d (j k) ((mul_comm _ _).trans e.symm))
    simp only [map_sum, mul_comm (l _), zs, map_smul, m1, map_zero, smul_eq_mul] at this
    exact (map_sum PadicInt.Coe.ringHom _ _).trans ((Finset.sum_congr rfl fun i _ => (PadicInt.coe_mul _ _).trans (mul_comm _ _)).trans this)
  have dm : ∀ k k', ι (δ (k * k')) = ι (δ k) * ι (δ k') ∧ φ (δ (k * k')) = φ (δ k) * φ (δ k') := fun k k' => by
    constructor <;> apply inj
    · simp only [map_mul, ← (a1 _ _ _ _ (j _)).2, det_mul]
    · simp only [map_mul, ← (b1 _ _ _ _ (j _)).2, det_mul]
  obtain ⟨w, hw⟩ := scalar_ratio_eq_norm bn r0 ρ ρ' (span_eq_top_of_trace_gram_det_ne_zero ρ (fun i => ⟨kk i, g1 i⟩) (by
      rw [show (of fun i j => _) = ((algebraMap (ttR p h) K).comp ι).mapMatrix tt from Matrix.ext fun i i' => by
        obtain ⟨J, δ, e⟩ := g2 i i'
        exact (congrArg trace (map_mul ρ _ _).symm).trans (a1 _ _ _ _ e).1, ← RingHom.map_det]
      exact (map_ne_zero_iff _ inj).2 ((map_ne_zero_iff _ (tt_inj cι eι)).2 g3)))
    (fun k => (b1 _ _ _ _ (j k)).1 ▸ (map_ne_zero_iff _ inj).2 (nz _ (by simpa [kφ, ct] using r0))) (fun k k' => by
      simp only [(a1 _ _ _ _ (j _)).1, (b1 _ _ _ _ (j _)).1, ← map_mul (algebraMap (ttR p h) K)]
      refine congrArg _ (eq_of_pow_eq_of_constantCoeff_eq r0 (mul_right_cancel₀ (nz (ι (δ (k * k'))) (by simp [kι, ct])) ?_) (by simp [kι, kφ, ct, mul_assoc]) (by simpa [kι, kφ, ct] using r0))
      have := pw (k * k')
      rw [(dm k k').1, (dm k k').2] at this
      simp only [mul_pow, (dm k k').1]
      linear_combination (ι (t (k * k')) ^ (2 * h - 2) * φ (t k') ^ (2 * h - 2) * ι (δ k')) * pw k + (ι (t (k * k')) ^ (2 * h - 2) * ι (t k) ^ (2 * h - 2) * φ (δ k)) * pw k'
        - (ι (t k) ^ (2 * h - 2) * ι (t k') ^ (2 * h - 2)) * this) (fun k => by
      obtain ⟨k, ⟨_, ⟨c, c1, rfl⟩, c2⟩, c3⟩ := k
      refine ⟨⟨fun v => MulAut.conjNormal q (k (MulAut.conjNormal q⁻¹ v)), ⟨_, ⟨_, mul_mem (mul_mem (inn ⟨q, rfl⟩) c1) (inn ⟨q⁻¹, rfl⟩), rfl⟩, fun v => by simp [c2]⟩, fun l o v => ?_⟩,
        a2 _ _ fun v => by simp, b2 _ _ fun v => by simp⟩
      simpa using c3 (l.comp (MulAut.conjNormal q : MulAut O).toMonoidHom) (o.comp (ck q)) (MulAut.conjNormal q⁻¹ v)) a3 b3
    ((map_ne_zero_iff _ inj).2 (nz _ (by simp [kψ]))) ((map_ne_zero_iff _ inj).2 (nz _ (by simp [kψ, kf])))
  rw [MonoidHom.mul_apply, MonoidHom.comp_apply f, m4, tt_nat ef, map_mul, mul_left_comm, left_eq_mul₀ ((map_ne_zero_iff _ inj).2 (nz _ (by simp [kψ])))] at hw
  obtain ⟨S, T, T0, rfl⟩ := IsFractionRing.div_surjective (ttR p h) w
  have it : ∀ i w, τ^[i] (algebraMap (ttR p h) K w) = algebraMap (ttR p h) K (σ^[i] w) := fun i w => ((Function.Semiconj.iterate_right (fun a => (eτ a).symm) i).eq w).symm
  have iq : ∀ i, τ^[i] (algebraMap (ttR p h) K S / algebraMap (ttR p h) K T) = algebraMap (ttR p h) K (σ^[i] S) / algebraMap (ttR p h) K (σ^[i] T) := fun i => by rw [← it, ← it, ← RingHom.coe_pow, map_div₀]
  refine nb p _ σ' b (b + 1) T S cσ (eσ none) (fun i d o => ?_) (hn ▸ sn) b.lt_succ_self (fun o => by simp [o] at hw) (inj ?_)
  · change coeff d (σ _) = 0
    rw [eσ, Option.elim_some, xs]
    rcases o with o | rfl
    · exact tt_z (tt_d0 cι eι _) o
    · simp [kι, c1]
  · simp only [iq, Finset.prod_div_distrib, ← map_prod, div_mul_eq_mul_div] at hw
    rw [hn, map_mul, mul_comm]
    exact (eq_of_div_eq_one hw).symm
end ProPGrothendieck.IR
