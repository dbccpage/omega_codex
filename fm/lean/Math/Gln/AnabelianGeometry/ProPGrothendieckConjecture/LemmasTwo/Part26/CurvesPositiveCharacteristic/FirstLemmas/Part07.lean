import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.FirstLemmas.Part06
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.LevelCompletedGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.Genus
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.RiemannHurwitz.UnramifiedOutside
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.CompactGroupGalois.PlaceOrbits

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.F ProPGrothendieck.SurfaceActionLimitTower.A Polynomial
open AbsoluteGrothendieck.L0 (Qb)
theorem n2_key {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] {v : AbsoluteValue F ℝ} (na : IsNonarchimedean v) {ω y c : F} (z : IsPrimitiveRoot ω p) (y1 : v y = 1)
    {S : Type} [FunLike S F F] [RingHomClass S F F] (σ : S) (s1 : σ (y ^ p) = y ^ p) (sΛ : σ (ω - 1) = ω - 1) (sc : σ c = c) (h : v (σ ((y - c) / (ω - 1)) - (y - c) / (ω - 1)) < 1) : σ y = y := by
  by_contra n
  have p0 := hp.out.ne_zero
  have y0 : y ≠ 0 := fun o => by simp [o] at y1
  have Λ0 : ω - 1 ≠ 0 := sub_ne_zero.2 (z.ne_one hp.out.one_lt)
  have r1 : (σ y / y) ^ p = 1 := by rw [div_pow, ← map_pow, s1, div_self (pow_ne_zero p y0)]
  have pr : IsPrimitiveRoot (σ y / y) p := IsPrimitiveRoot.iff_orderOf.2 (orderOf_eq_prime r1 fun o => n ((div_eq_one_iff_eq y0).1 o))
  obtain ⟨i, -, hi⟩ := pr.eq_pow_of_pow_eq_one z.pow_eq_one
  have vr : v (σ y / y) = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg _) p0).1 (by rw [← map_pow, r1, map_one])
  have k := abv_pow_sub_pow_le_abv_sub na vr.le v.map_one.le i
  rw [hi, one_pow] at k
  rw [show σ ((y - c) / (ω - 1)) - (y - c) / (ω - 1) = (σ y / y - 1) * y / (ω - 1) by rw [map_div₀, map_sub, sc, sΛ]; field_simp; ring, map_div₀, map_mul, y1, mul_one,
    div_lt_one (v.pos Λ0)] at h
  exact h.not_ge k
theorem n2_of (ug : UnramifiedCoveringsAreGood) : N2 := by
  intro p hp F _ _ v D L p2 na vc g x gn ga dx gd y ζ G du z G1 e
  have p0 := hp.out.ne_zero
  have z' := z.map_of_injective (algebraMap _ F).injective
  obtain ⟨l0, l1⟩ := norm_sub_one_pos_and_lt_one z
  have zc : algebraMap _ F ζ - 1 = algebraMap _ _ (ζ - 1) := by rw [map_sub, map_one]
  have al : Algebra.IsAlgebraic (Qb p)⟮x⟯ F := ((d0_chart p F v D L p2 na vc g x gn ga dx gd).2 x (.inl rfl)).1.alg
  have : Algebra.IsIntegral L F := ga.to_normal.toIsAlgebraic.isIntegral
  obtain ⟨yp0, my, -⟩ := id du
  have y0 : y ≠ 0 := fun o => yp0 (by simp [o, p0])
  have y1 : v y = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg _) p0).1 (by
    rw [← map_pow, e, abv_eq_of_abv_sub_lt₂ na (b := 1), v.map_one]
    rw [add_sub_cancel_left, abv_smul_eq_norm_mul vc, norm_pow, v.map_one]
    exact mul_lt_one_of_nonneg_of_lt_one_left (by positivity) (pow_lt_one₀ (norm_nonneg _) l1 p0) G1.le)
  have fc : ∀ (σ : F ≃ₐ[L] F) (c : Qb p), σ (algebraMap _ F c) = algebraMap _ F c := fun σ c => σ.commutes ⟨_, L.algebraMap_mem c⟩
  have fp : ∀ σ : F ≃ₐ[L] F, σ (y ^ p) = y ^ p := fun σ => σ.commutes ⟨_, my⟩
  obtain ⟨j, hj⟩ : ∃ j : ℕ, v (y - algebraMap _ F ζ ^ j) < ‖ζ - 1‖ := by
    by_contra! H
    have e2 := congrArg (eval y) (X_pow_sub_C_eq_prod z' hp.out.pos (rfl : (1 : F) ^ p = 1 ^ p))
    simp only [eval_sub, eval_pow, eval_X, eval_C, eval_prod, mul_one, one_pow] at e2
    have := Finset.prod_le_prod₀ (s := Finset.range p) (f := fun _ => ‖ζ - 1‖) (g := fun i => v (y - algebraMap _ F ζ ^ i)) (fun _ _ => l0.le) (fun i _ => H i)
    rw [Finset.prod_const, Finset.card_range, ← map_prod, ← e2, e, add_sub_cancel_left, abv_smul_eq_norm_mul vc, norm_pow] at this
    exact this.not_gt (mul_lt_of_lt_one_right (pow_pos l0 p) G1)
  have key : ∀ σ : F ≃ₐ[L] F, v (σ ((y - algebraMap _ F ζ ^ j) / (algebraMap _ F ζ - 1)) - (y - algebraMap _ F ζ ^ j) / (algebraMap _ F ζ - 1)) < 1 → σ y = y := fun σ h =>
    n2_key na z' y1 σ (fp σ) (by rw [map_sub, fc, map_one]) (by rw [map_pow, fc]) h
  have w1 : v ((y - algebraMap _ F ζ ^ j) / (algebraMap _ F ζ - 1)) < 1 := by rw [map_div₀, zc, vc, div_lt_one l0]; exact hj
  generalize hw : (y - algebraMap _ F ζ ^ j) / (algebraMap _ F ζ - 1) = w at key w1
  obtain ⟨E, hE⟩ : ∃ E : IntermediateField L F, E = L⟮y⟯ := ⟨_, rfl⟩
  have yE : y ∈ E := hE ▸ mem_adjoin_simple_self L y
  have : FiniteDimensional L E := hE ▸ adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral y)
  have fy : ∀ σ : F ≃ₐ[L] F, σ y = y → ∀ a ∈ E, σ a = a := fun σ h a m => by
    rw [hE] at m
    induction m using adjoin_induction with
    | mem a o => obtain rfl := o; exact h
    | algebraMap c => exact σ.commutes c
    | add _ _ _ _ a b => rw [map_add, a, b]
    | inv _ _ a => rw [map_inv₀, a]
    | mul _ _ _ _ a b => rw [map_mul, a, b]
  have hU : ∀ σ, σ ∈ E.fixingSubgroup ↔ σ y = y := fun σ => ⟨fun h => (mem_fixingSubgroup_iff E σ).1 h y yE, fun h => (mem_fixingSubgroup_iff E σ).2 (fy σ h)⟩
  have mE : ∀ a, (∀ σ : F ≃ₐ[L] F, σ y = y → σ a = a) → a ∈ E := fun a h => by
    rw [← InfiniteGalois.fixedField_fixingSubgroup E, mem_fixedField_iff]
    exact fun σ m => h σ ((hU σ).1 m)
  have rt : ∀ τ : F ≃ₐ[L] F, ∃ c : Qb p, τ y = algebraMap _ F c * y := fun τ => by
    obtain ⟨i, -, hi⟩ := z'.eq_pow_of_pow_eq_one (ξ := τ y / y) (by rw [div_pow, ← map_pow, fp, div_self (pow_ne_zero p y0)])
    exact ⟨ζ ^ i, by rw [map_pow, hi, div_mul_cancel₀ _ y0]⟩
  have nU : E.fixingSubgroup.Normal := ⟨fun σ m τ => (hU _).2 (by
    obtain ⟨c, hc⟩ := rt τ⁻¹
    show τ (σ (τ⁻¹ y)) = y
    rw [hc, map_mul σ, fc, (hU σ).1 m, ← hc]
    exact τ.apply_symm_apply y)⟩
  have kE : ∀ σ : F ≃ₐ[L] F, ∀ a ∈ E, σ a ∈ E := fun σ a m => mE _ fun u hu => by
    have h2 : σ⁻¹ (u (σ a)) = a := fy (σ⁻¹ * u * σ) ((hU _).1 (by simpa using nU.conj_mem u ((hU u).2 hu) σ⁻¹)) a m
    exact (σ.apply_symm_apply _).symm.trans (congrArg σ h2)
  have dec : ∀ (O : AbsoluteGrothendieck.ResiduesAndForms.C.Res.Place (Qb p) F) (f : F ≃ₐ[L] F), (∀ a, a ∈ O.1 ↔ f a ∈ O.1) → f y = y := fun O f hf => by
    have pl : IsPlaceTrivialOnConstants (Qb p) O.1 := place_of_ne_top_of_isAlgClosed O.2.2 O.2.1
    obtain ⟨h, mh, eh⟩ := exists_valuation_eq_pow_of_dividesOrders gn du pl
    rw [map_pow] at eh
    replace eh := (pow_left_inj₀ zero_le zero_le p0).1 eh
    have h0 : h ≠ 0 := fun o => by simp [o, y0] at eh
    have u1 : O.1.valuation (y / h) = 1 := by rw [map_div₀, eh, div_self ((_root_.map_ne_zero _).2 h0)]
    obtain ⟨c, hc⟩ := place_exists_residue x pl ((O.1.valuation_le_one_iff _).1 u1.le)
    have lt : ∀ a, O.1.valuation a < 1 → O.1.valuation (f a) < 1 := fun a l => by
      rw [valuation_lt_one_iff_eq_zero_or_inv_notMem] at l ⊢
      rw [← map_inv₀, ← hf, map_eq_zero_iff f f.injective]
      exact l
    obtain ⟨d, hd⟩ := rt f
    have k := O.1.valuation.map_sub_lt (lt _ hc) hc
    rw [map_sub f, fc, sub_sub_sub_cancel_right, map_div₀ f, hd, show f h = h from f.commutes ⟨h, mh⟩, mul_div_assoc, ← sub_one_mul, map_mul, u1, mul_one] at k
    rw [hd, place_residue_unique pl (x := algebraMap _ F d) (c := d) (d := 1) (by simp) (by simpa using k), map_one, one_mul]
  have gn0 := gn
  obtain ⟨_, _, _, e0⟩ := gn0
  obtain ⟨M', _, _, _, _, _, j', i, S', hj', -, hS', hRH⟩ := AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.RiemannHurwitz₂.riemannHurwitzOpenSubgroup_of_place_orbits AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois.compact_group_place_orbits (Qb p) L (F ≃ₐ[L] F) F (MulSemiringAction.toRingAut (F ≃ₐ[L] F) F) (IsScalarTower.toAlgHom (Qb p) L F)
    E.fixingSubgroup E.fixingSubgroup ∅ galois_toRingAut_linear_over_constants (fun a => (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := L) a).symm) E.fixingSubgroup_isOpen nU le_rfl
    (fun f hf => (show f = 1 from AlgEquiv.ext fun a => DFunLike.congr_fun hf a) ▸ one_mem _) (fun O _ _ _ f hf => (hU f).2 (dec O f hf))
  have h0 : S' = ∅ := Finset.eq_empty_of_forall_notMem fun W hW => by
    obtain ⟨_, h1, -⟩ := (hS' W).1 hW
    exact Finset.notMem_empty _ h1
  have hr : j'.fieldRange = E.restrictScalars (Qb p) := by
    ext a
    rw [AlgHom.mem_fieldRange, ← hj' a]
    exact ⟨fun h => mE a fun σ hσ => h ⟨σ, (hU σ).2 hσ⟩, fun m u => fy u.1 ((hU _).1 u.2) a m⟩
  let Q : M' ≃ₐ[Qb p] E.restrictScalars (Qb p) := (AlgEquiv.ofInjectiveField j').trans (equivOfEq hr)
  have gn' : IsFunctionFieldOfGenus (Qb p) (E.restrictScalars (Qb p)) (AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.gen (Qb p) M') := genus_transport_of_ringEquiv (k' := Qb p) (fun c => ⟨c, rfl⟩) Q.toRingEquiv (fun c => Q.commutes c) ⟨_, inferInstance, inferInstance, rfl⟩
  have le : L ≤ E.restrictScalars (Qb p) := fun a m => E.algebraMap_mem ⟨a, m⟩
  have ee : extendScalars le = E := SetLike.ext fun _ => Iff.rfl
  have mw : w ∈ E.restrictScalars (Qb p) := hw ▸ div_mem (sub_mem yE (pow_mem (le (L.algebraMap_mem ζ)) j)) (sub_mem (le (L.algebraMap_mem ζ)) (one_mem _))
  obtain ⟨-, fe⟩ := ug p F v D L p2 na vc g x gn ga dx gd (E.restrictScalars (Qb p)) _ le gn' (by
    rw [relfinrank_eq_finrank_of_le le, ee, IntermediateField.finrank_eq_fixingSubgroup_index (L := E)]
    rw [h0, e0] at hRH
    simp only [Finset.card_empty, Nat.cast_zero, add_zero] at hRH
    exact mul_left_cancel₀ (two_ne_zero (α := ℤ)) (by linear_combination hRH)) fun σ => ⟨kE σ, fun h a m => fy σ (key σ (h _ mw w1.le)) a m⟩
  obtain ⟨a, ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := L) y).2 fun σ => key σ (abv_sub_lt_of_lt_of_lt na (((fe.2 σ).1 _ mw).2.trans_lt w1) w1)
  exact ha ▸ a.2
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
