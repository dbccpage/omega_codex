import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Periods.ExponentialComparison
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.ReciprocityPairing
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Chebotarev.UnramifiedCharacter
namespace ArtinSoluble.P.DeRhamPeriods₂
open Filter Topology PadicPeriodWeights
open PadicHodge (Γ Qp epsL BdR σD)
open Tate (Loc localInvariantCoeff IsTateTwistTwoCocycle IsTate)
open C.Rec.Kummer (cyc)
open scoped TensorProduct
variable {p : ℕ} [hp : Fact p.Prime] (z : Roots p) (odd : p ≠ 2)

attribute [local irreducible] padicLogarithm Tate.localInvariantCoeff

theorem isCont_padicInt_of_continuous {T : Type} [TopologicalSpace T] {f : T → ℤ_[p]} (c : Continuous f) : IsCont ℤ_[p] f :=
  ⟨⊤, Module.Finite.fg_top, fun _ => trivial, fun n t =>
    ((c.tendsto t).eventually (eventually_norm_sub_lt _ (zpow_pos (Nat.cast_pos.2 hp.1.pos) (-n : ℤ)))).mono fun _ h => by
      rw [smul_eq_mul, Ideal.mul_top, jacobson_pow, ← PadicInt.norm_le_pow_iff_mem_span_pow]; exact h.le⟩

theorem toZMod_eq_zero {a : ℤ_[p]} : PadicInt.toZMod a = 0 ↔ (p : ℤ_[p]) ∣ a := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]

include odd

theorem norm_log {u : ℤ_[p]} (h : (p : ℤ_[p]) ∣ u - 1) : ‖zq u‖ = 1 ∧ ‖padicLogarithm (zq u)‖ = ‖zq u - 1‖ := by
  have e : ‖zq u ^ p - 1‖ = ‖(p : Qp p)‖ * ‖zq u - 1‖ := by
    obtain ⟨b, hb⟩ := h
    obtain ⟨c, hc⟩ := odd_sq_dvd_geom_sum₂_sub 1 b (hp.1.odd_of_ne_two odd)
    simp only [← hb, add_sub_cancel, one_pow, mul_one] at hc
    have n := (PadicInt.norm_lt_one_iff_dvd _).2 (dvd_mul_right (p : ℤ_[p]) c)
    rw [← map_pow, ← zq.map_one, ← map_sub, ← map_sub, ← map_natCast zq, norm_padicInt_embedding₂, norm_padicInt_embedding₂, norm_padicInt_embedding₂,
      show u ^ p - 1 = p * (u - 1) * (p * c + 1) by rw [← geom_sum_mul]; linear_combination (u - 1) * hc,
      norm_mul, PadicInt.norm_add_eq_max_of_ne (by rw [norm_one]; exact n.ne), norm_one, max_eq_right n.le, mul_one, norm_mul]
  have l := (PadicInt.norm_lt_one_iff_dvd _).2 h
  rw [← norm_padicInt_embedding₂, map_sub, map_one] at l
  have := norm_padicLogarithm (e.trans_lt (mul_lt_of_lt_one_right Log.norm_p_pos l))
  rw [e, plog_pow (Log.norm_eq_one l), norm_mul, mul_right_inj' Log.norm_p_pos.ne'] at this
  exact ⟨Log.norm_eq_one l, this⟩

theorem log_unit (u : ℤ_[p]ˣ) : ∃ l, padicLogarithm (zq u.1) = (p : Qp p) * zq l := by
  obtain ⟨b, h⟩ : (p : ℤ_[p]) ∣ u.1 ^ (p - 1) - 1 := by
    rw [← toZMod_eq_zero, map_sub, map_pow, map_one, ZMod.pow_card_sub_one_eq_one (u.isUnit.map _).ne_zero, sub_self]
  have e := (norm_log odd ⟨b, h⟩).2
  have q : padicLogarithm (zq u.1) = algebraMap ℚ_[p] _ (padicLogarithm (u.1 : ℚ_[p])) := by
    rw [show zq u.1 = algebraMap ℚ_[p] _ u.1 from rfl, padicLog_algebraMap (by simp)]
  rw [← zq.map_one, ← map_sub, h, map_pow, plog_pow ((norm_padicInt_embedding₂ _).trans (by simp)), ← map_natCast zq, norm_mul, norm_padicInt_embedding₂, norm_padicInt_embedding₂,
    PadicInt.norm_natCast_p_sub_one, one_mul, q, norm_algebraMap', norm_mul] at e
  refine ⟨⟨padicLogarithm (u.1 : ℚ_[p]) / p, ?_⟩, q.trans ?_⟩
  · rw [norm_div, e]; exact div_le_one_of_le₀ (mul_le_of_le_one_right (norm_nonneg _) b.2) (norm_nonneg _)
  · change _ = _ * algebraMap ℚ_[p] (Qp p) (_ / _)
    rw [map_div₀, map_natCast, mul_div_cancel₀ _ (NeZero.ne _)]

open C.Rec.Kummer in
theorem exists_kummer : ∃ (κ : Γ p → ℤ_[p]) (q : ℚ_[p]), ‖om z * q‖ = ‖(p : Qp p)‖ ∧ (IsExponentialClass ⊤ (fun g => zq (κ g)) fun _ => algebraMap _ _ q) ∧
    ∀ m, ¬ ∀ g, (p : ℤ_[p]) ∣ κ g - (cyc g - 1) * m := by
  have p0 := Log.norm_p_pos (p := p)
  obtain ⟨v1, v2⟩ := norm_log odd (u := 1 + p) (by simp)
  have v3 := fun n => (norm_log odd (u := (1 + p) ^ n) (Dvd.dvd.trans (by simp) (sub_one_dvd_pow_sub_one _ n))).2
  have fv : ∀ g : Γ p, g (zq (1 + p : ℤ_[p])) = zq (1 + p : ℤ_[p]) := by simp
  rw [show zq (1 + p : ℤ_[p]) - 1 = p by simp] at v2
  simp only [map_pow] at v3
  generalize zq (1 + p : ℤ_[p]) = v at *
  have v0 : v ≠ 0 := norm_ne_zero_iff.1 (by simp [v1])
  obtain ⟨N, ⟨r, κ, K, lg⟩, N0⟩ := ((eventually_exists_isKummerCocycle z (H := ⊤) (l := padicLogarithm v) fun g _ => by rw [← padicLogarithm_galois v1, fv]).and (eventually_ne_atTop 0)).exists
  have r0 : r 0 = v ^ p ^ N := by
    have := norm_padicLog_sub (x := r 0) (y := v ^ p ^ N) (by simp [v1]) (by
      rw [← dist_eq_norm]
      refine (IsUltrametricDist.dist_triangle_max _ 1 _).trans_lt (max_lt (by rw [dist_eq_norm]; exact K.near) ?_)
      rw [dist_eq_norm', ← v3, plog_pow v1, norm_mul, v2, Nat.cast_pow, norm_pow]
      exact mul_lt_of_lt_one_left p0 (pow_lt_one₀ p0.le Log.norm_p_lt N0))
    rwa [lg, plog_pow v1, Nat.cast_pow, sub_self, norm_zero, eq_comm, norm_sub_eq_zero_iff] at this
  have G : ∀ n m (g : Γ p), g (E z n (-m) * r n) = E z n (κ g - (cyc g - 1) * m) * (E z n (-m) * r n) := fun n m g => by
    simp only [map_mul, K.gal g trivial, gal_E, ← mul_assoc, ← AddChar.map_add_eq_mul]; congr 2; ring
  have E1 : ∀ {n a}, E z n a = 1 ↔ (p : ℤ_[p]) ^ n ∣ a := by
    intro n a; rw [E_eq_one, ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  obtain ⟨m, -, hm⟩ := (prim z N).eq_pow_of_pow_eq_one (ξ := r N / v) (by rw [div_pow, root_pow K.root, r0, div_self (pow_ne_zero _ v0)])
  have : ∀ g, ∃ k, κ g - (cyc g - 1) * m = p ^ N * k := fun g => E1.1 (by
    have := G N m g
    rwa [← (eq_div_iff v0).1 hm, ← E_nat, ← mul_assoc, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one, one_mul, fv,
      right_eq_mul₀ v0] at this)
  choose k hk using this
  obtain ⟨Ω, Ω1, h⟩ := C.Rec.Kummer.exists_period z
  obtain ⟨b, hb, l, e⟩ := h K
  rw [lead_iff, pow_one, Nat.cast_one] at l
  replace e : ∀ g : Γ p, al (epsL g : Qp p) * σD g b - b = al (zq (κ g)) := fun g => by
    have := e g trivial
    simp only [Algebra.smul_def, ← al_algebraMap_padicInt, mul_one] at this
    exact sub_eq_of_eq_add' this
  obtain ⟨q, hq⟩ := exists_rat (Ω := Ω * toPadicComplex₂ (padicLogarithm (r 0)) / omC z) fun g => by
    generalize Ω * toPadicComplex₂ (padicLogarithm (r 0)) / omC z = w at l
    simpa using (twistedCoboundary_mem_fil_succ_iff (χ := epsL) (s := 1) (g := g) l).1 (by rw [twistedCoboundary_apply, conj_one_left, e]; exact (leadingTerm_zero_al _).mem)
  have nq : ‖om z * q‖ = ‖(p : Qp p)‖ ^ N * ‖(p : Qp p)‖ := by
    rw [← norm_algebraMap' (Qp p), ← norm_toCp_eq, map_mul, map_mul, hq, ← omC, mul_div_cancel₀ _ (omC_ne_zero z), norm_mul, Ω1, norm_toCp_eq, lg]
    simp only [norm_mul, norm_pow, v2, one_mul]
  have P : Pole ⊤ epsL 1 (-1) (1 ⊗ₜ b) (fun g => zq (κ g)) (toPadicComplex₂ (algebraMap _ _ q)) :=
    ⟨⟨tmul_mem_ee 1 hb, fun g _ s => by
      have := congrArg (σD s) (e g)
      rw [al_algebraMap_padicInt, AlgHom.commutes, ← al_algebraMap_padicInt] at this
      simpa [PadicHodge.W.sD_mul] using this⟩, by omega, by rwa [hq, component_tmul, map_one, one_mul, σD_one],
      (map_ne_zero _).2 ((map_ne_zero _).2 (right_ne_zero_of_mul (norm_pos_iff.1 (nq ▸ by positivity : 0 < ‖om z * q‖)))), fun _ h => absurd trivial h⟩
  have pN : (p : Qp p) ^ N ≠ 0 := pow_ne_zero _ (NeZero.ne _)
  obtain ⟨b', P⟩ := P.change (c' := fun g => zq (k g)) (inv_ne_zero pN) ⟨-m / p ^ N, fun g _ => by
    have := congrArg zq (hk g)
    simp only [map_sub, map_mul, map_pow, map_natCast, map_one, show zq (cyc g) = epsL g from rfl] at this
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ofChar_apply]; field_simp; linear_combination -this⟩
  rw [← map_mul] at P
  refine ⟨k, q / p ^ N, ?_, by simpa [char_one (isChar_eps (p := p) (H := ⊤)), div_eq_inv_mul] using P.ku, fun a h => ?_⟩
  · rw [← mul_div_assoc, norm_div, nq, norm_pow, ← norm_algebraMap' (Qp p) (p : ℚ_[p]), map_natCast, mul_div_cancel_left₀ _ (by positivity)]
  obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ_[p]) (E z (N + 1) (-(m + p ^ N * a)) * r (N + 1))).2 fun g => by
    rw [G, E1.2 ((h g).imp fun c e => by linear_combination hk g + (p : ℤ_[p]) ^ N * e), one_mul]
  have ey : algebraMap _ (Qp p) y ^ p ^ (N + 1) = v ^ p ^ N := by
    rw [hy, mul_pow, root_pow K.root, r0, E_eq, pow_right_comm, (prim z _).1, one_pow, one_mul]
  have y1 : ‖algebraMap _ (Qp p) y‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne (p ^ (N + 1)))).1 (by rw [← norm_pow, ey]; simp [v1])
  obtain ⟨c, hc⟩ : ∃ c, padicLogarithm (algebraMap _ (Qp p) y) = (p : Qp p) * zq c := log_unit odd (PadicInt.mkUnits ((norm_algebraMap' _ y).symm.trans y1))
  have := congrArg padicLogarithm ey
  rw [plog_pow y1, plog_pow v1, hc, Nat.cast_pow, Nat.cast_pow, pow_succ, mul_assoc, mul_right_inj' pN] at this
  rw [← this, norm_mul, mul_eq_left₀ p0.ne', norm_mul, norm_padicInt_embedding₂] at v2
  exact (mul_lt_one_of_nonneg_of_lt_one_left p0.le Log.norm_p_lt c.2).ne v2

theorem dual_mod_p {w : Place p} (hw : w ∈ pPlaces p) {κ : Loc (⊤ : LimitField p).toSubgroup w → ℤ_[p]}
    {l : Fin 2 → Loc (⊤ : LimitField p).toSubgroup w → ℤ_[p]} (cκ : Continuous κ) (cl : ∀ i, Continuous (l i))
    (mκ : ∀ a b, κ (a * b) = κ a + (ArtinSoluble.eps p a : ℤ_[p]) * κ b) (ml : ∀ i a b, l i (a * b) = l i a + l i b)
    (c : Loc (⊤ : LimitField p).toSubgroup w) (hc : ArtinSoluble.eps p c = -1) (a b) (h1 : IsUnit (l 0 a)) (h2 : l 1 a = 0) (h3 : l 1 b = 1)
    (prim : ∀ m, ¬ ∀ g, (p : ℤ_[p]) ∣ κ g - ((ArtinSoluble.eps p g : ℤ_[p]) - 1) * m) :
    ∃ (i : _) (u : ℤ_[p]ˣ), (localInvariantCoeff ℤ_[p] fun a b => (zq (l i (a * b)) - zq (l i a)) * zq (κ a)) = zq u.1 := by
  have A : ∀ (R : Type) [CommRing R] [Algebra ℤ_[p] R], ∃ r : MatRep (Loc (⊤ : LimitField p).toSubgroup w) Unit R, IsTate ℤ_[p] r 1 ∧
      (∀ g, r g () () = algebraMap ℤ_[p] R (ArtinSoluble.eps p g)) ∧ (IsContCocycle ℤ_[p] r.lin ∅ fun g _ => algebraMap _ R (κ g)) ∧
      ∀ i, IsContCocycle ℤ_[p] (1 : MatRep (Loc (⊤ : LimitField p).toSubgroup w) Unit R).lin ∅ fun g (_ : Unit) => algebraMap _ R (l i g) := fun R _ _ => by
    have t : IsTate ℤ_[p] (1 : MatRep (Loc (⊤ : LimitField p).toSubgroup w) Unit R) _ := ⟨PadicInt.p_nonunit, fun i j => .const ((1 : Matrix _ _ R) i j), rfl⟩
    generalize MatRep.tate ℤ_[p] (1 : MatRep (Loc (⊤ : LimitField p).toSubgroup w) Unit R) = r at t
    have e : ∀ g, r g () () = algebraMap ℤ_[p] R (ArtinSoluble.eps p g) := fun g => by simp [t.apply, ep_padicInt_eq_eps, Algebra.algebraMap_eq_smul_one]
    exact ⟨r, t.symm, e, (cocycle_unit _ _).2 ⟨by simp only [mκ, e, map_add, map_mul, implies_true], (isCont_padicInt_of_continuous cκ).map (Algebra.linearMap ℤ_[p] R)⟩,
      fun i => (cocycle_unit _ _).2 ⟨fun a b => by simp [ml], (isCont_padicInt_of_continuous (cl i)).map (Algebra.linearMap ℤ_[p] R)⟩⟩
  obtain ⟨r0, t0, -, k0, l0⟩ := A ℤ_[p]
  by_cases h : ∃ i, IsUnit (Tate.pair ℤ_[p] (fun g (_ : Unit) => κ g) fun g _ => l i g)
  · obtain ⟨i, h⟩ := h
    exact ⟨i, h.unit, (congrArg (localInvariantCoeff _) (by ext; simp [Tate.cup])).trans (t0.pair_algHom k0 (l0 i) (Algebra.ofId _ (Qp p)))⟩
  obtain ⟨F, _, _, sur, ker⟩ : ∃ (F : Type) (_ : Field F) (_ : Algebra ℤ_[p] F), (⇑(algebraMap ℤ_[p] F)).Surjective ∧ ∀ x, algebraMap ℤ_[p] F x = 0 ↔ ¬ IsUnit x :=
    ⟨IsLocalRing.ResidueField ℤ_[p], inferInstance, inferInstance, IsLocalRing.residue_surjective, IsLocalRing.residue_eq_zero_iff⟩
  obtain ⟨r, t, e, k, L⟩ := A F
  have inv : r.lin.invariants = ⊥ := eq_bot_iff.2 fun x hx => funext fun ⟨⟩ => by
    have : -x () = x () := by simpa [Matrix.mulVec, dotProduct, e, hc] using congrFun (hx c) ()
    have n := (ker (2 : ℕ)).not_left.2 (PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes hp.1 Nat.prime_two).2 odd)))
    rw [map_natCast] at n
    exact (mul_eq_zero.1 (show ((2 : ℕ) : F) * x () = 0 by push_cast; linear_combination -this)).resolve_left n
  have li : LinearIndependent F (M := contCocycles ℤ_[p] (1 : MatRep (Loc (⊤ : LimitField p).toSubgroup w) Unit F).lin ∅) fun i => ⟨_, L i⟩ := Fintype.linearIndependent_iff.2 fun x h => by
    have E : ∀ g, x 0 * algebraMap _ F (l 0 g) + x 1 * algebraMap _ F (l 1 g) = 0 := fun g => by rw [Fin.sum_univ_two] at h; exact congr($h.1 g ())
    have x0 : x 0 = 0 := by simpa [h2, ker, h1] using E a
    exact Fin.forall_fin_two.2 ⟨x0, by simpa [x0, h3] using E b⟩
  have Z : t.form F ⟨_, k⟩ = 0 := LinearMap.ext_on_range (li.span_eq_top_of_card_eq_finrank (by
    rw [t.symm.finrank_contCocycles.2, inv]; simp [Dual.pDeg, hw, Place.locDeg]))
    fun i => (t0.pair_algHom k0 (l0 i) (Algebra.ofId _ F)).trans ((ker _).2 fun u => h ⟨i, u⟩)
  obtain ⟨x, hx⟩ := t.mem_range_cobd k fun h' hh => LinearMap.congr_fun Z ⟨h', hh⟩
  obtain ⟨m, hm⟩ := sur (x ())
  refine (prim m fun g => ?_).elim
  rw [← PadicInt.norm_lt_one_iff_dvd, ← PadicInt.not_isUnit_iff, ← ker, map_sub, ← congrFun₂ hx g ()]
  simp [Matrix.mulVec, dotProduct, e, hm, sub_mul]

theorem kato_formula_up_to_unit : ∃ (T : Chart (⊤ : Subgroup (Γ p))) (c : _) (u : ℤ_[p]ˣ), IsExponentialClass ⊤ c 1 ∧ T.inv (cupRight lε c) = zq u.1 * algebraMap _ _ (om z) := by
  obtain ⟨κ, q, nq, K, prim⟩ := exists_kummer z odd
  obtain ⟨D⟩ := nonempty_dec (p := p)
  obtain ⟨e, he⟩ := D.exists_equiv (H := ⊤) (L := ⊤) isOpen_univ (by simp)
  let T : Chart (⊤ : Subgroup (Γ p)) := ⟨isOpen_univ, _, _, e, fun g => by rw [D.eps, he]⟩
  have ec : ∀ g, cyc (e g).1 = ArtinSoluble.eps p g := fun g => isometry_padicInt_embedding.injective (T.eps g)
  have Zκ := K.choose_spec.1.z1 T.isOpen isChar_eps
  have ine : ∀ u, ∃ g : Loc (⊤ : LimitField p).toSubgroup (Place.ofQ p D.v), g.1 ∈ (Place.ofQ p D.v).I ∧ ArtinSoluble.eps p g = u := fun u => by
    obtain ⟨g, i, rfl⟩ := Cheb.padicCyclotomicCharacter_surjOn_inertia D.char u
    have i := (Place.ofAbsGaloisRat_mem_I_ofQ (p := p)).2 i
    exact ⟨⟨_, Place.I_le_D _ i, trivial⟩, i, congrArg (Cheb.padicCyclotomicCharacter₂ p) (show toAbsoluteGalois p (ofAbsGaloisRat p g) = g by simp)⟩
  choose lg hlg using log_unit odd
  obtain ⟨f, f0, f1⟩ := Cheb.exists_unramChar ⊤ (Place.ofQ p D.v)
  let l : Fin 2 → Γ p → ℤ_[p] := ![fun g => lg (cyclotomicCharacter (Qp p) p g.toRingEquiv), fun g => (f (e.symm ⟨g, trivial⟩)).toAdd]
  have l0 : ∀ g, zq (l 0 g) = (p : Qp p)⁻¹ * lε g := fun g => by
    rw [eq_inv_mul_iff_mul_eq₀ (NeZero.ne _), lε, logOf]; exact (hlg _).symm.trans (congrArg padicLogarithm rfl)
  have l1 : ∀ g, l 1 (e g) = (f g).toAdd := fun g => congrArg (fun x => (f x).toAdd) (e.symm_apply_apply g)
  have hl : ∀ i, IsHom ⊤ fun g => zq (l i g) := Fin.forall_fin_two.2 ⟨by
    simp only [l0]; exact ⟨fun _ _ _ _ => by simp only [lε_mul, mul_add], continuousOn_const.mul continuousOnInFiniteExtension_logCyclotomic.1⟩,
    fun a ha b hb => by
      have := l1 (e.symm ⟨a, ha⟩ * e.symm ⟨b, hb⟩)
      rw [map_mul f, toAdd_mul, ← l1, ← l1, map_mul, e.apply_symm_apply, e.apply_symm_apply] at this
      exact (congrArg zq this).trans (zq.map_add ..),
    (isometry_padicInt_embedding.continuous.comp' (f := l 1) (show Continuous fun g => (f (e.symm ⟨g, trivial⟩)).toAdd from
      continuous_toAdd.comp' ((map_continuous f).comp' ((map_continuous e.symm).comp' (continuous_id'.subtype_mk _))))).continuousOn⟩
  have cont : ∀ {k : Γ p → ℤ_[p]}, ContinuousOn (fun g => zq (k g)) (⊤ : Subgroup (Γ p)) → Continuous fun g => k (e g) := fun h =>
    isometry_padicInt_embedding.comp_continuous_iff.1 (h.restrict.comp e.continuous)
  obtain ⟨v1, v2⟩ := norm_log odd (u := 1 + p) (by simp)
  obtain ⟨v, hv⟩ := PadicInt.isUnit_iff.2 ((norm_padicInt_embedding₂ _).symm.trans v1)
  obtain ⟨a, ia, ha⟩ := ine v
  obtain ⟨c, -, hc⟩ := ine (-1)
  obtain ⟨φ, hφ⟩ := (Place.ofQ p D.v).exists_isFrob ⊤
  obtain ⟨i, u, hu⟩ := dual_mod_p odd (w := .ofQ p D.v) ((Place.char_ofSeq _).trans (by rw [D.char]; rfl)) (κ := fun g => κ (e g)) (l := fun i g => l i (e g))
    (cont (mem_cocycles_ofChar_iff.1 Zκ).2) (fun i => cont (hl i).2)
    (fun a b => isometry_padicInt_embedding.injective (by rw [map_add, map_mul, map_mul, ← ec]; exact Zκ.1 _ trivial _ trivial))
    (fun i a b => isometry_padicInt_embedding.injective (by rw [map_add, map_mul]; exact (hl i).1 _ trivial _ trivial)) c hc a ⟨φ, hφ.mem_D, hφ.1⟩ (by
      rw [show l 0 (e a) = lg v from congrArg lg (Units.ext (ha ▸ ec a)), PadicInt.isUnit_iff]
      rwa [show zq (1 + p : ℤ_[p]) - 1 = p by simp, ← hv, hlg, norm_mul, mul_eq_left₀ Log.norm_p_pos.ne', norm_padicInt_embedding₂] at v2)
    ((l1 a).trans (f0 a ia)) ((l1 _).trans (f1 _ hφ))
    fun m h => prim m fun g => by simpa only [← ec, e.apply_symm_apply] using h (e.symm ⟨g, trivial⟩)
  replace hu : T.inv (cupRight (fun g => zq (l i g)) fun g => zq (κ g)) = zq u.1 := by
    rw [T.inv_eq (cup_mem T.isOpen char_triv (by rwa [div_one]) (hom_mem_cocycles_trivial (hl i))), ← hu]; simp only [map_mul e]; rfl
  obtain rfl | rfl : i = 1 ∨ i = 0 := by omega
  · rw [T.reduce_hom (c' := 0) (hom_mem_cocycles_trivial (hl 1)) (fun s => (hl 1).hasWt_unram T.isOpen fun g _ d =>
      (congrArg zq (f0 (e.symm ⟨g, trivial⟩) (by rwa [← he, e.apply_symm_apply, D.ine]))).trans zq.map_zero) K (by rw [zero_smul]; exact .zero),
      map_zero, map_zero] at hu
    exact absurd hu.symm (u.isUnit.map zq).ne_zero
  rw [show (cupRight (fun g => zq (l 0 g)) fun g => zq (κ g)) = (p : Qp p)⁻¹ • cupRight lε fun g => zq (κ g) by
    ext a b; simp only [cupRight_apply, l0, Pi.smul_apply, smul_eq_mul]; ring, map_smul, inv_smul_eq_iff₀ (NeZero.ne _)] at hu
  have n0 := norm_pos_iff.1 (Log.norm_p_pos.trans_eq nq.symm)
  have q0 := (map_ne_zero (algebraMap _ (Qp p))).2 (right_ne_zero_of_mul n0)
  have o0 := (map_ne_zero (algebraMap _ (Qp p))).2 (om_ne_zero₂ z)
  obtain ⟨w, hw⟩ : ∃ w : ℤ_[p]ˣ, zq w.1 = algebraMap ℚ_[p] _ (p / (om z * q)) := ⟨PadicInt.mkUnits (u := p / (om z * q)) (by
    rw [norm_div, nq, ← norm_algebraMap' (Qp p), map_natCast, div_self Log.norm_p_pos.ne']), rfl⟩
  refine ⟨T, (algebraMap _ (Qp p) q)⁻¹ • fun g => zq (κ g), u * w, ?_, ?_⟩
  · convert K.smul (algebraMap _ (Qp p) q)⁻¹ using 1; exact funext fun _ => (inv_mul_cancel₀ q0).symm
  · rw [map_smul, map_smul, hu]; simp only [Units.val_mul, map_mul, hw, map_div₀, map_natCast, smul_eq_mul]; field_simp

theorem Chart.pair_exp {H : Subgroup (Γ p)} (E : Chart H) (s : Γ p) : ∃ u : ℤ_[p]ˣ, ∀ χ c Ω, IsChar H χ → C.IsExpAt z H (epsL / χ) s c Ω →
    ∀ h ∈ Z1 H (ofChar χ), C.expStar z χ s h = toPadicComplex₂ (zq u.1 * E.inv (cupRight h c)) / Ω := by
  classical
  have ho := E.isOpen
  have := H.quotient_finite_of_isOpen ho
  have := Fintype.ofFinite (Γ p ⧸ H)
  obtain ⟨T, c0, u, k, e⟩ := kato_formula_up_to_unit z odd
  obtain ⟨v, tr⟩ := E.trace T k (e ▸ mul_ne_zero (u.isUnit.map zq).ne_zero ((map_ne_zero _).2 (om_ne_zero₂ z)))
  obtain ⟨w, hw⟩ : ∃ w : ℤ_[p]ˣ, (epsL s : Qp p) = zq w.1 := ⟨cyclotomicCharacter (Qp p) p s.toRingEquiv, rfl⟩
  refine ⟨(v * u * w)⁻¹, fun χ c Ω hχ X h hh => ?_⟩
  obtain ⟨_ | j, b, W, P⟩ := (isExpAt_iff z).1 X
  · exact absurd P.neg (by simp)
  rw [wt_epsL_div ho hχ, Nat.cast_succ] at W
  have i : InvMod χ⁻¹ s 1 (tt p 1 * cp s b) := (P.ex.inv ho s).mono fun g f => mem_of_eq (fil_mul (leadingTerm_tt_one 1).mem f) (by
    simp only [twistedCoboundary_apply, map_mul, σ_tt, cyclotomic_conj₂, zpow_one, div_eq_mul_inv, Pi.mul_apply, Units.val_mul]; ring)
  obtain ⟨y, iy, f⟩ := i.lift ho (char_inv hχ)
  obtain ⟨a, r, -⟩ := iy.res ho hχ hh
  have r : Res s (fun g => tt p 1 * cp s b * al (h g)) a := r.congr (.of_forall fun g => mem_of_eq (neg_mem (fil_smul (h g) f)) (by ring))
  have K := (exists_isExponentialClass_sum ho).choose_spec fun q => if ↑s = q then epsL s * a else 0
  rw [star_eq (j := j) (Ω := Ω / omC z) z ho hχ (by linear_combination -W)
    (by rw [lead_iff, div_div, ← pow_succ']; simpa using (leadingTerm_tt_one 1).mul P.ld) (div_ne_zero (left_ne_zero_of_mul P.ne) (omC_ne_zero z)) i r,
    E.reduce hχ P.ex hh K ?_, tr _ (fun q => if ↑s = q then epsL s * a else 0) K, e, Fintype.sum_ite_eq, hw, div_div_eq_mul_div, omC, ← map_mul]
  · congr 2
    rw [map_units_inv, eq_inv_mul_iff_mul_eq₀ ((Units.isUnit _).map zq).ne_zero]; simp only [Units.val_mul, map_mul]; ring
  refine QuotientGroup.mk_surjective.forall.2 fun t => ?_
  by_cases m : (s : Γ p ⧸ H) = t
  · exact ⟨s, m, by simpa using r⟩
  · exact ⟨t, rfl, 0, .of_forall fun g => mem_of_eq (fil_smul (h g) (fil_mul (leadingTerm_tt_one 1).mem (P.only t (mt QuotientGroup.eq.2 m)))) (by simp [m, mul_comm])⟩

end ArtinSoluble.P.DeRhamPeriods₂
