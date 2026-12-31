import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section11.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section11.SL

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Multiplicative ProPGrothendieck.CurveTowers.T Topology Polynomial
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements)
open ProPGrothendieck.CurveTowers.T.K (ClassKillsSubgroup EveryKillingClassIsNorm KillingClassForms)
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p} (T : BranchedGaloisCover (Qb p) Y.Q) {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {U V : Subgroup Y.Q} {s : T.KK}
theorem eq_of_isSmoothWithCoordinate {L s'} (a : IsSmoothWithCoordinate v D L s) (b : IsSmoothWithCoordinate (p := p) v D L s') : v (D s) = v (D s') :=
  le_antisymm ((b.2.2.2.2 s a.1.1).2.trans (mul_le_of_le_one_left (v.nonneg _) a.1.2.1)) ((a.2.2.2.2 s' b.1.1).2.trans (mul_le_of_le_one_left (v.nonneg _) b.1.2.1))
theorem exists_inertia_step_val_af_sub_le (hv : IsNonarchimedean v) (hc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) {d} (hV : IsOpen (V : Set Y.Q)) (hn : d ∈ Subgroup.normalizer (V : Set Y.Q)) (hd : d ^ p ∈ V) {ζ : Qb p} (hζ : IsPrimitiveRoot ζ p)
    {y} (hy : y ∈ fx (Qb p) T.af V) (y0 : y ≠ 0) (e : T.af d y = ζ • y) (hs : IsSmoothWithCoordinate v D (fx (Qb p) T.af (Subgroup.zpowers d ⊔ V)) s) :
    (IsSmoothWithCoordinate v D (fx (Qb p) T.af V) s ∧ ∃ z ∈ fx (Qb p) T.af V, v z ≤ 1 ∧ v (T.af d z - z) = 1) ∨ ∃ (η : ℝ) (z : _), ‖ζ - 1‖ < η ∧ η ≤ 1 ∧ IsSmoothWithCoordinate v D (fx (Qb p) T.af V) z ∧ v (D z) = v (D s) * η ^ (p - 1) / ‖(p : Qb p)‖ ∧
      (∀ a ∈ fx (Qb p) T.af V, v (T.af d a - a) * η ≤ ‖ζ - 1‖ * v a) ∧ v (T.af d z - z) * η = ‖ζ - 1‖ ∧ ∃ c ∈ DistinguishedElements T v, c⁻¹ * d ∈ V := by
  have s0 := s0_holds
  have nd := kummerNormalForm_of s0
  have st := st_of s0
  have l := norm_sub_one_pos_and_lt_one hζ
  have hL : ∀ z, z ∈ fx _ T.af (Subgroup.zpowers d ⊔ V) ↔ T.af d z = z ∧ z ∈ fx _ T.af V := fun z => by
    rw [tower_mem_fixedField_iff T, tower_mem_fixedField_iff T]
    refine ⟨fun h => ⟨h d (Subgroup.mem_sup_left (Subgroup.mem_zpowers d)), fun c hc => h c (Subgroup.mem_sup_right hc)⟩, fun h c hc => ?_⟩
    exact (sup_le (Subgroup.zpowers_le.2 h.1) h.2 : _ ≤ (MulAction.stabilizer (RingAut T.KK) z).comap T.af) hc
  obtain ⟨g, hg, G, hG, η, e1, vG, hη⟩ := nd p T.KK v D _ Y.odd hv hc s ζ hs hζ (y ^ p)
    ((hL _).2 ⟨by rw [map_pow, e, _root_.smul_pow, hζ.pow_eq_one, one_smul], pow_mem hy p⟩) (pow_ne_zero _ y0)
  have g0 : g ≠ 0 := fun h => pow_ne_zero p y0 (by rw [e1, h, zero_pow hp.out.ne_zero, zero_mul])
  have e2 : (y / g) ^ p = 1 + η ^ p • G := by rw [div_pow, e1, mul_div_cancel_left₀ _ (pow_ne_zero _ g0)]
  have e3 : T.af d (y / g) = ζ • (y / g) := by rw [map_div₀, e, ((hL g).1 hg).1, smul_div_assoc]
  have e4 := adjoin_eigenvector_eq_fixedField T hV hn hd hζ (div_mem hy ((hL g).1 hg).2) (div_ne_zero y0 g0) e3
  let σ : T.KK ≃ₐ[fx _ T.af (Subgroup.zpowers d ⊔ V)] T.KK := AlgEquiv.ofRingEquiv (f := T.af d) fun m => ((hL _).1 m.2).1
  have m := div_mem hy ((hL g).1 hg).2
  have dz : ∀ c : Qb p, v (T.af d (c • (y / g - 1)) - c • (y / g - 1)) = ‖c‖ * (‖ζ - 1‖ * v (y / g)) := fun c => by
    rw [fieldAction_smul, map_sub (T.af d), e3, map_one, ← smul_sub, sub_sub_sub_cancel_right, abv_smul_eq_norm_mul hc, ← abv_smul_eq_norm_mul hc (ζ - 1), sub_smul, one_smul]
  have y1 : v (1 + η ^ p • G) = 1 → v (y / g) = 1 := fun o => (pow_eq_one_iff_of_nonneg (v.nonneg _) hp.1.ne_zero).1 (by rw [← v.map_pow, e2, o])
  have sm : ‖η‖ < 1 → v (y / g) = 1 := fun o => y1 ((abv_eq_of_abv_sub_lt₂ hv (by rw [add_sub_cancel_left, abv_smul_eq_norm_mul hc, norm_pow, v.map_one]; exact mul_lt_one_of_nonneg_of_lt_one_left (by positivity) (pow_lt_one₀ (norm_nonneg _) o hp.1.ne_zero) vG)).trans v.map_one)
  rcases hη with rfl | ⟨h1, h2, h3⟩
  · refine .inl ⟨e4 ▸ K.sl_of p T.KK v D _ Y.odd hv hc s ζ G (y / g) hs hζ hG vG e2, (ζ - 1)⁻¹ • (y / g - 1), SMulMemClass.smul_mem _ (sub_mem m (one_mem _)), by_contra fun o => ?_,
      by rw [dz, sm l.2, mul_one, norm_inv, inv_mul_cancel₀ l.1.ne']⟩
    rw [abv_smul_eq_norm_mul hc, norm_inv, inv_mul_le_iff₀ l.1, mul_one, not_le] at o
    have := congrArg (fun f => v (aeval (y / g) f)) (X_pow_sub_C_eq_prod hζ hp.1.pos (one_pow p))
    simp only [map_sub, map_pow (aeval (y / g)), aeval_X, aeval_C, map_one, map_prod, mul_one, e2, add_sub_cancel_left, abv_smul_eq_norm_mul hc, norm_pow] at this
    rw [Finset.prod_congr rfl fun i _ => abv_eq_of_abv_sub_lt₂ hv (b := y / g - 1) (by
      have := abv_pow_sub_pow_le_abv_sub hv (abv_primitiveRoot_eq_one_and_abv_prime_le hv (hζ.map_of_injective (algebraMap _ T.KK).injective)).1.le v.map_one.le i
      rw [← hc, map_sub, map_one] at o
      rw [sub_sub_sub_cancel_left, v.map_sub, map_pow]
      exact (one_pow (M := T.KK) i ▸ this).trans_lt o), Finset.prod_const, Finset.card_range] at this
    exact (pow_lt_pow_left₀ o l.1.le hp.1.ne_zero).not_ge (this.ge.trans (mul_le_of_le_one_right (by positivity) vG))
  have η0 : 0 < ‖η‖ := l.1.trans h1
  have sG := ((s0 p T.KK v D _ Y.odd hv hc s hs).2 G hG).2.2 h3
  obtain ⟨a1, -, a3, a2⟩ := st p T.KK v D _ Y.odd hv hc ζ η G (y / g) (η⁻¹ • (y / g - 1)) σ _ _ ⟨hζ, h1, h2, sG, e2, by rw [smul_inv_smul₀ (norm_pos_iff.1 η0), add_sub_cancel], e3⟩ e4.symm rfl
  have p0 : ‖(p : Qb p)‖ ≠ 0 := norm_ne_zero_iff.2 (Nat.cast_ne_zero.2 hp.1.ne_zero)
  refine .inr ⟨_, _, h1, h2, a1, by rw [eq_of_isSmoothWithCoordinate T hs sG, a3, ← map_natCast (algebraMap (Qb p) _), hc]; field_simp, fun a o => (a2 a o).2.1, ?_, exists_inertial_inv_mul_mem T v hv V hV d fun a ha va => lt_of_mul_lt_mul_right (a := ‖η‖)
    ((a2 a ha).2.1.trans_lt ((mul_le_of_le_one_right (norm_nonneg _) va).trans_lt (by rwa [one_mul]))) η0.le⟩
  rw [dz, h2.eq_or_lt.elim (fun o => y1 (le_antisymm (abv_add_le_of_le_of_le hv v.map_one.le (by rw [abv_smul_eq_norm_mul hc, norm_pow, o, one_pow, one_mul]; exact vG)) ((h3.2.2 _ (IntermediateField.algebraMap_mem _ (-η⁻¹))).trans_eq ?_))) sm, norm_inv]
  · field_simp
  rw [← one_mul (v _), ← one_pow p, ← o, ← norm_pow, ← abv_smul_eq_norm_mul hc, smul_sub, ← map_pow, (hp.1.odd_of_ne_two Y.odd).neg_pow, Algebra.algebraMap_eq_smul_one, smul_smul, mul_neg, ← mul_pow, mul_inv_cancel₀ (norm_pos_iff.1 η0)]
  simp [add_comm]
omit T in
theorem induction_zpowers_sup_open_subgroup (R : Subgroup Y.Q → Prop) (h0 : R U) (h : ∀ V ≤ U, ∀ d ∈ U, IsOpen (V : Set Y.Q) → d ∉ V → d ∈ Subgroup.normalizer (V : Set Y.Q) → d ^ p ∈ V → R (Subgroup.zpowers d ⊔ V) → R V) (le : V ≤ U) (hV : IsOpen (V : Set Y.Q)) : R V := by
  induction hn : V.index using Nat.strong_induction_on generalizing V with
  | _ n ih =>
    rcases le.eq_or_lt with rfl | hl
    · exact h0
    obtain ⟨d, dO, dV, dn, dp⟩ := ProPGrothendieck.CurveTowers.A.P.exists_mem_normalizer_pow_mem_of_lt Y U V hV hl
    have : Finite (Y.Q ⧸ V) := Subgroup.quotient_finite_of_isOpen _ hV
    have : V.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
    have l : V < Subgroup.zpowers d ⊔ V := right_lt_sup.2 fun h => dV (h (Subgroup.mem_zpowers d))
    exact h V le d dO hV dV dn dp (ih _ (hn ▸ Subgroup.index_strictAnti l) (sup_le (Subgroup.zpowers_le.2 dO) le) (Subgroup.isOpen_mono l.le hV) rfl)
variable (D) in
theorem exists_uniform_different_bound (le : V ≤ U) (hV : IsOpen (V : Set Y.Q)) : ∃ K ≥ 0, ∀ (w : AbsoluteValue T.KK ℝ) s, IsNonarchimedean w → (∀ c : Qb p, w (algebraMap _ _ c) = ‖c‖) → IsSmoothWithCoordinate w D (fx (Qb p) T.af U) s →
    ∃ s', IsSmoothWithCoordinate w D (fx (Qb p) T.af V) s' ∧ w (D s') ≤ K * w (D s) := by
  refine induction_zpowers_sup_open_subgroup (fun V => ∃ K ≥ 0, ∀ (w : AbsoluteValue T.KK ℝ) s, IsNonarchimedean w → (∀ c : Qb p, w (algebraMap _ _ c) = ‖c‖) → IsSmoothWithCoordinate w D (fx (Qb p) T.af U) s → ∃ s', IsSmoothWithCoordinate w D (fx (Qb p) T.af V) s' ∧ w (D s') ≤ K * w (D s))
    ⟨1, zero_le_one, fun w s _ _ o => ⟨s, o, (one_mul _).ge⟩⟩ (fun V _ d _ o a b c ⟨K, k0, k⟩ => ⟨K + K / ‖(p : Qb p)‖, by positivity, fun w s x y z => ?_⟩) le hV
  obtain ⟨ζ, hζ, u, u1, u2, u3⟩ := kummer_exists_primitiveRoot_eigenvector_af T o b c a
  obtain ⟨s', m, n⟩ := k w s x y z
  have := w.nonneg (D s)
  rcases exists_inertia_step_val_af_sub_le T x y o b c hζ u1 u2 u3 m with h | ⟨η, t, h1, h2, h3, h4, -⟩
  · exact ⟨s', h.1, n.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) this)⟩
  refine ⟨t, h3, h4.trans_le (le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left k0) this))⟩
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right ((mul_le_of_le_one_right (w.nonneg _) (pow_le_one₀ ((norm_nonneg _).trans h1.le) h2)).trans n) (norm_nonneg _)
theorem eventually_totally_ramified_near_places {𝓕 : Filter (AbsoluteValue T.KK ℝ)} (td : ∀ a, Tendsto (· a) 𝓕 (𝓝 (v a))) (ev : ∀ᶠ w : AbsoluteValue T.KK ℝ in 𝓕, IsNonarchimedean w ∧ ∀ c : Qb p, w (algebraMap _ _ c) = ‖c‖) (hv : IsNonarchimedean v) (hc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖)
    (hs : IsSmoothWithCoordinate v D (fx (Qb p) T.af U) s) (b : ∀ ρ > v (D s), ∀ᶠ w in 𝓕, ∃ t, IsSmoothWithCoordinate w D (fx (Qb p) T.af U) t ∧ w (D t) < ρ) (le : V ≤ U) (hV : IsOpen (V : Set Y.Q)) : (∀ u ∈ U, ∃ d ∈ DistinguishedElements T v, u * d⁻¹ ∈ V) →
      ∃ s', IsSmoothWithCoordinate v D (fx (Qb p) T.af V) s' ∧ ∀ ρ > v (D s'), ∀ᶠ w in 𝓕, (∀ u ∈ U, ∃ d ∈ DistinguishedElements T w, u * d⁻¹ ∈ V) ∧ ∃ t, IsSmoothWithCoordinate w D (fx (Qb p) T.af V) t ∧ w (D t) < ρ := by
  refine induction_zpowers_sup_open_subgroup (fun V => (∀ u ∈ U, ∃ d ∈ DistinguishedElements T v, u * d⁻¹ ∈ V) → ∃ s', IsSmoothWithCoordinate v D (fx (Qb p) T.af V) s' ∧ ∀ ρ > v (D s'), ∀ᶠ w in 𝓕, (∀ u ∈ U, ∃ d ∈ DistinguishedElements T w, u * d⁻¹ ∈ V) ∧ ∃ t, IsSmoothWithCoordinate w D (fx (Qb p) T.af V) t ∧ w (D t) < ρ)
    (fun _ => ⟨s, hs, fun ρ o => (b ρ o).mono fun w k => ⟨fun u m => ⟨1, fun a _ => by simp, by simpa⟩, k⟩⟩) (fun V _ d dU o a n c ih on => ?_) le hV
  obtain ⟨ζ, hζ, u, u1, u2, u3⟩ := kummer_exists_primitiveRoot_eigenvector_af T o n c a
  obtain ⟨s', m, ih⟩ := ih fun u k => (on u k).imp fun _ => And.imp_right fun x => Subgroup.mem_sup_right x
  have l := (norm_sub_one_pos_and_lt_one hζ).1
  have p0 : 0 < ‖(p : Qb p)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 hp.1.ne_zero)
  rcases exists_inertia_step_val_af_sub_le T hv hc o n c hζ u1 u2 u3 m with ⟨-, z, z1, z2, z3⟩ | ⟨η, z, h1, h2, h3, h4, -, h5, -⟩
  · obtain ⟨x, x1, x2⟩ := on d dU
    have := x1 z z2
    rw [← mul_inv_cancel_left d x, map_mul, RingAut.mul_apply, (tower_mem_fixedField_iff T _ _).1 z1 _ ((n _).2 (by simpa using inv_mem x2)), z3] at this
    exact this.false.elim
  have η0 := l.trans h1
  have z1 : v z = 1 := le_antisymm h3.1.2.1 (by simpa [hp.1.ne_zero] using h3.1.2.2 0 (zero_mem _))
  have d0 : v (T.af d z - z) ≠ 0 := left_ne_zero_of_mul (h5.trans_ne l.ne')
  have lt : v (D s') < v (D z) := by
    rw [h4, lt_div_iff₀ p0]
    refine mul_lt_mul_of_pos_left (lt_of_le_of_lt ?_ (pow_lt_pow_left₀ h1 l.le (Nat.sub_ne_zero_of_lt hp.1.one_lt))) (v.pos m.2.2.2.1)
    simpa only [← hc, map_sub, map_one, map_natCast] using (abv_primitiveRoot_eq_one_and_abv_prime_le hv (hζ.map_of_injective (algebraMap _ T.KK).injective)).2
  refine ⟨z, h3, fun ρ k => ?_⟩
  obtain ⟨r, r1, r2⟩ := exists_between (lt_min lt (show v (D s') < ρ * ‖(p : Qb p)‖ / η ^ (p - 1) by rwa [lt_div_iff₀ (pow_pos η0 _), ← div_lt_iff₀ p0, ← h4]))
  rw [lt_min_iff, lt_div_iff₀ (pow_pos η0 _), ← div_lt_iff₀ p0] at r2
  filter_upwards [ev, ih r r1, ((td z).mul_const r).eventually_lt (td (D z)) (by rw [z1, one_mul]; exact r2.1), ((((((td z).const_mul ‖ζ - 1‖).div (td _) d0).pow (p - 1)).const_mul r).div_const ‖(p : Qb p)‖).eventually_lt_const
    (by rw [z1, mul_one, ← h5, mul_div_cancel_left₀ _ d0]; exact r2.2)] with w ⟨w1, w2⟩ ⟨w3, t, t1, t2⟩ w4 w5
  rcases exists_inertia_step_val_af_sub_le T w1 w2 o n c hζ u1 u2 u3 t1 with h | ⟨θ, t', g1, -, g3, g4, g5, -, x, x1, x2⟩
  · exact (w4.not_ge ((h.1.2.2.2.2 z h3.1.1).2.trans (mul_le_mul_of_nonneg_left t2.le (w.nonneg _)))).elim
  refine ⟨fun u k => ?_, t', g3, (g4.trans_le (div_le_div_of_nonneg_right (mul_le_mul t2.le (pow_le_pow_left₀ (l.trans g1).le ((le_div_iff₀' (w.pos (v.ne_zero_iff.1 d0))).2 (g5 z h3.1.1)) _) (pow_pos (l.trans g1) _).le
    ((w.nonneg _).trans t2.le)) p0.le)).trans_lt w5⟩
  obtain ⟨I, hI, -⟩ := K.exists_closed_inertia_subgroup T w w1 w2
  rw [← hI] at w3 x1 ⊢
  obtain ⟨e, e1, e2⟩ := w3 u k
  let S : Subgroup Y.Q := ⟨⟨⟨{x | x ∈ Subgroup.normalizer (V : Set Y.Q) ∧ ∃ e ∈ I, x * e⁻¹ ∈ V}, fun {x y} ⟨a, e, f, g⟩ ⟨a', e', f', g'⟩ => ⟨mul_mem a a', e * e', mul_mem f f', by
    convert mul_mem (show x * (y * e'⁻¹) * x⁻¹ ∈ V from (a _).1 g') g using 1; group⟩⟩, one_mem _, 1, one_mem _, by simp⟩, fun {x} ⟨a, e, f, g⟩ => ⟨inv_mem a, e⁻¹, inv_mem f, (a _).2 (by simpa using inv_mem g)⟩⟩
  obtain ⟨-, f, f1, f2⟩ := (sup_le (Subgroup.zpowers_le.2 ⟨n, x, x1, by simpa [mul_assoc] using (n _).1 x2⟩) fun y k => ⟨V.le_normalizer k, 1, one_mem _, by simpa⟩ : _ ≤ S) e2
  exact ⟨f * e, mul_mem f1 e1, by rwa [mul_inv_rev, ← mul_assoc]⟩
end
theorem passageToBoundary_of (lu : K.SmoothLayersFormModPower) (_ : B.H0') (c1 : C1) : PassageToBoundary := by
  intro p hp Y T v D ζ U s hv hc hζ sm W dk iv
  classical
  have ⟨pt, un, mA, AW, fr, sA, φ, φs, hφ, ex, st⟩ := dk
  let 𝓕 : Filter (AbsoluteValue T.KK ℝ) := (𝓝[<] (1 : ℝ)).bind fun ρ => 𝓟 {w | ∃ ϖ : Qb p, ‖ϖ‖ = ρ ∧ LiesOverCircle T W s ρ w}
  have ri : ∀ {R}, (∀ᶠ w in 𝓕, R w) → HoldsNearBoundary T W s R := fun h => (eventually_bind.1 h).mono fun ρ o ϖ w a b => o ⟨ϖ, a, b⟩
  have ws : ∀ {ϖ : Qb p} {w}, LiesOverCircle T W s ‖ϖ‖ w → w s = ‖ϖ‖ := fun c => by simpa using (c.2.1 0).2
  have e1 : ∀ᶠ w in 𝓕, ∃ ϖ : Qb p, ϖ ≠ 0 ∧ ‖ϖ‖ < 1 ∧ LiesOverCircle T W s ‖ϖ‖ w := eventually_bind.2 (mem_of_superset (Ioo_mem_nhdsLT one_pos) fun ρ o w ⟨ϖ, a, b⟩ => ⟨ϖ, norm_pos_iff.1 (a ▸ o.1), a ▸ o.2, a ▸ b⟩)
  have ts : Tendsto (· s) 𝓕 (𝓝 1) := fun S o => show ∀ᶠ w in 𝓕, w s ∈ S from eventually_bind.2 (mem_of_superset (mem_nhdsWithin_of_mem_nhds o) fun ρ m w ⟨ϖ, a, b⟩ => by subst a; exact (congrArg (· ∈ S) (ws b)).mpr m)
  clear_value 𝓕
  have ev : ∀ᶠ w : AbsoluteValue T.KK ℝ in 𝓕, IsNonarchimedean w ∧ ∀ c : Qb p, w (algebraMap _ _ c) = ‖c‖ := e1.mono fun w ⟨_, _, _, c⟩ => ⟨c.1, fun x => (c.2.1 x).1⟩
  have e2 : ∀ a : W.A, ∀ᶠ w in 𝓕, w (s * a) < 1 := fun a => e1.mono fun w ⟨_, _, l, c⟩ => (w.map_mul _ _).trans_lt ((mul_le_of_le_one_right (w.nonneg s) (c.2.2 a a.2)).trans_lt (ws c ▸ l))
  have s0 : s ≠ 0 := fun o => sm.2.2.2.1 (by rw [o, map_zero])
  have sp : ∀ a : W.A, ∃ (b : Qb p) (a' : W.A), a.1 = algebraMap _ _ b + s * a' ∧ ‖b‖ ≤ 1 ∧ φ a = PowerSeries.C b + PowerSeries.X * φ a' := fun a => by
    obtain ⟨V, z, l⟩ := ex 0 (by simp)
    obtain ⟨b, -, -, m⟩ := (st V 0 z l).2 a
    rw [map_zero, sub_zero] at m
    have e : (a - ⟨s, sA⟩ * ⟨_, m⟩ : W.A).1 = algebraMap _ _ b := by simp [mul_div_cancel₀ _ s0]
    exact ⟨b, ⟨_, m⟩, by simp [mul_div_cancel₀ _ s0], by rw [← hc, ← e]; exact ((mA _).1 (Subtype.property _)).2.1, by rw [← (hφ _).1 b e, map_sub, map_mul, φs, sub_add_cancel]⟩
  have t1 : ∀ (n : ℕ) (a : W.A), ‖PowerSeries.coeff n (φ a)‖ = 1 → Tendsto (· a.1) 𝓕 (𝓝 1) := fun n => n.strong_induction_on fun n ih a o => by
    obtain ⟨b, a', x, y, z⟩ := sp a
    rcases y.eq_or_lt with y | y
    · exact tendsto_const_nhds.congr' ((ev.and (e2 a')).mono fun w k => ((abv_eq_of_abv_sub_lt₂ k.1.1 (by rw [x, add_sub_cancel_left, k.1.2, y]; exact k.2)).trans ((k.1.2 b).trans y)).symm)
    rcases n with _ | n
    · exact (y.ne (by simpa [z] using o)).elim
    have t := ts.mul (ih n n.lt_succ_self a' (by simpa [z, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C] using o))
    rw [mul_one] at t
    exact t.congr' ((ev.and (t.eventually_const_lt y)).mono fun w k => ((abv_eq_of_abv_sub_lt₂ k.1.1 (by rw [x, add_sub_cancel_right, k.1.2, w.map_mul]; exact k.2)).trans (w.map_mul _ _)).symm)
  have t2 : ∀ a ∈ W.A, Tendsto (· a) 𝓕 (𝓝 (v a)) := fun a m => (eq_or_ne a 0).elim (fun o => by simpa [o] using tendsto_const_nhds) fun a0 => by
    obtain ⟨n, e⟩ := (hφ ⟨a, m⟩).2.1.1
    replace e : ‖PowerSeries.coeff n (φ ⟨a, m⟩)‖ = v a := e
    generalize PowerSeries.coeff n (φ ⟨a, m⟩) = c at e
    have c0 := e ▸ v.pos a0
    have y : v (c⁻¹ • a) = 1 := by rw [abv_smul_eq_norm_mul hc, norm_inv, ← e, inv_mul_cancel₀ c0.ne']
    have x := (mA _).2 ⟨SMulMemClass.smul_mem _ ((mA a).1 m).1, y.le, fun V z => Algebra.smul_def c⁻¹ a ▸ mul_mem (z.1.2 _ (isAlgebraic_algebraMap _)) (((mA a).1 m).2.2 V z)⟩
    obtain ⟨k, z⟩ := (hφ ⟨_, x⟩).2.1.1
    rw [← e, ← mul_one ‖c‖]
    exact ((t1 k _ (z.trans y)).const_mul ‖c‖).congr' (ev.mono fun w k => by simp only [← abv_smul_eq_norm_mul k.2, smul_inv_smul₀ (norm_pos_iff.1 c0)])
  have t3 : ∀ a : fx (Qb p) T.af U, Tendsto (· a.1) 𝓕 (𝓝 (v a)) := fun a => by
    obtain ⟨b, x, b0, y⟩ := (fr a a.2).1
    simpa only [← map_div₀, mul_div_cancel_right₀ _ b0, Pi.div_def] using (t2 _ y).div (t2 b x) (v.pos b0).ne'
  have t4 : ∀ a, ∀ ρ > v a, ∀ᶠ w in 𝓕, w a < ρ := fun a ρ l => by
    have : CompactSpace U.toSubgroup := isCompact_iff_compactSpace.1 U.isClosed.isCompact
    have hO : ∀ z, IsOpen {f | T.af.comp U.toSubgroup.subtype f z = z} := fun z => (T.lin.2 z).preimage continuous_subtype_val
    have hF : ∀ z, (∀ f, T.af.comp U.toSubgroup.subtype f z = z) → z ∈ Set.range (algebraMap (fx (Qb p) T.af U) T.KK) := fun z o => ⟨⟨z, (tower_mem_fixedField_iff T _ _).2 fun d m => o ⟨d, m⟩⟩, rfl⟩
    have := charZero_of_injective_algebraMap (algebraMap (Qb p) T.KK).injective
    have := AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois.isGalois_of_isOpen_stabiliser hO hF
    have i := Algebra.IsIntegral.isIntegral (R := fx (Qb p) T.af U) a
    have mo := minpoly.monic i
    have sl := Normal.splits (F := fx (Qb p) T.af U) inferInstance a
    have z := minpoly.aeval (fx (Qb p) T.af U) a
    have r : ∀ y ∈ (minpoly (fx (Qb p) T.af U) a).aroots T.KK, v y = v a := fun y o => (minpoly.exists_algEquiv_of_root i.isAlgebraic (mem_aroots.1 o).2).elim fun σ e =>
      (AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois.exists_group_element_eq_algEquiv hO hF (fun f m => (tower_mem_fixedField_iff T _ _).1 m.2 _ f.2) σ).elim fun f g => (iv _ f.2 y).symm.trans (congrArg v ((g y).trans e))
    generalize minpoly (fx (Qb p) T.af U) a = P at mo sl z r
    have co : ∀ k < P.natDegree, v (P.coeff k) < ρ ^ (P.natDegree - k) := fun k o => by
      have n := sl.natDegree_eq_card_roots
      rw [natDegree_map] at n
      rw [show (P.coeff k).1 = _ from (coeff_map (p := P) (algebraMap _ T.KK) k).symm, sl.eq_prod_roots_of_monic (mo.map _), Multiset.prod_X_sub_C_coeff _ (n ▸ o.le), v.map_mul, v.map_pow, v.map_neg, v.map_one, one_pow, one_mul, ← n]
      refine (abv_multiset_sum_induction hv (R := (· ≤ v a ^ (P.natDegree - k))) (by positivity) _ (fun _ _ => le_trans) fun t m => ?_).trans_lt (pow_lt_pow_left₀ l (v.nonneg a) (Nat.sub_ne_zero_of_lt o))
      rw [map_multiset_prod, Multiset.map_congr rfl fun y x => r y (Multiset.mem_of_le (Multiset.mem_powersetCard.1 m).1 x), Multiset.map_const', Multiset.prod_replicate, (Multiset.mem_powersetCard.1 m).2]
    filter_upwards [ev, (eventually_all_finset _).2 fun k o => (t3 _).eventually_lt_const (co k (Finset.mem_range.1 o))] with w x y
    refine not_le.1 fun g => ?_
    have w0 := ((v.nonneg a).trans_lt l).trans_le g
    rw [aeval_eq_sum_range, Finset.sum_range_succ, mo.coeff_natDegree, one_smul, add_eq_zero_iff_eq_neg] at z
    refine (Finset.sum_induction _ (w · < w a ^ P.natDegree) (fun _ _ => st_lt x.1) (by simpa using pow_pos w0 _) fun k o => ?_).ne ((congrArg w z).trans ((w.map_neg _).trans (w.map_pow _ _)))
    rw [Algebra.smul_def, w.map_mul, w.map_pow, ← Nat.sub_add_cancel (Finset.mem_range.1 o).le, pow_add]
    exact mul_lt_mul_of_pos_right ((y k o).trans_le (pow_le_pow_left₀ ((v.nonneg a).trans l.le) g _)) (pow_pos w0 k)
  have td : ∀ a, Tendsto (· a) 𝓕 (𝓝 (v a)) := fun a => tendsto_order.2 ⟨fun ρ l => (eq_or_ne a 0).elim (fun o => .of_forall fun w => by simpa [o] using l) fun a0 => (le_or_gt ρ 0).elim (fun o => .of_forall fun w => o.trans_lt (w.pos a0)) fun o =>
    (t4 a⁻¹ ρ⁻¹ (by rw [map_inv₀]; exact inv_strictAnti₀ o l)).mono fun w k => (inv_lt_inv₀ (w.pos a0) o).1 (by rwa [← map_inv₀]), t4 a⟩
  have bs : ∀ ρ > v (D s), ∀ᶠ w in 𝓕, ∃ t, IsSmoothWithCoordinate w D (fx (Qb p) T.af U) t ∧ w (D t) < ρ := fun ρ l => by
    filter_upwards [e1, ((td (D s)).div ts one_ne_zero).eventually_lt_const (u := ρ) (by rwa [div_one])] with w ⟨ϖ, a, b, c⟩ x
    obtain ⟨⟨m1, m2, m3, -, m4⟩, -⟩ := (c1 p Y T v D ζ U s hv hc hζ sm W dk iv ϖ a b).2 w (ϖ⁻¹ • s) _ c (smul_inv_smul₀ a s) rfl
    have d0 : D (ϖ⁻¹ • s) ≠ 0 := by rw [D.map_smul]; exact smul_ne_zero (inv_ne_zero a) sm.2.2.2.1
    refine ⟨_, ⟨m1, m2, m3, d0, fun y o => ⟨(sm.2.2.2.2 y o).1, ?_⟩⟩, by rwa [D.map_smul, abv_smul_eq_norm_mul fun x => (c.2.1 x).1, norm_inv, ← ws c, inv_mul_eq_div]⟩
    have := (m4 y o).2
    rwa [Derivation.smul_apply, Derivation.smul_apply, smul_eq_mul, smul_eq_mul, inv_mul_cancel₀ d0, w.map_one, mul_one, w.map_mul, map_inv₀, inv_mul_le_iff₀' (w.pos d0)] at this
  refine ⟨fun a => ⟨fun ρ l => ri (t4 a ρ l), fun m l => ri ?_⟩, fun O le => ⟨fun on s' m ρ l => ?_, fun e ξ ρ ⟨ce, ld⟩ => ?_⟩⟩
  · obtain ⟨b, x, y⟩ := (fr a m).2 ((W.W.valuation_le_one_iff a).1 l.le)
    obtain ⟨c, b', z, u, -⟩ := sp ⟨b, x⟩
    have k := W.valuation.map_sub_lt (W.valuation.map_sub_lt l (W.W.mem_nonunits_iff.1 (W.W.mem_nonunits_iff_or.2 ((eq_or_ne (a - b) 0).imp_right fun o i => ((inv_le_one₀ (v.pos o)).1 (map_inv₀ v _ ▸ pt.1 _ i)).not_gt y))))
      ((map_mul _ s b'.1).trans_lt (mul_lt_one_of_lt_of_le un.2.1 ((W.W.valuation_le_one_iff _).2 (AW _ b'.2))))
    rw [sub_sub_cancel, show b = _ from z, add_sub_cancel_right, ← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at k
    replace u : ‖c‖ < 1 := u.lt_of_ne fun o => k.elim (fun i => by simp [(map_eq_zero _).1 i] at o) fun i => i (map_inv₀ (algebraMap (Qb p) T.KK) c ▸ pt.2.2.1 _ (by simp [o]))
    filter_upwards [ev, e2 b', t4 _ 1 y] with w w1 w2 w3
    exact sub_add_cancel a b ▸ st_lt w1.1 w3 ((congrArg w z).trans_lt (st_lt w1.1 (w1.2 c ▸ u) w2))
  · obtain ⟨t, x, y⟩ := eventually_totally_ramified_near_places T td ev hv hc sm bs le O.isOpen on
    exact ri (y ρ (eq_of_isSmoothWithCoordinate T m x ▸ l))
  obtain ⟨K, k0, k⟩ := exists_uniform_different_bound T D le O.isOpen
  obtain ⟨s', m, -⟩ := k v s hv hc sm
  choose y hy using fun n => ((lu p Y T v D ζ O s' hv hc hζ m).2.2.2 e n ce).1
  have p1 : ‖(p : Qb p)‖ < 1 := by rw [← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap']; exact Padic.norm_p_lt_one
  obtain ⟨n, n1, n2⟩ := (ld.and (((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) p1).mul_const (K * (v (D s) + 1))).eventually_lt_const (ld.exists.elim fun n o => (zero_mul _).trans_lt ((v.nonneg _).trans_lt (o _ (hy n)))))).exists
  obtain ⟨r, r1, r2⟩ := exists_between (max_lt (n1 _ (hy n)) n2)
  refine ⟨r, r2, ri ?_⟩
  filter_upwards [ev, bs _ (lt_add_one _), t4 _ r (max_lt_iff.1 r1).1] with w ⟨w1, w2⟩ ⟨t, a, b⟩ c
  obtain ⟨t', a', b'⟩ := k w t w1 w2 a
  refine ⟨ce, (((lu p Y T w D ζ O t' w1 w2 hζ a').2.2.2 e n ce).2 r _ (hy n) (lt_of_le_of_lt ?_ (max_lt_iff.1 r1).2)).2.mono fun j o x i => sub_add_sub_cancel (_ : T.KK) _ ξ ▸ st_lt w1 (o x i) c⟩
  rw [w.map_mul, w.map_pow, ← map_natCast (algebraMap (Qb p) _), w2]
  exact mul_le_mul_of_nonneg_left (b'.trans (mul_le_mul_of_nonneg_left b.le k0)) (by positivity)
end ProPGrothendieck.CurveTowers.W
