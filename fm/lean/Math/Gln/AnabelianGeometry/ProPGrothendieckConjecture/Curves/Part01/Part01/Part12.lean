import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part06

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Polynomial
open AbsoluteGrothendieck.L0 (Qb)
theorem derivation_comm_algEquiv {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {M : IntermediateField k Ω} [Algebra.IsSeparable M Ω] (D : Derivation k Ω Ω) (hD : ∀ a ∈ M, D a ∈ M) (s : Ω ≃ₐ[M] Ω) (a : Ω) : D (s a) = s (D a) := by
  have f : ∀ m ∈ M, s m = m := fun m o => s.commutes ⟨m, o⟩
  have key : ∀ P : M[X], D (s (aeval a P)) - s (D (aeval a P)) = s (aeval a (derivative P)) * (D (s a) - s (D a)) := by
    intro P
    induction P using Polynomial.induction_on with
    | C m => rw [aeval_C, derivative_C, map_zero, map_zero, zero_mul, s.commutes, sub_eq_zero]; exact (f _ (hD _ m.2)).symm
    | add P R h1 h2 => simp only [map_add]; linear_combination h1 + h2
    | monomial n m ih =>
      rw [pow_succ, ← mul_assoc]
      generalize C m * X ^ n = P at ih
      simp only [derivative_mul, derivative_X, map_mul, map_add, aeval_X, mul_one, Derivation.leibniz, smul_eq_mul]
      linear_combination (s a) * ih
  have h := key (minpoly _ a)
  rw [minpoly.aeval] at h
  simp only [map_zero, sub_self] at h
  exact sub_eq_zero.1 ((mul_eq_zero.1 h.symm).resolve_left ((_root_.map_ne_zero _).2 ((Algebra.IsSeparable.isSeparable M a).aeval_derivative_ne_zero (minpoly.aeval _ a))))
variable {p : ℕ} [Fact p.Prime] {F F' : Type} [Field F] [Algebra (Qb p) F] [Field F'] [Algebra (Qb p) F'] (ε : F →ₐ[Qb p] F')
theorem exists_derivation_restrict_of_stable (D' : Derivation (Qb p) F' F') (h : ∀ a, ∃ b, ε b = D' (ε a)) : ∃ D : Derivation (Qb p) F F, ∀ a, ε (D a) = D' (ε a) := by
  choose f hf using h
  exact ⟨.mk' ⟨⟨f, fun a b => ε.injective (show ε _ = ε _ by simp [hf])⟩, fun c a => ε.injective (show ε _ = ε _ by simp [hf])⟩ fun a b => ε.injective (show ε (f _) = ε (a • f b + b • f a) by simp [hf]), hf⟩
variable {ε} {L : IntermediateField (Qb p) F} {W V : ValuationSubring F} {W' V' : ValuationSubring F'} {v : AbsoluteValue F ℝ} {v' : AbsoluteValue F' ℝ} {D : Derivation (Qb p) F F} {D' : Derivation (Qb p) F' F'} {x y a : F}
theorem apply_mem_map_intermediateField_iff₂ : ε a ∈ L.map ε ↔ a ∈ L := ⟨fun ⟨_, m, e⟩ => ε.injective e ▸ m, fun m => ⟨a, m, rfl⟩⟩
theorem compatibility₄ (h : ∀ a, ε a ∈ W' ↔ a ∈ W) : (W'.valuation.comap ε.toRingHom).IsEquiv W.valuation :=
  Valuation.isEquiv_iff_val_le_one.2 fun {a} => (W'.valuation_le_one_iff _).trans ((h a).trans (W.valuation_le_one_iff _).symm)
theorem valuation_map_lt_one_iff (h : ∀ a, ε a ∈ W' ↔ a ∈ W) : W'.valuation (ε a) < 1 ↔ W.valuation a < 1 := (compatibility₄ h).lt_one_iff_lt_one
theorem map_mem_Ch_iff : ε a ∈ ModelChart (L.map ε) (ε y) ↔ a ∈ ModelChart L y := by
  refine and_congr apply_mem_map_intermediateField_iff₂ ?_
  rw [show Subring.closure (insert (ε y) (algebraMap (Qb p) F' '' {c | ‖c‖ ≤ 1})) = (Subring.closure (insert y (algebraMap (Qb p) F '' {c | ‖c‖ ≤ 1}))).map ε.toRingHom by
    rw [RingHom.map_closure, Set.image_insert_eq, Set.image_image]; simp]
  generalize Subring.closure (R := F) _ = R
  let φ := R.equivMapOfInjective ε.toRingHom ε.injective
  refine ⟨fun ⟨P, m, e⟩ => ⟨P.map φ.symm.toRingHom, m.map _, ε.toRingHom.injective ?_⟩, fun h => h.map_of_comp_eq φ.toRingHom ε.toRingHom (RingHom.ext fun _ => rfl)⟩
  rw [hom_eval₂, eval₂_map, map_zero, ← e]
  congr 1
  exact RingHom.ext (φ.surjective.forall.2 fun r => congrArg (fun z : R => ε z) (φ.symm_apply_apply r))
theorem exists_mem_Lr_map_eq (h : ∀ a, ε a ∈ W' ↔ a ∈ W) {b : F'} (m : b ∈ ModelLocalRing (L.map ε) (ε x) W') : ∃ a ∈ ModelLocalRing L x W, ε a = b := by
  obtain ⟨y, y1, y2, c, c1, c2, c3⟩ := m
  obtain ⟨y, rfl, y3⟩ : ∃ z, ε z = y ∧ (z = x ∨ z = x⁻¹) := y2.elim (fun e => ⟨x, e.symm, .inl rfl⟩) fun e => ⟨_, (map_inv₀ ε x).trans e.symm, .inr rfl⟩
  obtain ⟨c, -, rfl⟩ := id c1.1
  obtain ⟨a, -, rfl⟩ : b ∈ L.map ε := by
    have := div_mem c3.1 c1.1
    rwa [mul_div_cancel_right₀ _ fun e => by simp [e] at c2] at this
  exact ⟨a, ⟨y, (h y).1 y1, y3, c, map_mem_Ch_iff.1 c1, (compatibility₄ h).eq_one_iff_eq_one.1 c2, map_mem_Ch_iff.1 (map_mul ε a c ▸ c3)⟩, rfl⟩
theorem Sz_map₂ (h : ∀ a, ε a ∈ W' ↔ a ∈ W) (k : ∀ a, ε a ∈ V' ↔ a ∈ V) (pl : IsPlaceTrivialOnConstants (Qb p) V') (s : PlaceLiesInResidueDisc L x W V) : PlaceLiesInResidueDisc (L.map ε) (ε x) W' V' := ⟨pl, fun b m => by
  obtain ⟨a, n, rfl⟩ := exists_mem_Lr_map_eq h m
  obtain ⟨c, c1, c2⟩ := s.2 a n
  exact ⟨c, by rwa [← ε.commutes, ← map_sub, valuation_map_lt_one_iff k], fun o => c2 ((valuation_map_lt_one_iff h).1 o)⟩⟩
variable (hv : ∀ a, v' (ε a) = v a)
include hv
theorem exists_Pt_extension (na : IsNonarchimedean v') (w : IsSpecialFibrePoint₂ p v W) : ∃ W', IsSpecialFibrePoint₂ p v' W' ∧ ∀ a, ε a ∈ W' ↔ a ∈ W := by
  let φ := W.toSubring.equivMapOfInjective ε.toRingHom ε.injective
  have m : ∀ a : W, φ a ∈ (IsLocalRing.maximalIdeal W).comap φ.symm.toRingHom ↔ W.valuation a < 1 := fun a =>
    (iff_of_eq (congrArg (· ∈ IsLocalRing.maximalIdeal W) (φ.symm_apply_apply a))).trans (W.valuation_lt_one_iff a)
  obtain ⟨W', w', h1, h2⟩ := a3_pt na (W.toSubring.map ε.toRingHom) (by rintro _ ⟨a, m, rfl⟩; exact (hv a).trans_le (w.1 a m)) (fun c o => ⟨_, w.2.2.1 c o, ε.commutes c⟩)
    ((IsLocalRing.maximalIdeal W).comap φ.symm.toRingHom) (φ.surjective.forall.2 fun a o => not_lt.1 fun l => by
      have l : v (1 - a) < 1 := by rwa [← hv, map_sub, map_one]
      simpa using W.valuation.map_add_lt (a3_lt w l) ((m a).1 o)) (by
      obtain ⟨a, a1, a2⟩ := w.2.2.2
      refine ⟨φ ⟨a⁻¹, (W.mem_or_inv_mem a).resolve_left a2⟩, (m _).2 ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).2 (.inr (by rwa [inv_inv]))), (hv _).trans ?_⟩
      rw [map_inv₀, a1.eq_of_not_lt fun o => a2 (w.2.1 a o), inv_one])
  refine ⟨W', w', fun a => ⟨fun o => by_contra fun n => ?_, fun o => h1 _ ⟨a, o, rfl⟩⟩⟩
  have : W'.valuation (ε a⁻¹) < 1 := h2 _ ((m ⟨a⁻¹, (W.mem_or_inv_mem a).resolve_left n⟩).2 ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).2 (.inr (by rwa [inv_inv]))))
  rw [FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, map_inv₀, inv_inv, inv_eq_zero, map_eq_zero] at this
  exact this.elim (fun e => n (e ▸ W.zero_mem)) (· o)
variable (hD : ∀ a, ε (D a) = D' (ε a))
include hD
theorem smooth_of_smooth_map (h : CurveTowers.F.IsSmoothWithCoordinate v' D' (L.map ε) (ε x)) : CurveTowers.F.IsSmoothWithCoordinate v D L x := by
  classical
  obtain ⟨⟨h0, h1, h2⟩, h3, h4, h5, h6⟩ := h
  refine ⟨⟨apply_mem_map_intermediateField_iff₂.1 h0, hv x ▸ h1, fun b m => by simpa [← hv] using h2 _ (apply_mem_map_intermediateField_iff₂.2 m)⟩, fun A => ?_, fun a o k => ?_, fun e => h5 (by rw [← hD, e, map_zero]), fun a m => ?_⟩
  · obtain ⟨N, ϖ, n1, n2, n3, n4⟩ := h3 (A.image fun a : L => ⟨ε a, apply_mem_map_intermediateField_iff₂.2 a.2⟩)
    refine ⟨N.comap ε.toRingHom, ϖ, fun a m => apply_mem_map_intermediateField_iff₂.1 (n1 m), fun a m => n2 _ (Finset.mem_image_of_mem _ m), show ε _ ∈ N by rwa [ε.commutes], fun a m =>
      ⟨fun o => hv a ▸ (n4 _ m).1 ((_root_.map_ne_zero _).2 o), fun o => ?_⟩⟩
    obtain ⟨b, e⟩ := (n4 _ m).2 ((hv a).trans_le o)
    choose c c1 c2 using fun i => n1 (b i).2
    replace c2 : ∀ i, ε (c i) = b i := c2
    exact ⟨fun i => ⟨c i, show ε _ ∈ N from c2 i ▸ (b i).2⟩, by simpa [← hv, c2] using e⟩
  · exact (h4 (ε a) (hv a ▸ o) fun n => (k n).elim fun b o => ⟨ε b, apply_mem_map_intermediateField_iff₂.2 o.1, by simpa [← hv] using o.2⟩).imp fun c o => by simpa [← hv] using o
  · have := h6 _ (apply_mem_map_intermediateField_iff₂.2 m)
    rwa [← hD, ← hD, hv, hv, hv, apply_mem_map_intermediateField_iff₂] at this
theorem Gd_of_Gd_map (na : IsNonarchimedean v') (h : Gd v' D' (L.map ε) (ε x)) : Gd v D L x := by
  refine ⟨smooth_of_smooth_map hv hD h.1, fun y e a m c o => (map_mem_Ch_iff (ε := ε)).1 ?_, fun W w a m o => ?_⟩
  · rw [map_smul]
    exact h.2.1 _ (e.imp (congrArg ε) fun e => e ▸ map_inv₀ ε x) _ (map_mem_Ch_iff.2 m) c (by rwa [← map_smul, hv])
  · obtain ⟨W', w', k⟩ := exists_Pt_extension hv na w
    obtain ⟨b, b1, b2⟩ := h.2.2 W' w' _ (apply_mem_map_intermediateField_iff₂.2 m) ((k a).2 o)
    obtain ⟨b, b3, rfl⟩ := exists_mem_Lr_map_eq k b1
    exact ⟨b, b3, by rwa [← map_sub, hv] at b2⟩
theorem Or_of_Or_map (vc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) (h : G.HasNoExactRegularForm v' D' (L.map ε)) : G.HasNoExactRegularForm v D L := fun g m o r => by
  rw [← hv, hD]
  refine h _ (apply_mem_map_intermediateField_iff₂.2 m) (hv g ▸ o) ⟨hD g ▸ apply_mem_map_intermediateField_iff₂.2 r.1, ?_⟩
  rintro W' _ w ⟨⟨s, s0, rfl⟩, s1, s2⟩
  have k : ∀ a, ε a ∈ W' ↔ a ∈ W'.comap ε.toRingHom := fun _ => .rfl
  have u : IsParameterAt L (W'.comap ε.toRingHom) s := ⟨s0, (valuation_map_lt_one_iff k).1 s1, fun a m o => (compatibility₄ k _ _).1 (s2 _ (apply_mem_map_intermediateField_iff₂.2 m) ((valuation_map_lt_one_iff k).2 o))⟩
  have : ε (D g / D s) ∈ W' := r.2 _ s ⟨fun a m => hv a ▸ w.1 _ m, fun a o => w.2.1 _ (hv a ▸ o), fun c o => show ε _ ∈ W' from ε.commutes c ▸ w.2.2.1 c o, by_contra fun n => ?_⟩ u
  · rwa [map_div₀, hD, hD] at this
  have l : v s < 1 := not_le.1 fun o => ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).1 u.2.1).elim (fun e => by norm_num [e] at o) fun e => n ⟨_, by rw [map_inv₀]; exact inv_le_one_of_one_le₀ o, e⟩
  have q : ‖(p : Qb p)‖ < 1 := by rw [← map_natCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap']; exact Padic.norm_p_lt_one
  have q0 : 0 < ‖(p : Qb p)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one q0 l
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (p : Qb p) (Nat.pos_of_ne_zero fun e : n = 0 => by simp [e, q.le.not_gt] at hn)
  rw [← hc, norm_pow] at hn q
  obtain ⟨z, e⟩ := (W'.valuation_le_iff _ _).1 (s2 (ε (algebraMap _ _ c)) (apply_mem_map_intermediateField_iff₂.2 (L.algebraMap_mem c)) (a3_lt w (by
    rw [hv, vc]; exact lt_of_pow_lt_pow_left₀ n zero_le_one (by rwa [one_pow]))))
  have := congrArg v' e
  rw [map_mul, hv, vc] at this
  exact (lt_of_pow_lt_pow_left₀ n (norm_nonneg c) hn).not_ge (this ▸ (mul_le_of_le_one_left (v'.nonneg _) (w.1 _ z.2)).trans (hv s).le)
end ProPGrothendieck.CurveTowers.A.P
