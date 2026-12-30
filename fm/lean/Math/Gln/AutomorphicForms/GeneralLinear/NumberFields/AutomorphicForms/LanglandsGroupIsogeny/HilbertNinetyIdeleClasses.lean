import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.OrbitProducts

open Filter Function NumberField GaussianFoundations.Ideles SteinbergRankThree
open Maass.Legs.ReciprocityClassField.ClassField (both ext_both adeleMap_both₂ both_self ev_adeleMap_eq_one_iff arch_adeleMap_eq_one)

noncomputable section
namespace GeneralLinearForms.Unique.IdeleClassHilbertNinety

theorem adeleNorm_equiv {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F] (f : K ≃+* F) (x : Adele F) :
    adeleNorm f.toRingHom x = adeleMap₃ f.symm.toRingHom x := by
  let := f.toRingHom.toAlgebra
  have r : Module.finrank K F = 1 := by
    have := Module.finrank_mul_finrank ℚ K F
    rw [← (LinearEquiv.ofBijective f.toRingHom.toRatAlgHom.toLinearMap f.bijective).finrank_eq] at this
    exact (mul_eq_left₀ Module.finrank_pos.ne').1 this
  have e : ∀ x, adeleMap₃ f.toRingHom (adeleMap₃ f.symm.toRingHom x) = x := ext_both (by simp)
  have := adeleNorm_adeleMap (K := K) (F := F) (adeleMap₃ f.symm.toRingHom x)
  rwa [r, pow_one, show algebraMap K F = f.toRingHom from rfl, e] at this

variable {E : Type} [Field E] [NumberField E]

abbrev am (g : Gal(E/ℚ)) : Adele E →+* Adele E := adeleMap₃ g.toRingEquiv.toRingHom
theorem am_mul (g h : Gal(E/ℚ)) (x) : am (g * h) x = am g (am h x) := adeleMap_comp₂ h.toRingEquiv.toRingHom g.toRingEquiv.toRingHom x
theorem am_one : ∀ x : Adele E, am 1 x = x := ext_both (by simp)
theorem norm_eq (g : Gal(E/ℚ)) (x) : adeleNorm g.toRingEquiv.toRingHom x = am g⁻¹ x := adeleNorm_equiv g.toRingEquiv x
theorem back_mul (g h : Gal(E/ℚ)) (w) : back (g * h) w = back h (back g w) := rfl
theorem back_one (w : Place E) : back 1 w = w := IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext fun _ => .rfl)
theorem back_pow (g : Gal(E/ℚ)) (k : ℕ) (w) : back (g ^ k) w = (back g)^[k] w := by
  induction k with
  | zero => exact back_one w
  | succ k i => rw [pow_succ, back_mul, i, iterate_succ_apply']
theorem back_inj (g : Gal(E/ℚ)) : Injective (back g) := LeftInverse.injective (g := back g⁻¹) fun w => by rw [← back_mul, mul_inv_cancel, back_one]

theorem norm_part (g : Gal(E/ℚ)) {y : Idele E} (h : am g⁻¹ y.1 = y.1) (w : Place E) :
    ideleNorm g.toRingEquiv.toRingHom (atFin w (fin w y)) = atFin (back g w) (fin (back g w) y) := by
  obtain ⟨z, e, -⟩ := ideleNorm_atFin g.toRingEquiv.toRingHom w (fin w y)
  refine e.trans (congrArg _ (Units.ext ?_))
  rw [← ev_atFin z, ← e, val_ideleNorm, ev_adeleNorm_congr _ (y := y.1), norm_eq, h]
  · rfl
  · intro u k
    obtain rfl : u = w := back_inj g k
    exact ev_atFin _

theorem kill_local {χ : HCh E} {w : Place E} (u : ∀ a : (w.adicCompletion E)ˣ, ‖a.1‖ = 1 → χ (atFin w a) = 1) (p : χ (primeClass w) = 1) (a) : χ (atFin w a) = 1 := by
  have k (a : (w.adicCompletion E)ˣ) (n : ℕ) (h : ‖a.1‖ = (pnorm w : ℝ)⁻¹ ^ n) : χ (atFin w a) = 1 := by
    obtain ⟨b, m, e⟩ := exists_atFin_eq_pow h
    rw [e, QuotientGroup.mk_mul, QuotientGroup.mk_pow, map_mul, map_pow, u b m, show χ (primeIdele w) = 1 from p, one_pow, one_mul]
  obtain ⟨n, e⟩ := exists_norm_eq_zpow a.ne_zero
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using k a⁻¹ n (by simp [e])
  · exact k a n (by simp [e])

theorem eq_prod {y : Idele E} (a : arch y.1 = 1) (S : Finset (Place E)) (h : ∀ w ∉ S, ev w y.1 = 1) : y = ∏ w ∈ S, atFin w (fin w y) := by
  refine Units.ext (Adele.ext ?_ fun w => ?_) <;> rw [Units.coe_prod, map_prod]
  · simp only [a, arch_atFin, Finset.prod_const_one]
  · by_cases m : w ∈ S
    · rw [Finset.prod_eq_single_of_mem w m fun u _ n => ev_atFin_ne n.symm _, ev_atFin, fin_eq_ev]
    · rw [h w m, Finset.prod_eq_one fun u k => ev_atFin_ne (by rintro rfl; exact m k) _]

theorem apply_amap_idele_eq_one {F : Type} [Field F] [NumberField F] (i : F →+* E) {δ : Gal(E/ℚ)} (fx : ∀ a, δ (i a) = i a) {χ : HCh E} (hp : (orderOf δ).Prime)
    (n : ∏ k ∈ Finset.range (orderOf δ), mv (δ ^ k) χ = 1) (f : ∀ᶠ w in cofinite, back δ w = w → χ (primeClass w) = 1) (x : Idele F) :
    χ (Units.map (adeleMap₃ i).toMonoidHom x : Idele E) = 1 := by
  classical
  obtain ⟨N, z, k⟩ := exists_U_le_ker χ
  have g := eventually_cofinite.1 (f.and (eventually_atFin_mem_U E z))
  let ξ : Idele F →ₜ* Circle := ⟨χ.toMonoidHom.comp ((QuotientGroup.mk' _).comp (Units.map (adeleMap₃ i).toMonoidHom)),
    χ.continuous.comp (QuotientGroup.continuous_mk.comp (Units.continuous_map (continuous_adeleMap₄ i)))⟩
  refine eq_one ξ (fun a => ?_) (g.toFinset.image (primeUnder i)) (fun v m a => ?_) x
  · have : ((Units.map (adeleMap₃ i).toMonoidHom (diag a) : Idele E) : Class E) = 1 :=
      (QuotientGroup.eq_one_iff _).2 ⟨Units.map i.toMonoidHom a, Units.ext (adeleMap_algebraMap₆ i a).symm⟩
    exact (congrArg χ this).trans (map_one χ)
  let y : Idele E := Units.map (adeleMap₃ i).toMonoidHom (atFin v a)
  have c (k : ℕ) (b) : (δ ^ k) (i b) = i b := by
    induction k with
    | zero => rfl
    | succ k h => rw [pow_succ, AlgEquiv.mul_apply, fx, h]
  have fy (k : ℕ) : am (δ ^ k)⁻¹ y.1 = y.1 := (adeleMap_comp₂ i _ _).symm.trans (by
    rw [show (δ ^ k)⁻¹.toRingEquiv.toRingHom.comp i = i from RingHom.ext fun b => (δ ^ k).symm_apply_eq.2 (c k b).symm]; rfl)
  show χ (QuotientGroup.mk' _ y) = 1
  rw [eq_prod (y := y) (arch_adeleMap_eq_one i (arch_atFin a)) (finite_primeUnder i v).toFinset fun w h => (ev_adeleMap_eq_one_iff i).2 (ev_atFin_ne (fun q => h ((Set.Finite.mem_toFinset _).2 q)) a), map_prod, map_prod]
  refine prod_orbits (back δ) hp (fun w => by rw [← back_pow, pow_orderOf_eq_one, back_one]) _ _ (fun w h => ?_) (fun w h e => ?_) fun w _ => ?_
  · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h ⊢
    rw [back, ← primeUnder_comp, show δ.toRingEquiv.toRingHom.comp i = i from RingHom.ext fx, h]
  · have : w ∉ g.toFinset := fun q => m (Finset.mem_image.2 ⟨w, q, by simpa using h⟩)
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at this
    exact kill_local (fun b q => k _ (this.2 b q)) (this.1 e) _
  · let ev : HCh E →* Circle := ⟨⟨fun ψ => ψ (atFin w (fin w y)), rfl⟩, fun _ _ => rfl⟩
    have := congrArg ev n
    rw [map_prod, map_one] at this
    refine (Finset.prod_congr rfl fun j _ => ?_).trans this
    show _ = χ (classNorm _ _)
    rw [classNorm_mk, norm_part _ (fy j), back_pow]; rfl

theorem shift {A : Type} [AddCommGroup A] (τ : Gal(E/ℚ)) (s : Gal(E/ℚ) → A) : ∑ k ∈ Finset.range (orderOf τ), s (τ * τ ^ k) = ∑ k ∈ Finset.range (orderOf τ), s (τ ^ k) := by
  have := (Finset.sum_range_succ' (fun k => s (τ ^ k)) (orderOf τ)).symm.trans (Finset.sum_range_succ ..)
  simpa [pow_succ'] using this

theorem exists_down (τ : Gal(E/ℚ)) {y : Idele E} (h : am τ y.1 = y.1) :
    ∃ x : Idele (IntermediateField.fixedField (.zpowers τ)), Units.map (adeleMap₃ (algebraMap _ E)).toMonoidHom x = y := by
  let F := IntermediateField.fixedField (.zpowers τ)
  have z : (orderOf τ : ℚ) ≠ 0 := mod_cast (orderOf_pos τ).ne'
  let s : E →ₗ[ℚ] E := (orderOf τ : ℚ)⁻¹ • ∑ k ∈ Finset.range (orderOf τ), (τ ^ k).toLinearMap
  have hs (a) : s a = (orderOf τ : E)⁻¹ * ∑ k ∈ Finset.range (orderOf τ), (τ ^ k) a := by simp [s, Algebra.smul_def, Finset.mul_sum]
  have m (a) : s a ∈ F := by
    have : τ ∈ MulAction.stabilizer _ (s a) := by
      show τ (s a) = s a
      rw [hs, map_mul, map_inv₀, map_natCast, map_sum, ← shift τ (· a)]; rfl
    exact fun g => Subgroup.zpowers_le.2 this g.2
  obtain ⟨Φ, c, e⟩ := exists_adeleLinear (K := F) (s.codRestrict F.toSubalgebra.toSubmodule m)
  have up : ∀ x, adeleMap₃ (algebraMap F E) (Φ x) = algebraMap E _ (orderOf τ : E)⁻¹ * ∑ k ∈ Finset.range (orderOf τ), am (τ ^ k) x := ext_both fun a b => by
    simp only [e, adeleMap_both₂, ← both_self, ← map_sum, ← map_mul]
    congr 1
    ext
    · exact (hs a).trans (by simp [Prod.fst_sum])
    · exact (hs b).trans (by simp [Prod.snd_sum])
  have right (x) (h : am τ x = x) : adeleMap₃ (algebraMap F E) (Φ x) = x := by
    have (k : ℕ) : am (τ ^ k) x = x := by
      induction k with
      | zero => exact am_one x
      | succ k i => rw [pow_succ, am_mul, h, i]
    simp only [up, this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← mul_assoc, ← map_natCast (algebraMap E (Adele E)), ← map_mul, inv_mul_cancel₀ (mod_cast z), map_one, one_mul]
  have inj : Injective (adeleMap₃ (algebraMap F E)) := by
    have d (a : F) : s.codRestrict F.toSubalgebra.toSubmodule m (algebraMap F E a) = a := Subtype.ext <| (hs _).trans <| by
      rw [Finset.sum_congr rfl fun k _ => show (τ ^ k) (algebraMap F E a) = a from a.2 ⟨τ ^ k, Subgroup.npow_mem_zpowers ..⟩]
      have : (orderOf τ : E) ≠ 0 := mod_cast z
      simp [this]
    exact LeftInverse.injective (g := Φ) (ext_both fun a b => by rw [adeleMap_both₂, e, d, d])
  have h' : am τ y⁻¹.1 = y⁻¹.1 := Units.eq_inv_of_mul_eq_one_left (by nth_rw 1 [← h]; rw [← map_mul, Units.mul_inv, map_one])
  exact ⟨.mkOfMulEqOne (Φ y.1) (Φ y⁻¹.1) (inj (by rw [map_mul, right _ h, right _ h', Units.mul_inv, map_one])), Units.ext (right _ h)⟩

theorem exists_fixed (τ : Gal(E/ℚ)) (x : Idele E) (a : E) (h : am τ x.1 = x.1 * algebraMap E _ a) : ∃ b : Eˣ, am τ (x * diag b).1 = (x * diag b).1 := by
  have : ∀ k : ℕ, ∃ a : E, am (τ ^ k) x.1 = x.1 * algebraMap E _ a ∧ (k = 0 → a = 1) := fun k => by
    induction k with
    | zero => exact ⟨1, by rw [pow_zero, am_one, map_one, mul_one], fun _ => rfl⟩
    | succ k i =>
      obtain ⟨b, i, -⟩ := i
      exact ⟨_, by rw [pow_succ, am_mul, h, map_mul, i, adeleMap_algebraMap₆, mul_assoc, ← map_mul], by simp⟩
  choose c hc c0 using this
  obtain ⟨θ, n⟩ : ∃ θ, ∑ k ∈ Finset.range (orderOf τ), c k * (τ ^ k) θ ≠ 0 := by
    by_contra! n
    have i := (linearIndependent_monoidHom E E).comp (fun k : Fin (orderOf τ) => ((τ ^ k.1 : Gal(E/ℚ)) : E →* E)) fun j k e =>
      Fin.ext (pow_injOn_Iio_orderOf j.2 k.2 (AlgEquiv.ext fun b => DFunLike.congr_fun e b))
    have := Fintype.linearIndependent_iff.1 i (fun k => c k) (funext fun θ => by
      rw [Finset.sum_apply]; exact (Finset.sum_range fun k => c k * (τ ^ k) θ).symm.trans (n θ)) ⟨0, orderOf_pos τ⟩
    exact one_ne_zero ((c0 0 rfl).symm.trans this)
  refine ⟨.mk0 _ n, ?_⟩
  have : (x * diag (.mk0 _ n)).1 = ∑ k ∈ Finset.range (orderOf τ), am (τ ^ k) (x.1 * algebraMap E _ θ) := by
    simp only [Units.val_mul, diag_val, Units.val_mk0, map_sum, Finset.mul_sum, map_mul, hc, adeleMap_algebraMap₆, mul_assoc]; rfl
  rw [this, map_sum, ← shift τ (am · _)]
  simp only [am_mul]

end GeneralLinearForms.Unique.IdeleClassHilbertNinety

open GeneralLinearForms.Unique IdeleClassHilbertNinety in
theorem GeneralLinearForms.Unique.heckeCharacterHilbertNinety_of_duality (h1 : St_char) (h44 : St_dual) : HeckeCharacterHilbertNinety := by
  intro E _ _ δ χ hp n f
  refine factor_class h1 h44 _ (pos_classNorm _) (classNorm_real _) χ fun c h => ?_
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
  rw [classNorm_mk] at h
  obtain ⟨a, (e : diag a = _)⟩ := QuotientGroup.eq.1 h.symm
  obtain ⟨b, k⟩ := exists_fixed δ⁻¹ x a (by rw [← norm_eq, ← val_ideleNorm, ← diag_val, e, ← Units.val_mul, mul_inv_cancel_left])
  obtain ⟨y, e⟩ := exists_down δ⁻¹ k
  have := apply_amap_idele_eq_one (algebraMap _ E) (δ := δ) (fun a => a.2 ⟨δ, by simp⟩) hp n f y
  rwa [e, QuotientGroup.mk_mul_of_mem _ (show diag b ∈ IdeleGroup.principalSubgroup (𝓞 E) E from ⟨b, rfl⟩)] at this
