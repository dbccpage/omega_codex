import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.SettingExistence.Generators
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.SettingExistence.FieldOfValues
noncomputable section
namespace ArtinSoluble.G.MkFrame
open R Polynomial Pointwise Classical

section
variable {ι A : Type} [CommRing A]

theorem exists_choice (W : Type) [CommGroup W] : ∃ ch : Set W → W, (∀ s, ch s⁻¹ = (ch s)⁻¹) ∧ (∀ s, s⁻¹ = s → ch s = 1) ∧ ∀ s, s⁻¹ ≠ s → ch s ∈ s := by
  choose! e he using fun (s : Set W) (h : s⁻¹ ≠ s) => show s.Nonempty from Set.nonempty_iff_ne_empty.2 (by rintro rfl; simp at h)
  obtain ⟨r, hr⟩ := embeddingToCardinal (α := Set W)
  refine ⟨fun s => if r s < r s⁻¹ then e s else if r s⁻¹ < r s then (e s⁻¹)⁻¹ else 1, fun s => ?_, fun s h => by simp [h], fun s h => ?_⟩
  · rcases lt_trichotomy (r s) (r s⁻¹) with k | k | k
    exacts [by simp [k, k.not_gt], by simp [k], by simp [k, k.not_gt]]
  · rcases (hr.ne h).lt_or_gt with k | k
    · simpa [k, k.not_gt] using he s⁻¹ (by simpa using h.symm)
    · simpa [k] using he s h

theorem reflect_prod [Nontrivial A] (s : Finset ι) (α : ι → A) : (∏ i ∈ s, (X - C (α i))).reflect s.card = ∏ i ∈ s, (1 - C (α i) * X) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s h ih =>
    rw [Finset.prod_cons, Finset.prod_cons, Finset.card_cons, add_comm, reflect_mul _ _ (natDegree_X_sub_C_le _) (by simp), ih]
    simp

theorem existsUnique_iff [IsDomain A] [Infinite A] [Fintype ι] {a b : ι → A} (h : ∀ t, ∏ i, (a i - t) = ∏ i, (b i - t)) (y : A) :
    (∃! i, a i = y) ↔ ∃! i, b i = y := by
  have k : ∀ a : ι → A, (∃! i, a i = y) ↔ (((Finset.univ.val.map a).map fun x => X - C x).prod.roots.filter (· = y)).card = 1 := fun a => by
    rw [roots_multiset_prod_X_sub_C, Multiset.filter_map, Multiset.card_map, Fintype.existsUnique_iff_card_one]; rfl
  have e : ∏ i, (X - C (a i)) = ∏ i, (X - C (b i)) := Polynomial.funext fun t => by
    simp only [eval_prod, eval_sub, eval_X, eval_C, ← neg_sub (a _) t, ← neg_sub (b _) t, Finset.prod_neg, h]
  simp only [k, Multiset.map_map, Finset.prod_map_val, Function.comp, e]
end

variable {p : ℕ} [hp : Fact p.Prime] {D : Setting p} {Y : Slice D} (V : Values Y.toSliceRing) {w : Place p}

def θ : D.W →* V.κˣ := (Units.map (V.bar.comp Y.axis₀).toMonoidHom).comp D.θ₀

theorem θ_inj {x y : D.W} : (θ V x : V.κ) = θ V y ↔ x = y := by
  refine ⟨fun h => D.θ₀_injective (Units.ext (MvPowerSeries.ext fun n => (ZMod.castHom (dvd_refl p) Y.𝔽).injective ?_)), fun h => by rw [h]⟩
  have i : Function.Injective V.bar := RingHom.lift_injective_of_ker_le_ideal _ _ fun a => (V.red_algebraMap a).1
  exact congrArg (MvPowerSeries.coeff n) (Y.axis_injective (i h))

def mon (H : Y.Λ[X]) : V.O[X] := (H.reflect p).map (algebraMap _ _)

theorem mon_red (H : Y.Λ[X]) : (mon V H).map V.red = ((H.map (Ideal.Quotient.mk Y.𝔓)).reflect p).map V.bar := by
  rw [mon, reflect_map, map_map, map_map]; rfl

def simple (P : V.κ[X]) : Set D.W := {x | (P.roots.filter fun r : V.κ => r ^ 2 = θ V x).card = 1}

variable (hY : Y.Laws)
include hY

theorem monic (hw : w ∉ D.pR) : ((Y.H w).reflect p).Monic ∧ ((Y.H w).reflect p).natDegree = p := by
  have a : ((Y.H w).reflect p).natDegree ≤ p := natDegree_reflect_le.trans (max_le le_rfl (hY.H_natDegree w hw))
  have b : ((Y.H w).reflect p).coeff p = 1 := by simpa using hY.H_coeff_zero w hw
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one _ a b, natDegree_eq_of_le_of_coeff_ne_zero a (b ▸ one_ne_zero)⟩

theorem exists_roots (hw : w ∉ D.pR) : ∃ α : ZMod p → V.O, mon V (Y.H w) = ∏ i, (X - C (α i)) ∧
    ∀ x, x ∈ simple V ((mon V (Y.H w)).map V.red) ↔ ∃! i, V.red (α i) ^ 2 = θ V x := by
  obtain ⟨a, b⟩ := monic hY hw
  have m : (mon V (Y.H w)).Monic := a.map _
  have s := MkValues.splits_of_closed V.Ω _ m
  obtain ⟨α, hα⟩ : ∃ α : ZMod p → V.O, (mon V (Y.H w)).roots = Finset.univ.val.map α := by
    have e : ZMod p ≃ (mon V (Y.H w)).roots := Fintype.equivOfCardEq (by
      rw [Multiset.card_coe, ← s.natDegree_eq_card_roots, mon, a.natDegree_map, b, ZMod.card])
    exact ⟨(fun x : (mon V (Y.H w)).roots => (x : V.O)) ∘ e, by rw [← Multiset.map_map, Multiset.map_univ_val_equiv, Multiset.map_univ_coe]⟩
  refine ⟨α, (s.eq_prod_roots_of_monic m).trans (by rw [hα, Multiset.map_map]; rfl), fun x => ?_⟩
  change Multiset.card _ = 1 ↔ _
  rw [s.roots_map_of_ne_zero (m.map _).ne_zero, hα, Multiset.map_map, Multiset.filter_map, Multiset.card_map, Fintype.existsUnique_iff_card_one]; rfl

theorem eval_red (hw : w ∉ D.pR) {φ : D.GK} (hφ : w.IsFrob D.K φ) (t) :
    ((mon V (Y.H w)).map V.red).eval t = (t • 1 - D.V (θ V) φ).det := by
  rw [mon_red, hY.H_axis w hw φ hφ, ← Matrix.reverse_charpoly, reverse, Matrix.charpoly_natDegree_eq_dim, ZMod.card, reflect_reflect,
    ← Matrix.charpoly_map, Matrix.eval_charpoly, θ, ← D.V_map, Matrix.smul_one_eq_diagonal]
  rfl

theorem mem_simple (hw : w ∉ D.pR) {φ : 𝔾 p} (hφ : w.IsFrob D.K φ) (h2 : φ * φ ∈ D.K1) (x) :
    x ∈ simple V ((mon V (Y.H w)).map V.red) ↔ ∃! j, D.ξ j (φ * φ) = x := by
  lift φ to D.GK using hφ.mem
  obtain ⟨α, h1, h⟩ := exists_roots V hY hw
  simp only [h, ← θ_inj V]
  refine existsUnique_iff (fun t => ?_) _
  obtain ⟨t, rfl⟩ := IsAlgClosed.exists_eq_mul_self t
  have e := congrArg₂ (· * ·) (eval_red V hY hw hφ t) (eval_red V hY hw hφ (-t))
  have k : (t • 1 - D.V (θ V) φ) * (-t • 1 - D.V (θ V) φ) = D.V (θ V) (φ * φ) - (t * t) • 1 := by
    simp only [map_mul, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; module
  simp only [h1, Polynomial.map_prod, eval_prod, ← Finset.prod_mul_distrib, ← Matrix.det_mul] at e
  rw [k, D.V_K1 _ (g := φ * φ) h2, Matrix.smul_one_eq_diagonal, Matrix.diagonal_sub, Matrix.det_diagonal] at e
  exact Eq.trans (Finset.prod_congr rfl fun i _ => by simp; ring) e

theorem oneUnit (hw : w ∉ D.pR) {φ : 𝔾 p} (hφ : w.IsFrob D.K φ) (h2 : φ * φ ∈ D.K1) {x} (hx : x ∈ simple V ((mon V (Y.H w)).map V.red))
    {a : V.O} (ha : (mon V (Y.H w)).IsRoot a) (e : V.red a ^ 2 = θ V x) : V.OneUnit a := by
  rw [mem_simple V hY hw hφ h2] at hx
  lift φ to D.GK using hφ.mem
  obtain ⟨v, v0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 ((eval_red V hY hw hφ _).symm.trans (ha.map (f := V.red)))
  rw [Matrix.sub_mulVec, sub_eq_zero, Matrix.smul_mulVec, Matrix.one_mulVec] at hv
  obtain ⟨j, hj⟩ := Function.ne_iff.1 v0
  have e1 := D.V_mulVec (θ V) (φ * φ) v j
  rw [map_mul, ← Matrix.mulVec_mulVec, ← hv, Matrix.mulVec_smul, ← hv, smul_smul, ← pow_two (V.red a), e, Subgroup.coe_mul, D.act_K1 h2] at e1
  have e2 := ((θ_inj V).1 (mul_right_cancel₀ hj e1)).symm
  have e3 := D.V_mulVec (θ V) φ v j
  rw [← hv, hx.unique (y₁ := D.act φ j) (by simpa [mul_assoc, e2] using D.ξ_conj φ.2 h2 j) e2] at e3
  have e4 : V.red a = θ V (D.ξ j φ) := mul_right_cancel₀ hj e3
  generalize D.ξ j φ = y at e4
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (Y.axis₀ (D.θ₀ y))
  obtain ⟨R, hR, m⟩ := V.integral a ⟨_, (monic hY hw).1, (eval_map _ _).symm.trans ha⟩
  have := V.cnl hR
  have := V.isLocalHom hR
  refine ⟨R, hR, (⟨a, m⟩ - algebraMap _ R b) + algebraMap _ R (b - 1), IsLocalRing.nonunits_add (fun u => ?_) fun u => ?_, by simp⟩
  · refine (V.isUnit_iff _).1 (u.map R.val) ?_
    rw [map_sub, map_sub, sub_eq_zero]
    exact e4.trans (congrArg V.bar hb.symm)
  · have := Y.axis_finite.to_isIntegral.isLocalHom Y.axis_injective
    have u := (isUnit_of_map_unit _ _ u).map (Ideal.Quotient.mk Y.𝔓)
    rw [map_sub, hb, map_one, ← map_one Y.axis₀, ← map_sub, SliceRing.axis₀, RingHom.comp_apply] at u
    simpa [D.constantCoeff_θ₀] using (isUnit_of_map_unit Y.axis _ u).map MvPowerSeries.constantCoeff

omit hY in
theorem smul_notMem (hw : w ∉ D.pR) {g} (hg : g ∈ D.Kc) : g • w ∉ D.pR := by
  rwa [(D.conjStable_basePlaces.isStable D.isGoodModulus_basePlaces.stable).smul_mem_iff hg]

theorem simple_c (hw : w ∉ D.pR) {φ : 𝔾 p} (hφ : w.IsFrob D.K φ) (h2 : φ * φ ∈ D.K1) :
    simple V ((mon V (Y.H (D.c • w))).map V.red) = (simple V ((mon V (Y.H w)).map V.red))⁻¹ := by
  ext x
  rw [Set.mem_inv, mem_simple V hY hw hφ h2, mem_simple V hY (smul_notMem hw D.conjugation_mem_conjugationFixedField) (frob_conj D D.c_mem_F hφ)
    (by rw [conj_mul]; exact D.conj_mem_K1 D.c_mem_F h2), conj_mul]
  exact (Equiv.neg _).existsUnique_congr fun j => by rw [D.ξ_c _ _ (D.K1_le_K h2), inv_eq_iff_eq_inv]; rfl

theorem isRoot_c (hw : w ∉ D.pR) {a : V.Oˣ} (ha : (mon V (Y.H w)).IsRoot a) : (mon V (Y.H (D.c • w))).IsRoot ↑a⁻¹ := by
  let _ := a.invertible
  rw [mon, IsRoot, eval_map] at ha ⊢
  rw [hY.H_c w hw, eval₂_mul, eval₂_C, mul_eq_zero, map_eq_zero_iff _ V.injective] at ha
  exact (eval₂_reflect_eq_zero_iff _ (a : V.O) p _ (hY.H_natDegree _ (smul_notMem hw D.conjugation_mem_conjugationFixedField))).2
    (ha.resolve_left fun e => (monic hY hw).1.ne_zero (by simp [hY.H_c w hw, e]))

omit hY in
theorem kinds (h : Line D w) : ∃ φ, w.IsFrob D.K φ ∧ φ * φ ∈ D.K1 ∧
    ((∀ x, (∃! j, D.ξ j (φ * φ) = x) → ∃! j, D.ξ j (φ * φ) = x⁻¹) → ∃! j, D.ξ j (φ * φ) = 1) := by
  have sq : ∀ {x y : D.W}, x * x = y * y → x = y := fun e => pow_left_injective two_ne_zero (by simpa only [pow_two] using e)
  have si : ∀ {x : D.W}, x = x⁻¹ → x = 1 := fun e => sq (by rw [mul_one, mul_eq_one_iff_eq_inv]; exact e)
  rcases h.kind with ⟨q, k, hk, rfl⟩ | ⟨-, φ, hφ, ⟨h1, inj⟩ | ⟨hω, j, hj⟩⟩
  · have h2 := mul_mem q.φ_mem_K1 q.φ_mem_K1
    have kF := D.K_le_F hk
    refine ⟨_, q.isDeep.isFrob.smul hk, ?_⟩
    rw [conj_mul]
    have e := fun j => (D.ξ_conj hk h2 j).trans (D.ξ_mul_K1 (D.K1_le_K q.φ_mem_K1) q.φ_mem_K1 j)
    refine ⟨D.conj_mem_K1 kF h2, fun _ => ⟨D.act k 0, by simp [e], fun j hj => ?_⟩⟩
    obtain ⟨j, rfl⟩ : ∃ i, D.act k i = j := ⟨D.act k⁻¹ j, by simp [← D.act_mul kF (inv_mem kF)]⟩
    exact congrArg _ (by_contra fun n => q.ξ_ne_one j n (sq (by rw [← e, mul_one]; exact hj)))
  · have inj : Function.Injective fun j => D.ξ j (φ * φ) := fun i j e => inj (sq (by simpa only [D.ξ_mul_K1 hφ.mem h1] using e))
    refine ⟨φ, hφ, mul_mem h1 h1, fun H => ?_⟩
    choose f hf using fun j => (H _ (inj.existsUnique_of_mem_range ⟨j, rfl⟩)).exists
    have iv : Function.Involutive f := fun j => inj (by simp [hf])
    obtain ⟨j, e : f j = j⟩ := Equiv.Perm.exists_fixed_point_of_prime (p := 2) (n := 1) (σ := iv.toPerm)
      (by rw [ZMod.card]; exact D.p_odd.not_two_dvd_nat) (Equiv.ext iv)
    exact inj.existsUnique_of_mem_range ⟨j, si (by simpa only [e] using hf j)⟩
  · have hF := D.K_le_F hφ.mem
    have h2 : φ * φ ∈ D.K1 := D.mem_K1.2 ⟨D.mem_Kω.2 ⟨mul_mem hφ.mem hφ.mem, by simp⟩, by simp [D.rot_mul _ hF _ hF, hω]⟩
    have e : ∀ j, D.ξ (D.rot φ + -j) (φ * φ) = D.ξ j (φ * φ) := fun j => by simpa [mul_assoc, Setting.act, hω] using D.ξ_conj hφ.mem h2 j
    refine ⟨φ, hφ, h2, fun H => ?_⟩
    obtain ⟨i, i1, i2⟩ := H _ ⟨j, rfl, hj⟩
    obtain rfl : i = j := mul_left_cancel₀ (Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; exact D.p_ne_two))
      (by linear_combination hj _ (e j) - i2 _ ((e i).trans i1))
    rw [← si i1]; exact ⟨i, rfl, hj⟩

theorem exists_root : ∃ root : Place p → V.Oˣ, (∀ q : D.Probe, root q.w = 1) ∧ ∀ w, Line D w → V.OneUnit (root w) ∧
    (∃ α : ZMod p → V.O, (Y.H w).map (algebraMap Y.Λ V.O) = ∏ i, (1 - C (α i) * X) ∧ α 0 = root w ∧
      ∀ i, V.red (α i) ^ 2 = V.red (α 0) ^ 2 → i = 0) ∧ (∀ g ∈ D.K, root (g • w) = root w) ∧ root (D.c • w) = (root w)⁻¹ ∧
    ∀ v, Line D v → (Y.H w).map (Ideal.Quotient.mk Y.𝔓) = (Y.H v).map (Ideal.Quotient.mk Y.𝔓) → V.red (root w) = V.red (root v) := by
  obtain ⟨ch, c1, c2, c3⟩ := exists_choice D.W
  let s (H : Y.Λ[X]) := simple V ((mon V H).map V.red)
  let P (H : Y.Λ[X]) (a : V.Oˣ) := (mon V H).IsRoot a ∧ V.red a ^ 2 = θ V (ch (s H))
  choose! r hr using fun H (h : ∃ a, P H a) => h
  have nm : ∀ {w}, Line D w → w ∉ D.pR := fun h k => k.elim h.deep.1.not_mem_pPlaces h.notMem
  have mem : ∀ {w}, Line D w → ch (s (Y.H w)) ∈ s (Y.H w) := fun {w} h => by
    obtain ⟨φ, f1, f2, f3⟩ := kinds h
    simp only [← mem_simple V hY (nm h) f1 f2] at f3
    by_cases e : (s (Y.H w))⁻¹ = s (Y.H w)
    · rw [c2 _ e]; exact f3 fun x hx => e.ge hx
    · exact c3 _ e
  have uniq : ∀ {w}, w ∉ D.pR → ch (s (Y.H w)) ∈ s (Y.H w) → ∃! a, P (Y.H w) a := fun {w} hw m => by
    obtain ⟨α, a1, a2⟩ := exists_roots V hY hw
    obtain ⟨i, i1, i2⟩ := (a2 _).1 m
    have k : ∀ a, (mon V (Y.H w)).IsRoot a ↔ ∃ i, α i = a := fun a => by simp only [a1, isRoot_prod, root_X_sub_C, Finset.mem_univ, true_and]
    have u : IsUnit (α i) := (V.isUnit_iff _).2 (ne_zero_pow two_ne_zero (i1.trans_ne (Units.ne_zero _)))
    refine ⟨u.unit, ⟨(k _).2 ⟨i, rfl⟩, i1⟩, fun a ha => Units.ext ?_⟩
    obtain ⟨j, e⟩ := (k _).1 ha.1
    rw [← e, i2 j (by simpa only [e] using ha.2)]; rfl
  have spec : ∀ {w}, Line D w → P (Y.H w) (r (Y.H w)) := fun h => hr _ (uniq (nm h) (mem h)).exists
  have one : ∀ {w}, Line D w → V.OneUnit (r (Y.H w)) := fun h =>
    let ⟨_, f1, f2, _⟩ := kinds h
    oneUnit V hY (nm h) f1 f2 (mem h) (spec h).1 (spec h).2
  have cj : ∀ {w}, Line D w → r (Y.H (D.c • w)) = (r (Y.H w))⁻¹ := fun {w} h => by
    obtain ⟨φ, f1, f2, -⟩ := kinds h
    have e : s (Y.H (D.c • w)) = (s (Y.H w))⁻¹ := simple_c V hY (nm h) f1 f2
    have u := uniq (smul_notMem (nm h) D.conjugation_mem_conjugationFixedField) (by rw [e, c1]; exact Set.inv_mem_inv.2 (mem h))
    exact u.unique (hr _ u.exists) ⟨isRoot_c V hY (nm h) (spec h).1, by simp [e, c1, (spec h).2]⟩
  refine ⟨fun w => r (Y.H w), fun q => ?_, fun w h => ⟨one h, ?_, fun g hg => congrArg r (hY.H_smul w (nm h) g hg), cj h, fun v hv e => ?_⟩⟩
  · have h := line_of_probe D q
    obtain ⟨n, hn, e⟩ := Red.exists_c_smul q
    have k := cj h
    rw [← hY.H_smul _ (smul_notMem (nm h) D.conjugation_mem_conjugationFixedField) n (D.N_le_K hn), ← mul_smul, show (n * D.c) • q.w = q.w from congrArg Marked.w e] at k
    refine (Units.inv_eq_self_iff _ |>.1 k.symm).resolve_right fun k => ?_
    obtain ⟨R, -, x, hx, e⟩ := one h
    have u := ((TorusCoord.isUnit_two D.p_ne_two).map ((algebraMap Y.Λ R).comp (algebraMap ℤ_[p] Y.Λ))).neg
    rw [map_ofNat] at u
    rw [k, Units.val_neg, Units.val_one] at e
    exact hx (by rwa [show x = -2 from Subtype.ext (show (x : V.O) = -2 by linear_combination -e)])
  · obtain ⟨α, a1, a2⟩ := exists_roots V hY (nm h)
    obtain ⟨s1, s2⟩ := spec h
    simp only [a1, isRoot_prod, root_X_sub_C] at s1
    obtain ⟨j, -, hj⟩ := s1
    rw [← hj] at s2
    refine ⟨fun i => α (i + j), ?_, by simpa using hj, fun i e => ?_⟩
    · have := reflect_prod Finset.univ α
      rw [← a1, Finset.card_univ, ZMod.card, mon, reflect_map, reflect_reflect] at this
      exact this.trans (Equiv.prod_comp (Equiv.addRight j) _).symm
    · simp only [zero_add] at e
      simpa using ((a2 _).1 (mem h)).unique (e.trans s2) s2
  · have k : ∀ {w}, Line D w → V.red (r (Y.H w)) ∈ ((mon V (Y.H w)).map V.red).roots.filter
        fun t : V.κ => t ^ 2 = θ V (ch (simple V ((mon V (Y.H w)).map V.red))) := fun h =>
      Multiset.mem_filter.2 ⟨(mem_roots (((monic hY (nm h)).1.map _).map _).ne_zero).2 (spec h).1.map, (spec h).2⟩
    have k1 := k h
    have k2 := k hv
    rw [mon_red, ← e, ← mon_red] at k2
    obtain ⟨t, ht⟩ := Multiset.card_eq_one.1 (mem h)
    rw [ht, Multiset.mem_singleton] at k1 k2
    exact k1.trans k2.symm

omit hY in
theorem _root_.ArtinSoluble.G.exists_frame {X : R.Slice D} (h : X.Laws) (V : Values X.toSliceRing) : Nonempty (Frame X V) := by
  obtain ⟨τ, hτ⟩ := exists_τ D
  obtain ⟨φ, hφ, φq⟩ := exists_φ D
  obtain ⟨root, rq, hr⟩ := exists_root V h
  obtain ⟨k, ℓ, l1, l2, g, g1, g2⟩ := exists_log D
  obtain ⟨ζ, hζ⟩ : ∃ ζ : V.Oˣ, IsPrimitiveRoot ζ p := by
    obtain ⟨z, hz⟩ := (MkValues.splits_of_closed V.Ω _ (cyclotomic.monic p V.O)).exists_eval_eq_zero (degree_cyclotomic_pos p _ hp.out.pos).ne'
    exact ⟨_, ((isRoot_cyclotomic_iff_charZero hp.out.pos).1 hz).isUnit_unit hp.out.ne_zero⟩
  exact ⟨{
    τ, φ, root, ζ, ζ_prim := hζ, frob_testPrime := φq, root_testPrime := rq
    isDeep := fun h => ⟨⟨h.deep.1, (hτ _ h).1, (hφ _ h).1⟩, h.deep⟩
    tame_τ := fun h => (hτ _ h).2.1
    τ_smul := fun h g hg => ((hτ _ h).2.2 g (D.setting_le_conjugationFixedField hg)).trans (actτ_K D hg _)
    τ_c := fun h => by rw [(hτ _ h).2.2 _ D.conjugation_mem_conjugationFixedField, actτ, if_neg D.c_notMem_E]
    φ_smul := fun h => (hφ _ h).2
    root_oneUnit := fun h => (hr _ h).1
    root_spec := fun h => (hr _ h).2.1
    root_smul := fun h => (hr _ h).2.2.1
    root_c := fun h => (hr _ h).2.2.2.1
    root_congr := fun h => (hr _ h).2.2.2.2 _
    cyc := fun g => AddChar.zmodChar p hζ.pow_eq_one (ℓ g)
    cyc_mul := fun g a h b => by rw [l1 g a h b, AddChar.map_add_eq_mul]
    cyc_pow := _root_.funext fun g => by simp [← AddChar.map_nsmul_eq_pow]
    cyc_ker := ⟨k, fun g hg => ⟨(l2 g hg).1, by
      rw [← (l2 g hg).2, AddChar.zmodChar_apply, hζ.pow_eq_one_iff_dvd, ← ZMod.natCast_eq_zero_iff, ZMod.natCast_zmod_val]⟩⟩
    cyc_surj := ⟨g, g1, by rw [g2, AddChar.zmodChar_apply, ZMod.val_one, pow_one]⟩ }⟩

end ArtinSoluble.G.MkFrame
