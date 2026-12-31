import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Section20.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part02.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IwasawaAlgebraRigidity.TwistedRanks.LimitCharacter
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part20

noncomputable section
namespace ProPGrothendieck.CurveTowers.X
open IntermediateField ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.R ProPGrothendieck.CurveTowers.G ProPGrothendieck.CurveTowers.C ProPGrothendieck.CurveTowers.V ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.MM AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ Multiplicative PadicInt
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [hp : Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {T : BranchedGaloisCover (Qb p) Y.Q} {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK} {s : T.KK} {ζ : ℕ → Qb p} {N : Subfield T.KK}
theorem exists_inertial_map_moving_root_of_unity (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) {z : Qb p} (z1 : IsPrimitiveRoot z p) [IsGalois N T.KK] (e : adjoin (Qb p) (N : Set T.KK) = fx _ T.af ⊤) (n0 : ∀ c : ℚ_[p], algebraMap (Qb p) T.KK (algebraMap _ _ c) ∈ N)
    (nu : V.IsUnramifiedSubfield p v N) (iv : ∀ τ : T.KK ≃ₐ[N] T.KK, ∀ a ∈ fx (Qb p) T.af ⊤, v (τ a) = v a) : ∃ (g : Qb p ≃+* Qb p) (σ κ : _), T.LiesOverWithActionFixing g σ κ ∅ ∧ g z ≠ z ∧ ∀ a ∈ fx (Qb p) T.af ⊤, v a ≤ 1 → v (σ a - a) < 1 := by
  have m1 := abv_eq_prime_zpow_of_mem_adjoin na vc nu fun τ a m => iv τ a (e.le m)
  generalize hM : adjoin N (algebraMap _ T.KK '' {c : Qb p | PadicElementCondition c}) = M at m1
  have : IsGalois M.toSubfield T.KK := inferInstanceAs (IsGalois M T.KK)
  have m0 : ∀ c : MultiplicativeFormalGroupLeaf₂.Gal.maxUnramified p, algebraMap (Qb p) T.KK c ∈ M.toSubfield := fun c => (adjoin_le_iff (T := (M.toSubfield.comap (algebraMap (Qb p) T.KK)).toIntermediateField fun c => M.algebraMap_mem ⟨_, n0 c⟩)).2
    (by rintro c ⟨n, -, b, o⟩; exact hM.le (subset_adjoin _ _ ⟨c, Te_of_pow_eq_one b o, rfl⟩)) c.2
  obtain ⟨τ, n⟩ : ∃ τ : T.KK ≃ₐ[M.toSubfield] T.KK, τ (algebraMap _ _ z) ≠ algebraMap _ _ z := by_contra fun n => by
    obtain ⟨a, o⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 (not_exists_not.1 n)
    obtain ⟨k, q⟩ := m1 (algebraMap _ _ (z - 1)) (by rw [map_sub, map_one, ← o]; exact sub_mem a.2 (one_mem _)) ((map_ne_zero _).2 (sub_ne_zero.2 (z1.ne_one hp.out.one_lt)))
    have := norm_primitiveRoot_sub_one_pow_eq_norm_prime (k := 0) (by simpa using z1)
    rw [← vc, q, ← map_natCast (algebraMap ℚ_[p] (Qb p)), norm_algebraMap', Padic.norm_p, ← zpow_natCast, ← zpow_mul, ← zpow_neg_one, zpow_right_inj₀ (by exact_mod_cast hp.out.pos) (by exact_mod_cast hp.out.ne_one)] at this
    have := Int.natCast_dvd_natCast.1 (show ((p ^ 0 * (p - 1) : ℕ) : ℤ) ∣ (1 : ℕ) from Int.dvd_neg.1 (Dvd.intro_left _ this))
    have := Y.odd
    have := hp.out.two_le
    simp at *; omega
  let σ : T.KK ≃ₐ[N] T.KK := .ofRingEquiv (f := τ.toRingEquiv) fun a => τ.commutes ⟨a, M.algebraMap_mem a⟩
  obtain ⟨b, -, hb⟩ := CuspidalExtension.exists_continuous_galois_restriction₂ (L := ℚ_[p]) (L' := N) (algebraMap (Qb p) T.KK) fun c => ⟨⟨_, n0 c⟩, rfl⟩
  choose k _ hk using fun (τ : T.KK ≃ₐ[N] T.KK) d => ((towerGaloisCorrespondence_holds _ _ T).2.1 ⊤ isOpen_univ).2.2 (τ.toRingEquiv * T.af d * τ.toRingEquiv⁻¹) fun a m => Eq.symm (τ.symm_apply_eq.1 (Eq.symm ((tower_mem_fixedField_top_iff T _).1
    ((Subfield.closure_le (t := (fx (Qb p) T.af ⊤).toSubfield.comap (τ.symm : T.KK →+* T.KK))).2 (Set.union_subset (by rintro _ ⟨c, rfl⟩; exact Set.mem_of_eq_of_mem (s := fx (Qb p) T.af ⊤) (hb τ.symm c).symm (IntermediateField.algebraMap_mem _ _))
      fun a o => Set.mem_of_eq_of_mem (s := fx (Qb p) T.af ⊤) (τ.symm.commutes ⟨a, o⟩) (e.le (subset_adjoin _ _ o))) (e.ge m)) d)))
  refine ⟨(b σ).toRingEquiv, σ.toRingEquiv, ⟨⟨k σ, k σ.symm, fun d => T.inj ?_, fun d => T.inj ?_⟩, fun d d' => T.inj ?_⟩, ⟨fun c => (hb σ c).symm, fun d a => ?_, by simp⟩, fun o => n ((hb σ z).symm.trans (congrArg _ o)), fun a m l =>
    abv_map_sub_self_lt_one_of_mem_adjoin_range na vc (c4_k0 Y.odd) m0 m1 τ (fun z => iv σ _ (IntermediateField.algebraMap_mem _ z)) ((Subfield.closure_le (t := (adjoin M.toSubfield _).toSubfield)).2 (Set.union_subset (subset_adjoin _ _) fun a o => (adjoin M.toSubfield _).algebraMap_mem ⟨a, M.algebraMap_mem ⟨a, o⟩⟩) (e.ge m)) l⟩
  iterate 2 rw [← hk, ← hk]; exact RingEquiv.ext fun a => by simp
  · simp only [map_mul, ← hk]; group
  exact Eq.trans (by simp) (DFunLike.congr_fun (hk σ d) _)
theorem exists_smaller_class_isUnit_pairing (fu : T.IsFreeOnPlacesWithGenus Y.g) (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ _ c) = ‖c‖) (hζ : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) (sm : IsSmoothWithCoordinate v D (fx _ T.af ⊤) s) (dx : D s = 1) {g : Qb p ≃+* Qb p} {σ κ} (ov : T.LiesOverWithActionFixing g σ κ ∅)
    (n : g (ζ 1) ≠ ζ 1) (rs : ∀ a ∈ fx (Qb p) T.af ⊤, v a ≤ 1 → v (σ a - a) < 1) {R : (Y.Q → ℤ_[p]) → T.KK → Prop} {z1 : ζ 1 ^ p = 1} (hR : ∀ l y, R l y ↔ y ≠ 0 ∧ ∀ d, T.af d y = AddChar.zmodChar p z1 (toZMod (l d)) • y) (ex : ∀ l, IsHom p ⊤ l → ∃ y, R l y)
    {l y} (hl : IsHom p ⊤ l) (r : R l y) (v1 : v (p * D y / y) = 1) : ∃ f w, IsHom p ⊤ f ∧ R f w ∧ v (p * D w / w) < 1 ∧ IsUnit (SecondMomentModules.om p (tp Y.a) (tp Y.b) f l) := by
  by_contra! H
  simp only [hR] at *
  obtain ⟨c, hc⟩ : ∃ c, c = ((cyclotomicCharacter (Qb p) p g : ℤ_[p]ˣ) : ℤ_[p]) := ⟨_, rfl⟩
  have gz : g (ζ 1) = ζ 1 ^ c.appr 1 := (cyclotomicCharacter.spec p (n := 1) g (ζ 1) (hζ 1).1.pow_eq_one).trans (hc ▸ (pow_appr_eq_pow_of_toZModPow_eq (hζ 1).1.pow_eq_one (ZMod.natCast_zmod_val _).symm).symm)
  have ca : toZMod c = c.appr 1 := (sub_eq_zero.1 ((map_sub toZMod c (c.appr 1)).symm.trans ((FreeQuotientUniqueCurveFinGen.a2_z _).2 (by simpa using Ideal.mem_span_singleton.1 (appr_spec 1 c))))).trans (map_natCast _ _)
  generalize hψ : AddChar.zmodChar p z1 = ψ at *
  have ψ0 : ∀ a, algebraMap _ T.KK (ψ a) ≠ 0 := fun a => (map_ne_zero _).2 (left_ne_zero_of_mul_eq_one ((ψ.map_add_eq_mul a (-a)).symm.trans (by simp)))
  have sg : ∀ {m : Y.Q → ℤ_[p]} {y}, (∀ d, T.af d y = ψ (toZMod (m (κ d))) • y) → ∀ d, T.af d (σ y) = ψ (toZMod (m d)) ^ c.appr 1 • σ y := fun h => κ.surjective.forall.2 fun d => by
    rw [← ov.2.1, h, Algebra.smul_def, Algebra.smul_def, map_mul, ov.1, ← hψ, AddChar.zmodChar_apply, map_pow g, gz, pow_right_comm]
  have dl : ∀ a ∈ fx (Qb p) T.af ⊤, v (D a) ≤ v a := fun a m => by simpa [dx] using (sm.2.2.2.2 a m).2
  have sl : ∀ {m : Y.Q → ZMod p} {y}, y ≠ 0 → (∀ d, T.af d y = ψ (m d) • y) → v (p * D (σ y / y) / (σ y / y)) < 1 := fun {m y} y0 h => by
    have f : y ^ p ∈ fx (Qb p) T.af ⊤ := (tower_mem_fixedField_top_iff T _).2 fun d => by rw [map_pow, h, smul_pow, ← ψ.map_nsmul_eq_pow]; simp
    obtain ⟨k, q⟩ := exists_abv_eq_norm_const sm f (pow_ne_zero p y0)
    have k0 : algebraMap _ T.KK k ≠ 0 := v.ne_zero_iff.1 (by rw [vc, ← q]; simpa using fun o => (y0 o).elim)
    obtain ⟨u, m, u1, e⟩ : ∃ u ∈ fx (Qb p) T.af ⊤, v u = 1 ∧ y ^ p = algebraMap _ _ k * u := ⟨_, div_mem f (IntermediateField.algebraMap_mem _ k), by rw [map_div₀, q, ← vc, div_self (v.ne_zero k0)], (mul_div_cancel₀ _ k0).symm⟩
    have u0 : u ≠ 0 := v.ne_zero_iff.1 (u1 ▸ one_ne_zero)
    have m' : σ u ∈ fx (Qb p) T.af ⊤ := (tower_mem_fixedField_top_iff T _).2 (κ.surjective.forall.2 fun d => by rw [← ov.2.1, (tower_mem_fixedField_top_iff T _).1 m])
    have t : v (σ u / u - 1) < 1 := by rw [div_sub_one u0, map_div₀, u1, div_one]; exact rs u m u1.le
    rw [mul_div_assoc, ← g2_dp D (div_ne_zero ((map_ne_zero σ).2 y0) y0), div_pow, ← map_pow, e, map_mul, ov.1, mul_div_mul_comm, ← map_div₀, ← Algebra.smul_def, D.map_smul, Algebra.smul_def, Algebra.smul_def,
      mul_div_mul_left _ _ (by simpa using k0), map_div₀, W.HasSameLeadingTerm₂.eq na (a := σ u / u) (b := 1) (by rwa [W.HasSameLeadingTerm₂, v.map_one]), v.map_one, div_one]
    simpa using (dl _ (sub_mem (div_mem m' m) (one_mem _))).trans_lt t
  have cκ := (towerGaloisCorrespondence_holds _ _ T).2.2.1 _ _ _ _ ov
  have k := fun {l m} (a : IsHom p ⊤ l) (b : IsHom p ⊤ m) => hc ▸ (h2_action_iff_forall_om_comp_eq_mul Y.a Y.b _ _).1 (SurfaceZariskiDensity.actsOnSecondHomologyBy_cyclotomicCharacter_of_Ov ⟨RingHom.id _⟩ T fu hζ ov) ((C.c1M a).comp Subgroup.topEquiv.symm.toMonoidHom) ((C.c1M b).comp Subgroup.topEquiv.symm.toMonoidHom)
    (continuousOn_univ.1 a.1) (continuousOn_univ.1 b.1)
  have S := isProPSurfaceGroup_surfaceSystem_top Y.sf
  obtain ⟨π, hπ, he⟩ := u0_h2_dual p S
  have hκ := C.c1_lin (C.isHom_comp_continuous₂ hl (t := κ.toMonoidHom) cκ) hl (-1)
  have t : ∀ m, IsHom p ⊤ m → (p : ℤ_[p]) ∣ SecondMomentModules.om p (tp Y.a) (tp Y.b) m fun d => l (κ d) + -1 * l d := fun m a => by
    have b := C.isHom_comp_continuous₂ a (t := κ.symm.toMonoidHom) (cκ.continuous_symm_of_equiv_compact_to_t2 (f := κ.toEquiv))
    obtain ⟨w, w0, w1⟩ := ex m a
    have := mt A.P.padicInt_isUnit_of_not_prime_dvd (H _ (w / σ w) (C.c1_lin a b (-c)) ⟨div_ne_zero w0 ((map_ne_zero σ).2 w0), fun d => by
      rw [map_div₀, w1, sg (m := m ∘ κ.symm) (by simpa using w1), map_add, map_mul, map_neg, ca, neg_mul, ← nsmul_eq_mul, ψ.map_add_eq_mul, ψ.map_neg_eq_inv, ψ.map_nsmul_eq_pow]
      simp only [Algebra.smul_def, map_mul, map_inv₀]; rw [mul_div_mul_comm, div_eq_mul_inv (algebraMap _ _ _)]; rfl⟩ (by
      have := sl w0 w1
      rw [← inv_div (σ w), D.leibniz_inv, ← v.map_neg]
      convert this using 2
      have := (map_ne_zero σ).2 w0
      rw [smul_eq_mul]; field_simp))
    convert (not_not.1 this).neg_right using 1
    have := k b hl
    simp [om, C.c1M, SecondMomentModules.om, tp, mul_add, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum] at this ⊢
    linear_combination this
  have e : ∀ d, toZMod (l (κ d)) = toZMod (l d) := fun d => by
    have : (p : ℤ_[p]) ∣ l (κ d) + -1 * l d := (u0_h2_rep p S hπ he hκ d trivial).symm ▸ Finset.dvd_sum fun j _ => by
      have k := t _ (hπ j.swap)
      have h1 : ∀ j i, π j (tp Y.a i) = if .inl i = j then 1 else 0 := fun j i => he j (.inl i)
      have h2 : ∀ j i, π j (tp Y.b i) = if .inr i = j then 1 else 0 := fun j i => he j (.inr i)
      first | refine Dvd.dvd.mul_right ?_ (π j d) | refine Dvd.dvd.mul_left ?_ (π j d)
      cases j <;> simpa [SecondMomentModules.om, h1, h2, -neg_add_rev] using k
    simpa [add_neg_eq_zero] using (FreeQuotientUniqueCurveFinGen.a2_z _).2 this
  have s0 := (map_ne_zero σ).2 r.1
  have y0 := pow_ne_zero (c.appr 1) r.1
  have u := dl (σ y / y ^ c.appr 1) ((tower_mem_fixedField_top_iff T _).2 fun d => by rw [map_div₀, sg (m := l) (by simpa only [e] using r.2), map_pow, r.2, smul_pow, Algebra.smul_def, Algebra.smul_def, mul_div_mul_left _ _ (by simp [ψ0])])
  rw [← div_le_one (v.pos (div_ne_zero s0 y0)), ← map_div₀] at u
  have a := derivation_mul_div_mul_eq_add D (div_ne_zero s0 y0) y0
  have b := derivation_mul_div_mul_eq_add D (div_ne_zero s0 r.1) r.1
  rw [div_mul_cancel₀ _ y0, g2_dp D r.1] at a
  rw [div_mul_cancel₀ _ r.1] at b
  have := abv_sub_lt_of_lt_of_lt na (sl r.1 r.2) (abv_mul_lt_of_lt_of_le_one (show v p < 1 by rw [s0_nat vc]; exact Padic.norm_p_lt_one) u)
  rw [show _ - _ = algebraMap (Qb p) _ (algebraMap ℚ_[p] _ ((c.appr 1 - 1 : ℤ) : ℚ_[p])) * (p * D y / y) by simp only [Int.cast_sub, map_sub, Int.cast_natCast, map_natCast, Int.cast_one, map_one, mul_div_assoc]; linear_combination (p : T.KK) * (a - b), v.map_mul, v1, vc, norm_algebraMap', mul_one,
    Padic.norm_intCast_lt_one_iff] at this
  refine n (gz.trans ((pow_eq_pow_of_modEq ((Nat.modEq_iff_dvd.2 (by simpa using this)).symm : c.appr 1 ≡ 1 [MOD p]) z1).trans (pow_one _)))
end ProPGrothendieck.CurveTowers.X
