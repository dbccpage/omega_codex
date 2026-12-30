import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Markings.Places

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Markings
open Function Polynomial

open AnabelianReciprocityLaw.Layers.Places
open scoped Pointwise

variable {k Ω L : Type} [Field k] [Field Ω] [Field L] [Algebra k[X] Ω] {V W : ValuationSubring Ω}

theorem LiesOver.valuation_eq_one {z : k} (h : LiesOver V (some z)) {p : k[X]} (hp : p.eval z ≠ 0) :
    V.valuation (algebraMap k[X] Ω p) = 1 :=
  ((V.valuation_le_one_iff _).2 (h.mem p)).eq_of_not_lt (mt (h.valuation_lt_one p).1 hp)

theorem LiesOver.valuation_constant {z : Option k} (h : LiesOver V z) {c : k} (hc : c ≠ 0) :
    V.valuation (algebraMap k[X] Ω (C c)) = 1 :=
  (V.valuation_eq_one_iff _).1 (hc.isUnit.map (((algebraMap k[X] Ω).comp C).codRestrict V h.constants))

theorem exists_centre (q : integralClosure k[X] Ω →+* L) : ∃ V : ValuationSubring Ω,
    (∀ f : integralClosure k[X] Ω, f.1 ∈ V) ∧ ∀ f, V.valuation f.1 < 1 ↔ q f = 0 := by
  have := RingHom.ker_isPrime q
  let R := Localization.AtPrime (RingHom.ker q)
  obtain ⟨j, hj⟩ : ∃ j : R →+* Ω, ∀ f, j (algebraMap (integralClosure k[X] Ω) R f) = f.1 :=
    ⟨_, IsLocalization.lift_eq (M := (RingHom.ker q).primeCompl) (g := algebraMap _ Ω) fun f =>
      Ne.isUnit fun h => f.2 (by simp [show f.1 = 0 from Subtype.ext h])⟩
  obtain ⟨V, hV, _⟩ := IsLocalRing.exists_factor_valuationRing j
  refine ⟨V, fun f => hj f ▸ hV _, fun f => ?_⟩
  rw [← hj]
  exact (V.valuation_lt_one_iff ⟨_, hV _⟩).symm.trans <|
    (isUnit_map_iff (j.codRestrict V.toSubring hV) _).not.trans
      (IsLocalization.AtPrime.to_map_mem_maximal_iff R (RingHom.ker q) f)

variable [Algebra (RatFunc k) Ω] [IsScalarTower k[X] (RatFunc k) Ω]

theorem LiesOver.notMem (h : LiesOver V (none : Option k)) : algebraMap k[X] Ω X ∉ V := by
  simpa [coordinate] using ((valuation_lt_one_iff ..).1 h.vanishes).resolve_left (coordinate_ne_zero _)

theorem LiesOver.unique : ∀ {z w : Option k}, LiesOver V z → LiesOver V w → z = w
  | none, none, _, _ => rfl
  | none, some _, h, h' | some _, none, h', h => (h.notMem (h'.mem X)).elim
  | some z, some w, h, h' => by simpa [sub_eq_zero] using (h.valuation_lt_one (X - C w)).1 h'.vanishes

instance instNormalAlgEquivRatFuncInertiaOff (S : Set (Option k)) : (inertiaOff Ω S).Normal := by
  refine ⟨fun γ hγ δ => inertiaOff_le (H := (inertiaOff Ω S).comap (MulAut.conj δ).toMonoidHom)
    ((Subgroup.isClosed_topologicalClosure _).preimage (IsTopologicalGroup.continuous_conj δ)) ?_ hγ⟩
  exact fun z hz V hV γ hγ =>
    inertiaAt_subset_inertiaOff hz (hV.smul δ) ((inertiaAt_smul δ).ge ⟨γ, hγ, rfl⟩)

variable [IsAlgClosed k]

theorem exists_order (z : Option k) (p : k[X]) : p ≠ 0 → ∃ n : ℤ, ∀ V : ValuationSubring Ω, LiesOver V z →
    V.valuation (algebraMap k[X] Ω p) = V.valuation (coordinate Ω z) ^ n := by
  refine Submonoid.closure_induction ?_ (fun _ => ⟨0, by simp⟩) (fun p q _ _ hp hq h => ?_)
    (IsAlgClosed.splits p)
  · rintro _ (⟨c, rfl⟩ | ⟨c, rfl⟩) hc
    · exact ⟨0, fun V hV => by simp [hV.valuation_constant (C_ne_zero.1 hc)]⟩
    rcases z with _ | z
    · refine ⟨-1, fun V hV => ?_⟩
      simpa [coordinate] using V.valuation.map_add_eq_of_lt_left
        (((V.valuation_le_one_iff _).2 (hV.constants c)).trans_lt
          (not_le.1 (mt (V.valuation_le_one_iff _).1 hV.notMem)))
    obtain rfl | hz := eq_or_ne z (-c)
    · exact ⟨1, by simp [coordinate]⟩
    · exact ⟨0, fun V hV => by rw [zpow_zero, hV.valuation_eq_one (by simpa [add_eq_zero_iff_eq_neg])]⟩
  · obtain ⟨m, hm⟩ := hp (left_ne_zero_of_mul h)
    obtain ⟨n, hn⟩ := hq (right_ne_zero_of_mul h)
    exact ⟨m + n, fun V hV => by simp [hm V hV, hn V hV, zpow_add₀, coordinate_ne_zero]⟩

theorem LiesOver.comap_eq {z : Option k} (hV : LiesOver V z) (hW : LiesOver W z) :
    V.comap (algebraMap (RatFunc k) Ω) = W.comap (algebraMap (RatFunc k) Ω) := by
  ext f
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective k[X] f
  obtain rfl | hp := eq_or_ne p 0
  · simp
  obtain ⟨m, hm⟩ := exists_order (Ω := Ω) z p hp
  obtain ⟨n, hn⟩ := exists_order (Ω := Ω) z q (nonZeroDivisors.ne_zero hq)
  have key {V : ValuationSubring Ω} (hV : LiesOver V z) :
      algebraMap k[X] Ω p / algebraMap k[X] Ω q ∈ V ↔ 0 ≤ m - n := by
    have h := V.valuation.pos_iff.2 (coordinate_ne_zero z)
    rw [← V.valuation_le_one_iff, map_div₀, hm V hV, hn V hV, ← zpow_sub₀ h.ne',
      zpow_le_one_iff_right_of_lt_one₀ h hV.vanishes]
  simp only [ValuationSubring.mem_comap, map_div₀, ← IsScalarTower.algebraMap_apply, key hV, key hW]

theorem LiesOver.exists_smul_eq [IsAlgClosure (RatFunc k) Ω] [CharZero k] {z : Option k}
    (hV : LiesOver V z) (hW : LiesOver W z) : ∃ δ : Ω ≃ₐ[RatFunc k] Ω, δ • V = W :=
  exists_smul_eq_of_comap_eq (hV.comap_eq hW) rfl

variable [Algebra.IsAlgebraic (RatFunc k) Ω]

variable (k) in
omit [IsAlgClosed k] in
theorem exists_integral_multiple (x : Ω) : ∃ p : k[X], p ≠ 0 ∧ IsIntegral k[X] (algebraMap k[X] Ω p * x) := by
  simpa only [Algebra.smul_def] using ((IsFractionRing.isAlgebraic_iff k[X] (RatFunc k) Ω).2
    (Algebra.IsAlgebraic.isAlgebraic x)).exists_integral_multiple

theorem LiesOver.exists_multiple {z : k} (h : LiesOver V (some z)) {x : Ω}
    (hx : x ∈ integers Ω (V.comap (algebraMap (RatFunc k) Ω))) :
    ∃ p : k[X], p.eval z ≠ 0 ∧ IsIntegral k[X] (algebraMap k[X] Ω p * x) := by
  obtain ⟨p, hp, hpx⟩ := exists_integral_multiple k x
  obtain ⟨q, hq, hz⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp z
  refine ⟨q, mt dvd_iff_isRoot.2 hz, by_contra fun hn => ?_⟩
  have : IsIntegrallyClosedIn (integralClosure k[X] Ω).toSubring Ω :=
    inferInstanceAs (IsIntegrallyClosedIn (integralClosure k[X] Ω) Ω)
  obtain ⟨W, hW, hxW⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
    (R := (integralClosure k[X] Ω).toSubring) hn
  have poly (p : k[X]) : algebraMap k[X] Ω p ∈ W := hW isIntegral_algebraMap
  obtain hu | hu := ((W.valuation_le_one_iff _).2 (poly (X - C z))).eq_or_lt
  · have := (W.valuation_le_one_iff _).2 (hW hpx)
    rw [hq, map_mul (algebraMap k[X] Ω), mul_assoc, map_mul, map_pow, map_pow, hu, one_pow, one_mul] at this
    exact hxW ((W.valuation_le_one_iff _).1 this)
  · exact hxW (mul_mem (poly q) (mem_integers.1 hx W (h.comap_eq ⟨fun _ => poly _, hu⟩).symm))

theorem LiesOver.inertiaAt_eq {z : k} (h : LiesOver V (some z)) {q : integralClosure k[X] Ω →+* L}
    (hq : ∀ f, V.valuation f.1 < 1 ↔ q f = 0) :
    inertiaAt k V = {γ : Ω ≃ₐ[RatFunc k] Ω | ∀ f, q (γ • f) = q f} := by
  ext γ
  have fixes (f) : q (γ • f) = q f ↔ V.valuation (γ f - f) < 1 := by
    rw [← sub_eq_zero, ← map_sub, ← hq]; rfl
  refine ⟨fun hγ f => (fixes f).2 (hγ _ (h.mem_of_isIntegral f.2)), fun hγ x hx => ?_⟩
  obtain ⟨b, hb, hbx, hu⟩ : ∃ b, IsIntegral k[X] b ∧ IsIntegral k[X] (b * x) ∧ ¬ V.valuation b < 1 := by
    obtain ⟨b, hb, hbx, hu⟩ := exists_denominator (V.comap (algebraMap (RatFunc k) Ω)) hx
    obtain ⟨p, hp, hb⟩ := h.exists_multiple hb
    obtain ⟨p', hp', hbx⟩ := h.exists_multiple hbx
    refine ⟨_, (isIntegral_algebraMap (x := p')).mul hb, ?_, ?_⟩
    · rw [mul_left_comm, mul_assoc, mul_assoc]
      exact isIntegral_algebraMap.mul hbx
    · simpa [h.valuation_eq_one hp, h.valuation_eq_one hp'] using hu
  have hu' : ¬ V.valuation (γ b) < 1 := fun h' =>
    hu ((hq ⟨b, hb⟩).2 ((hγ _).symm.trans ((hq _).1 h')))
  refine (le_mul_of_one_le_left' (not_lt.1 hu')).trans_lt ?_
  rw [← map_mul, show γ b * (γ x - x) = γ (b * x) - b * x - (γ b - b) * x by rw [map_mul]; ring]
  exact V.valuation.map_sub_lt ((fixes ⟨_, hbx⟩).1 (hγ _))
    (valuation_mul_lt_one ((fixes ⟨b, hb⟩).1 (hγ _)) hx)

theorem exists_place_of_vanishes (z : k) (q : integralClosure k[X] Ω →+* L)
    (hq : q (algebraMap k[X] _ (X - C z)) = 0) :
    ∃ V, LiesOver V (some z) ∧ inertiaAt k V = {γ : Ω ≃ₐ[RatFunc k] Ω | ∀ f, q (γ • f) = q f} := by
  obtain ⟨V, hV, hc⟩ := exists_centre q
  have h : LiesOver V (some z) := ⟨fun c => hV (algebraMap _ _ (C c)), (hc _).2 hq⟩
  exact ⟨V, h, h.inertiaAt_eq hc⟩

theorem eq_one_of_fixes_generic (q : integralClosure k[X] Ω →+* L)
    (hq : ∀ z, q (algebraMap k[X] _ (X - C z)) ≠ 0) {γ : Ω ≃ₐ[RatFunc k] Ω}
    (hγ : ∀ f, q (γ • f) = q f) : γ = 1 := by
  obtain ⟨V, hV, hc⟩ := exists_centre q
  obtain rfl : V = ⊤ := by_contra fun h => by
    obtain ⟨_ | z, hz⟩ := exists_point h fun c : k => hV (algebraMap _ _ (C c))
    exacts [hz.notMem (hV (algebraMap k[X] _ X)), hq z ((hc _).1 hz.vanishes)]
  ext x
  obtain ⟨p, hp, hx⟩ := exists_integral_multiple k x
  have := (hc (γ • ⟨_, hx⟩ - ⟨_, hx⟩)).2 (by rw [map_sub, hγ, sub_self])
  simpa [valuation_lt_one_iff, sub_eq_zero, (map_ne_zero_iff _ (algebraMap_injective (Ω := Ω))).2 hp]
    using this

theorem LiesOver.exists_point {z : k} (h : LiesOver V (some z)) :
    ∃ q : integralClosure k[X] Ω →+* k, (∀ p : k[X], q (algebraMap _ _ p) = p.eval z) ∧
      inertiaAt k V = {γ : Ω ≃ₐ[RatFunc k] Ω | ∀ f, q (γ • f) = q f} := by
  obtain ⟨r, hr⟩ : ∃ r : integralClosure k[X] Ω →+* IsLocalRing.ResidueField V,
      ∀ f, V.valuation f.1 < 1 ↔ r f = 0 :=
    ⟨(IsLocalRing.residue V).comp ((algebraMap _ Ω).codRestrict V fun f => h.mem_of_isIntegral f.2),
      fun f => ((IsLocalRing.residue_eq_zero_iff _).trans
        (V.valuation_lt_one_iff ⟨f, h.mem_of_isIntegral f.2⟩)).symm⟩
  let i := r.comp ((algebraMap k[X] _).comp C)
  let _ := i.toAlgebra
  have value (p : k[X]) : r (algebraMap _ _ p) = i (p.eval z) := sub_eq_zero.1 <| by
    simpa [i] using (hr (algebraMap _ _ (p - C (p.eval z)))).1 (h.valuation_sub_eval p)
  have range (f) : ∃ c, i c = r f := minpoly.degree_eq_one_iff (A := k).1 <|
    IsAlgClosed.degree_eq_one_of_irreducible k <| minpoly.irreducible <|
      (Algebra.IsIntegral.isIntegral (R := k[X]) f).map_of_comp_eq (evalRingHom z) r
        (RingHom.ext fun p => (value p).symm)
  obtain ⟨q, hq⟩ : ∃ q : integralClosure k[X] Ω →+* k, ∀ f, i (q f) = r f :=
    ⟨(i.rangeRestrictFieldEquiv.symm : _ →+* k).comp (r.codRestrict i.fieldRange range),
      fun f => i.rangeRestrictFieldEquiv_apply_symm_apply _⟩
  exact ⟨q, fun p => i.injective (by rw [hq, value]),
    h.inertiaAt_eq fun f => by rw [hr, ← hq, map_eq_zero]⟩

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Markings
