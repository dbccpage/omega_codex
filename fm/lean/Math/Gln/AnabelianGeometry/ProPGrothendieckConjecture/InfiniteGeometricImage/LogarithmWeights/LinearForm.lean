import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.CocycleStability
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.DeckGroupFaithful

noncomputable section
namespace ProPGrothendieck.SO.P
open PowerSeries ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR Filter Topology
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped Classical
theorem cocycle_conj_sub {V R : Type} [Group V] [CommRing R] (E : V →* R) {c : V → R} (h : ∀ y z, c (y * z) = c y + E y * c z) (u y : V) : c (u * y * u⁻¹) - c y = (E u - 1) * c y - c u * (E y - 1) := by
  have := h (u * y * u⁻¹) u
  rw [inv_mul_cancel_right, h u y, map_mul, map_mul, mul_right_comm (E u), ← map_mul, mul_inv_cancel, map_one] at this
  linear_combination -this
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] {U : Subgroup Q} {x : Q → ℂ_[p]} {A : Q → Polynomial ℂ_[p]} {t : U →* ℂ_[p]} {k : MulAut Q}
theorem in_k : k ∈ (⁅U, U⁆ : Subgroup Q).map MulAut.conj ↔ ∃ u ∈ commutator U, MulAut.conj u.1 = k := by
  rw [← U.map_subtype_commutator, Subgroup.map_map]; rfl
theorem in_1 {R : Type} [CommRing R] (E : U →* R) {u} (m : u ∈ commutator U) : E u = 1 := congrArg Units.val (Abelianization.commutator_subset_ker E.toHomUnits m)
theorem in_w {R : Type} [CommRing R] (E : U →* R) {k' : U → U} (m : ∃ k ∈ (⁅U, U⁆ : Subgroup Q).map MulAut.conj, ∀ y, (k' y : Q) = k y) : ∃ u ∈ commutator U, (∀ c : U → R, (∀ y z, c (y * z) = c y + E y * c z) → c ∘ k' - c = -c u • (⇑E - 1)) ∧
    ∀ f : R, (f • (⇑E - 1)) ∘ k' - f • (⇑E - 1) = 0 := by
  obtain ⟨_, m', e⟩ := m
  obtain ⟨u, m, rfl⟩ := in_k.1 m'
  have (c : U → R) (h : ∀ y z, c (y * z) = c y + E y * c z) : c ∘ k' - c = -c u • (⇑E - 1) := funext fun y => by
    rw [Pi.sub_apply, Function.comp, show k' y = u * y * u⁻¹ from Subtype.ext (e y), cocycle_conj_sub E h, in_1 E m]; simp
  exact ⟨u, m, this, fun f => by rw [this _ fun y z => by simp; ring]; simp [in_1 E m]⟩
variable [TopologicalSpace Q]
theorem in_nn {G : Subgroup (MulAut Q)} (le : MulAut.conj.range ≤ G) : U.map MulAut.conj ≤ HomologyTrivialStabilizer p G U := by
  rintro _ ⟨u, m, rfl⟩
  have k (y) : u * y * u⁻¹ ∈ U ↔ y ∈ U := by rw [mul_mem_cancel_right (inv_mem m), mul_mem_cancel_left m]
  refine mem_nn_iff.2 ⟨le ⟨u, rfl⟩, k, fun l h => funext fun y => ?_⟩
  by_cases w : y ∈ U
  · have := h.2.2 _ ((k y).2 w) u m
    rw [inv_mul_cancel_right, h.2.2 u m y w, add_comm] at this
    exact (add_right_cancel this).symm
  · exact (h.2.1 _ (mt (k y).1 w)).trans (h.2.1 _ w).symm
theorem in_f (E : U →* PolynomialPowerSeries ℂ_[p]⟦X⟧) (n1 : ⇑E - 1 ≠ 0) {c} (m : c ∈ PlaneCocycles E) : (c ∈ WordKilledCocycles (⁅U, U⁆.map MulAut.conj) E 1 ↔ ∀ u ∈ commutator U, c u = 0) ∧ ∀ n, c ∈ WordKilledCocycles (⁅U, U⁆.map MulAut.conj) E (n + 2) := by
  have ku := fun k (o : k ∈ ⁅U, U⁆.map MulAut.conj) => (mem_nn_iff.1 (in_nn (p := p) le_rfl (Subgroup.map_mono (U.commutator_le_self) o))).2.1
  have z := (mem_planeCocycles_iff.1 m).2
  refine ⟨⟨fun o u w => ?_, fun o => Submodule.subset_span ⟨m, fun l a b => ?_⟩⟩, fun n => (mem_Fk_iff ku).2 ⟨m, fun i l j => monotone_differenceFiltration (show 2 ≤ _ by omega) ((words_kill_iff_extendByZero_mem ku 2).1 (fun l a b => ?_) i l j)⟩⟩
  · have := (words_kill_iff_extendByZero_mem ku 1).2 ((mem_Fk_iff ku).1 o).2 [fun y => u * y * u⁻¹] rfl fun k' q => ⟨_, in_k.2 ⟨u, w, rfl⟩, by rw [List.mem_singleton.1 q]; exact fun _ => rfl⟩
    refine (smul_eq_zero_iff_left n1).1 (funext fun y => ?_)
    simpa [cocycle_conj_sub E z, in_1 E w] using congrFun this y
  · obtain ⟨k, rfl⟩ := List.length_eq_one_iff.1 a
    obtain ⟨u, w, e, -⟩ := in_w E (b k (by simp))
    simp [e c z, o u w]
  · obtain ⟨k, k', rfl⟩ := List.length_eq_two.1 a
    obtain ⟨u, -, e, -⟩ := in_w E (b k' (by simp))
    obtain ⟨-, -, -, f⟩ := in_w E (b k (by simp))
    simp only [List.foldr, e c z, f]
theorem in_go (E : U →* PolynomialPowerSeries ℂ_[p]⟦X⟧) (ct : Continuous E) {y} (un : IsUnit (E y - 1)) : WordFlagComplemented (⁅U, U⁆.map MulAut.conj) E := by
  have n1 : ⇑E - 1 ≠ 0 := fun o => un.ne_zero (congrFun o y)
  have le (n) : WordKilledCocycles (⁅U, U⁆.map MulAut.conj) E n ≤ PlaneCocycles E := Submodule.span_le.2 fun c o => o.1
  rintro (_ | _ | n)
  · exact ⟨PlaneCocycles E, bot_unique (inf_le_left.trans (Submodule.span_le.2 fun c o => o.2 [] rfl nofun)), sup_eq_right.2 (le 0)⟩
  · have e : ⇑E - 1 ∈ PlaneCocycles E := mem_planeCocycles_iff.2 ⟨ct.sub continuous_const, fun y z => by simp; ring⟩
    obtain ⟨v, w⟩ := un.exists_left_inv
    refine ⟨PlaneCocycles E ⊓ LinearMap.ker (.proj y), bot_unique fun c ⟨o, m, (q : c y = 0)⟩ => funext fun z => un.mul_right_eq_zero.1 ?_, (sup_le (le 1) inf_le_left).antisymm fun c m =>
      Submodule.mem_sup.2 ⟨(c y * v) • (⇑E - 1), Submodule.smul_mem _ _ ((in_f E n1 e).1.2 fun u o => by simp [in_1 E o]), _, ⟨sub_mem m (Submodule.smul_mem _ _ e), by simp [mul_assoc, w]⟩, add_sub_cancel ..⟩⟩
    have s : y * z * y⁻¹ * z⁻¹ ∈ commutator U := Subgroup.commutator_mem_commutator (Subgroup.mem_top y) (Subgroup.mem_top z)
    have := cocycle_conj_sub E (mem_planeCocycles_iff.1 m).2 y z
    rw [← inv_mul_cancel_right (y * z * y⁻¹) z, (mem_planeCocycles_iff.1 m).2, (in_f E n1 m).1.1 o _ s, in_1 E s, q] at this
    simpa using this.symm
  · exact ⟨⊥, inf_bot_eq _, (sup_bot_eq _).trans ((le _).antisymm fun c m => (in_f E n1 m).2 n)⟩
theorem additiveForm_subgroup_pow {l : Q → ℂ_[p]} (h : IsZeroExtendedHom U l) (u : U) (n : ℕ) : l (u ^ n : U) = n * l u := by
  induction n with
  | zero => simpa using h.2.2 1 (one_mem _) 1 (one_mem _)
  | succ n i => rw [pow_succ, Subgroup.coe_mul, h.2.2 _ (u ^ n).2 _ u.2, i]; push_cast; ring
def lf : ℂ_[p] × Polynomial ℂ_[p] →+ PolynomialPowerSeries (Polynomial ℂ_[p]) := .mk' (fun a => C (Polynomial.C (Polynomial.monomial 1 a.1)) + X * C (a.2.map Polynomial.C)) fun a b => by
  simp only [Prod.fst_add, Prod.snd_add, map_add, Polynomial.map_add]; ring
omit [TopologicalSpace Q] in
theorem cf_linearForm (a : ℂ_[p] × Polynomial ℂ_[p]) (i n j) : cf i n j (mp Polynomial.coeToPowerSeries.ringHom (lf a)) = if i = 1 ∧ n = 0 ∧ j = 0 then a.1 else if i = 0 ∧ j = 1 then a.2.coeff n else 0 := by
  have : cf i n j (mp Polynomial.coeToPowerSeries.ringHom (lf a)) = ((coeff j (C (Polynomial.C (Polynomial.monomial 1 a.1)) + X * C (a.2.map Polynomial.C))).coeff n).coeff i := by
    simp only [cf, mp, coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe]; rfl
  rw [this]
  rcases j with _ | _ | j <;> rcases i with _ | _ | i <;> rcases n with _ | n <;> simp [coeff_X, Polynomial.coeff_C, Polynomial.coeff_monomial]
theorem tendsto_planeCharacter_pow_linearForm (hx : IsZeroExtendedHom U x) (hA : ∀ n, IsZeroExtendedHom U fun y => (A y).coeff n) (u : U) (o : ∀ᶠ N : ℕ in atTop, t (u ^ p ^ N) = 1) :
    Tendsto (fun N : ℕ => ((p : ℂ_[p]) ^ N)⁻¹ • (PlaneCharacter x A t (u ^ p ^ N) - 1)) atTop (𝓝 (mp Polynomial.coeToPowerSeries.ringHom (lf (x u, A u)))) := tendsto_iff_tendsto_cf.2 fun i n j => by
  have p0 : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have T : Tendsto (fun N : ℕ => (p : ℂ_[p]) ^ N) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one)
  have e (N : ℕ) : A (u ^ N : U) = (N : ℂ_[p]) • A u := Polynomial.ext fun n => additiveForm_subgroup_pow (hA n) u N
  have := ((T.pow (i + j - 1)).mul_const (if i + j = 0 then 0 else x u ^ i / i.factorial / j.factorial * (A u ^ j).coeff n))
  convert this.congr' (o.mono fun N w => ?_) using 2
  · rw [cf_linearForm]
    rcases j with _ | _ | j <;> rcases i with _ | _ | i <;> rcases n with _ | n <;> simp [Polynomial.coeff_one]
  rw [polynomialPowerSeries_coeff_smul, polynomialPowerSeries_coeff_sub, cf_planeCharacter, w, additiveForm_subgroup_pow hx, e, smul_pow, Polynomial.coeff_smul, Nat.cast_pow, eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ p0)]
  split_ifs with q
  · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.1 q
    simp [cf, Polynomial.coeff_one, apply_ite constantCoeff]
  · rw [← mul_assoc, mul_pow_sub_one q, show cf i n j (1 : PolynomialPowerSeries ℂ_[p]⟦X⟧) = 0 by
      rcases j with _ | j <;> rcases i with _ | i <;> simp [cf, Polynomial.coeff_one, coeff_one, apply_ite (coeff _)] at q ⊢]
    simp only [smul_eq_mul]; ring
theorem in_s [IsTopologicalGroup Q] [CompactSpace U] (hx : IsZeroExtendedHom U x) (x0 : x ≠ 0) : ∃ s ∈ FiniteOrderCharacters₂ p U, s ≠ 1 ∧ ∀ y : U, x y = 0 → s y = 1 := by
  obtain ⟨y, w⟩ := Function.ne_iff.1 x0
  lift y to U using by_contra fun o => w (hx.2.1 y o)
  let B := IsUltrametricDist.ball_openAddSubgroup ℂ_[p] (norm_pos_iff.2 w)
  let f : U →* Multiplicative (ℂ_[p] ⧸ B.1) := .mk' (fun y => .ofAdd (x y)) fun a b => congrArg (fun s : ℂ_[p] => Multiplicative.ofAdd (s : ℂ_[p] ⧸ B.1)) (hx.2.2 _ a.2 _ b.2)
  have := QuotientAddGroup.discreteTopology B.2
  have lc : IsLocallyConstant f := (IsLocallyConstant.iff_continuous (Y := ℂ_[p] ⧸ B.1) _).2 (continuous_quot_mk.comp (hx.1.comp continuous_subtype_val))
  have : Finite f.range := lc.range_finite
  have : NeZero (Monoid.exponent f.range : ℂ_[p]) := ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨φ, q⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity f.range ℂ_[p] (a := f.rangeRestrict y) fun o => by
    simpa [B, IsUltrametricDist.ball_openAddSubgroup] using (QuotientAddGroup.eq_zero_iff _).1 (congrArg Subtype.val o)
  refine ⟨(Units.coeHom _).comp (φ.comp f.rangeRestrict), (lc.desc f.rangeRestrict Subtype.val Subtype.val_injective).comp fun a => (φ a).1, fun o => q (Units.ext (DFunLike.congr_fun o y)), fun z o => ?_⟩
  have : f.rangeRestrict z = 1 := Subtype.ext (congrArg (fun s : ℂ_[p] => Multiplicative.ofAdd (s : ℂ_[p] ⧸ B.1)) o)
  simp [this]
end ProPGrothendieck.SO.P
