import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.Divisors.AdeleMultiplication
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part21
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part09.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.Places

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open PowerSeries Filter AbsoluteGrothendieck.ClassGroupPTorsion.C ProPGrothendieck.SurfaceActionLimitTower.A
open AbsoluteGrothendieck.ResiduesAndForms.C.Res (Place IsUnif)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord Dv LL)
variable {k : Type} [Field k] [IsAlgClosed k] {Y : Fn k} {d : Derivation k Y.F Y.F} {K : Dv k Y.F} {V : Place k Y.F} {M : AddSubgroup Y.F} {g m w : Y.F}
theorem exists_neg_le_ord_forall_place (f : Y.F) : ∃ C : ℕ, ∀ V : Place k Y.F, -(C : ℤ) ≤ ord V f := by
  obtain ⟨c, h⟩ := ((ord_finite (k := k) f).image fun V => ord V f).bddBelow
  refine ⟨(-c).toNat, fun V => ?_⟩
  by_cases o : ord V f = 0
  · omega
  · have : c ≤ ord V f := h ⟨V, o, rfl⟩
    omega
theorem isUnif_sub_value_of_ord_derivation_eq (kn : IsDivisorOfDualForm d K) {c : k} (e : HasValueAtPlace₉ V g c) (d0 : d g ≠ 0) (o : ord V (d g) = -K V) : IsUnif V (g - algebraMap k _ c) := by
  rw [show d g = d (g - algebraMap k _ c) by simp] at d0 o
  replace e := (val_lt_one_iff V _).1 e
  generalize g - algebraMap k _ c = b at *
  obtain ⟨u, h⟩ := exists_isUnif_thm V
  have b0 : b ≠ 0 := by rintro rfl; simp at d0
  have q := ord_div V b0 h.1
  have := ord_unif V h
  have := e.resolve_left b0
  refine isUnif_of_ord V (by_contra fun n => ?_)
  have := ord_add_ge V (rk_mul_ge V (.inr (ord_unif V h).ge) (rk_reg kn V (a := b / u) ((mem_iff_ord _ _).2 (by omega))) le_rfl)
    (rk_mul_ge V (a := b / u) (n := 1) (.inr (by omega)) (rk_reg kn V ((mem_iff_ord V u).2 (by omega))) le_rfl)
  rw [← smul_eq_mul, ← smul_eq_mul, ← d.leibniz, mul_div_cancel₀ _ h.1] at this
  have := this.resolve_left d0
  omega
theorem pl_place_valuationSubring (V : Place k Y.F) : IsPlaceTrivialOnConstants k V.1 := place_of_ne_top_of_isAlgClosed V.2.2 V.2.1
theorem value_ne_zero_iff_ord_eq_zero {c : k} (e : HasValueAtPlace₉ V g c) : c ≠ 0 ↔ g ≠ 0 ∧ ord V g = 0 := by
  have := (mem_iff_ord _ _).1 (mem_place_of_valuation_sub_lt_one₃ (pl_place_valuationSubring V) e)
  rw [show g ≠ 0 ∧ ord V g = 0 ↔ ¬ V.1.valuation g < 1 by rw [val_lt_one_iff, not_or]; exact and_congr_right fun _ => by omega]
  exact not_congr ⟨fun o => by simpa [o, HasValueAtPlace₉] using e, fun o => place_residue_unique (pl_place_valuationSubring V) e (by simpa using o)⟩
theorem ev_of_ev_mul_of_ne_zero {c c' : k} (e : HasValueAtPlace₉ V g c) (c0 : c ≠ 0) (e' : HasValueAtPlace₉ V (g * w) (c * c')) : HasValueAtPlace₉ V w c' := by
  obtain ⟨g0, o⟩ := (value_ne_zero_iff_ord_eq_zero e).1 c0
  obtain ⟨b, h⟩ := exists_value_thm V (show w ∈ V.1 by
    rw [← inv_mul_cancel_left₀ g0 w]; exact mul_mem ((mem_iff_ord _ _).2 (by rw [ord_inv]; omega)) (mem_place_of_valuation_sub_lt_one₃ (pl_place_valuationSubring V) e'))
  rwa [mul_left_cancel₀ c0 (place_residue_unique (pl_place_valuationSubring V) e' (place_valuation_mul_sub_lt_one (pl_place_valuationSubring V) e h))]
def memberOrderBound (d : Derivation k Y.F Y.F) (K : Dv k Y.F) (A q : ℕ) (m g w : Y.F) : Prop := ∀ V, w ≠ 0 → -(q * K V) ≤ ord V (m ^ q * (d g / m) ^ A * w) ∧
  (ord V (m ^ q * (d g / m) ^ A * w) ≤ -(q * K V) → ord V m = -K V ∧ ord V (d g) = -K V)
theorem eventually_memberOrderBound {p : ℕ} (hp : 1 < p) (m0 : m ≠ 0) (d0 : d g ≠ 0) (h : ∀ V, -K V ≤ ord V m ∧ (ord V m = -K V → -K V ≤ ord V (d g) ∧ (ord V (d g) = -K V → w ∈ V.1))) :
    ∀ᶠ A in atTop, ∀ᶠ a in atTop, memberOrderBound d K A (p ^ a) m g w := by
  obtain ⟨C, hC⟩ := exists_neg_le_ord_forall_place w
  obtain ⟨B, hB⟩ := exists_neg_le_ord_forall_place (d g / m)
  refine (eventually_gt_atTop C).mono fun A l => ((tendsto_pow_atTop_atTop_of_one_lt hp).eventually_gt_atTop (A * B + C)).mono fun a l' V w0 => ?_
  generalize p ^ a = q at l'
  have q0 := div_ne_zero d0 m0
  rw [ord_mul V (mul_ne_zero (pow_ne_zero _ m0) (pow_ne_zero _ q0)) w0, ord_mul V (pow_ne_zero _ m0) (pow_ne_zero _ q0), ord_pow, ord_pow]
  have c := hC V
  have b := mul_le_mul_of_nonneg_left (hB V) (Int.natCast_nonneg A)
  have e := ord_div V d0 m0
  obtain ⟨h1, h2⟩ := h V
  zify at l l'
  rcases h1.eq_or_lt with h1 | h1
  · obtain ⟨h2, h3⟩ := h2 h1.symm
    rcases h2.eq_or_lt with h2 | h2
    · have := (mem_iff_ord _ _).1 (h3 h2.symm)
      rw [e, ← h1, ← h2]
      exact ⟨by linarith, fun _ => ⟨rfl, rfl⟩⟩
    · have := mul_le_mul_of_nonneg_left (show 1 ≤ ord V (d g / m) by omega) (Int.natCast_nonneg A)
      rw [← h1]
      exact ⟨by linarith, fun _ => by linarith⟩
  · have := mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt h1) (Int.natCast_nonneg q)
    exact ⟨by linarith, fun _ => by linarith⟩
omit [IsAlgClosed k] in
theorem exists_conjugate_powerSeries_expansion {β : Y.F ≃+* Y.F} {σ : k ≃+* k} (s : IsSemilinearOver β σ) {t : Y.F →ₐ[k] Y.F⟦X⟧} (h : IsDiagonalExpansion g t) (e : β g = g) : ∃ t' : Y.F →ₐ[k] Y.F⟦X⟧, IsDiagonalExpansion g t' ∧ ∀ a i, coeff i (t' (β a)) = β (coeff i (t a)) := by
  let t' : Y.F →ₐ[k] Y.F⟦X⟧ := ⟨(PowerSeries.map β.toRingHom).comp (t.toRingHom.comp β.symm.toRingHom), σ.surjective.forall.2 fun c => by
    show PowerSeries.map β.toRingHom (t (β.symm (algebraMap k _ (σ c)))) = _
    rw [← s, β.symm_apply_apply, t.commutes, PowerSeries.algebraMap_apply, map_C, PowerSeries.algebraMap_apply]
    exact congrArg _ (s c)⟩
  have q (a) : t' (β a) = PowerSeries.map β.toRingHom (t a) := congrArg (fun x => PowerSeries.map β.toRingHom (t x)) (β.symm_apply_apply a)
  refine ⟨t', ⟨β.surjective.forall.2 fun a => ?_, ?_⟩, fun a i => by rw [q, coeff_map]; rfl⟩
  · rw [q, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, h.1]; rfl
  · rw [← e, q, h.2, map_add, map_C, map_X]; rfl
theorem fixedSectionPowerIsForm_of (hs : HS) (_ : OperatorOnForms) (_ : CurvePullbackStatement) (vb : RatiosAndCoordinates) (jt : EqualJets) (cb : CoveringAuxiliaryStatement) : FixedSectionPowerIsForm := by
  intro p hp k _ _ _ Y d x dx γ t₀ K ig ty kn hk M va
  obtain ⟨fM, -, vb⟩ := vb p k Y d x dx γ t₀ K ig ty kn M va
  obtain ⟨J₀, jt⟩ := jt p k Y d x dx γ t₀ K ig ty kn M va
  replace cb := cb p k Y d x dx γ t₀ K ig ty kn M va
  replace hs (g) (d0 : d g ≠ 0) := hs p k Y ((d g)⁻¹ • d) g (inv_mul_cancel₀ d0)
  have uq {g} (d0 : d g ≠ 0) {t t' : Y.F →ₐ[k] Y.F⟦X⟧} (h : IsDiagonalExpansion g t) (h' : IsDiagonalExpansion g t') : t = t' := ((hs g d0).2.2.2.1 Y.F).1 t t' (fun a => (h.1 a).trans (h'.1 a).symm) (h.2.trans h'.2.symm)
  have mK : ∀ m ∈ M, ∀ V, m = 0 ∨ -K V ≤ ord V m := fun m o V => (va.1 o).1.imp_right (· V)
  have rg {m g V} (m0 : m ≠ 0) (o : g * m ∈ M) (e : ord V m = -K V) : g ∈ V.1 := by
    rw [← mul_inv_cancel_right₀ m0 g]
    exact rk_mem V (rk_mul_ge V (mK _ o V) (.inr (ord_inv V m).ge) (by omega))
  refine (eventually_ge_atTop J₀).mono fun J hJ => ?_
  let T : Set (Y.F × Y.F × Y.F) := {z | z.1 ∈ M ∧ z.1 ≠ 0 ∧ d z.2.1 ≠ 0 ∧ z.2.1 * z.1 ∈ M ∧ ∃ g', ∃ t : Y.F →ₐ[k] Y.F⟦X⟧, ∃ i ≤ J, g' * z.1 ∈ M ∧ IsDiagonalExpansion z.2.1 t ∧ z.2.2 = coeff i (t g')}
  have fT : T.Finite := by
    choose! τ hτ using fun g (o : d g ≠ 0) => show ∃ t : Y.F → Y.F⟦X⟧, ∀ t' : Y.F →ₐ[k] Y.F⟦X⟧, IsDiagonalExpansion g t' → ⇑t' = t from let ⟨t, h⟩ := (hs g o).1; ⟨t, fun t' h' => by rw [uq o h h']⟩
    refine (Set.finite_range fun z : M × M × M × Fin (J + 1) => (z.1.1, z.2.1.1 / z.1.1, coeff z.2.2.2.1 (τ (z.2.1.1 / z.1.1) (z.2.2.1.1 / z.1.1)))).subset ?_
    rintro ⟨m, g, _⟩ ⟨a1, a2, a3, a4, g', t, i, a5, a6, a7, rfl⟩
    exact ⟨(⟨m, a1⟩, ⟨_, a4⟩, ⟨_, a6⟩, ⟨i, by omega⟩), by simp only [mul_div_cancel_right₀ _ a2, hτ g a3 t a7]⟩
  refine ((eventually_gt_atTop 0).and ((eventually_all_finite fT).2 fun z ⟨a1, a2, a3, a4, g', t, i, _, a6, a7, e⟩ => eventually_memberOrderBound (K := K) (w := z.2.2) hp.out.one_lt a2 a3 fun V =>
    ⟨(mK _ a1 V).resolve_left a2, fun o => ⟨(rk_reg kn V (rg a2 a4 o)).resolve_left a3, fun o' => let ⟨c, h⟩ := exists_value_thm V (rg a2 a4 o)
      e ▸ (((hs _ a3).2.2.2.2 t a7).2 V c (isUnif_sub_value_of_ord_derivation_eq kn h a3 o') g' (rg a2 a6 o)).1 i⟩⟩)).mono fun A ⟨A0, hA⟩ => ((eventually_all_finite fT).2 hA).mono fun a ha => ?_
  have q0 : p ^ a ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  simp only [pow_add p a]
  generalize p ^ a = q at ha q0
  have sg : ∀ y ∈ MembersFromJets d M J A q, y ≠ 0 → ∃ z ∈ T, z.2.2 ≠ 0 ∧ z.1 ^ q * (d z.2.1 / z.1) ^ A * z.2.2 = y := by
    rintro _ ⟨m, a1, g, g', t, i, a5, a4, a6, a7, rfl⟩ n
    exact ⟨(m, g, _), ⟨a1, fun o : m = 0 => n (by simp [o, q0]), fun o : d g = 0 => n (by simp [o, A0.ne']), a4, g', t, i, a5, a6, a7, rfl⟩, right_ne_zero_of_mul n, rfl⟩
  have lo : ∀ y ∈ MembersFromJets d M J A q, y ≠ 0 → ∀ V, -(q * K V) ≤ ord V y := fun y o n V => let ⟨z, b, c, e⟩ := sg y o n; e ▸ (ha z b V c).1
  refine ⟨fun y o => or_iff_not_imp_left.2 fun n V => by simpa using lo y o n V, fun j h hh hβ => ?_⟩
  have ch (V : Place k Y.F) : ∃ m ∈ M, ∃ g c, ∃ t : Y.F →ₐ[k] Y.F⟦X⟧, ∃ y, m ≠ 0 ∧ d g ≠ 0 ∧ g * m ∈ M ∧ IsDiagonalExpansion g t ∧ ord V m = -K V ∧ IsUnif V (g - algebraMap k _ c) ∧ y ≠ 0 ∧ ord V y = -(q * K V) ∧
      (∀ U, ord U y ≤ -(q * K U) → ord U m = -K U ∧ ord U (d g) = -K U) ∧ y ∈ MembersFromJets d M J A q ∧ y * g ∈ MembersFromJets d M J A q ∧ ∀ m' ∈ M, ∀ i ≤ J, y * coeff i (t (m' / m)) ∈ MembersFromJets d M J A q := by
    obtain ⟨m, a1, m', a2, c, a3, -, u⟩ := vb V V
    have m0 : m ≠ 0 := fun o => by simpa [o, ord_neg, ord_const] using ord_unif V u
    obtain ⟨d0, e⟩ := kn V _ u
    rw [map_sub, d.map_algebraMap, sub_zero] at d0 e
    obtain ⟨t, ht⟩ := (hs _ d0).1
    have a4 : ∀ m' ∈ M, m' / m * m ∈ M := fun m' o => by rwa [div_mul_cancel₀ _ m0]
    have n := div_ne_zero d0 m0
    refine ⟨m, a1, _, c, t, m ^ q * (d (m' / m) / m) ^ A, m0, d0, a4 _ a2, ht, a3, u, by simp [m0, d0], ?_, fun U => ?_, ⟨m, a1, _, 1, t, 0, J.zero_le, a4 _ a2, by simpa, ht, by simp⟩,
      ⟨m, a1, _, _, t, 0, J.zero_le, a4 _ a2, a4 _ a2, ht, by rw [coeff_zero_eq_constantCoeff_apply, ht.1]⟩, fun m'' o i l => ⟨m, a1, _, _, t, i, l, a4 _ a2, a4 _ o, ht, rfl⟩⟩
    · rw [ord_mul V (pow_ne_zero _ m0) (pow_ne_zero _ n), ord_pow, ord_pow, ord_div V d0 m0, a3, e]; ring
    · simpa only [mul_one] using (ha (m, m' / m, 1) ⟨a1, m0, d0, a4 _ a2, 1, t, 0, J.zero_le, by simpa, ht, by simp⟩ U one_ne_zero).2
  have ex : ∀ y ∈ MembersFromJets d M J A q, y ≠ 0 → ∀ V : Place k Y.F, (∀ z ∈ MembersFromJets d M J A q, z / y ∈ V.1) → ord V y = -(q * K V) := fun y o n V l => by
    obtain ⟨-, -, -, -, -, z, -, -, -, -, -, -, z0, e, -, b, -⟩ := ch V
    have := (mem_iff_ord _ _).1 (l z b)
    have := lo y o n V
    have := ord_div V z0 n
    omega
  let _ : MulSemiringAction PUnit Y.F := .compHom _ (1 : PUnit →* RingAut Y.F)
  let Z : CurveTowers.S.CharPTower p := @CurveTowers.S.CharPTower.mk p k Y.F PUnit _ _ _ _ _ _ _ {} _ ⟨fun _ _ _ => rfl⟩ d x
  obtain ⟨P⟩ := exists_place (k := k) (F := Y.F)
  obtain ⟨-, -, g₁, -, -, y₁, -, d1, -, -, -, -, y0, -, -, y1, y2, -⟩ := ch P
  refine CurveTowers.W.exists_section_pow_mem_productSumsSubgroup (Y := Z) CurveTowers.S.s1_holds hp.out hk (((fT.image fun z => z.1 ^ q * (d z.2.1 / z.1) ^ A * z.2.2).insert 0).subset fun y o => or_iff_not_imp_left.2 fun n =>
    (sg y o n).imp fun _ b => ⟨b.1, b.2.2⟩) y2 y1 (fun o : IsAlgebraic k (y₁ * g₁ / y₁) => d1 ?_) fun W w (y : Y.F) o n l => ?_
  · rw [mul_div_cancel_left₀ _ y0] at o
    obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one k g₁ (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible o.isIntegral))
    exact d.map_algebraMap c
  obtain ⟨V, rfl⟩ : ∃ V : Place k Y.F, V.1 = W := ⟨⟨W, place_algebraMap_mem w, w.1⟩, rfl⟩
  have e := ex y o n V l
  refine ⟨?_, fun W' (σ : k ≃+* k) w' l' => ?_⟩
  · show h / y ^ p ^ j ∈ V.1
    rw [div_eq_mul_inv]
    exact rk_mem V (rk_mul_ge V (hh.imp_right (· V)) (.inr (ord_inv V _).ge) (by rw [ord_pow, e, Finsupp.smul_apply, nsmul_eq_mul]; push_cast; linarith))
  obtain ⟨V', rfl⟩ : ∃ V : Place k Y.F, V.1 = W' := ⟨⟨W', place_algebraMap_mem w', w'.1⟩, rfl⟩
  replace l' : ∀ z ∈ MembersFromJets d M J A q, ∀ a, HasValueAtPlace₉ V (z / y) a → HasValueAtPlace₉ V' (z / y) (σ a) := l'
  have e' := ex y o n V' fun z b => let ⟨a, h⟩ := exists_value_thm V (l z b); mem_place_of_valuation_sub_lt_one₃ w' (l' z b a h)
  obtain ⟨m, a1, g, c, t, z, m0, d0, a2, ht, a3, u, z0, a4, a5, a6, a7, a8⟩ := ch V
  obtain ⟨b, hb⟩ := exists_value_thm V (l z a6)
  have b0 : σ b ≠ 0 := (map_ne_zero σ).2 ((value_ne_zero_iff_ord_eq_zero hb).2 ⟨div_ne_zero z0 n, by rw [ord_div V z0 n, a4, e, sub_self]⟩)
  have tr (s) (i : z * s ∈ MembersFromJets d M J A q) (a) (f : HasValueAtPlace₉ V s a) : HasValueAtPlace₉ V' s (σ a) := ev_of_ev_mul_of_ne_zero (l' z a6 b hb) b0 (by
    rw [← map_mul, div_mul_eq_mul_div]; exact l' _ i _ (by rw [← div_mul_eq_mul_div]; exact place_valuation_mul_sub_lt_one w hb f))
  obtain ⟨c1, c2⟩ := a5 V' (by have := ((value_ne_zero_iff_ord_eq_zero (l' z a6 b hb)).1 b0).2; rw [ord_div V' z0 n] at this; omega)
  obtain ⟨β, s1, s2, s3⟩ := jt m a1 g t V V' σ c m0 a2 ht a3 c1 u (isUnif_sub_value_of_ord_derivation_eq kn (tr g a7 c u.2.1) d0 c2) fun m' o i l => tr _ (a8 m' o i (l.trans hJ))
  obtain ⟨ω, r, ac⟩ := cb β σ s1 s2
  obtain ⟨r1, rfl, r2⟩ := hβ β σ ω r ac
  have fy : β y = y := by
    obtain ⟨⟨m, g, _⟩, ⟨a1, m0, d0, a4, g', t, i, -, a6, a7, rfl⟩, -, rfl⟩ := sg y o n
    have f1 : β m = m := by simpa [← map_natCast (algebraMap k Y.F), r1] using ac.2.2 m a1
    have f2 (s) (o : s * m ∈ M) : β s = s := s2 s ⟨_, o, m, a1, (mul_div_cancel_right₀ _ m0).symm⟩
    obtain ⟨t', h1, h2⟩ := exists_conjugate_powerSeries_expansion s1 a7 (f2 g a4)
    simp only [map_mul, map_pow, map_div₀, f1]
    rw [← h2, f2 g' a6, uq d0 h1 a7, ← mul_one (β (d g)), ← ac.2.1, f2 g a4]
  intro a f
  have := (CurveTowers.O.eq_vlt s3 _).2 f
  rwa [map_sub, map_div₀, map_pow, r2, fy, s1] at this
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
