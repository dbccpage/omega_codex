import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Affine.Monic.Balls
noncomputable section
namespace ArtinAllFields.Kron.MonicAffineCocycles
open NumberField Topology
open ArtinSoluble.Z.K (Af Pl idem box)
open ArtinSoluble.Z.K.Ad (ev val ev_ext ev_idem val_eq val_alg)
variable {E k : Type} [Field E] [NumberField E] [Field k] {p : ℕ} [CharP k p] {P : Set (Pl E)} {v : Pl E} {e y : Af E} {μ : Set (Af E) → k}

theorem sum_periodic {Q : Type} [AddCommGroup Q] [Fintype Q] {f : Q → k} {t : Q} {c : k} (h : ∀ q, c * f (q + t) = f q)
    (d : p ∣ addOrderOf t) : ∑ q, f q = 0 := by
  classical
  by_contra ne
  obtain rfl : c = 1 := (mul_eq_right₀ ne).1 (by
    rw [Finset.mul_sum]; exact (Fintype.sum_equiv (Equiv.addRight t) _ _ fun q => (h q).symm).symm)
  have per : f.Periodic t := by simpa using h
  refine ne ((Fintype.sum_fiberwise' (QuotientAddGroup.mk (s := AddSubgroup.zmultiples t)) per.lift).symm.trans
    (Finset.sum_eq_zero fun j _ => ?_))
  have : Nat.card {q : Q // (q : Q ⧸ AddSubgroup.zmultiples t) = j} = _ := 
    (Nat.card_congr (QuotientAddGroup.preimageMkEquivAddSubgroupProdSet _ {j})).trans (Nat.card_prod _ _)
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, this, Nat.card_zmultiples, nsmul_eq_mul,
    (CharP.cast_eq_zero_iff k p _).2 (d.mul_right _), zero_mul]

theorem exists_gen {R : Type} [CommRing R] [IsDedekindDomain R] [Fintype (ClassGroup R)] [Module.Free ℤ R] [Module.Finite ℤ R]
    {v : IsDedekindDomain.HeightOneSpectrum R} {a : R} (ha : a ∉ v.asIdeal) :
    ∃ u : R, u ≠ 0 ∧ (∀ w : IsDedekindDomain.HeightOneSpectrum R, u ∈ w.asIdeal ↔ w = v) ∧ a ∣ u - 1 := by
  have nz := mem_nonZeroDivisors_of_ne_zero v.ne_bot
  obtain ⟨u, hu⟩ := (ClassGroup.mk0_eq_one_iff (pow_mem nz (Fintype.card (ClassGroup R)))).1
    (by rw [← SubmonoidClass.mk_pow _ nz, map_pow, pow_card_eq_one])
  change _ = Ideal.span {u} at hu
  have mem (I : Ideal R) (hI : I.IsPrime) : u ∈ I ↔ I = v.asIdeal := by
    rw [← Ideal.span_singleton_le_iff_mem, ← hu, hI.pow_le_iff Fintype.card_ne_zero]
    exact ⟨fun h => (v.isMaximal.eq_of_le hI.ne_top h).symm, fun h => h.ge⟩
  have u0 : u ≠ 0 := fun z => v.ne_bot ((mem ⊥ inferInstance).1 z).symm
  have : Finite (R ⧸ Ideal.span {a}) := Ideal.finiteQuotientOfFreeOfNeBot _ 
    fun z => ha (Ideal.span_singleton_eq_bot.1 z ▸ zero_mem _)
  have un : IsUnit (Ideal.Quotient.mk (Ideal.span {a}) u) := by
    by_contra n
    obtain ⟨I, _, m⟩ := exists_max_ideal_of_mem_nonunits n
    exact ha ((mem (I.comap (Ideal.Quotient.mk _)) inferInstance).1 m ▸ by simp)
  obtain ⟨n, n0, hn⟩ := (isOfFinOrder_of_finite un.unit).exists_pow_eq_one
  refine ⟨u ^ n, pow_ne_zero _ u0, fun w => ?_, Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 ?_)⟩
  · rw [w.isPrime.pow_mem_iff_mem n n0, mem _ w.isPrime, IsDedekindDomain.HeightOneSpectrum.ext_iff]
  · simpa using congrArg Units.val hn

theorem exists_dil (hv : v ∉ P) (he : IsUnit e) (hy : ev v y = 0) : ∃ u : Eˣ, ∃ g, sp P u.1⁻¹ u = g ∧ IsUnit g ∧ IsUnit (g - 1) ∧
    (∀ w ≠ v, val w g = 1) ∧ val v g < 1 ∧ (g - 1) * y ∈ lat e := by
  obtain ⟨a, ha, m⟩ := ArtinSoluble.Z.K.Ad.exists_smul_mem (w := v) (U := {z : Unit → Af E | z () ∈ lat e})
    (((isTest_lat he).isOpen.preimage (continuous_apply ())).mem_nhds (lat e).zero_mem) (u := fun _ => y) fun _ => hy
  obtain ⟨u, u0, mem, d⟩ := exists_gen ha
  have u0 : (u : E) ≠ 0 := by simpa using u0
  have lt (w : Pl E) : w.valuation E u < 1 ↔ w = v := (w.valuation_lt_one_iff_mem u).trans (mem w)
  have one (w : Pl E) (h : w ≠ v) : w.valuation E u = 1 := (w.valuation_le_one u).eq_of_not_lt ((lt w).not.2 h)
  have le (w : Pl E) : w.valuation E (u - 1) ≤ w.valuation E a := ArtinSoluble.Z.K.Ad.v_dvd d
  generalize (u : E) = u at u0 lt one le
  have u1 : u ≠ 1 := fun z => by simpa [z] using lt v
  have sub : sp P u⁻¹ u - 1 = sp P (u⁻¹ - 1) (u - 1) := by rw [← piecewiseAdele_sub, piecewiseAdele_self, map_one]
  refine ⟨.mk0 u u0, sp P u⁻¹ u, rfl, isUnit_piecewiseAdele (inv_ne_zero u0) u0,
    sub ▸ isUnit_piecewiseAdele (by simpa [sub_eq_zero]) (sub_ne_zero.2 u1), fun w h => ?_, by simp [val_piecewiseAdele, hv, lt], fun w => le_trans ?_ (m w)⟩
  · by_cases k : w ∈ P <;> simp [val_piecewiseAdele, k, one w h]
  rw [Pi.smul_apply, ArtinSoluble.Z.K.Ad.smul_eq, map_mul, map_mul, val_alg, sub, val_piecewiseAdele]
  refine mul_le_mul' (le_trans ?_ (le w)) le_rfl
  split_ifs with k
  · rw [show u⁻¹ - 1 = -(u - 1) / u by field_simp; ring, map_div₀, Valuation.map_neg, one w (ne_of_mem_of_not_mem k hv), div_one]
  · rfl

theorem exists_inv {n : ℕ} (n0 : n ≠ 0) : ∃ T : Finset (Pl E), ∀ y, (∀ w ∈ T, ev w y ≠ 0) →
    ∃ z, y * z ∈ ball (algebraMap E (Af E) (n : E)) 1 := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : Finset (Pl E), ∀ w ∉ T, 1 ≤ w.valuation E n :=
    ⟨(Ideal.finite_factors (I := Ideal.span {(n : 𝓞 E)}) (by simpa)).toFinset, fun w h => not_lt.1 fun l => h (by simpa using val_nat_lt.1 l)⟩
  refine ⟨T, fun y h => ?_⟩
  obtain ⟨z, hz⟩ : ∃ z : Af E, ∀ w, ev w z = if w ∈ T then (ev w y)⁻¹ else 0 :=
    ⟨⟨fun w => if w ∈ T then (ev w y)⁻¹ else 0, T.eventually_cofinite_notMem.mono fun w h => by simp [h]⟩, fun _ => rfl⟩
  refine ⟨z, mem_ball.2 (mem_lat.2 fun w => ?_)⟩
  rw [val_alg]
  by_cases k : w ∈ T
  · simp [val_eq, hz, k, h w k]
  · simpa [val_eq, hz, k] using hT w k

variable (W : Wild p P) (dist : IsDist (punct P) μ)
  (eqv : ∀ u : Eˣ, ∃ c, ∀ U, IsTest (punct P) U → c * μ ((sp P u.1⁻¹ u * ·) '' U) = μ U)
include W dist eqv

theorem ball_null (hv : v ∉ P) (he : IsUnit e) (hy : ev v y = 0) (sub : ball e y ⊆ punct P)
    (null : ∀ V, IsTest (ball e y) V → (∀ x ∈ V, ev v x ≠ 0) → μ V = 0) : μ (ball e y) = 0 := by
  obtain ⟨w, hw, big⟩ : ∃ w ∈ P, val w e < val w y := by
    by_contra! h
    refine (sub (a := idem Pᶜ * y) fun w => ?_).1 (by simp [← mul_assoc])
    by_cases k : w ∈ P
    · simpa [val_eq, ev_idem, k] using h w k
    · simp [val_eq, ev_idem, k]
  obtain ⟨u, g, hg, ug, ug', one, lt, mem⟩ := exists_dil hv he hy
  obtain ⟨c, hc⟩ := eqv u
  rw [hg] at hc
  have int (w) : val w g ≤ 1 := (eq_or_ne w v).elim (· ▸ lt.le) fun h => (one w h).le
  have ue := ug'.mul he
  have le : (g - 1) * e ∈ lat e := fun w => by
    rw [map_mul]; exact mul_le_of_le_one_left' ((val w).map_sub_le (int w) (map_one _).le)
  obtain ⟨Q, _, _, π, f, surj, ord, hf, sum⟩ := partition W.prime dist he ue le sub
  refine sum.trans (sum_periodic (c := c) (surj.forall.2 fun t => ?_) (ord ⟨_, mem⟩ w (W.lt w hw) (by
    simpa only [map_mul] using mul_lt_mul_of_pos_left big (val_pos ug'))))
  have eq : ball ((g - 1) * e) (g * (y + t.1)) = ball ((g - 1) * e) (y + (t + ⟨_, mem⟩ : lat e).1) := ball_eq fun w => by
    rw [AddSubgroup.coe_add, show ∀ t, g * (y + t) - (y + (t + (g - 1) * y)) = (g - 1) * t from fun t => by ring, map_mul, map_mul]
    exact mul_le_mul' le_rfl (t.2 w)
  have s := eq.subset.trans (ball_subset le (Subtype.prop _))
  rw [← map_add, hf, hf, ← hc _ ((isTest_ball ue _).of_sub ((ball_subset le t.2).trans sub)), mul_ball ug, ← eq,
    ball_split dist ue (ug.mul ue) (fun w => by rw [map_mul]; exact mul_le_of_le_one_left' (int w)) (s.trans sub),
    null _ (((isTest_ball ue _).of_sub s).diff (isTest_ball (ug.mul ue) _).isClopen), add_zero]
  intro x hx
  obtain ⟨_, rfl, n⟩ := ball_diff (S := {v}) (fun w h => by rw [map_mul _ g, one w h, one_mul]) (fun w (h : w = v) => by
    rw [h, map_mul, map_mul, map_mul, Valuation.map_sub_swap, Valuation.map_one_sub_of_lt _ lt, one_mul]
    exact mul_le_mul' le_rfl (by simpa [val_eq, hy] using t.2 v)) hx
  exact n

theorem exists_off (hv : v ∉ P) {U} (t : IsTest (punct P) U) (ne : μ U ≠ 0) :
    ∃ V, IsTest U V ∧ (∀ x ∈ V, ev v x ≠ 0) ∧ μ V ≠ 0 := by
  by_contra! null
  obtain ⟨e, he, sub⟩ := exists_radius t
  refine ne (dist.mem_of_cover t (Q := ⊥) (𝓑 := {B | ∀ y ∈ B, y ∈ U ∧ B = ball e y})
    (fun B h B' h' y m => ⟨(h y m.1).1, by rw [(h y m.1).2, (h' y m.2).2, Set.inter_self]⟩) (fun B h => ?_)
    fun y m => ⟨ball e y, fun z hz => ⟨sub y m hz, (ball_eq hz).symm⟩, self_mem_ball, sub y m⟩)
  have tB : IsTest U B := by
    obtain rfl | ⟨y, m⟩ := B.eq_empty_or_nonempty
    · exact .empty
    · rw [(h y m).2]; exact (isTest_ball he y).of_sub (sub y (h y m).1)
  refine ⟨tB.mono t.sub, by_contra fun n => n (null B tB fun y m z => n ?_)⟩
  obtain rfl := (h y m).2
  exact ball_null W dist eqv hv he z (tB.sub.trans t.sub) fun V tV => null V (tV.mono tB.sub)

theorem exists_small (ne : μ (shell p P) ≠ 0) {n : ℕ} (n0 : n ≠ 0) : ∃ (a : E) (B : _), IsTest (punct P) B ∧ μ B ≠ 0 ∧
    ∀ y ∈ B, y * algebraMap E _ a ∈ ball (algebraMap E _ (n : E)) 1 := by
  classical
  have key (T : Finset (Pl E)) : ∃ U, IsTest (shell p P) U ∧ (∀ w ∈ T, ∀ x ∈ U, ev w x ≠ 0) ∧ μ U ≠ 0 := by
    induction T using Finset.induction_on with
    | empty => exact ⟨_, W.isTest.of_sub le_rfl, by simp, ne⟩
    | insert v T _ ih =>
      obtain ⟨U, t, h, ne⟩ := ih
      simp only [Finset.forall_mem_insert]
      by_cases hv : v ∈ P
      · exact ⟨U, t, ⟨fun x m => W.ev_ne (t.sub m).1 hv, h⟩, ne⟩
      obtain ⟨V, tV, h', ne⟩ := exists_off W dist eqv hv (t.mono W.isTest.sub) ne
      exact ⟨V, tV.mono t.sub, ⟨h', fun w hw x m => h w hw x (tV.sub m)⟩, ne⟩
  obtain ⟨T, hT⟩ := exists_inv (E := E) n0
  obtain ⟨U, t, h, ne⟩ := key T
  replace t := t.mono W.isTest.sub
  have op := (isTest_ball ((Nat.cast_ne_zero.2 n0 : (n : E) ≠ 0).isUnit.map (algebraMap E (Af E))) 1).isOpen
  generalize ball (algebraMap E (Af E) (n : E)) 1 = O at op hT ⊢
  by_contra no
  refine ne (dist.mem_of_local t (Q := ⊥) fun y hy => ?_)
  obtain ⟨a, ha⟩ := (ArtinSoluble.Z.K.denseRange_algebraMap (k := E)).exists_mem_open (op.preimage (continuous_const_mul y))
    (hT y fun w k => h w k y hy)
  filter_upwards [eventually_isTest (t.isOpen.mem_nhds hy),
    eventually_isTest ((op.preimage (continuous_mul_const (algebraMap E (Af E) a))).mem_nhds (x := y) ha)] with B b b'
  exact by_contra fun n => no ⟨a, B, b.mono t.sub, n, fun _ m => b'.sub m⟩

end ArtinAllFields.Kron.MonicAffineCocycles
