import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.BaseChange
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FunctionalEquation.Avatar

noncomputable section
namespace ArtinSoluble.Z.PartialLFunctionIdentity
open Polynomial Filter Function Pointwise

variable {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]} {G G₁ : Subgroup GQ} {χ ψ : GQ → ℂ_[p]} {π π' π₁ π₁' : Form} {S T : Set QPlace}
  {v : QPlace} {a φ φ₁ : GQ}

theorem exists_frob (π : Form) (v) : ∃ φ, IsFrob π.G v φ := by
  obtain ⟨m, d, -⟩ := LocalCoefficients.Loc.WeilGroupRankOne.weil.phi (PadicHeckeCharacter.pt π.K v)
  obtain ⟨n, h⟩ := (LocalCoefficients.Loc.WeilGroupRankOne.weil.mem _ _).1 m
  obtain rfl := d.symm.trans (LocalCoefficients.Loc.WeilGroupRankOne.weil.uniq _ _ _ h)
  exact ⟨_, C.Zeta.ArtinReciprocity.isFrob (F := π.K) h⟩

theorem resDeg_smul (h : ∀ g, a * g * a⁻¹ ∈ G₁ ↔ g ∈ G) (v) : resDeg G₁ (a • v) = resDeg G v := by
  let f := (MulAut.conj a).toMonoidHom
  have hf : Injective f := (MulAut.conj a).injective
  have m (H : Subgroup GQ) (g) : g ∈ H.map f ↔ a⁻¹ * g * a ∈ H := Subgroup.mem_map_equiv
  have hD : v.D.map f = (a • v).D := by ext; rw [m, QPlace.mem_D_smul]
  have hI : v.I.map f = (a • v).I := by ext; rw [m, QPlace.mem_I_smul]
  have hG : G.map f = G₁ := by ext; rw [m, ← h]; simp [mul_assoc]
  rw [resDeg, resDeg, ← Subgroup.relIndex_map_map_of_injective _ v.D hf, Subgroup.map_sup, Subgroup.map_inf _ _ _ hf, hD, hI, hG]

theorem frob_smul (h : ∀ g, a * g * a⁻¹ ∈ G₁ ↔ g ∈ G) : IsFrob G v φ → IsFrob G₁ (a • v) (a * φ * a⁻¹) := fun ⟨m, _, f, i⟩ =>
  ⟨(h φ).2 m, _, f.smul a, by rw [resDeg_smul h, conj_pow, QPlace.mem_I_smul]; simpa [mul_assoc] using i⟩

theorem char_pow (c : IsChar G S χ) (m : φ ∈ G) (n : ℕ) : χ (φ ^ n) = χ φ ^ n := by
  induction n with
  | zero => simp [c.2]
  | succ n ih => rw [pow_succ, c.3 _ (pow_mem m n) _ m, ih, pow_succ]

theorem char_frob (c : IsChar G S χ) (u : ∀ i ∈ G, i ∈ v.I → χ i = 1) (le : G₁ ≤ G) (f : IsFrob G v φ) (f₁ : IsFrob G₁ v φ₁) :
    χ φ₁ = χ φ ^ (resDeg G₁ v / resDeg G v) := by
  have : (v.I.subgroupOf v.D).Normal := ⟨fun _ h g => QPlace.conj_mem_I g.2 h⟩
  obtain ⟨x, hx⟩ := v.exists_isFrob
  lift x to v.D using hx.mem_D
  let q := QuotientGroup.mk' (v.I.subgroupOf v.D)
  have hq (a b) : q a = q b ↔ a.1⁻¹ * b.1 ∈ v.I := QuotientGroup.eq
  have key {φ n} : HasDeg v φ n → ∃ y : v.D, y.1 = φ ∧ q x ^ n = q y := fun ⟨y, hy, i⟩ =>
    ⟨⟨φ, by simpa using mul_mem (pow_mem hy.mem_D n) (v.I_le_D i)⟩, rfl, by
      rw [(hq x ⟨y, hy.mem_D⟩).2 (hx.isFrob_iff.1 hy), ← map_pow, hq]; exact i⟩
  have i : (φ ^ (resDeg G₁ v / resDeg G v))⁻¹ * φ₁ ∈ v.I := by
    obtain ⟨y, rfl, e⟩ := key f.2
    obtain ⟨z, rfl, e₁⟩ := key f₁.2
    rw [← Subgroup.coe_pow, ← hq, map_pow, ← e, ← pow_mul, Nat.mul_div_cancel' (resDeg_dvd le v), e₁]
  generalize resDeg G₁ v / resDeg G v = n at i
  have m := mul_mem (inv_mem (pow_mem f.1 n)) (le f₁.1)
  simpa [u _ m i, char_pow c f.1] using c.3 _ (pow_mem f.1 n) _ m

theorem ae_iff {P : QPlace → Prop} : (∀ᶠ v in almostAll, P v) ↔ ∃ n, ∀ v : QPlace, n ≤ v.char → P v := by
  simpa [almostAll, -eventually_comap] using (atTop_basis.comap QPlace.char).eventually_iff (q := P)

theorem ae_smul {P : QPlace → Prop} (h : ∀ᶠ v in almostAll, P v) : ∀ᶠ v in almostAll, ∀ g : GQ, P (g • v) :=
  ae_iff.2 ((ae_iff.1 h).imp fun _ h v le g => h _ (by simpa))

theorem isChar (t : π.IsTwist ι χ π') : IsChar π.G .univ χ := t.alg.elim fun _ h => h.1 ▸ h.2.char

theorem ae_unr (h : π.IsPadicAvatar ι χ) : ∀ᶠ v in almostAll, ∀ i ∈ π.G, i ∈ v.I → χ i = 1 := by
  filter_upwards [h.frob, (eventually_ne_atTop p).comap QPlace.char] with v f n
  obtain ⟨φ, hφ⟩ := exists_frob π v
  refine (h.loc n).1.1 (by_contra fun r => PadicHeckeCharacter.char_ne h.char hφ.1 ?_)
  simpa [Form.H, (h.loc n).2.2 r] using (f φ hφ).symm

theorem ae_val (t : π.IsTwist ι χ π') : ∀ᶠ v in almostAll, ∃ φ z, IsFrob π.G v φ ∧ χ φ = ι z := by
  obtain ⟨α, e, h⟩ := t.alg
  refine h.frob.mono fun v f => (exists_frob α v).imp fun φ hφ => ⟨-(α.euler (α.pl v)).coeff 1, e ▸ hφ, ?_⟩
  rw [map_neg, ← coeff_map, ← Form.H, f φ hφ]; simp [coeff_one]

theorem ae_euler (t : π.IsTwist ι χ π') :
    ∀ᶠ v in almostAll, ∀ φ z, IsFrob π.G v φ → χ φ = ι z → π'.euler (π'.pl v) = (π.euler (π.pl v)).comp (.C z * X) :=
  t.frob.mono fun v f φ z hφ e => Polynomial.map_injective ι ι.injective ((f φ hφ).trans (by simp [Polynomial.map_comp, e, Form.H]))

theorem ae_euler_up (t : π.IsTwist ι χ π') (t₁ : π₁.IsTwist ι χ π₁') (le : π₁.G ≤ π.G) : ∀ᶠ v in almostAll, ∀ φ z, IsFrob π.G v φ → χ φ = ι z →
    π₁'.euler (π₁'.pl v) = (π₁.euler (π₁.pl v)).comp (.C (z ^ (resDeg π₁.G v / resDeg π.G v)) * X) := by
  obtain ⟨α, g, h⟩ := t.alg
  filter_upwards [ae_euler t₁, ae_unr h] with v f u φ z hφ e
  obtain ⟨φ₁, f₁⟩ := exists_frob π₁ v
  exact f _ _ f₁ (by rw [char_frob (isChar t) (g ▸ u) le hφ f₁, e, map_pow])

theorem congr (t : π.IsTwist ι χ π') (e : Set.EqOn χ ψ π.G) : π.IsTwist ι ψ π' :=
  ⟨t.field, t.alg.imp fun _ ⟨g, a⟩ => ⟨g, a.rank, PadicHeckeCharacter.char_congr a.char (g ▸ e), a.frob.mono fun _ h φ f => e (g.le f.1) ▸ h φ f⟩,
    t.frob.mono fun _ h φ f => e f.1 ▸ h φ f⟩

theorem cancel (t : π.IsTwist ι χ π') (t₁ : π.IsTwist ι (χ * ψ) π₁) (h : ∃ α : Form, α.G = π.G ∧ α.IsPadicAvatar ι ψ) : π'.IsTwist ι ψ π₁ := by
  refine ⟨t₁.field.trans t.field.symm, t.field ▸ h, ?_⟩
  filter_upwards [t.frob, t₁.frob] with v a b φ f
  rw [t.field] at f
  simp [a φ f, b φ f, Polynomial.comp_assoc, mul_assoc]

theorem isConj (t : π.IsTwist ι χ π') (t₁ : π₁.IsTwist ι ψ π₁') (c : π.IsConj a π₁) (h : ∀ g ∈ π.G, ψ (a * g * a⁻¹) = χ g) : π'.IsConj a π₁' := by
  refine ⟨t.field ▸ t₁.field ▸ c.field, ?_⟩
  filter_upwards [ae_val t, ae_euler t, ae_smul (ae_euler t₁), c.frob] with v ⟨φ, z, f, e⟩ x y k
  rw [x φ z f e, y a _ z (frob_smul c.field f) ((h φ f.1).trans e), k]

theorem ofRoots_comp (a : Multiset ℂ) (z) : (ofRoots a).comp (.C z * X) = ofRoots (a.map (· * z)) := by
  simp [ofRoots, multiset_prod_comp, mul_assoc]

theorem isBC (t : π.IsTwist ι χ π') (t₁ : π₁.IsTwist ι χ π₁') (c : π.IsBC π₁) : π'.IsBC π₁' := by
  refine ⟨t.field ▸ t₁.field ▸ c.le, ?_⟩
  filter_upwards [ae_val t, ae_euler t, ae_euler_up t t₁ c.le, c.frob] with v ⟨φ, z, f, e⟩ x y ⟨a, k, k₁⟩
  rw [x φ z f e, y φ z f e, k, k₁, ofRoots_comp, ofRoots_comp, t.field, t₁.field]
  exact ⟨_, rfl, by simp [mul_pow]⟩

theorem place_eq_iff_exists_smul₃ {w} : π.pl v = π.pl w ↔ ∃ g ∈ π.G, g • v = w := C.Zeta.place_eq_iff_exists_smul π.K

theorem of_above (le : π₁.G ≤ π.G) {w} : π₁.pl w ∈ π₁.pl '' {w | π.pl w = π.pl v} → ∃ g ∈ π.G, g • v = w := fun ⟨_, a, b⟩ =>
  place_eq_iff_exists_smul₃.1 ((Eq.symm a).trans (place_eq_iff_exists_smul₃.2 ((place_eq_iff_exists_smul₃.1 b).imp fun _ h => ⟨le h.1, h.2⟩)))

theorem wt_mul (g) (h : a ∈ π.G) : π.wt (g * a) = π.wt g :=
  congrArg π.weights (RingHom.ext fun z => congrArg (fun z => Qb.toC (g z)) (h z))

theorem isInd (t : π.IsTwist ι χ π') (t₁ : π₁.IsTwist ι χ π₁') (c : π.IsInd π₁) {k : GQ → ℤ} (hk : ∀ g, ∀ a ∈ π.G, k (g * a) = k g)
    (w : ∀ g, π'.wt g = (π.wt g).image (· + k g)) (w₁ : ∀ g, π₁'.wt g = (π₁.wt g).image (· + k g)) : π'.IsInd π₁' := by
  refine ⟨t.field ▸ t₁.field ▸ c.le, ?_, fun g n => ?_⟩
  · filter_upwards [ae_val t, ae_euler t, ae_smul (ae_euler_up t t₁ c.le), c.frob] with v ⟨φ, z, f, e⟩ x y ⟨s, b, k⟩
    refine ⟨s, ?_, ?_⟩
    · rw [Set.BijOn, Set.SurjOn, Set.image_subset_iff] at b ⊢
      simpa only [Set.MapsTo, Set.InjOn, Set.preimage, Set.mem_image, place_eq_iff_exists_smul₃, t.field, t₁.field] using b
    rw [x φ z f e, k, Polynomial.prod_comp, t.field, t₁.field]
    refine Finset.prod_congr rfl fun u hu => ?_
    obtain ⟨g, hg, rfl⟩ := of_above c.le (b.1 hu)
    have m := (isChar t).3
    rw [y g _ z (frob_smul (fun _ => by rw [mul_mem_cancel_right (inv_mem hg), mul_mem_cancel_left hg]) f) (by
      rw [m _ (mul_mem hg f.1) _ (inv_mem hg), mul_comm, ← m _ (inv_mem hg) _ (mul_mem hg f.1), inv_mul_cancel_left, e])]
    simp [Polynomial.comp_assoc, mul_pow]
  · simp only [w, w₁, Finset.image_add_right, Finset.mem_preimage, c.wt, t.field]
    exact exists_congr fun a => and_congr_right fun h => by rw [hk g a h]

theorem card_wt (π : Form) (g) : (π.wt g).card = π.N := by
  obtain ⟨P, h⟩ := π.exists_isCusp
  have this (σ) : (P.inf σ).card = π.f.n := UnitaryWhittaker.Im.card_inf P σ
  simp only [h.inf, Multiset.card_map] at this
  exact this _

theorem rank_ind (c : π.IsInd π₁) (d : ∀ w, (π.euler w).natDegree ≤ π.N) (d₁ : ∀ᶠ v in almostAll, (π₁.euler (π₁.pl v)).coeff π₁.N ≠ 0) :
    π₁.G.relIndex π.G * π₁.N ≤ π.N := by
  obtain ⟨n, hn⟩ := ae_iff.1 (c.frob.and (ae_smul d₁))
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (PadicHeckeCharacter.open_grp (K := π₁.K)) π₁.G.one_mem
  obtain ⟨v, lt, i, f⟩ := GQ.chebotarev (U := U.toSubgroup) U.isOpen 1 n
  obtain ⟨φ, hφ⟩ := v.exists_isFrob
  have sp : v.D ≤ U.toSubgroup := fun g hg => by
    obtain ⟨k, j, hj, h⟩ := hφ.generates (U := U.toSubgroup) U.isOpen hg
    exact (mul_mem_cancel_left (inv_mem (mul_mem (pow_mem (by simpa using f φ hφ) k) (i v rfl hj)))).1 (QuotientGroup.eq.1 h.symm)
  obtain ⟨⟨s, b, e⟩, nz⟩ := hn v lt.le
  replace nz (w) (h : w ∈ s) : (π₁.euler (π₁.pl w)).coeff π₁.N ≠ 0 := (of_above c.le (b.1 h)).elim fun g k => k.2 ▸ nz g
  choose r m hr using fun g : π.G => b.2.2 ⟨g.1⁻¹ • v, place_eq_iff_exists_smul₃.2 ⟨g, g.2, smul_inv_smul _ _⟩, rfl⟩
  have inj (x y) (e : r x = r y) : x.1⁻¹ * y.1 ∈ π₁.G := by
    obtain ⟨g, hg, e⟩ := place_eq_iff_exists_smul₃.1 ((hr x).symm.trans (e ▸ hr y))
    have : (y.1 * g * x.1⁻¹) • v = v := by rw [mul_smul, mul_smul, e, smul_inv_smul]
    simpa [mul_assoc] using π₁.G.mul_mem (hU (U.isNormal'.conj_mem' _ (sp (QPlace.mem_D.2 this)) x)) (inv_mem hg)
  have : π₁.G.relIndex π.G ≤ Nat.card s := Nat.card_le_card_of_injective (fun x => ⟨r x.out, m _⟩) fun x y e =>
    Quotient.out_equiv_out.1 (QuotientGroup.leftRel_apply.2 (inj _ _ (congrArg Subtype.val e)))
  refine (Nat.mul_le_mul_right _ this).trans (le_trans ?_ (d (π.pl v)))
  simp only [e, ← expand_eq_comp_X_pow, Nat.card_eq_finsetCard]
  have pos (w) := Nat.div_pos (Nat.le_of_dvd (π₁.resDeg_ne_zero w).bot_lt (resDeg_dvd c.le w)) (π.resDeg_ne_zero w).bot_lt
  rw [natDegree_prod _ _ fun w h => (expand_ne_zero (pos w)).2 fun z => nz w h (by rw [z]; rfl)]
  exact Finset.card_nsmul_le_sum _ _ _ fun w h => by
    rw [natDegree_expand]; exact (le_natDegree_of_ne_zero (nz w h)).trans (Nat.le_mul_of_pos_right _ (pos w))

theorem per_ind {M : Type} [CommMonoid M] (f : ℤ → M) (c : π.IsInd π₁) (r : π₁.G.relIndex π.G * π₁.N ≤ π.N) :
    ∏ᶠ σ : GQ ⧸ π₁.G, ∏ k ∈ π₁.wt σ.out, f k = ∏ᶠ σ : GQ ⧸ π.G, ∏ k ∈ π.wt σ.out, f k := by
  have := π₁.G.quotient_finite_of_isOpen (PadicHeckeCharacter.open_grp (K := π₁.K))
  have := π₁.G.finiteIndex_of_finite_quotient
  have := Subgroup.finiteIndex_of_le c.le
  have := Fintype.ofFinite (GQ ⧸ π.G)
  have := Fintype.ofFinite (π.G ⧸ π₁.G.subgroupOf π.G)
  have e (g) : (π.wt g).val = ∑ h : π.G ⧸ π₁.G.subgroupOf π.G, (π₁.wt (g * h.out)).val := by
    refine Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset (π.wt g).2).2 fun k hk => ?_)
      (by simpa [card_wt, Subgroup.relIndex, Subgroup.index] using r)
    obtain ⟨h, m, hk⟩ := (c.wt g k).1 hk
    obtain ⟨a, e⟩ := QuotientGroup.mk_out_eq_mul (π₁.G.subgroupOf π.G) ⟨h, m⟩
    exact Multiset.mem_sum.2 ⟨QuotientGroup.mk ⟨h, m⟩, Finset.mem_univ _, by rw [e, Subgroup.coe_mul, ← mul_assoc, wt_mul (a := a.1.1) _ a.2]; exact hk⟩
  rw [← finprod_eq_of_bijective (f := fun x => ∏ k ∈ π₁.wt (x.1.out * x.2.out), f k) _ (Subgroup.quotientEquivProdOfLE c.le).symm.bijective]
  · simp only [finprod_eq_prod_of_fintype, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun σ _ => ?_
    rw [Finset.prod_eq_multiset_prod (π.wt _), e, ← Multiset.coe_mapAddMonoidHom, map_sum, Multiset.prod_sum]; rfl
  · rintro ⟨σ, h⟩
    obtain ⟨a, e⟩ := QuotientGroup.mk_out_eq_mul π₁.G (σ.out * h.out)
    rw [show (Subgroup.quotientEquivProdOfLE c.le).symm (σ, h) = QuotientGroup.mk (σ.out * h.out) from
      congrArg (fun h => (Subgroup.quotientEquivProdOfLE c.le).symm (σ, h)) h.out_eq.symm, e, wt_mul _ a.2]

theorem bracket_eq {F} (h : π.IsBracket S T F) : π.bracket S T = F := by
  obtain ⟨d, c, a⟩ : π.IsBracket S T (π.bracket S T) := Classical.epsilon_spec ⟨F, h⟩
  obtain ⟨d', c', b⟩ := h
  refine AnalyticOnNhd.eq_of_eventuallyEq (z₀ := ((max c c' + 1 : ℝ) : ℂ)) (fun _ _ => d.analyticAt _) (fun _ _ => d'.analyticAt _) ?_
  filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (lt_add_one (max c c')))] with s hs
  obtain ⟨L, h, e⟩ := a s (max_lt_iff.1 hs).1
  obtain ⟨L', h', e'⟩ := b s (max_lt_iff.1 hs).2
  rw [e, e', h.unique h']

theorem q_eq (π : Form) (w : RamanujanSelberg.Pl π.K) : (LocalCorrespondence.lf w).q = w.asIdeal.absNorm :=
  (C.Zeta.TateFactors.localField_q_eq (WeilDeligneTheory.ptV π.K w)).trans (LocalCoefficients.Loc.WeilGroupRankOne.weil.phi _).2.2.2

theorem residueCard_place_eq_char_pow_resDeg (π : Form) (v) : (LocalCorrespondence.lf (π.pl v)).q = v.char ^ resDeg π.G v := (q_eq π _).trans (C.Zeta.FunctionalEquation₂.absNorm_eq (F := π.K) (v := v))

theorem isBracket_insert {F} (h : π.IsBracket S T F) (hS : IsFinitePlaceSet π.G S) (hv : v ∉ S) (z : (π.euler (π.pl v)).coeff 0 = 1) :
    π.IsBracket (S ∪ primeOf π.G v) T fun s => (π.euler (π.pl v)).eval (((LocalCorrespondence.lf (π.pl v)).q : ℂ) ^ (-s)) * F s := by
  classical
  obtain ⟨d, c, h⟩ := h
  have e : π.pl '' primeOf π.G v = {π.pl v} := Set.eq_singleton_iff_unique_mem.2
    ⟨⟨v, place_eq_iff_exists_smul₃.1 rfl, rfl⟩, Set.forall_mem_image.2 fun _ m => (place_eq_iff_exists_smul₃.2 m).symm⟩
  have n : π.pl v ∉ π.pl '' S := fun ⟨w, m, q⟩ => (place_eq_iff_exists_smul₃.1 q).elim fun g k => hv (k.2 ▸ hS.stable g k.1 w m)
  rw [Form.IsBracket, Set.image_union, e]
  generalize π.pl v = u, π.pl '' S = U at n h z
  have q : (1 : ℝ) < (LocalCorrespondence.lf u).q := q_eq π u ▸ C.Zeta.TateFactors.one_lt_abs u
  have q0 : 0 < (LocalCorrespondence.lf u).q := Nat.cast_pos.1 (one_pos.trans q)
  obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff.1 ((π.euler u).continuousAt.eventually_ne (x := 0) (y := 0) (by simp [← coeff_zero_eq_eval_zero, z]))
  refine ⟨((π.euler u).differentiable.comp (differentiable_neg.const_cpow (.inl (Nat.cast_ne_zero.2 q0.ne')))).mul d,
    max c (-Real.logb (LocalCorrespondence.lf u).q r), fun s hs => ?_⟩
  obtain ⟨L, hL, e⟩ := h s (max_lt_iff.1 hs).1
  let f (w) := (π.euler w).eval (((LocalCorrespondence.lf w).q : ℂ) ^ (-s))
  have ne : f u ≠ 0 := hr (by
    rw [dist_zero_right, Complex.norm_natCast_cpow_of_pos q0, ← Real.lt_logb_iff_rpow_lt q r0]; exact neg_lt.1 (max_lt_iff.1 hs).2)
  refine ⟨f u * L, (hasProd_subtype_iff_mulIndicator (f := f⁻¹) (s := (U ∪ {u})ᶜ)).2 (((hasProd_ite_eq u (f u)).mul
    ((hasProd_subtype_iff_mulIndicator (f := f⁻¹) (s := Uᶜ)).1 hL)).congr_fun fun w => ?_), by rw [e, mul_assoc]⟩
  by_cases k : w = u <;> simp [Set.mulIndicator, k, n, ne]

theorem bracket_conj (h : ∀ g, a * g * a⁻¹ ∈ π₁.G ↔ g ∈ π.G) (eu : ∀ v, π₁.euler (π₁.pl (a • v)) = π.euler (π.pl v)) :
    π₁.bracket (a • S) ∅ = π.bracket S ∅ := by
  have onto (π : Form) : Surjective π.pl := fun v => ⟨⟨_, (WeilDeligneTheory.ptV π.K v).max⟩, IsDedekindDomain.HeightOneSpectrum.ext (WeilDeligneTheory.ptV π.K v).ov⟩
  have k (v w) : π₁.pl (a • v) = π₁.pl (a • w) ↔ π.pl v = π.pl w := by
    rw [place_eq_iff_exists_smul₃, place_eq_iff_exists_smul₃, (MulAut.conj a).surjective.exists]; simp [h, mul_smul]
  obtain ⟨e, he⟩ : ∃ e : _ ≃ _, ∀ v, e (π.pl v) = π₁.pl (a • v) := by
    choose r hr using onto π
    exact ⟨.ofBijective (fun w => π₁.pl (a • r w)) ⟨fun _ _ => by simp [k, hr],
      ((onto π₁).comp (MulAction.surjective a)).forall.2 fun v => ⟨π.pl v, (k _ _).2 (hr _)⟩⟩, fun v => (k _ _).2 (hr _)⟩
  have m : ∀ w, w ∉ π.pl '' S ↔ e w ∉ π₁.pl '' (a • S) := (onto π).forall.2 fun v => by
    rw [← Set.image_smul, Set.image_image]; simp only [he, Set.mem_image, k]
  have f : ∀ w, π₁.euler (e w) = π.euler w ∧ (LocalCorrespondence.lf (e w)).q = (LocalCorrespondence.lf w).q := (onto π).forall.2 fun v => by
    rw [he, eu, residueCard_place_eq_char_pow_resDeg, residueCard_place_eq_char_pow_resDeg, resDeg_smul h]; simp
  refine congrArg Classical.epsilon (funext fun F => ?_)
  simp only [Form.IsBracket, Set.image_empty, finprod_mem_empty, ← (e.subtypeEquiv (q := (· ∉ π₁.pl '' (a • S))) m).hasProd_iff, comp_def, Equiv.subtypeEquiv_apply, f]

theorem finite_of_zero {B : Base p} (h : C.IsAlg B G χ 0) : ∃ n, 0 < n ∧ ∀ g ∈ G, χ g ^ n = 1 := by
  obtain ⟨F, _, rfl⟩ := C.Zeta.exists_field (PadicHeckeCharacter.isAlg_iff.1 h).1
  obtain ⟨η, κ, v, al, e⟩ := C.Zeta.TateFactors.exists_hecke h
  have z (τ) : κ τ = 0 := by
    let _ := τ.toAlgebra
    let _ := Qb.toC.toAlgebra
    have : IsScalarTower ℚ Qb ℂ := .of_algebraMap_eq' (Subsingleton.elim _ _)
    let j : Qb →ₐ[F] ℂ := IsAlgClosed.lift
    let i : Qb →ₐ[ℚ] ℂ := ⟨j.toRingHom, by simp⟩
    exact (congrArg κ (RingHom.ext fun x => ((i.restrictNormal_commutes Qb x).trans (j.commutes x)).symm)).trans (e (i.restrictNormal' Qb))
  obtain ⟨n, n0, hn⟩ := AutomorphicRepresentationsGL.fin_order (η.mul η) fun a => (map_mul η.χ (a, 1) (a, 1)).symm.trans
    ((al _ (mul_one _) fun w => mul_self_pos.2 (a.1 w).ne_zero).trans (by simp [z]))
  have w := (v.mul v).zpow n
  have o : IsPadicAvatar₂ B.ι ((η.mul η).pow n) 1 := ⟨(IsPadicAvatar₂.one (ι := B.ι) (K := F)).char, fun _ _ _ => by
    rw [C.Zeta.TateFactors.loc_pow, zpow_natCast, AutomorphicRepresentationsGL.Hecke.loc_apply, hn]; simp⟩
  exact ⟨2 * n, by omega, fun g m => by simpa [pow_mul, sq] using w.eqOn o g m⟩

end ArtinSoluble.Z.PartialLFunctionIdentity
