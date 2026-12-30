import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.TestFunctions

noncomputable section
namespace ArtinSoluble.C.Zeta.KoszulCochains
open NumberField IsDedekindDomain WithZero FractionalIdeal
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K]

def dv (I : FractionalIdeal (𝓞 K)⁰ K) : Pl K →₀ ℤ := Finsupp.ofSupportFinite (fun v => count K v I) (finite_factors I)

def lv (x : Kˣ) : Pl K →₀ ℤ := -dv (spanSingleton _ x.1)

theorem val_eq (x : Kˣ) (v : Pl K) : v.valuation K x = exp (lv x v) := by
  obtain ⟨a, b, hb, h⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x.1
  have ha : a ≠ 0 := by rintro rfl; exact x.ne_zero (by simp [← h])
  change _ = exp (-count K v _)
  rw [count_well_defined K v (a := b) (J := Ideal.span {a}) (spanSingleton_ne_zero_iff.2 x.ne_zero)
    (by rw [coeIdeal_span_singleton, spanSingleton_mul_spanSingleton, ← h, div_eq_inv_mul]), ← h, map_div₀,
    v.valuation_of_algebraMap, v.valuation_of_algebraMap, v.intValuation_if_neg ha,
    v.intValuation_if_neg (nonZeroDivisors.ne_zero hb), ← exp_sub]
  congr 1; ring

theorem ord_eq (x : Kˣ) (v : Pl K) : ord v x = -lv x v := by rw [ord, val_eq, log_exp]

@[simp] theorem principalDivisor_mul₄ (x y : Kˣ) : lv (x * y) = lv x + lv y := by
  ext v; apply exp_injective; simp [← val_eq]

@[simp] theorem principalDivisor_one₂ : lv (1 : Kˣ) = 0 := by ext v; apply exp_injective; simp [← val_eq]

@[simp] theorem principalDivisor_inv₂ (x : Kˣ) : lv x⁻¹ = -lv x := eq_neg_of_add_eq_zero_left (by rw [← principalDivisor_mul₄, inv_mul_cancel, principalDivisor_one₂])

@[simp] theorem lv_div_eq_sub (x y : Kˣ) : lv (x / y) = lv x - lv y := by simp [div_eq_mul_inv, sub_eq_add_neg]

@[simp] theorem principalDivisor_zpow (x : Kˣ) (n : ℤ) : lv (x ^ n) = n • lv x := by
  ext v; apply exp_injective; rw [Finsupp.smul_apply, exp_zsmul]; simp [← val_eq]

@[simp] theorem lv_prod_eq_sum {ι : Type} (s : Finset ι) (x : ι → Kˣ) : lv (∏ i ∈ s, x i) = ∑ i ∈ s, lv (x i) := by
  classical induction s using Finset.induction <;> simp [*]

theorem torsion_lv_eq_zero_of_isOfFinOrder {x : Kˣ} (h : IsOfFinOrder x) (v) : lv x v = 0 := by
  obtain ⟨n, hn, h⟩ := isOfFinOrder_iff_zpow_eq_one.1 h
  simpa [hn] using congr(lv $h v)

theorem mem_unitsAt {V : Set (Pl K)} {x : Kˣ} : x ∈ UnitsAt V ↔ ∀ v ∈ V, lv x v = 0 :=
  forall₂_congr fun v _ => by simp [val_eq]

def cl (a : Pl K →₀ ℤ) : ClassGroup (𝓞 K) := a.prod fun v n => cls v ^ n

theorem cl_add (a b : Pl K →₀ ℤ) : cl (a + b) = cl a * cl b := Finsupp.prod_add_index' (by simp) (by simp [zpow_add])

theorem cl_sub (a b : Pl K →₀ ℤ) : cl (a - b) = cl a / cl b := by rw [eq_div_iff_mul_eq', ← cl_add]; simp

theorem cl_single (v : Pl K) (n : ℤ) : cl (.single v n) = cls v ^ n := by simp [cl]

def divisorIdeal₂ (a : Pl K →₀ ℤ) : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  a.prod fun v n => mk0 K ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩ ^ n

theorem classGroup_mk_idealOfDivisor (a : Pl K →₀ ℤ) : ClassGroup.mk K (divisorIdeal₂ a) = cl a := by simp [divisorIdeal₂, cl, cls, map_finsuppProd]

theorem divisor_idealOfDivisor (a : Pl K →₀ ℤ) : dv (divisorIdeal₂ a).1 = a := by
  ext v; rw [← count_finsuppProd K v a]; change count K v _ = _; simp [divisorIdeal₂, Finsupp.prod]

theorem fractionalIdeal_divisor_inj {I J : FractionalIdeal (𝓞 K)⁰ K} (hI : I ≠ 0) (hJ : J ≠ 0) (h : dv I = dv J) : I = J := by
  rw [← finprod_heightOneSpectrum_factorization' K hI, ← finprod_heightOneSpectrum_factorization' K hJ]
  exact finprod_congr fun v => congrArg _ (DFunLike.congr_fun h v)

theorem cl_surj : Function.Surjective (cl (K := K)) := ClassGroup.induction K fun I =>
  ⟨dv I.1, by rw [← classGroup_mk_idealOfDivisor, Units.ext (fractionalIdeal_divisor_inj (divisorIdeal₂ (dv I.1)).ne_zero I.ne_zero (divisor_idealOfDivisor _))]⟩

theorem cl_eq_one {a : Pl K →₀ ℤ} : cl a = 1 ↔ ∃ x, lv x = a := by
  rw [← classGroup_mk_idealOfDivisor, ClassGroup.mk_eq_one_iff, isPrincipal_iff]
  constructor
  · rintro ⟨x, h⟩
    exact ⟨(Units.mk0 x (spanSingleton_ne_zero_iff.1 (h ▸ (divisorIdeal₂ a).ne_zero)))⁻¹, by
      rw [principalDivisor_inv₂, lv, Units.val_mk0, ← h, divisor_idealOfDivisor, neg_neg]⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x⁻¹.1, fractionalIdeal_divisor_inj (divisorIdeal₂ (lv x)).ne_zero (spanSingleton_ne_zero_iff.2 x⁻¹.ne_zero)
      ((divisor_idealOfDivisor _).trans (neg_injective (principalDivisor_inv₂ x)).symm)⟩

theorem cl_mem {D : Set (Pl K)} {a : Pl K →₀ ℤ} :
    cl a ∈ Subgroup.closure (cls '' D) ↔ ∃ x, ∀ v ∉ D, lv x v = a v := by
  constructor
  · intro h
    obtain ⟨b, hb, e⟩ : ∃ b : Pl K →₀ ℤ, (∀ v ∉ D, b v = 0) ∧ cl b = cl a := by
      generalize cl a = c at h
      induction h using Subgroup.closure_induction with
      | mem _ h =>
        obtain ⟨v, hv, rfl⟩ := h
        exact ⟨.single v 1, fun w hw => Finsupp.single_eq_of_ne (by grind), by simp [cl_single]⟩
      | one => exact ⟨0, by simp, by simp [cl]⟩
      | mul _ _ _ _ h h' =>
        obtain ⟨b, hb, rfl⟩ := h; obtain ⟨c, hc, rfl⟩ := h'
        exact ⟨b + c, fun v h => by simp [hb v h, hc v h], cl_add _ _⟩
      | inv _ _ h =>
        obtain ⟨b, hb, rfl⟩ := h
        exact ⟨0 - b, fun v h => by simp [hb v h], by rw [cl_sub]; simp [cl]⟩
    obtain ⟨x, hx⟩ := cl_eq_one.1 (show cl (a - b) = 1 by simp [cl_sub, e])
    exact ⟨x, fun v h => by simp [hx, hb v h]⟩
  · rintro ⟨x, hx⟩
    rw [show cl a = cl (a - lv x) by simp [cl_sub, cl_eq_one.2 ⟨x, rfl⟩]]
    exact prod_mem fun v hv => zpow_mem (Subgroup.subset_closure
      (Set.mem_image_of_mem _ (by by_contra h; simp [hx v h] at hv))) _

theorem exists_prescribed_valuations {T : Set (Pl K)} (hT : T.Finite) (a : Pl K → ℤ) : ∃ x, ∀ v ∈ T, lv x v = a v := by
  have key (n : Pl K → ℕ) : ∃ x, ∀ v ∈ T, lv x v = -n v := by
    choose π hπ using fun v : Pl K => v.intValuation_exists_uniformizer
    obtain ⟨y, hy⟩ := exists_forall_sub_mem_ideal (s := hT.toFinset) (·.asIdeal) (n · + 1) (fun v _ => v.prime)
      (fun v _ w _ h e => h (HeightOneSpectrum.ext e)) fun v => π v ^ n v
    have (v) (h : v ∈ T) : v.valuation K (y : K) = exp (-n v : ℤ) := by
      have e : v.intValuation (π v ^ n v) = exp (-n v : ℤ) := by rw [map_pow, hπ, ← exp_nsmul]; congr 1; simp
      rw [v.valuation_of_algebraMap, ← e]
      refine Valuation.map_eq_of_sub_lt _ (((v.intValuation_le_pow_iff_mem _ _).2 (hy v (by simpa))).trans_lt ?_)
      rw [e, exp_lt_exp]; omega
    by_cases h0 : (y : K) = 0
    · exact ⟨1, fun v h => absurd (this v h).symm (by rw [h0, _root_.map_zero]; exact exp_ne_zero)⟩
    · exact ⟨.mk0 _ h0, fun v h => exp_injective (by rw [← val_eq]; exact this v h)⟩
  obtain ⟨x, hx⟩ := key fun v => (-a v).toNat
  obtain ⟨y, hy⟩ := key fun v => (a v).toNat
  exact ⟨x / y, fun v h => by rw [lv_div_eq_sub, Finsupp.sub_apply, hx v h, hy v h]; omega⟩

theorem exists_nat (a : Pl K →₀ ℤ) : ∃ M : ℕ, 0 < M ∧ ∀ v : Pl K, v.valuation K M ≤ exp (a v) := by
  refine ⟨∏ v ∈ a.support, v.asIdeal.absNorm ^ (-a v).toNat, Finset.prod_pos fun v _ =>
    pow_pos (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot)) _, fun v => ?_⟩
  rw [← map_natCast (algebraMap (𝓞 K) K), v.valuation_of_algebraMap]
  by_cases h : a v = 0
  · rw [h]; exact v.intValuation_le_one _
  refine ((v.intValuation_le_pow_iff_mem _ (-a v).toNat).2 ?_).trans (exp_le_exp.2 (by omega))
  push_cast
  exact Ideal.prod_mem _ (Finsupp.mem_support_iff.2 h) (Ideal.pow_mem_pow (Ideal.absNorm_mem _) _)

structure Reps (Cn D : Set (Pl K)) (R : Finset (Pl K →₀ ℤ)) : Prop where
  prime : ∀ a ∈ R, ∀ v ∈ Cn ∪ D, a v = 0
  inj : ∀ a ∈ R, ∀ b ∈ R, ∀ x, (∀ v ∉ D, lv x v = a v - b v) → a = b
  surj : ∀ b : Pl K →₀ ℤ, ∃ a ∈ R, ∃ x, ∀ v ∉ D, lv x v = a v - b v

variable {Cn D : Set (Pl K)} {R : Finset (Pl K →₀ ℤ)}

theorem exists_reps (h : (Cn ∪ D).Finite) : ∃ R, Reps Cn D R ∧ R.card = classNo D := by
  classical
  set H := Subgroup.closure (cls '' D)
  have e (a b) : (cl a : _ ⧸ H) = cl b ↔ ∃ x, ∀ v ∉ D, lv x v = a v - b v := by
    rw [QuotientGroup.eq_iff_div_mem, ← cl_sub]; exact cl_mem
  have (c : _ ⧸ H) : ∃ a, (cl a : _ ⧸ H) = c ∧ ∀ v ∈ Cn ∪ D, a v = 0 := by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective.comp cl_surj c
    obtain ⟨x, hx⟩ := exists_prescribed_valuations h (-a)
    exact ⟨a + lv x, (e _ _).2 ⟨x, by simp⟩, fun v h => by simp [hx v h]⟩
  choose r h1 h2 using this
  refine ⟨Finset.univ.image r, ⟨Finset.forall_mem_image.2 fun c _ => h2 c, ?_, fun b => ⟨r (cl b), by simp, (e _ _).1 (h1 _)⟩⟩, ?_⟩
  · simp only [Finset.forall_mem_image]
    intro c _ d _ x hx
    exact congrArg r (by simpa only [h1] using (e _ _).2 ⟨x, hx⟩)
  · rw [Finset.card_image_of_injective _ fun c d h => by rw [← h1 c, h, h1]]
    exact Nat.card_eq_fintype_card.symm

theorem Reps.isClasses (h : Reps Cn ∅ R) : IsClasses Cn R := by
  refine ⟨fun a ha v hv => h.prime a ha v (.inl hv), Set.mapsTo_univ _ _, fun a ha b hb (e : cl a = cl b) => ?_, fun c _ => ?_⟩
  · obtain ⟨x, hx⟩ := cl_eq_one.1 (show cl (a - b) = 1 by simp [cl_sub, e])
    exact h.inj a ha b hb x (by simp [hx])
  · obtain ⟨b, rfl⟩ := cl_surj c
    obtain ⟨a, ha, x, hx⟩ := h.surj b
    exact ⟨a, ha, div_eq_one.1 ((cl_sub a b).symm.trans (cl_eq_one.2 ⟨x, Finsupp.ext fun v => hx v id⟩))⟩

structure Gen (D : Set (Pl K)) (v : Pl K) (g : Kˣ) (N : ℤ) : Prop where
  new : v ∉ D
  pos : 0 < N
  self : lv g v = N
  off : ∀ w ∉ insert v D, lv g w = 0
  dvd : ∀ x, (∀ w ∉ insert v D, lv x w = 0) → N ∣ lv x v

theorem exists_gen {v : Pl K} (hv : v ∉ D) : ∃ g N, Gen D v g N := by
  classical
  set c : _ ⧸ Subgroup.closure (cls '' D) := QuotientGroup.mk (cls v)
  have e (n : ℤ) : (orderOf c : ℤ) ∣ n ↔ ∃ x, ∀ w ∉ D, lv x w = Finsupp.single v n w := by
    rw [orderOf_dvd_iff_zpow_eq_one, ← cl_mem, cl_single, ← QuotientGroup.eq_one_iff]; rfl
  obtain ⟨g, hg⟩ := (e _).1 dvd_rfl
  exact ⟨g, orderOf c, hv, mod_cast orderOf_pos c, by simpa using hg v hv, by grind,
    fun x hx => (e _).2 ⟨x, by grind⟩⟩

variable {v : Pl K} {g : Kˣ} {N : ℤ}

theorem Gen.basis (h : Gen D v g N) {m : ℕ} {u : Fin m → Kˣ} (hu : IsUnitBasis D u) :
    IsUnitBasis (insert v D) (Fin.cons g u : Fin (m + 1) → Kˣ) := by
  refine ⟨Fin.cases (mem_unitsAt.2 h.off) fun i w hw => hu.mem i w fun h => hw (.inr h), fun y hy => ?_⟩
  rw [mem_unitsAt] at hy
  obtain ⟨k, hk⟩ := h.dvd y hy
  obtain ⟨n, h1, h2⟩ := hu.basis (y / g ^ k) (mem_unitsAt.2 fun w hw => by
    have := h.self; have := h.off w; have := hy w; simp; grind)
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ← div_div]
  refine ⟨Fin.cons k n, h1, fun n' h' => ?_⟩
  obtain rfl : n' 0 = k := by
    have := torsion_lv_eq_zero_of_isOfFinOrder h' v
    simp [fun i => mem_unitsAt.1 (hu.mem i) v h.new, hk, h.self] at this
    nlinarith [h.pos]
  rw [← h2 (Fin.tail n') h', Fin.cons_self_tail]

theorem Gen.reps (h : Gen D v g N) (hv : v ∉ Cn) (hR : Reps Cn (insert v D) R) :
    ∃ R', Reps Cn D R' ∧ ∀ (F : Type) [AddCommMonoid F] (f : _ → F),
      ∑ a ∈ R', f a = ∑ a ∈ R, ∑ j ∈ Finset.Ioc (-N) 0, f (a + .single v j) := by
  classical
  have key : ∀ p ∈ R ×ˢ Finset.Ioc (-N) 0, ∀ q ∈ R ×ˢ Finset.Ioc (-N) 0, ∀ x,
      (∀ w ∉ D, lv x w = (p.1 + .single v p.2 : Pl K →₀ ℤ) w - (q.1 + .single v q.2 : Pl K →₀ ℤ) w) → p = q := by
    rintro ⟨a, i⟩ hp ⟨b, j⟩ hq x hx
    simp only [Finset.mem_product, Finset.mem_Ioc, Finsupp.add_apply] at hp hq hx
    obtain rfl := hR.inj a hp.1 b hq.1 x (by grind)
    have e : lv x v = i - j := by simpa using hx v h.new
    have := Int.eq_zero_of_abs_lt_dvd (h.dvd x (by grind)) (abs_lt.2 (by omega))
    congr 1; omega
  refine ⟨(R ×ˢ Finset.Ioc (-N) 0).image fun p => p.1 + .single v p.2, ⟨?_, ?_, fun b => ?_⟩, fun F _ f => ?_⟩
  · refine Finset.forall_mem_image.2 fun p hp w hw => ?_
    have := hR.prime p.1 (Finset.mem_product.1 hp).1 w; have := h.new
    rw [Finsupp.add_apply]; clear key; grind
  · simp only [Finset.forall_mem_image]
    intro p hp q hq x hx; rw [key p hp q hq x hx]
  · obtain ⟨a, ha, x, hx⟩ := hR.surj b
    obtain ⟨t, ht⟩ : ∃ t, t = a v - b v - lv x v := ⟨_, rfl⟩
    refine ⟨_, Finset.mem_image_of_mem _ (a := (a, -(t % N)))
      (by simp [ha, Int.emod_lt_of_pos t h.pos, Int.emod_nonneg t h.pos.ne']), x * g ^ (t / N), fun w hw => ?_⟩
    by_cases e : w = v
    · simp [e, h.self]; linarith [Int.emod_add_ediv_mul t N]
    · simp [e, hx w (by simp [e, hw]), h.off w (by simp [e, hw])]
  · rw [Finset.sum_image fun p hp q hq e => key p hp q hq 1 fun w _ => by
      rw [show (p.1 + .single v p.2 : Pl K →₀ ℤ) = _ from e]; simp, Finset.sum_product]

theorem basis_comp {ι κ : Type} [Fintype ι] [Fintype κ] {x : ι → Kˣ} (h : IsUnitBasis D x) (e : κ ≃ ι) :
    IsUnitBasis D (x ∘ e) :=
  ⟨fun _ => h.mem _, fun y hy => ((e.arrowCongr (.refl ℤ)).existsUnique_congr fun n => by
    rw [← e.prod_comp]; simp).2 (h.basis y hy)⟩

end ArtinSoluble.C.Zeta.KoszulCochains
