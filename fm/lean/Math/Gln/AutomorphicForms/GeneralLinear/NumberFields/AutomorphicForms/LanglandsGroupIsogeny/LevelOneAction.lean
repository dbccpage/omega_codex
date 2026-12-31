import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupIsogeny.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.ModelOverNumberField
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.UniformiserValue
import Gln.GaussianModel.LanglandsGroup.PrimeLabels.Uniqueness

open Filter Topology Function NumberField IsDedekindDomain
open GaussianFoundations.Ideles (Class Place primeClass pnorm)
open SteinbergRankThree (classNorm primeUnder)
open GaussianFoundations LanglandsGroupTheory
open Maass.Legs (primesAbove mem_primesAbove eventually_primesAbove)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Unique.MovesP

theorem hom {N Γ : Type} [Group N] [Group Γ] [Finite Γ] (H : Subgroup N) (P : N → Γ → Prop) (mul : ∀ g δ h ε, P g δ → P h ε → P (g * h) (δ * ε))
    (hs : ∀ δ, ∃ g, P g δ) (h1 : ∀ g, P g 1 ↔ g ∈ H) (h2 : ∀ g δ ε, P g δ → P g ε → δ = ε) (hi : H.index = Nat.card Γ) :
    ∃ δ : N →* Γ, Surjective δ ∧ ∀ g, (δ g = 1 ↔ g ∈ H) ∧ P g (δ g) := by
  choose s hs using hs
  have k (δ) (g : N) (e : (s δ : N ⧸ H) = g) : P g δ := by
    simpa using mul _ _ _ _ (hs δ) ((h1 _).2 (QuotientGroup.eq.1 e))
  have i : Injective fun δ => (s δ : N ⧸ H) := fun δ ε e => h2 _ _ _ (k δ _ e) (hs ε)
  have : Finite (N ⧸ H) := Nat.finite_of_card_ne_zero (hi.trans_ne Nat.card_pos.ne')
  have b := (i.bijective_of_nat_card_le hi.le).2
  choose d hd using fun g : N => (b g).imp fun δ => k δ g
  exact ⟨.mk' d fun g h => h2 _ _ _ (hd _) (mul _ _ _ _ (hd g) (hd h)), fun δ => ⟨s δ, h2 _ _ _ (hd _) (hs δ)⟩,
    fun g => ⟨⟨fun e => (h1 g).1 (e ▸ hd g), fun m => h2 _ _ _ (hd g) ((h1 g).2 m)⟩, hd g⟩⟩

variable {E : Type} [Field E] [NumberField E]

theorem back_mul (δ ε : Gal(E/ℚ)) (w : Place E) : back (δ * ε) w = back ε (back δ w) := SteinbergRankThree.primeUnder_comp ε.toRingEquiv.toRingHom δ.toRingEquiv.toRingHom w
theorem mem_back {δ : Gal(E/ℚ)} {w : Place E} {a : 𝓞 E} : a ∈ (back δ w).asIdeal ↔ δ • a ∈ w.asIdeal := SteinbergRankThree.mem_primeUnder _
theorem back_one (w : Place E) : back 1 w = w := HeightOneSpectrum.ext (Ideal.ext fun a => by rw [mem_back, one_smul])
theorem back_inv (δ : Gal(E/ℚ)) (w : Place E) : back δ (back δ⁻¹ w) = w := by rw [← back_mul, inv_mul_cancel, back_one]
theorem inv_back (δ : Gal(E/ℚ)) (w : Place E) : back δ⁻¹ (back δ w) = w := back_inv δ⁻¹ w
theorem tendsto_back (δ : Gal(E/ℚ)) : Tendsto (back δ) cofinite cofinite := SteinbergRankThree.tendsto_primeUnder _
theorem smul_nat (δ : Gal(E/ℚ)) (j : ℕ) : δ • (j : 𝓞 E) = j := map_natCast (MulSemiringAction.toRingHom _ _ δ) j
theorem above {δ : Gal(E/ℚ)} {w : Place E} {p : Nat.Primes} : back δ w ∈ primesAbove E p ↔ w ∈ primesAbove E p := by
  rw [mem_primesAbove, mem_primesAbove, mem_back, smul_nat]

theorem pnorm_back (δ : Gal(E/ℚ)) (w : Place E) : pnorm (back δ w) = pnorm w := by
  have k (δ : Gal(E/ℚ)) (w : Place E) : pnorm (back δ w) ≤ pnorm w := by
    obtain ⟨n, a, b⟩ := SteinbergRankThree.exists_pnorm_eq_under δ.toRingEquiv.toRingHom w
    rw [b]; exact Nat.le_self_pow a _
  exact (k δ w).antisymm (by simpa only [inv_back] using k δ⁻¹ (back δ w))
theorem deg_back (δ : Gal(E/ℚ)) (w : Place E) : primeDegree (back δ w) = primeDegree w := by rw [primeDegree, pnorm_back, primeDegree]

open ValueP in
theorem eq_one {δ : Gal(E/ℚ)} (f : ∀ᶠ w in cofinite, back δ w = w) : δ = 1 := by
  obtain ⟨θ, z, h⟩ := prim (E := E)
  refine h δ (by_contra fun o => ?_)
  have d : θ - δ • θ ≠ 0 := fun e => o (sub_eq_zero.1 e).symm
  let N := Ideal.absNorm (Ideal.span {θ - δ • θ}) * ∏ w ∈ (eventually_cofinite.1 f).toFinset, pnorm w
  have n : (N : 𝓞 E) ≠ 0 := Nat.cast_ne_zero.2 (mul_ne_zero (by simpa using d) (Finset.prod_ne_zero_iff.2 fun w _ => (Ideles.one_lt_pnorm w).ne_bot))
  have dv : θ - δ • θ ∣ N := (Ideal.mem_span_singleton.1 (Ideal.absNorm_mem _)).trans (Nat.cast_dvd_cast (dvd_mul_right _ _))
  obtain ⟨k, u, u'⟩ := nonunit (mul_ne_zero n z)
  obtain ⟨I, m, l⟩ := exists_max_ideal_of_mem_nonunits u
  let v : Place E := ⟨I, m.isPrime, fun e => u' (by simpa [e] using l)⟩
  have b : (k : 𝓞 E) * N ∈ I := by
    by_cases e : back δ v = v
    · have l' : δ • (1 + k * (N * θ)) ∈ I := (mem_back (w := v)).1 (by rw [e]; exact l)
      have a : (k : 𝓞 E) * N * (θ - δ • θ) ∈ I := by
        convert I.sub_mem l l' using 1
        simp only [smul_add, smul_mul', smul_one, smul_nat]; ring
      exact (m.isPrime.mem_or_mem a).elim id fun q => I.mul_mem_left _ (I.mem_of_dvd dv q)
    · exact I.mul_mem_left _ (I.mem_of_dvd (Nat.cast_dvd_cast ((Finset.dvd_prod_of_mem pnorm (a := v) (by simpa using e)).mul_left _)) (Ideal.absNorm_mem I))
  refine m.ne_top (I.eq_top_iff_one.2 ?_)
  convert I.sub_mem l (I.mul_mem_right θ b) using 1
  ring

theorem keeps (f : E →+* E) : Ideles.U E 1 ≤ (Ideles.U E 1).comap (classNorm f).toMonoidHom := by
  rintro _ ⟨x, h, rfl⟩
  refine ⟨SteinbergRankThree.ideleNorm f x, ?_, (SteinbergRankThree.classNorm_mk f x).symm⟩
  have h := Ideles.mem_level.1 h
  refine Ideles.mem_level.2 ⟨?_, fun v => ?_⟩
  · rw [SteinbergRankThree.val_ideleNorm, SteinbergRankThree.arch_adeleNorm_congr f (y := 1) (by rw [h.1, map_one]), map_one, map_one]
  · have : ‖Ideles.ev v (SteinbergRankThree.ideleNorm f x).1‖ = 1 := by
      rw [SteinbergRankThree.val_ideleNorm, SteinbergRankThree.norm_ev_adeleNorm]; exact Finset.prod_eq_one fun w _ => (h.2 w).1
    refine ⟨this, ?_⟩
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (by simp [this])

def qn (δ : Gal(E/ℚ)) : IdeleClasses E →ₜ* IdeleClasses E where
  toMonoidHom := QuotientGroup.map _ _ _ (keeps δ.toRingEquiv.toRingHom)
  continuous_toFun := (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 (QuotientGroup.continuous_mk.comp (map_continuous (classNorm δ.toRingEquiv.toRingHom)))

theorem eventually_qn_primeClass_eq (δ : Gal(E/ℚ)) : ∀ᶠ w in cofinite, qn δ (primeClass w : IdeleClasses E) = (primeClass (back δ w) : IdeleClasses E) := by
  filter_upwards [SteinbergRankThree.eventually_classNorm_primeClass δ.toRingEquiv.toRingHom one_ne_zero] with w h
  obtain ⟨u, a, b⟩ := h 1 (by rw [pow_one]; exact (pnorm_back δ w).symm)
  show ((classNorm δ.toRingEquiv.toRingHom (primeClass w) : Class E) : IdeleClasses E) = _
  rw [b, pow_one, QuotientGroup.mk_mul_of_mem _ a]; rfl

variable {M : Model} (Λ : Labels M.N E)

def relabelPlaces (δ : Gal(E/ℚ)) : Labels M.N E where
  group := Λ.group
  isOpen := Λ.isOpen
  index := Λ.index
  cls := (qn δ).comp Λ.cls
  cycles := by
    filter_upwards [Λ.cycles, eventually_primesAbove.2 (eventually_qn_primeClass_eq δ)] with p h q θ f
    obtain ⟨g, b, c⟩ := h θ f
    let e : primesAbove E p ≃ primesAbove E p := ⟨fun w => ⟨back δ⁻¹ w, above.2 w.2⟩, fun w => ⟨back δ w, above.2 w.2⟩,
      fun w => Subtype.ext (back_inv _ _), fun w => Subtype.ext (inv_back _ _)⟩
    refine ⟨g ∘ e, b.comp (Equiv.sigmaCongr e fun w => finCongr (deg_back δ⁻¹ w).symm).bijective, fun w => ?_⟩
    obtain ⟨u, a, k⟩ := c (e w)
    refine ⟨u, a.trans (by rw [← deg_back δ⁻¹ w]; rfl), ?_⟩
    show qn δ (Λ.cls u) = _
    rw [k, q _ (e w).2]; exact congrArg (fun v => (primeClass v : IdeleClasses E)) (back_inv δ w)

def MovesFrobenius (g : M.Z) (δ : Gal(E/ℚ)) : Prop := ∀ᶠ w in cofinite, ∀ u, Λ.IsFrob w u → ∀ u' : Λ.group, u'.1 = g⁻¹ * u * g → Λ.IsFrob (back δ w) u'

theorem occurs (δ : Gal(E/ℚ)) : ∃ g, Normalises g Λ.group ∧ MovesFrobenius Λ g δ := by
  obtain ⟨g, a, b⟩ := Λ.exists_conj (relabelPlaces Λ δ)
  refine ⟨g, fun p => (a p).symm, ?_⟩
  filter_upwards [(tendsto_back δ).eventually b, eventually_qn_primeClass_eq δ] with w b q u f u' e
  obtain ⟨p, θ, c, d, k⟩ := f.power
  refine (b u' u (by rw [e]; simp [mul_assoc])).2 ⟨?_, p, θ, above.2 c, d, by rw [deg_back]; exact k⟩
  show qn δ (Λ.cls u) = _
  rw [f.cls, q]

variable {Λ}
theorem mem {G : Type} [Group G] {H : Subgroup G} {g : G} (n : Normalises g H) (x : G) : g⁻¹ * x * g ∈ H ↔ x ∈ H := by
  rw [← n]; simp [mul_assoc]

theorem names {g θ : M.Z} {w} (n : Normalises g Λ.group) (a : Λ.IsCycleOfPrime w θ) (b : ∀ u' : Λ.group, u'.1 = g⁻¹ * θ ^ primeDegree w * g → Λ.IsFrob w u') :
    Λ.IsCycleOfPrime w (g⁻¹ * θ * g⁻¹⁻¹) := by
  refine ⟨fun k => by rw [conj_pow, inv_inv, mem n, a.mem_iff], ⟨_, (mem n _).2 a.takes.mem⟩, by rw [conj_pow, inv_inv], (b _ rfl).cls⟩

theorem mv_one {g : M.Z} (n : Normalises g Λ.group) : MovesFrobenius Λ g 1 ↔ g ∈ Λ.group := by
  refine ⟨fun h => ?_, fun m => .of_forall fun w u f u' e => ?_⟩
  · obtain ⟨t, p, ⟨h1, h2⟩, θ, f, m⟩ := (dense_frobenius M.N ((eventually_primesAbove.2 h).and Λ.eventually_good) (Λ.isOpen.mem_nhds Λ.group.one_mem)).exists
    have m : θ ∈ Λ.group := (Λ.group.mul_mem_cancel_right (UniquenessHypothesesOverField.real_mem Λ.isOpen _)).1 m
    obtain ⟨w, a, b⟩ := h2.prime f
    have := h1 w a ⟨_, b.takes.mem⟩ ((h2.isFrob_iff a).2 ⟨θ, f, b, rfl⟩)
    rw [back_one] at this
    exact inv_mem_iff.1 ((h2.mem_iff f m b).2 (names n b this))
  · rw [back_one]
    convert f.conj (⟨g, m⟩ : Λ.group)⁻¹
    exact Subtype.ext (by simpa using e)

theorem mv_unique {g : M.Z} (n : Normalises g Λ.group) {δ ε} (a : MovesFrobenius Λ g δ) (b : MovesFrobenius Λ g ε) : δ = ε := by
  refine mul_inv_eq_one.1 (eq_one ?_)
  filter_upwards [a, b, Λ.eventually_exists] with w a b ⟨u, f⟩
  have := (a u f ⟨_, (mem n _).2 u.2⟩ rfl).cls.symm.trans (b u f _ rfl).cls
  rw [back_mul, (eq_of_pow_eq one_pos (congrArg (· ^ 1) this)).1, inv_back]

end GeneralLinearForms.Unique.MovesP

open GeneralLinearForms.Unique MovesP in
theorem GeneralLinearForms.Unique.s_moves : St_moves := by
  intro M E _ _ Λ N hN hi
  have n (g : N) := (hN g).1 g.2
  obtain ⟨δ, s, h⟩ := hom (Λ.group.subgroupOf N) (fun g δ => MovesFrobenius Λ g δ) (fun g δ h ε a b => by
      filter_upwards [a, (tendsto_back δ).eventually b] with w a b u f u' e
      rw [back_mul]
      exact b _ (a u f ⟨_, (mem (n g) _).2 u.2⟩ rfl) u' (by rw [e]; simp [mul_assoc]))
    (fun δ => by obtain ⟨g, a, b⟩ := occurs Λ δ; exact ⟨⟨g, (hN g).2 a⟩, b⟩) (fun g => mv_one (n g)) (fun g _ _ => mv_unique (n g)) hi
  refine ⟨δ, s, fun g => ⟨(h g).1, ?_⟩⟩
  have G : ∀ᶠ w in cofinite, ∀ p, w ∈ primesAbove E p → Λ.Good p :=
    eventually_primesAbove.1 (Λ.eventually_good.mono fun p a w b q c => eq_of_primesAbove b c ▸ a)
  filter_upwards [(h g).2, G] with w a G u f
  refine ⟨a u f, fun e => ?_⟩
  obtain ⟨p, -, c, -⟩ := f.power
  obtain ⟨θ, fr, b, k⟩ := ((G p c).isFrob_iff c).1 f
  rw [e] at a
  obtain ⟨j, m⟩ : ∃ j : ℕ, g.1⁻¹ * θ ^ j ∈ Λ.group := by
    obtain ⟨i, m⟩ := (G p c).unique fr b (names (n g) b (k ▸ a u f))
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg i (Nat.cast_ne_zero.2 (primeDegree_pos w).ne'))
    rw [← Int.emod_add_mul_ediv i (primeDegree w), hj, zpow_add, zpow_mul, zpow_natCast, zpow_natCast, ← mul_assoc, ← k, mul_mem_cancel_right (zpow_mem u.2 _)] at m
    exact ⟨j, m⟩
  set C := Subgroup.closure (Set.range fun v : Λ.group => (g.1 * v) ^ orderOf (δ g))
  have le : Λ.group ≤ N := fun x m => (hN x).2 fun y => by rw [mul_mem_cancel_right (inv_mem m), mul_mem_cancel_left m]
  have c1 : θ ^ (j * orderOf (δ g)) ∈ C := Subgroup.subset_closure ⟨⟨_, m⟩, by simp [pow_mul]⟩
  have c2 : θ ^ (primeDegree w * orderOf (δ g)) ∈ C := by
    rw [← mul_mem_cancel_left c1, ← pow_add, ← add_mul]
    exact Subgroup.subset_closure ⟨⟨_, m⟩ * u, by simp [pow_mul, pow_add, k, mul_assoc]⟩
  obtain ⟨r, hr⟩ := Nat.gcd_dvd_right j (primeDegree w)
  have o : orderOf (δ g) ∣ r := by
    have : δ g = δ (g * ⟨_, le m⟩) := by rw [map_mul, (h ⟨_, le m⟩).1.2 m, mul_one]
    rw [orderOf_dvd_iff_pow_eq_one, this, ← map_pow, (h _).1]
    show (g.1 * (g.1⁻¹ * θ ^ j)) ^ r ∈ Λ.group
    rw [mul_inv_cancel_left, ← pow_mul, b.mem_iff]
    exact hr.dvd.trans (Nat.mul_dvd_mul_right (Nat.gcd_dvd_left _ _) r)
  have c3 : θ ^ (Nat.gcd j (primeDegree w) * orderOf (δ g)) ∈ C := by
    rw [← Nat.gcd_mul_right, ← zpow_natCast, Nat.gcd_eq_gcd_ab, zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
    exact mul_mem (zpow_mem c1 _) (zpow_mem c2 _)
  obtain ⟨t, rfl⟩ := o
  rw [k, hr, ← mul_assoc, pow_mul]
  exact pow_mem c3 _
