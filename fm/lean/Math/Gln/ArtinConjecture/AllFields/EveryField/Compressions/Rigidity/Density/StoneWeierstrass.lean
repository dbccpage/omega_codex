import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.CancellationLemmas.ModuleMeasures
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Rat.CompressionRigidity.RigidityDensity
open ArtinSoluble Filter
variable {p : ℕ} [Fact p.Prime] {M M' X G k : Type} [AddCommGroup M] [Module ℤ_[p] M] [AddCommGroup M'] [Module ℤ_[p] M'] [TopologicalSpace X] {c : ℕ}

structure Good (K : Submodule ℤ_[p] M) : Prop where
  sat : ∀ {f} (c : ℕ), c ≠ 0 → c • f ∈ K → f ∈ K
  closed : ∀ {f}, (∀ c : ℕ, c ≠ 0 → ∃ h, f + c • h ∈ K) → f ∈ K

theorem Good.comap {K : Submodule ℤ_[p] M} (h : Good K) (L : M' →ₗ[ℤ_[p]] M) : Good (K.comap L) :=
  ⟨fun c n m => h.sat c n (by simpa using m), fun k => h.closed fun c n => let ⟨g, m⟩ := k c n; ⟨L g, by simpa using m⟩⟩

theorem near_dvd (n : c ≠ 0) : ∀ᶠ a : ℤ_[p] in nhds 0, ↑c ∣ a := Metric.eventually_nhds_iff.2 ⟨‖(c : ℤ_[p])‖, by simpa, fun a l =>
  ⟨⟨a / c, by rw [norm_div]; exact div_le_one_of_le₀ (dist_zero_right a ▸ l).le (norm_nonneg _)⟩, Subtype.ext (mul_div_cancel₀ (a : ℚ_[p]) (b := (c : ℚ_[p])) (by simpa)).symm⟩⟩

theorem open_dvd (n : c ≠ 0) : IsOpen {a : ℤ_[p] | ↑c ∣ a} := isOpen_iff_eventually.2 fun a h =>
  ((tendsto_sub_nhds_zero_iff.2 (tendsto_id (x := nhds a))).eventually (near_dvd n)).mono fun _ => (dvd_sub_left h).1

theorem lc_mod (e) : IsLocallyConstant (PadicInt.toZModPow (p := p) e) := (IsLocallyConstant.iff_eventually_eq _).2 fun a =>
  ((tendsto_sub_nhds_zero_iff.2 (tendsto_id (x := nhds a))).eventually (near_dvd (NeZero.ne (p ^ e)))).mono fun _ h => by
    rw [← RingHom.sub_mem_ker_iff, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]; simpa using h

theorem divide (n : c ≠ 0) {f g : C(X, ℤ_[p])} (d : ∀ x, ↑c ∣ g x - f x) : ∃ h, f + c • h = g := by
  choose h e using d
  exact ⟨⟨h, (Continuous.isClosedEmbedding (by fun_prop) (mul_right_injective₀ (a := (c : ℤ_[p])) (by simpa))).continuous_iff.2 ((g - f).continuous.congr e)⟩,
    ContinuousMap.ext fun x => by simp [← e]⟩

variable (p) in
def ind {Y : Type} {u : X → Y} (h : IsLocallyConstant u) (y : Y) : C(X, ℤ_[p]) := ⟨fun x => if u x = y then 1 else 0, (h.comp fun z => if z = y then (1 : ℤ_[p]) else 0).continuous⟩
@[simp] theorem ind_apply {Y : Type} [DecidableEq Y] {u : X → Y} (h : IsLocallyConstant u) (y x) : ind p h y x = if u x = y then 1 else 0 := by simp [ind]

theorem finite_test [CompactSpace X] {ι : Type} {Y : ι → Type} {u : ∀ i, X → Y i} (lc : ∀ i, IsLocallyConstant (u i)) (f : C(X, ℤ_[p]))
    (h : ∀ x y, (∀ i, u i x = u i y) → f x = f y) (n : c ≠ 0) : ∃ s : Finset ι, ∀ x y, (∀ i ∈ s, u i x = u i y) → ↑c ∣ f x - f y := by
  obtain ⟨s, k⟩ := ((open_dvd n).preimage (f := fun z : X × X => f z.1 - f z.2) (by fun_prop)).isClosed_compl.isCompact.elim_finite_subcover (fun i => {z | u i z.1 ≠ u i z.2})
    (fun i => ((lc i).comp_continuous continuous_fst).prodMk ((lc i).comp_continuous continuous_snd) {z | z.1 ≠ z.2}) fun z m => Set.mem_iUnion.2 (not_forall.1 fun e => m (by simp [h _ _ e]))
  exact ⟨s, fun x y e => by_contra fun n => let ⟨i, m, n⟩ := Set.mem_iUnion₂.1 (@k (x, y) n); n (e i m)⟩

theorem Good.top {K : Submodule ℤ_[p] C(ℤ_[p], ℤ_[p])} (g : Good K) (h : ∀ m : ℕ, .id _ ^ m ∈ K) (u) : u ∈ K := g.closed fun c n => by
  obtain ⟨δ, pos, d⟩ := Metric.eventually_nhds_iff.1 (near_dvd (p := p) n)
  obtain ⟨m, l⟩ := (Metric.tendsto_nhds.1 (PadicInt.hasSum_mahler u).tendsto_sum_nat δ pos).exists
  obtain ⟨v, e⟩ := divide n fun x => d (((dist_zero_right _).trans (dist_eq_norm _ _).symm).trans_lt ((ContinuousMap.dist_apply_le_dist x).trans_lt l))
  refine ⟨v, e ▸ sum_mem fun m _ => ?_⟩
  have : mahler m ∈ K := g.sat _ m.factorial_ne_zero <| by
    have e : m.factorial • mahler m = (descPochhammer ℤ m).sum fun j a => a • ContinuousMap.id ℤ_[p] ^ j := ContinuousMap.ext fun x => by
      rw [ContinuousMap.smul_apply, mahler_apply, ← Ring.descPochhammer_eq_factorial_smul_choose]; simp [Polynomial.smeval_eq_sum, Polynomial.sum, Polynomial.smul_pow]
    rw [e]; exact K.sum_mem fun j _ => zsmul_mem (h j) _
  generalize (fwdDiff 1)^[m] u 0 = a
  convert K.smul_mem a this using 1; exact ContinuousMap.ext fun x => by simp [PadicInt.mahlerTerm_apply, mul_comm]

theorem Good.stone [CompactSpace X] [Nonempty X] {K : Submodule ℤ_[p] C(X, ℤ_[p])} (g : Good K) (𝒜 : Submonoid C(X, ℤ_[p])) (le : ∀ a ∈ 𝒜, a ∈ K) (f : C(X, ℤ_[p]))
    (h : ∀ x y, (∀ a ∈ 𝒜, a x = a y) → f x = f y) : f ∈ K := g.closed fun c n => by
  have lc (i : 𝒜 × ℕ) := (lc_mod i.2).comp_continuous i.1.1.continuous
  obtain ⟨s, d⟩ := finite_test lc f (fun x y e => h x y fun a m => PadicInt.ext_of_toZModPow.1 fun j => e (⟨a, m⟩, j)) n
  let u (x) (i : s) := PadicInt.toZModPow i.1.2 (i.1.1.1 x)
  have mem (y : ∀ i : s, ZMod (p ^ i.1.2)) (t : Finset s) : ∀ a ∈ 𝒜, a * ∏ i ∈ t, ind p (lc i) (y i) ∈ K := by
    induction t using Finset.induction with
    | empty => simpa
    | insert i t n ih =>
      intro a m
      rw [Finset.prod_insert n, mul_left_comm]
      exact ((g.comap (.mulRight _ (a * ∏ i ∈ t, ind p (lc i) (y i)))).comap (ContinuousMap.compRightAlgHom ℤ_[p] ℤ_[p] i.1.1.1).toLinearMap).top
        (fun j => by have := ih _ (mul_mem (pow_mem i.1.1.2 j) m); rwa [mul_assoc] at this) (ind p (lc_mod i.1.2) (y i))
  have val (y x) : (∏ i : s, ind p (lc i) ((y : ∀ i : s, ZMod (p ^ i.1.2)) i)) x = if u x = y then 1 else 0 := by
    simp only [ContinuousMap.prod_apply, ind_apply, Fintype.prod_boole, funext_iff, u, Function.comp]
  obtain ⟨v, e⟩ := divide n (f := f) (g := ∑ y, f (u.invFun y) • (1 * ∏ i : s, ind p (lc i) (y i))) fun x => by
    simp only [ContinuousMap.sum_apply, ContinuousMap.smul_apply, one_mul, val]
    simpa using d (u.invFun (u x)) x fun i m => congrFun (Function.apply_invFun_apply (f := u)) ⟨i, m⟩
  exact ⟨v, e ▸ sum_mem fun y _ => K.smul_mem _ (mem y _ 1 (one_mem _))⟩

variable [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [hG : IsFiniteZpModule p G]

theorem lc_mk (U : OpenSubgroup G) : IsLocallyConstant (QuotientGroup.mk : G → G ⧸ U.toSubgroup) :=
  have : DiscreteTopology (G ⧸ U.toSubgroup) := QuotientGroup.discreteTopology (N := U.toSubgroup) U.isOpen; fun s => (isOpen_discrete s).preimage QuotientGroup.continuous_mk

theorem uniform (f : C(G, ℤ_[p])) (n : c ≠ 0) : ∀ᶠ U : OpenSubgroup G in atBot, ∀ x : G, ↑c ∣ f (x : G ⧸ U.toSubgroup).out - f x := by
  have := hG.compactSpace; have := hG.totallyDisconnectedSpace
  obtain ⟨s, d⟩ := finite_test lc_mk f (fun x y e => congrArg f <| inv_mul_eq_one.1 <| by_contra fun n =>
    let ⟨U, l⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_ne (x := x⁻¹ * y)) (Ne.symm n); l (QuotientGroup.eq.1 (e U.1)) rfl) n
  exact (eventually_le_atBot (s.inf id)).mono fun U l x => d _ _ fun V m => QuotientGroup.eq.2 (l.trans (Finset.inf_le m) (QuotientGroup.eq.1 (QuotientGroup.out_eq' (x : G ⧸ U.toSubgroup))))

theorem approx (f : C(G, ℤ_[p])) (n : c ≠ 0) : ∀ᶠ U : OpenSubgroup G in atBot, ∃ h, f + c • h = ∑ᶠ q : G ⧸ U.toSubgroup, f q.out • ind p (lc_mk U) q :=
  (uniform f n).mono fun U h => have := hG.compactSpace; have := Fintype.ofFinite (G ⧸ U.toSubgroup); divide n fun x => by simpa [finsum_eq_sum_of_fintype] using h x

variable (p G) in
def chars : Submonoid C(G, ℤ_[p]) := ⟨⟨{χ | χ 1 = 1 ∧ ∀ a b, χ (a * b) = χ a * χ b}, fun a b => ⟨by simp [a.1, b.1], fun _ _ => by simp only [ContinuousMap.mul_apply, a.2, b.2]; ring⟩⟩, rfl, by simp⟩

def Free (f : C(G, ℤ_[p])) : Prop := ∀ x y, IsOfFinOrder (x⁻¹ * y) → f x = f y

variable (p G c) in
def small : Submonoid C(G, ℤ_[p]) := ⟨⟨{χ | χ ∈ chars p G ∧ Free χ ∧ ∃ h, 1 + c • h = χ}, fun ⟨a, b, h, e⟩ ⟨a', b', h', e'⟩ =>
  ⟨mul_mem a a', fun x y t => congrArg₂ (· * ·) (b x y t) (b' x y t), h + h' + c * h * h', by rw [← e, ← e']; ring⟩⟩, one_mem _, fun _ _ _ => rfl, 0, by simp⟩

theorem separate (n : c ≠ 0) {x y : G} (h : ∀ χ ∈ small p G c, χ x = χ y) : IsOfFinOrder (x⁻¹ * y) := by
  obtain ⟨r, q, -, -, t⟩ := IsFiniteZpModule.exists_torus (p := p) G
  obtain ⟨κ, cont, nat⟩ : ∃ κ : AddChar ℤ_[p] ℤ_[p], Continuous κ ∧ ∀ m : ℕ, κ m = (1 + c * p) ^ m :=
    have l := tendsto_pow_atTop_nhds_zero_of_norm_lt_one ((PadicInt.norm_lt_one_iff_dvd _).2 (dvd_mul_left (p : ℤ_[p]) c))
    ⟨_, PadicInt.continuous_addChar_of_value_at_one l, fun m => by rw [← nsmul_one m, AddChar.map_nsmul_eq_pow, PadicInt.addChar_of_value_at_one_def]⟩
  have dv (a) : ↑c ∣ κ a - 1 := by
    obtain ⟨m, d⟩ := PadicInt.denseRange_natCast.exists_mem_open ((open_dvd n).preimage (f := fun b => κ a - κ b) (by fun_prop)) ⟨a, by simp⟩
    rw [← sub_add_sub_cancel _ (κ m)]; exact dvd_add d (nat m ▸ .trans (by simp) (sub_one_dvd_pow_sub_one _ m))
  refine (t _).2 (Multiplicative.toAdd.injective (funext fun i => by_contra fun (ne : _ ≠ 0) => ?_))
  have e : κ ((q x).toAdd i) = κ ((q y).toAdd i) := h ⟨fun g => κ ((q g).toAdd i), cont.comp ((continuous_apply i).comp q.continuous)⟩
    ⟨⟨by simp, by simp [κ.map_add_eq_mul]⟩, fun a b o => by have := (t _).1 o; rw [map_mul, map_inv, inv_mul_eq_one] at this; simp [this], divide n fun _ => dv _⟩
  replace e : κ ((q (x⁻¹ * y)).toAdd i) = 1 := by rw [map_mul, toAdd_mul, Pi.add_apply, κ.map_add_eq_mul, ← e, ← κ.map_add_eq_mul]; simp
  generalize (q (x⁻¹ * y)).toAdd i = a at e ne
  have all (b) : κ (b * a) = 1 := PadicInt.denseRange_natCast.induction_on b (isClosed_eq (by fun_prop) (by fun_prop)) fun m => by rw [← nsmul_eq_mul, κ.map_nsmul_eq_pow, e, one_pow]
  have := nat (p ^ a.valuation)
  rw [Nat.cast_pow, ← (Units.inv_mul_eq_iff_eq_mul _).2 (PadicInt.unitCoeff_spec ne), all] at this
  have : (1 + c * p) ^ p ^ a.valuation = 1 := by exact_mod_cast this.symm
  simp [n, NeZero.ne p] at this

theorem Good.dense {K : Submodule ℤ_[p] C(G, ℤ_[p])} (g : Good K) {a f} (m : a ∈ small p G 1) (n : c ≠ 0) (h : ∀ χ ∈ small p G c, a * χ ∈ K) (fr : Free f) : f ∈ K := by
  have := hG.compactSpace
  have : a * _ ∈ K := (g.comap (.mulLeft _ a)).stone _ h ⟨fun x => a x⁻¹ * f x, by fun_prop⟩ fun x y e =>
    congrArg₂ (· * ·) (m.2.1 _ _ (by rw [← mul_inv]; exact (separate n e).inv)) (fr x y (separate n e))
  convert this using 1; exact ContinuousMap.ext fun x => by simp [← mul_assoc, ← m.1.2, m.1.1]

variable [Field k] [CharZero k] [Algebra ℤ_[p] k] (F Z : C(G, ℤ_[p]) →ₗ[ℤ_[p]] k) {N : Submodule ℤ_[p] k} (mem : ∀ f g, F f * Z g ∈ N)
  (sep : ∀ y, (∀ c : ℕ, c ≠ 0 → ∃ z ∈ N, y + c • z = 0) → y = 0)
include mem sep

theorem exists_graph : ∃ Γ : Submodule ℤ_[p] (C(G × G, ℤ_[p]) × k), Good (Γ.comap (.inl ..)) ∧ (∀ y, (0, y) ∈ Γ → y = 0) ∧
    ∀ f g : C(G, ℤ_[p]), (f.comp .fst * g.comp .snd, F f * Z g) ∈ Γ := by
  have := hG.compactSpace
  obtain ⟨R, m, e⟩ : ∃ R : OpenSubgroup G → C(G × G, ℤ_[p]) →ₗ[ℤ_[p]] k, (∀ U φ, R U φ ∈ N) ∧ ∀ U (f g : C(G, ℤ_[p])),
      R U (f.comp .fst * g.comp .snd) = F (∑ᶠ q : G ⧸ U.toSubgroup, f q.out • ind p (lc_mk U) q) * Z (∑ᶠ q : G ⧸ U.toSubgroup, g q.out • ind p (lc_mk U) q) := by
    have fin (U : OpenSubgroup G) := Fintype.ofFinite (G ⧸ U.toSubgroup)
    refine ⟨fun U => ∑ a : G ⧸ U.toSubgroup, ∑ b : G ⧸ U.toSubgroup, (ContinuousMap.evalAlgHom ℤ_[p] ℤ_[p] (a.out, b.out)).toLinearMap.smulRight (F (ind p (lc_mk U) a) * Z (ind p (lc_mk U) b)), ?_⟩
    simp only [LinearMap.sum_apply, finsum_eq_sum_of_fintype, map_sum, Finset.sum_mul_sum, map_smul, smul_mul_smul_comm]
    exact ⟨fun _ _ => sum_mem fun _ _ => sum_mem fun _ _ => N.smul_mem _ (mem ..), fun _ _ _ => rfl⟩
  refine ⟨⟨⟨⟨{x | ∀ c : ℕ, c ≠ 0 → ∀ᶠ U in atBot, ∃ z ∈ N, x.2 + c • z = R U x.1}, fun a b c n => ((a c n).and (b c n)).mono fun U ⟨⟨z, m, e⟩, z', m', e'⟩ =>
    ⟨_, add_mem m m', by rw [Prod.fst_add, Prod.snd_add, map_add, ← e, ← e']; ring⟩⟩, fun c _ => .of_forall fun _ => ⟨0, by simp⟩⟩,
    fun r x a c n => (a c n).mono fun U ⟨z, m, e⟩ => ⟨_, N.smul_mem r m, by simp [← e]⟩⟩, ⟨fun a na h c n => ?_, fun h c n => ?_⟩,
    fun y h => sep y fun c n => by simpa using (h c n).exists, fun f g c n => ?_⟩
  · exact (h _ (mul_ne_zero na n)).mono fun U ⟨z, m, e⟩ => ⟨z, m, by rw [LinearMap.inl_apply, map_nsmul] at e; simpa [mul_assoc, na] using e⟩
  · obtain ⟨v, h⟩ := h c n
    exact (h c n).mono fun U ⟨z, mz, e⟩ => ⟨_, sub_mem mz (m U v), by rw [LinearMap.inl_apply] at e ⊢; simp only [map_add, map_nsmul] at e ⊢; linear_combination e⟩
  filter_upwards [approx f n, approx g n] with U ⟨u, a⟩ ⟨v, b⟩
  exact ⟨_, add_mem (mem f v) (mem u (g + c • v)), by simp only [e, ← a, ← b, map_add, map_nsmul]; ring⟩

theorem rigid (gF : Good F.ker) {ε} (mε : ε ∈ small p G 1) (H : ∀ χ ∈ chars p G, F χ ≠ 0 → F (ε * χ) ≠ 0 → F χ * Z (ε * χ) = F (ε * χ) * Z χ)
    (U : OpenSubgroup G) (tors : ∀ g, IsOfFinOrder g → g ∈ U) (ω : G ⧸ U.toSubgroup → ℤ) (inv : ∀ g h, ε g = ε h → ω g = ω h) (g) :
    ∑ᶠ h, (ω h - ω (g / h)) • (F (ind p (lc_mk U) (g / h)) * Z (ind p (lc_mk U) h)) = 0 := by
  have := hG.compactSpace; have := Fintype.ofFinite (G ⧸ U.toSubgroup)
  have fr (g) : Free (ind p (lc_mk U) g) := fun x y o => by simp [(QuotientGroup.eq (s := U.toSubgroup)).2 (tors _ o)]
  by_cases z : ∀ g, F (ind p (lc_mk U) g) = 0
  · simp [z]
  have ball (m : ℕ) : ∃ a ∈ small p G 1, ∃ c ≠ 0, ∀ χ ∈ small p G c, ∀ j < m, F (ε ^ j * (a * χ)) ≠ 0 := by
    induction m with
    | zero => exact ⟨1, one_mem _, 1, by simp⟩
    | succ m ih =>
      obtain ⟨a, ma, c, n, ih⟩ := ih
      obtain ⟨b, mb, ne⟩ := not_forall₂.1 fun h => z fun g => gF.dense (mul_mem (pow_mem mε m) ma) n h (fr g)
      obtain ⟨d, nd, ne⟩ := not_forall₂.1 (mt gF.closed ne)
      refine ⟨a * b, mul_mem ma ⟨mb.1, mb.2.1, b - 1, by simp⟩, _, mul_ne_zero n nd, fun χ ⟨x, y, h, e⟩ => Nat.forall_lt_succ_right.2 ⟨?_, fun z => ne ⟨ε ^ m * a * b * c * h, ?_⟩⟩⟩
      · rw [mul_assoc]; exact ih _ (mul_mem mb ⟨x, y, d • h, by rwa [smul_smul]⟩)
      rw [LinearMap.mem_ker, ← z, ← e, mul_smul]; congr 1; ring
  obtain ⟨Γ, good, zero, pure⟩ := exists_graph F Z mem sep
  let pull (u : C(G × G, G)) := (ContinuousMap.compRightAlgHom ℤ_[p] ℤ_[p] u).toLinearMap
  obtain ⟨B, hB⟩ : ∃ B : C(G, ℤ_[p]) →ₗ[ℤ_[p]] C(G, ℤ_[p]) →ₗ[ℤ_[p]] C(G × G, ℤ_[p]), ∀ w f x, B w f x = (w x.2 - w x.1) * f (x.1 * x.2) :=
    ⟨(LinearMap.mul _ _).compl₁₂ (pull .snd - pull .fst) (pull ⟨_, continuous_mul⟩), fun _ _ _ => rfl⟩
  have : (B ⟨_, ((lc_mk U).comp fun q => (ω q : ℤ_[p])).continuous⟩ (ind p (lc_mk U) g), 0) ∈ Γ := by
    refine (good.comap (B.flip _)).stone (.powers ε) ?_ _ fun x y e => congrArg Int.cast (inv x y (e ε (Submonoid.mem_powers ε)))
    rintro _ ⟨m, rfl⟩
    obtain ⟨a, ma, c, n, ne⟩ := ball (m + 1)
    refine (good.comap (B (ε ^ m))).dense ma n (fun χ mχ => ?_) (fr g)
    replace ne := ne χ mχ; replace mχ := mul_mem ma.1 mχ.1
    generalize a * χ = χ at ne mχ
    have e : F χ * Z (ε ^ m * χ) = F (ε ^ m * χ) * Z χ := by
      induction m with
      | zero => simp
      | succ m ih =>
        have := H _ (mul_mem (pow_mem mε.1 m) mχ) (ne m (by omega))
        rw [← mul_assoc, ← pow_succ'] at this
        refine mul_left_cancel₀ (ne m (by omega)) ?_
        linear_combination F χ * this (ne _ (by omega)) + F (ε ^ (m + 1) * χ) * ih fun j _ => ne j (by omega)
    refine Set.mem_of_eq_of_mem (s := Γ) (x := (B (ε ^ m) χ, (0 : k))) (Prod.ext (ContinuousMap.ext fun x => ?_) (sub_eq_zero.2 e).symm) (Γ.sub_mem (pure χ (ε ^ m * χ)) (pure (ε ^ m * χ) χ))
    simp [hB, mχ.2]; ring
  apply zero
  convert sub_mem (Γ.sum_mem (t := .univ) fun h _ => zsmul_mem (pure (ind p (lc_mk U) (g / h)) (ind p (lc_mk U) h)) (ω h - ω (g / h))) this using 1
  refine Prod.ext (ContinuousMap.ext fun x => ?_) (by simp [finsum_eq_sum_of_fintype, Prod.snd_sum])
  rcases eq_or_ne (x.1 * x.2 : G ⧸ U.toSubgroup) g with rfl | n
  · simp [Prod.fst_sum, hB]
  simp [Prod.fst_sum, hB, eq_div_iff_mul_eq', n]

end ArtinAllFields.EF.Rat.CompressionRigidity.RigidityDensity
