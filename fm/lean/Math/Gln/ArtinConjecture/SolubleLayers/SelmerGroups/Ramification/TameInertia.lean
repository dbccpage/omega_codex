import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Ramification.KummerInertia
open scoped NumberField Pointwise
open IsDedekindDomain
noncomputable section
namespace ArtinSoluble.FrobeniusInertiaGalois₂

def Gen (P : Ideal AlgebraicIntegers₃) (p : ℕ) (s : G) : Prop :=
  s ∈ Ine P ∧ ∀ n : ℕ, n.Coprime p → ∀ y : Qb, y ^ n = p → IsPrimitiveRoot (s y / y) n
lemma resolv_sum {K V : Type} [Field K] [AddCommGroup V] [Module K V] (u : ℕ → V) {c : ℕ} {ω : K}
    (hω : IsPrimitiveRoot ω c) (hc : 0 < c) :
    ∑ j ∈ Finset.range c, ∑ i ∈ Finset.range c, (ω ^ j) ^ i • u i = (c : K) • u 0 := by
  rw [Finset.sum_comm, Finset.sum_eq_single 0]
  · simp [Nat.cast_smul_eq_nsmul]
  · intro i hi h0
    rw [← Finset.sum_smul]
    have h1 : ω ^ i ≠ 1 := hω.pow_ne_one_of_pos_of_lt h0 (Finset.mem_range.1 hi)
    have h2 := mul_geom_sum (ω ^ i) c
    rw [pow_right_comm, hω.pow_eq_one, one_pow, sub_self, mul_eq_zero,
      or_iff_right (sub_ne_zero.2 h1)] at h2
    simp only [pow_right_comm ω _ i, h2, zero_smul]
  · intro h; exact absurd (Finset.mem_range.2 hc) h

lemma resolv_eig {K V : Type} [Field K] [AddCommGroup V] [Module K V] (u : ℕ → V) {c : ℕ} {ζ : K}
    (f : V →+ V) (hζ : ζ ^ c = 1) (hu : u c = u 0) (hf : ∀ i, f (ζ ^ i • u i) = ζ ^ i • u (i + 1)) :
    ζ • f (∑ i ∈ Finset.range c, ζ ^ i • u i) = ∑ i ∈ Finset.range c, ζ ^ i • u i := by
  rw [map_sum, Finset.smul_sum]
  simp only [hf, smul_smul, ← pow_succ']
  have h1 := Finset.sum_range_succ' (fun i => ζ ^ i • u i) c
  rw [Finset.sum_range_succ, hζ, hu, pow_zero] at h1
  exact (add_right_cancel h1).symm

variable {P : Ideal AlgebraicIntegers₃} {p : ℕ}

lemma not_mem_cop (hP : P.IsMaximal) (h : (p : AlgebraicIntegers₃) ∈ P) {n : ℕ} (hn : n.Coprime p) :
    (n : AlgebraicIntegers₃) ∉ P := notMem_of_coprime hP.ne_top h hn.symm

lemma cop_pos (hp : p.Prime) {n : ℕ} (hn : n.Coprime p) : 0 < n :=
  Nat.pos_of_ne_zero (by rintro rfl; exact hp.ne_one (by simpa using hn))

lemma root_int {z : Qb} {n : ℕ} (hn : 0 < n) (hz : z ^ n = 1) : ∃ y : AlgebraicIntegers₃, (y : Qb) = z ∧ y ^ n = 1 :=
  ⟨⟨z, IsIntegral.of_pow hn (hz ▸ isIntegral_one)⟩, rfl, NumberField.RingOfIntegers.ext hz⟩

lemma inertia_fixes_rootOfUnity_of_coprime (hP : P.IsMaximal) (hp : p.Prime) (h : (p : AlgebraicIntegers₃) ∈ P) {n : ℕ} (hn : n.Coprime p)
    {z : Qb} (hz : z ^ n = 1) {g : G} (hg : g ∈ Ine P) : g z = z := by
  obtain ⟨y, rfl, hy⟩ := root_int (cop_pos hp hn) hz
  have := hP.isPrime
  exact congrArg (fun x : AlgebraicIntegers₃ => (x : Qb)) (inertia_smul_rootOfUnity₂ (not_mem_cop hP h hn) hy hg)

lemma frob_fix (hP : P.IsMaximal) (hp : p.Prime) (h : (p : AlgebraicIntegers₃) ∈ P) {n : ℕ} (hn : n.Coprime p)
    {z : Qb} (hz : z ^ n = 1) {φ : G} (hφ : IsFrob ⊥ P φ) : φ z = z ^ p := by
  obtain ⟨y, rfl, hy⟩ := root_int (cop_pos hp hn) hz
  have h2 := hφ.2 y
  rw [card_bot hp hP h] at h2
  have := kummer_eq (not_mem_cop hP h hn) (y := y ^ p) (y' := φ • y)
    (fun a => hP.ne_top (by
      rw [Ideal.eq_top_iff_one, ← hy]
      exact P.pow_mem_of_mem (hP.isPrime.mem_of_pow_mem _ a) _ (cop_pos hp hn)))
    (by rw [← smul_pow', pow_right_comm, hy, smul_one, one_pow]) h2
  exact congrArg (fun x : AlgebraicIntegers₃ => (x : Qb)) this

lemma unit_form (hP : P.IsMaximal) (hp : p.Prime) (h : (p : AlgebraicIntegers₃) ∈ P) (N : Fld)
    [FiniteDimensional ℚ N] : ∃ e : ℕ, e ≠ 0 ∧ ∀ y ∈ N, y ≠ 0 → ∃ (k : ℤ) (A B : AlgebraicIntegers₃), A ∉ P ∧ B ∉ P ∧
      y ^ e / (p : Qb) ^ k * B = A := by
  have := nf N
  set v := placeUnder₆ N P
  have p0 : (p : N) ≠ 0 := by exact_mod_cast hp.ne_zero
  have vp : v.valuation N (p : N) ≠ 0 := by simpa using p0
  have lt : v.valuation N (p : N) < 1 := by
    have := (v.valuation_lt_one_iff_mem (K := N) (p : 𝓞 N)).2 ((nat_mem_under N P p).2 h)
    simpa using this
  have lt' : WithZero.log (v.valuation N (p : N)) < 0 := by
    rw [← WithZero.exp_lt_exp, WithZero.exp_log vp]; simpa using lt
  obtain ⟨e, he⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 lt'.le)
  refine ⟨e, by omega, fun y hy y0 => ?_⟩
  let y' : N := ⟨y, hy⟩
  have vy : v.valuation N y' ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact fun a => y0 (congrArg Subtype.val a)
  set k := -WithZero.log (v.valuation N y') with hk
  have h1 : v.valuation N (y' ^ e / (p : N) ^ k) = 1 := by
    rw [map_div₀, map_pow, map_zpow₀, ← WithZero.exp_log vy, ← WithZero.exp_log vp,
      ← WithZero.exp_nsmul, ← WithZero.exp_zsmul, ← WithZero.exp_sub, ← WithZero.exp_zero]
    congr 1
    simp only [nsmul_eq_mul, smul_eq_mul, ← he, hk]; ring
  obtain ⟨a, b, hab⟩ := v.exists_primeCompl_mul_eq_of_integer (K := N) _ h1.le
  have hb : (b : 𝓞 N) ∉ v.asIdeal := b.2
  have ha : a ∉ v.asIdeal := by
    rw [← v.valuation_eq_one_iff_notMem (K := N), ← hab, map_mul, h1,
      (v.valuation_eq_one_iff_notMem (K := N)).2 hb, mul_one]
  refine ⟨k, algebraMap _ AlgebraicIntegers₃ a, algebraMap _ AlgebraicIntegers₃ (b : 𝓞 N), ha, hb, ?_⟩
  have := congrArg (fun x : N => (x : Qb)) hab
  push_cast at this
  exact this

lemma no_eig (hP : P.IsMaximal) (hp : p.Prime) (h : (p : AlgebraicIntegers₃) ∈ P) (N : Fld)
    [FiniteDimensional ℚ N] : ∃ e : ℕ, e.Coprime p ∧ ∀ z : Qb, z ^ e = p → ∀ g ∈ Ine P, g z = z →
      ∀ y ∈ N, y ≠ 0 → ∀ (ζ : Qb) (r : ℕ), r.Coprime p → ζ ^ r = 1 → ζ * g y = y → ζ = 1 := by
  obtain ⟨e, e0, he⟩ := unit_form hP hp h N
  obtain ⟨a, e', hc, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd e0 p hp.ne_one
  have hc' : e'.Coprime p := ((Nat.Prime.coprime_iff_not_dvd hp).2 hc).symm
  refine ⟨e', hc', fun z hz g hg gz y hy y0 ζ r hr hζ hgy => ?_⟩
  obtain ⟨k, A, B, hA, hB, e1⟩ := he y hy y0
  have ep := cop_pos hp hc'
  set x := y ^ p ^ a / z ^ k with hx
  have e2 : (x * B) ^ e' = ((A * B ^ (e' - 1) : AlgebraicIntegers₃) : Qb) := by
    have : x ^ e' = y ^ (p ^ a * e') / (p : Qb) ^ k := by
      rw [hx, div_pow, ← pow_mul, ← hz, ← zpow_natCast z, ← zpow_natCast (z ^ k), ← zpow_mul,
        ← zpow_mul, mul_comm k]
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ep.ne'
    change _ = (A : Qb) * (B : Qb) ^ (s.succ - 1)
    rw [mul_pow, this, ← e1]; simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]; ring
  let C : AlgebraicIntegers₃ := ⟨x * B, IsIntegral.of_pow ep (e2 ▸ (A * B ^ (e' - 1)).2)⟩
  have e3 : C ^ e' = A * B ^ (e' - 1) := NumberField.RingOfIntegers.ext e2
  have hC : C ∉ P := fun c => by
    have := P.pow_mem_of_mem c _ ep
    rw [e3] at this
    exact (hP.isPrime.mem_or_mem this).elim hA fun b => hB (hP.isPrime.mem_of_pow_mem _ b)
  obtain ⟨ξ, rfl, hξ⟩ := root_int (cop_pos hp hr) hζ
  have gx : (ξ : Qb) ^ p ^ a * g x = x := by
    rw [hx, map_div₀, map_zpow₀, gz, map_pow, ← mul_div_assoc, ← mul_pow, hgy]
  have e4 : ξ ^ p ^ a * g • C * B = C * g • B := NumberField.RingOfIntegers.ext (by
    change (ξ : Qb) ^ p ^ a * g (x * B) * B = x * B * g B
    rw [map_mul, ← mul_assoc, gx]; ring)
  have e5 : (ξ ^ p ^ a - 1) * (C * B) ∈ P := by
    have := P.sub_mem (P.mul_mem_left C (hg B)) (P.mul_mem_left (ξ ^ p ^ a * B) (hg C))
    convert this using 1
    linear_combination e4
  have e6 : ξ ^ p ^ a - 1 ∈ P := (hP.isPrime.mem_or_mem e5).resolve_right fun c =>
    (hP.isPrime.mem_or_mem c).elim hC hB
  have e7 := kummer_eq (not_mem_cop hP h hr) (y := 1) (y' := ξ ^ p ^ a)
    ((Ideal.ne_top_iff_one P).1 hP.ne_top) (by rw [pow_right_comm, hξ, one_pow, one_pow]) e6
  have : ξ = 1 := (pow_eq_one_iff_of_coprime (hr.pow_right a)).1 ⟨hξ, e7⟩
  rw [this]; rfl

lemma wild (hP : P.IsMaximal) (hp : p.Prime) (h : (p : AlgebraicIntegers₃) ∈ P) (N : Fld)
    [FiniteDimensional ℚ N] : ∃ e : ℕ, e.Coprime p ∧ ∀ z : Qb, z ^ e = p → ∀ w ∈ Ine P, w z = z →
      ∃ b : ℕ, w ^ p ^ b ∈ Gal N := by
  obtain ⟨N', fd, le, nm⟩ := exists_normal N
  have : (Gal N').Normal := ⟨fun n hn g => nm g n hn⟩
  have D0 : (Gal N').index ≠ 0 := by
    rw [Gal, ← IntermediateField.finrank_eq_fixingSubgroup_index]; exact Module.finrank_pos.ne'
  obtain ⟨b, M, hc, hD⟩ := Nat.exists_eq_pow_mul_and_not_dvd D0 p hp.ne_one
  have hc' : M.Coprime p := ((Nat.Prime.coprime_iff_not_dvd hp).2 hc).symm
  have M0 := cop_pos hp hc'
  have := fd_cyc M0
  obtain ⟨e, he, H⟩ := no_eig hP hp h (N' ⊔ cyclotomicSubfield₂ M)
  refine ⟨e, he, fun z hz w hw wz => ⟨b, mem_Gal.2 fun y hy => ?_⟩⟩
  set g := w ^ p ^ b with hg
  have gI : g ∈ Ine P := pow_mem hw _
  have gz : g z = z := mem_Gal_adjoin.1 (pow_mem (mem_Gal_adjoin.2 wz) _)
  have gM : g ^ M ∈ Gal N' := by rw [hg, ← pow_mul, ← hD]; exact (Gal N').pow_index_mem w
  have : NeZero M := ⟨M0.ne'⟩
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb M
  let u : ℕ → Qb := fun i => (g ^ i) y
  have uN : ∀ i, u i ∈ N' := fun i => mem_of_fixed fun n hn => by
    have := mem_Gal.1 (nm (g ^ i)⁻¹ n hn) y (le hy)
    rw [inv_inv] at this
    change (n * g ^ i) y = (g ^ i) y
    rw [show n * g ^ i = g ^ i * ((g ^ i)⁻¹ * n * g ^ i) by group, AlgEquiv.mul_apply, this]
  have key : ∀ j : ℕ, g (∑ i ∈ Finset.range M, (ω ^ j) ^ i • u i) =
      ∑ i ∈ Finset.range M, (ω ^ j) ^ i • u i := fun j => by
    have hj : (ω ^ j) ^ M = 1 := by rw [pow_right_comm, hω.pow_eq_one, one_pow]
    have e1 := resolv_eig u (g : Qb →+* Qb).toAddMonoidHom hj
      (by simpa [u] using mem_Gal.1 gM y (le hy)) (fun i => by
        change g ((ω ^ j) ^ i * (g ^ i) y) = (ω ^ j) ^ i * (g ^ (i + 1)) y
        rw [map_mul, map_pow, inertia_fixes_rootOfUnity_of_coprime hP hp h hc' hj gI, pow_succ' g, AlgEquiv.mul_apply])
    by_cases h0 : ∑ i ∈ Finset.range M, (ω ^ j) ^ i • u i = 0
    · rw [h0, map_zero]
    · have e2 := H z hz g gI gz _ (sum_mem fun i _ => mul_mem (pow_mem
        ((le_sup_right : cyclotomicSubfield₂ M ≤ _) (IntermediateField.subset_adjoin ℚ _ hj)) i)
        ((le_sup_left : N' ≤ _) (uN i))) h0 _ M hc' hj e1
      rw [e2, one_smul] at e1
      rw [e2]; exact e1
  have e3 : g ((M : Qb) • u 0) = (M : Qb) • u 0 := by
    rw [← resolv_sum u hω M0, map_sum]; exact Finset.sum_congr rfl fun j _ => key j
  simpa [u, M0.ne'] using e3

lemma pow_apply_root {g : G} {z c : Qb} (h : g z = c * z) (hc : g c = c) (k : ℕ) :
    (g ^ k) z = c ^ k * z := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, hc, h]; ring

lemma ratio_pow {g : G} {z : Qb} {e : ℕ} (hp : p.Prime) (hz : z ^ e = p) : (g z / z) ^ e = 1 := by
  rw [div_pow, ← map_pow, hz, map_natCast, div_self (by exact_mod_cast hp.ne_zero)]

lemma root_ne {z : Qb} {e : ℕ} (hp : p.Prime) (he : 0 < e) (hz : z ^ e = p) : z ≠ 0 := by
  rintro rfl; rw [zero_pow he.ne'] at hz; exact hp.ne_zero (by exact_mod_cast hz.symm)
variable {P : Ideal AlgebraicIntegers₃} {p : ℕ}

lemma ord_bot (hP : P.IsMaximal) (hp : p.Prime) (h : (p : AlgebraicIntegers₃) ∈ P) [NumberField (⊥ : Fld)]
    (u : (⊥ : Fld)ˣ) (hu : (u : (⊥ : Fld)) = p) : ord (placeUnder₆ ⊥ P) u = 1 := by
  have e : (placeUnder₆ ⊥ P).asIdeal = Ideal.span {(p : 𝓞 (⊥ : Fld))} := Ideal.ext fun a => by
    obtain ⟨n, rfl⟩ := bot_int a
    rw [Ideal.mem_span_singleton]
    refine (under_bot hp hP h n).trans ⟨fun d => by simpa using map_dvd (Int.castRingHom _) d,
      fun ⟨c, hc⟩ => (under_bot hp hP h n).1 ?_⟩
    rw [hc]; exact Ideal.mul_mem_right _ _ ((nat_mem_under _ _ _).2 h)
  have := (placeUnder₆ ⊥ P).intValuation_singleton (by exact_mod_cast hp.ne_zero) e
  rw [← HeightOneSpectrum.valuation_of_algebraMap (K := (⊥ : Fld))] at this
  rw [ord, hu, show (placeUnder₆ ⊥ P).valuation (⊥ : Fld) (p : (⊥ : Fld)) = _ from by simpa using this]
  simp

lemma moves (hP : P.IsMaximal) (hp : p.Prime) (h : (p : AlgebraicIntegers₃) ∈ P) {r : ℕ} (hr : r.Prime)
    (hc : r.Coprime p) {y : Qb} (hy : y ^ r = p) : ∃ g ∈ Ine P, g y ≠ y := by
  by_contra! H
  have := nf ⊥
  have := fd_cyc hr.pos
  have := fd_adjoin y
  have y0 := root_ne hp hr.pos hy
  have hG : GalOver ⊥ (cyclotomicSubfield₂ r ⊔ IntermediateField.adjoin ℚ {y}) := by
    refine ⟨bot_le, fun g _ x hx => ?_⟩
    rw [mem_Gal_sup, mem_Gal_cyc, mem_Gal_adjoin] at hx ⊢
    refine ⟨fun z hz => ?_, ?_⟩
    · rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hx.1 _ (by rw [← map_pow, hz, map_one])]
      exact g.apply_symm_apply z
    · have e1 : g⁻¹ y = g⁻¹ y / y * y := by field_simp
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, e1, map_mul x, hx.1 _ (ratio_pow hp hy), hx.2,
        ← e1]
      exact g.apply_symm_apply y
  let u : (⊥ : Fld)ˣ := Units.mk0 (p : (⊥ : Fld)) (by exact_mod_cast hp.ne_zero)
  have := dvd_ord hG (P := P) (fun g hg => mem_Gal_sup.2 ⟨mem_Gal_cyc.2 fun z hz =>
    inertia_fixes_rootOfUnity_of_coprime hP hp h hc hz hg.1, mem_Gal_adjoin.2 (H g hg.1)⟩) (r := r) u (y := y)
    ((le_sup_right : _ ≤ cyclotomicSubfield₂ r ⊔ _) (IntermediateField.mem_adjoin_simple_self ℚ y))
    (by simpa [u] using hy)
  rw [ord_bot hP hp h u rfl] at this
  exact hr.ne_one (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) this)

lemma closed_of (x : Qb) (Q : Qb → Prop) : IsClosed {g : G | Q (g x)} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro g hg
  have := fd_adjoin x
  have o := (isOpen_Gal (IntermediateField.adjoin ℚ {x})).preimage (continuous_const_mul g⁻¹)
  refine Filter.mem_of_superset (o.mem_nhds (by simp)) fun a ha hq => hg ?_
  have e : (g⁻¹ * a) x = x := mem_Gal_adjoin.1 ha
  have : a x = g x := by rw [← congrArg g e]; exact (g.apply_symm_apply _).symm
  simpa [this] using hq

lemma closed_Ine (P : Ideal AlgebraicIntegers₃) : IsClosed (Ine P : Set G) := by
  have : (Ine P : Set G) = ⋂ x : AlgebraicIntegers₃, {g : G | ∃ y : AlgebraicIntegers₃, (y : Qb) = g x ∧ y - x ∈ P} := by
    ext g
    simp only [SetLike.mem_coe, mem_Ine, Set.mem_iInter, Set.mem_ofPred_eq]
    refine forall_congr' fun x => ⟨fun a => ⟨_, rfl, a⟩, fun ⟨y, e, a⟩ => ?_⟩
    rwa [show g • x = y from NumberField.RingOfIntegers.ext e.symm]
  rw [this]
  exact isClosed_iInter fun x => closed_of (x : Qb) fun t => ∃ y : AlgebraicIntegers₃, (y : Qb) = t ∧ y - x ∈ P

lemma pow_root (hP : P.IsMaximal) (hp : p.Prime) (h : (p : AlgebraicIntegers₃) ∈ P) {r : ℕ} (hc : r.Coprime p)
    {y : Qb} (hy : y ^ r = p) {g : G} (hg : g ∈ Ine P) (k : ℕ) : (g ^ k) y = (g y / y) ^ k * y := by
  have := root_ne hp (cop_pos hp hc) hy
  exact pow_apply_root (by field_simp) (inertia_fixes_rootOfUnity_of_coprime hP hp h hc (ratio_pow hp hy) hg) k

lemma moves_all (hP : P.IsMaximal) (hp : p.Prime) (h : (p : AlgebraicIntegers₃) ∈ P) (y : ℕ → Qb) (S : Finset ℕ)
    (hS : ∀ r ∈ S, r.Prime ∧ r.Coprime p ∧ y r ^ r = p) : ∃ g ∈ Ine P, ∀ r ∈ S, g (y r) ≠ y r := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, by simp⟩
  | insert a S ha ih =>
    obtain ⟨g, hg, H⟩ := ih fun r hr => hS r (Finset.mem_insert_of_mem hr)
    obtain ⟨pa, ca, ya⟩ := hS a (Finset.mem_insert_self _ _)
    by_cases h0 : g (y a) = y a
    swap
    · exact ⟨g, hg, Finset.forall_mem_insert _ _ _ |>.2 ⟨h0, H⟩⟩
    obtain ⟨g', hg', m'⟩ := moves hP hp h pa ca ya
    refine ⟨g * g' ^ ∏ r ∈ S, r, mul_mem hg (pow_mem hg' _),
      Finset.forall_mem_insert _ _ _ |>.2 ⟨fun e => m' ?_, fun r hr => ?_⟩⟩
    · have y0 := root_ne hp pa.pos ya
      replace e : (g' ^ ∏ r ∈ S, r) (y a) = y a := g.injective (e.trans h0.symm)
      rw [pow_root hP hp h ca ya hg', mul_eq_right₀ y0] at e
      have cop : a.Coprime (∏ r ∈ S, r) := Nat.Coprime.prod_right fun r hr =>
        (Nat.coprime_primes pa (hS r (Finset.mem_insert_of_mem hr)).1).2 fun e => ha (e ▸ hr)
      exact (div_eq_one_iff_eq y0).1
        ((pow_eq_one_iff_of_coprime cop).1 ⟨ratio_pow hp ya, e⟩)
    · obtain ⟨-, cr, yr⟩ := hS r (Finset.mem_insert_of_mem hr)
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun r : ℕ => r) hr
      rw [AlgEquiv.mul_apply, pow_root hP hp h cr yr hg', hc, pow_mul, ratio_pow hp yr, one_pow,
        one_mul]
      exact H r hr

lemma exists_gen (hP : P.IsMaximal) (hp : p.Prime) (h : (p : AlgebraicIntegers₃) ∈ P) : ∃ s, Gen P p s := by
  have ex : ∀ r : ℕ, ∃ y : Qb, 0 < r → y ^ r = p := fun r => by
    by_cases h0 : 0 < r
    · exact (IsAlgClosed.exists_pow_nat_eq (p : Qb) h0).imp fun _ a _ => a
    · exact ⟨0, fun a => absurd a h0⟩
  choose y hy using ex
  classical
  obtain ⟨s, hs, H⟩ := (closed_Ine P).isCompact.inter_iInter_nonempty
    (fun r : {r : ℕ // r.Prime ∧ r.Coprime p} => {g : G | g (y r) ≠ y r})
    (fun r => closed_of (y r) (· ≠ y r)) (fun S => by
      obtain ⟨g, hg, H⟩ := moves_all hP hp h y (S.image Subtype.val) (fun r hr => by
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hr
        exact ⟨a.2.1, a.2.2, hy _ a.2.1.pos⟩)
      exact ⟨g, hg, Set.mem_iInter₂.2 fun r hr => H _ (Finset.mem_image_of_mem _ hr)⟩)
  refine ⟨s, hs, fun n hn z hz => ?_⟩
  have n0 := cop_pos hp hn
  have z0 := root_ne hp n0 hz
  rw [IsPrimitiveRoot.iff_orderOf]
  refine orderOf_eq_of_pow_and_pow_div_prime n0 (ratio_pow hp hz) fun r hr ⟨d, hd⟩ e => ?_
  have cr : r.Coprime p := Nat.Coprime.coprime_dvd_left ⟨d, hd⟩ hn
  rw [hd, Nat.mul_div_cancel_left _ hr.pos, div_pow, ← map_pow,
    div_eq_one_iff_eq (pow_ne_zero _ z0)] at e
  have hzd : (z ^ d) ^ r = p := by rw [← pow_mul, mul_comm, ← hd, hz]
  have e1 : (y r / z ^ d) ^ r = 1 := by
    rw [div_pow, hzd, hy r hr.pos, div_self (by exact_mod_cast hp.ne_zero)]
  refine Set.mem_iInter.1 H ⟨r, hr, cr⟩ ?_
  have e2 : y r = y r / z ^ d * z ^ d := by field_simp
  change s (y r) = y r
  rw [e2, map_mul, e, inertia_fixes_rootOfUnity_of_coprime hP hp h cr e1 hs]

end ArtinSoluble.FrobeniusInertiaGalois₂
