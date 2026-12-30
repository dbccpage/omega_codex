import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.DecompositionGroups.DivisibleClassesStatements

noncomputable section
namespace ProPGrothendieck.RestrictedRamification.B
open Multiplicative Finset
variable {p : ℕ} [hp : Fact p.Prime] {D B A : Type} [Group D] [CommRing B] [IsDomain B] [MulSemiringAction D B] [CommGroup A] (θ : D →* Multiplicative ℤ_[p]) (g₀ : D)
def memTowerLayer (n : ℕ) (b : B) : Prop := b ≠ 0 ∧ ∀ g, (p : ℤ_[p]) ^ n ∣ (θ g).toAdd → g • b = b
def conjugateProductHom (k : ℕ) : B →* B := ∏ i ∈ range k, MulDistribMulAction.toMonoidHom B (g₀ ^ i)
def powMemTower (b : B) : Prop := b ≠ 0 ∧ ∃ n, ∀ g, θ g = 1 → g • b ^ p ^ n = b ^ p ^ n
variable {θ g₀} {n : ℕ} {b b' : B}
omit [IsDomain B] in
theorem conjugateProductHom_apply (k : ℕ) (b : B) : conjugateProductHom g₀ k b = ∏ i ∈ range k, g₀ ^ i • b := by simp [conjugateProductHom]
omit [IsDomain B] in
theorem memTowerLayer.cg (h : memTowerLayer θ n b) {g g' : D} (e : (p : ℤ_[p]) ^ n ∣ (θ g).toAdd - (θ g').toAdd) : g • b = g' • b := by
  rw [← mul_inv_cancel_left g' g, mul_smul, h.2 (g'⁻¹ * g) (by simpa [neg_add_eq_sub] using e)]
theorem memTowerLayer.mul (h : memTowerLayer θ n b) (h' : memTowerLayer θ n b') : memTowerLayer θ n (b * b') := ⟨mul_ne_zero h.1 h'.1, fun g e => by rw [smul_mul', h.2 g e, h'.2 g e]⟩
theorem memTowerLayer.pow (h : memTowerLayer θ n b) (k : ℕ) : memTowerLayer θ n (b ^ k) := ⟨pow_ne_zero _ h.1, fun g e => by rw [smul_pow', h.2 g e]⟩
omit [IsDomain B] in
theorem memTowerLayer.le (h : memTowerLayer θ n b) {k} (l : n ≤ k) : memTowerLayer θ k b := ⟨h.1, fun g e => h.2 g ((pow_dvd_pow _ l).trans e)⟩
omit [IsDomain B] in
theorem memTowerLayer.sm (h : memTowerLayer θ n b) (g : D) : memTowerLayer θ n (g • b) := ⟨(smul_ne_zero_iff_ne g).2 h.1, fun u e => by rw [← mul_smul]; exact h.cg (by simpa using e)⟩
variable (o : θ g₀ = ofAdd 1)
include o
theorem memTowerLayer.nm (h : memTowerLayer θ n b) : memTowerLayer θ 0 (conjugateProductHom g₀ (p ^ n) b) ∧ (∀ g : D, conjugateProductHom g₀ (p ^ n) (g • b) = conjugateProductHom g₀ (p ^ n) b) ∧ ∀ k, conjugateProductHom g₀ (p ^ n * k) b = conjugateProductHom g₀ (p ^ n) b ^ k := by
  have a : g₀ • conjugateProductHom g₀ (p ^ n) b = conjugateProductHom g₀ (p ^ n) b := mul_right_cancel₀ h.1 (by
    have := (prod_range_succ' (g₀ ^ · • b) (p ^ n)).symm.trans (prod_range_succ _ _)
    rw [pow_zero, one_smul, h.2 (g₀ ^ p ^ n) (by simp [o])] at this
    simpa only [conjugateProductHom_apply, Finset.smul_prod', ← mul_smul, ← pow_succ'] using this)
  have c : ∀ g : D, g • conjugateProductHom g₀ (p ^ n) b = conjugateProductHom g₀ (p ^ n) b := fun g => by
    refine Eq.trans ?_ ((MulAction.stabilizer D _).pow_mem a ((θ g).toAdd.appr n))
    rw [conjugateProductHom_apply, Finset.smul_prod', Finset.smul_prod']
    exact prod_congr rfl fun i _ => (h.sm _).cg (by simpa [o] using Ideal.mem_span_singleton.1 (PadicInt.appr_spec n _))
  refine ⟨⟨by rw [conjugateProductHom_apply]; exact prod_ne_zero_iff.2 fun i _ => (h.sm _).1, fun g _ => c g⟩, fun g => ?_, fun k => ?_⟩
  · rw [← c g, conjugateProductHom_apply, conjugateProductHom_apply, Finset.smul_prod']
    exact prod_congr rfl fun i _ => by rw [← mul_smul, ← mul_smul]; exact h.cg (by simp [add_comm])
  · induction k with
    | zero => simp [conjugateProductHom_apply]
    | succ k ih =>
      rw [pow_succ, ← ih, mul_add, mul_one, conjugateProductHom_apply, conjugateProductHom_apply, conjugateProductHom_apply, prod_range_add]
      exact congrArg _ (prod_congr rfl fun i _ => h.cg (by simp [o]))
theorem exists_invariant_form_on_roots (hc : ∀ b : B, b ≠ 0 → (∀ g, θ g = 1 → g • b = b) → ∃ n, memTowerLayer θ n b) (S : ℕ → B → A) (s1 : ∀ j a a', memTowerLayer θ 0 a → memTowerLayer θ 0 a' → S j (a * a') = S j a * S j a')
    (s2 : ∀ j a, memTowerLayer θ 0 a → S j a = S (j + 1) a ^ p) (s3 : ∀ n b, memTowerLayer θ n b → S n (conjugateProductHom g₀ (p ^ n) b) = 1) : ∃ T : B → A, ∀ b, powMemTower θ b →
    (∀ b', powMemTower θ b' → T (b * b') = T b * T b' ∧ ((∀ g, θ g = 1 → g • b * b' = b * g • b') → T b = T b')) ∧ (∀ g : D, T (g • b) = T b) ∧ (∀ n, b ^ p ^ n = 1 → T b = 1) ∧ (memTowerLayer θ 0 (b ^ p) → T b = S 1 (b ^ p)) := by
  classical
  have f1 : ∀ n, memTowerLayer θ n (1 : B) := fun n => ⟨one_ne_zero, fun g _ => smul_one g⟩
  have s0 : ∀ j, S j 1 = 1 := fun j => by simpa using s3 j 1 (f1 j)
  have sp : ∀ j a, memTowerLayer θ 0 a → ∀ k, S j (a ^ k) = S j a ^ k := fun j a h k => by
    induction k with
    | zero => simp [s0]
    | succ k ih => rw [pow_succ, pow_succ, s1 _ _ _ (h.pow k) h, ih]
  have sq : ∀ k j a, memTowerLayer θ 0 a → S (j + k) (a ^ p ^ k) = S j a := fun k j a h => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, pow_mul, sp _ _ (h.pow _), ← add_assoc, ← s2 _ _ (h.pow _), ih]
  let v : ℕ → B → A := fun n b => S (n + n) (conjugateProductHom g₀ (p ^ n) (b ^ p ^ n))
  have up : ∀ {n k b}, memTowerLayer θ n (b ^ p ^ n) → n ≤ k → memTowerLayer θ k (b ^ p ^ k) ∧ v k b = v n b := fun {n k b} h l => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le l
    refine ⟨by rw [pow_add, pow_mul]; exact (h.pow _).le l, ?_⟩
    simp only [v]
    rw [pow_add, pow_mul, map_pow, (h.nm o).2.2, ← pow_mul, ← pow_add, add_add_add_comm, sq _ _ _ (h.nm o).1]
  obtain ⟨T, t⟩ : ∃ T : B → A, ∀ {n b}, memTowerLayer θ n (b ^ p ^ n) → T b = v n b := ⟨fun b => if h : ∃ n, memTowerLayer θ n (b ^ p ^ n) then v h.choose b else 1, fun {n b} h => by
    have e : ∃ n, memTowerLayer θ n (b ^ p ^ n) := ⟨n, h⟩
    simp only [dif_pos e]
    rw [← (up e.choose_spec (le_max_left _ n)).2, (up h (le_max_right _ _)).2]⟩
  have ex : ∀ b : B, powMemTower θ b → ∃ n, memTowerLayer θ n (b ^ p ^ n) := fun b ⟨z, n, h⟩ => by
    obtain ⟨k, f⟩ := hc _ (pow_ne_zero _ z) h
    exact ⟨n + k, by rw [pow_add, pow_mul]; exact (f.pow _).le le_add_self⟩
  have ko : ∀ {n} {b : B}, memTowerLayer θ n (b ^ p ^ n) → powMemTower θ b := fun {n b} h => ⟨ne_zero_pow (pow_ne_zero _ hp.out.ne_zero) h.1, n, fun g e => h.2 g (by simp [e])⟩
  have mu : ∀ b b', powMemTower θ b → powMemTower θ b' → T (b * b') = T b * T b' := fun b b' h h' => by
    obtain ⟨n, f⟩ := ex b h
    obtain ⟨k, f'⟩ := ex b' h'
    replace f := (up f (le_max_left n k)).1
    replace f' := (up f' (le_max_right n k)).1
    rw [t f, t f', t (mul_pow b b' _ ▸ f.mul f')]
    simp only [v]
    rw [mul_pow, map_mul, s1 _ _ _ (f.nm o).1 (f'.nm o).1]
  have fx : ∀ b, b ≠ 0 → (∀ g, θ g = 1 → g • b = b) → T b = 1 := fun b z h => by
    obtain ⟨n, f⟩ := hc b z h
    rw [t (f.pow _)]
    simp only [v]
    rw [map_pow, sq _ _ _ (f.nm o).1, s3 _ _ f]
  refine ⟨T, fun b h => ⟨fun b' h' => ⟨mu b b' h h', fun e => ?_⟩, fun g => ?_, fun n e => ?_, fun f => ?_⟩⟩
  · obtain ⟨n, f⟩ := ex b' h'
    obtain ⟨k, l⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero n hp.out.ne_zero)
    have u : powMemTower θ (b' ^ k) := ko (pow_right_comm b' _ _ ▸ f.pow k)
    have w : ∀ g, θ g = 1 → g • (b' * b' ^ k) = b' * b' ^ k := fun g q => by rw [← pow_succ', ← Nat.succ_eq_add_one, ← l]; exact f.2 g (by simp [q])
    refine mul_right_cancel (b := T (b' ^ k)) ?_
    rw [← mu _ _ h u, ← mu _ _ h' u, fx _ (mul_ne_zero h'.1 u.1) w, fx _ (mul_ne_zero h.1 u.1) fun g q => mul_left_cancel₀ ((smul_ne_zero_iff_ne g).2 h'.1) ?_]
    rw [← smul_mul', mul_left_comm, smul_mul', w g q, ← mul_assoc, e g q]
    ring
  · obtain ⟨n, f⟩ := ex b h
    rw [t f, t (smul_pow' g b _ ▸ f.sm g)]
    simp only [v]
    rw [← smul_pow', (f.nm o).2.1]
  · rw [t (e ▸ f1 n)]
    simp only [v, e, map_one, s0]
  · have := (f.nm o).2.2 p
    rw [t (n := 1) (by simpa using f.le zero_le_one), ← sq 1 1 _ f]
    simp only [v]
    rw [pow_zero, one_mul, conjugateProductHom_apply 1] at this
    simp [-map_pow, this]
omit o in
theorem torsion_eventually_prime_pow_smul_wp_eq_zero (w : PadicQuotientModule p) : ∀ᶠ n in Filter.atTop, p ^ n • w = 0 := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  filter_upwards [((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := p))).mul_const x).norm.eventually_le_const (u := 1) (by simp)] with n o
  exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_one.2 ⟨⟨_, o⟩, by simp; rfl⟩)
theorem rh_one_of_form_on_cocycles {G : Type} [Group G] [TopologicalSpace G] [T2Space G] [TopologicalSpace D] [CompactSpace D] {χ : G →* ℤ_[p]ˣ} {Z : Subgroup G} (π : D →* G) (cπ : Continuous π) (cθ : Continuous θ)
    (lc : ∀ b : B, IsLocallyConstant fun g : D => g • b) (hZ : ∀ g, π g ∈ Z ↔ θ g = 1) (su : ∀ u ∈ Z, ∃ g, π g = u) (ι : Multiplicative (PadicQuotientModule p) →* B) (i1 : Function.Injective ι)
    (i2 : ∀ (g : D) t, g • ι (ofAdd t) = ι (ofAdd ((χ (π g) : ℤ_[p]) • t))) (km : ∀ c ∈ TwistedTorsionCocycles χ Z, ∀ n, p ^ n • c = 0 → ∃ b : B, b ≠ 0 ∧ ∀ (g : D) (u : Z), π g = u → g • b = ι (ofAdd (c u)) * b)
    (S : ℕ → B → Multiplicative (PadicQuotientModule p)) (s1 : ∀ j a a', memTowerLayer θ 0 a → memTowerLayer θ 0 a' → S j (a * a') = S j a * S j a') (s2 : ∀ j a, memTowerLayer θ 0 a → S j a = S (j + 1) a ^ p)
    (s3 : ∀ n b, memTowerLayer θ n b → S n (conjugateProductHom g₀ (p ^ n) b) = 1) (s4 : ∃ b, memTowerLayer θ 0 (b ^ p) ∧ S 1 (b ^ p) ≠ 1 ∧ ∀ g : D, (π g = 1 → g • b = b) ∧ ∃ t, g • b = ι (ofAdd t) * b) (g : D) : HasEigenFormOnClasses χ Z (π g) 1 := by
  classical
  have : T2Space (Multiplicative ℤ_[p]) := inferInstanceAs (T2Space ℤ_[p])
  have : CompactSpace θ.ker := isCompact_iff_compactSpace.1 (isClosed_singleton.preimage cθ).isCompact
  let φ : θ.ker → Z := fun g => ⟨π g, (hZ g).2 g.2⟩
  have cφ : Continuous φ := (cπ.comp continuous_subtype_val).subtype_mk _
  have sφ : Function.Surjective φ := fun u => let ⟨g, e⟩ := su u u.2; ⟨⟨g, (hZ g).1 (e ▸ u.2)⟩, Subtype.ext e⟩
  have : CompactSpace Z := sφ.compactSpace cφ
  obtain ⟨T, t⟩ := exists_invariant_form_on_roots o (fun b z h => by
    obtain e | e := {g : D | g • b = b}ᶜ.eq_empty_or_nonempty
    · exact ⟨0, z, fun g _ => not_not.1 fun n => e.le n⟩
    obtain ⟨x, m, l⟩ := ((lc b).isOpen_fiber b).isClosed_compl.isCompact.exists_isMinOn e (continuous_toAdd.comp cθ).norm.continuousOn
    obtain ⟨n, q⟩ := PadicInt.exists_pow_neg_lt p (norm_pos_iff.2 fun a : (θ x).toAdd = 0 => m (h x a))
    exact ⟨n, z, fun g a => not_not.1 fun k => (l k).not_gt (((PadicInt.norm_le_pow_iff_mem_span_pow _ _).2 (Ideal.mem_span_singleton.2 a)).trans_lt q)⟩) S s1 s2 s3
  let K : (Z → PadicQuotientModule p) → B → Prop := fun c b => powMemTower θ b ∧ ∀ (g : D) (u : Z), π g = u → g • b = ι (ofAdd (c u)) * b
  obtain ⟨ρ, r⟩ : ∃ ρ : (Z → PadicQuotientModule p) → PadicQuotientModule p, ∀ c b, K c b → ρ c = (T b).toAdd := ⟨fun c => if h : ∃ b, K c b then (T h.choose).toAdd else 0, fun c b h => by
    have e : ∃ b, K c b := ⟨b, h⟩
    simp only [dif_pos e]
    rw [((t _ e.choose_spec.1).1 b h.1).2 fun g q => by rw [e.choose_spec.2 g (φ ⟨g, q⟩) rfl, h.2 g (φ ⟨g, q⟩) rfl]; ring]⟩
  have tw : ∀ {n} {w : PadicQuotientModule p}, p ^ n • w = 0 → ι (ofAdd w) ^ p ^ n = 1 := fun e => by rw [← map_pow, ← ofAdd_nsmul, e, ofAdd_zero, map_one]
  have ex : ∀ c ∈ TwistedTorsionCocycles χ Z, ∃ b, K c b := fun c m => by
    obtain ⟨n, q⟩ := (m.1.range_finite.eventually_all.2 fun w _ => torsion_eventually_prime_pow_smul_wp_eq_zero w).exists
    obtain ⟨b, z, h⟩ := km c m n (funext fun u => q _ ⟨u, rfl⟩)
    exact ⟨b, ⟨z, n, fun g e => by rw [smul_pow', h g (φ ⟨g, e⟩) rfl, mul_pow, tw (q _ ⟨_, rfl⟩), one_mul]⟩, h⟩
  refine ⟨ρ, ?_, fun w => ?_, fun c m c' m' => ?_⟩
  · obtain ⟨b, f, n, h⟩ := s4
    have z := ne_zero_pow hp.out.ne_zero f.1
    choose τ e using fun g => (h g).2
    have q : ∀ {g t}, g • b = ι (ofAdd t) * b → τ g = t := fun {g t} a => ofAdd.injective (i1 (mul_right_cancel₀ z ((e g).symm.trans a)))
    choose s hs using sφ
    have k : ∀ (g : D) (u : Z), π g = u → g • b = ι (ofAdd (τ (s u))) * b := fun g u a => by
      rw [← e, ← mul_inv_cancel_left g (s u), mul_smul, (h (g⁻¹ * s u)).1 (by rw [map_mul, map_inv, a, inv_mul_eq_one]; exact congrArg Subtype.val (hs u).symm)]
    have kb : powMemTower θ b := ⟨z, 1, fun g _ => by simpa using f.2 g (by simp)⟩
    refine ⟨fun u => τ (s u), ⟨fun A => (cφ.isClosedMap.isQuotientMap cφ fun u => ⟨_, hs u⟩).isOpen_preimage.1 ?_, fun u v => q ?_⟩, by rwa [r _ b ⟨kb, k⟩, (t b kb).2.2.2 f]⟩
    · refine ((IsLocallyConstant.iff_eventually_eq fun g : θ.ker => τ (s (φ g))).2 fun x => ?_) A
      filter_upwards [((lc b).comp_continuous continuous_subtype_val).eventually_eq x] with y a
      exact q ((e _).trans ((k y _ rfl).symm.trans (a.trans (k x _ rfl))))
    · have a : ∀ u, π (s u) = u := fun u => congrArg Subtype.val (hs u)
      rw [e, ← k (s u * s v) (u * v) (by simp [a]), mul_smul, e (s v), smul_mul', i2, e, a, ofAdd_add, map_mul]
      ring
  · obtain ⟨n, q⟩ := (torsion_eventually_prime_pow_smul_wp_eq_zero w).exists
    have k : powMemTower θ (ι (ofAdd w)) := ⟨((Group.isUnit _).map ι).ne_zero, n, fun g _ => by rw [tw q, smul_one]⟩
    rw [r _ _ ⟨k, fun g u e => by rw [i2, ← map_mul, ← ofAdd_add, sub_add_cancel, e]⟩, (t _ k).2.2.1 n (tw q), toAdd_one]
  · obtain ⟨b, ⟨z, n, k⟩, h⟩ := ex c m
    obtain ⟨b', ⟨z', n', k'⟩, h'⟩ := ex c' m'
    refine ⟨?_, fun e => ?_⟩
    · rw [r c b ⟨⟨z, n, k⟩, h⟩, r c' b' ⟨⟨z', n', k'⟩, h'⟩, ← toAdd_mul, ← ((t b ⟨z, n, k⟩).1 b' ⟨z', n', k'⟩).1]
      refine r _ _ ⟨⟨mul_ne_zero z z', n + n', fun g e => ?_⟩, fun g u e => ?_⟩
      · rw [mul_pow, smul_mul', pow_add, pow_mul, pow_mul' b', smul_pow' g (b ^ _), smul_pow' g (b' ^ _), k g e, k' g e]
      · rw [smul_mul', h g u e, h' g u e, Pi.add_apply, ofAdd_add, map_mul]
        ring
    · have a : ∀ x : D, x • g • b = g • (g⁻¹ * x * g) • b := fun x => by simp [mul_smul]
      rw [one_smul, r c b ⟨⟨z, n, k⟩, h⟩, ← (t b ⟨z, n, k⟩).2.1 g]
      refine r _ _ ⟨⟨(smul_ne_zero_iff_ne g).2 z, n, fun x q => ?_⟩, fun x u q => ?_⟩
      · rw [smul_pow', a, ← smul_pow', ← smul_pow', k _ (by simpa using q), smul_pow']
      · have l : θ (g⁻¹ * x * g) = 1 := by simpa using (hZ x).1 (q ▸ u.2)
        rw [a, h _ (φ ⟨_, l⟩) rfl, smul_mul', i2, e u (φ ⟨_, l⟩) (by simp [φ, q, mul_assoc])]
end ProPGrothendieck.RestrictedRamification.B
