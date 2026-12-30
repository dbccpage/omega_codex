import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.Steinberg
section
open scoped NumberField Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement GaloisComparison IsDedekindDomain WithZero
namespace WeilDeligneTheory

section abs
variable {Γ R : Type} [Group Γ] [CommRing R] [MulSemiringAction Γ R] {Q : Ideal R} {g : Γ}
def Unip (Q : Ideal R) (g : Γ) : Prop := ∀ i, ∀ a ∈ Q ^ i, g • a - a ∈ Q ^ (i + 1)
lemma Unip.mem (h : Unip Q g) {i a} (ha : a ∈ Q ^ i) : g • a ∈ Q ^ i := by
  simpa using add_mem (Ideal.pow_le_pow_right (Nat.le_succ i) (h i a ha)) ha
lemma unip_of (h1 : ∀ a, g • a - a ∈ Q) (h2 : ∀ a ∈ Q, g • a - a ∈ Q ^ 2) : Unip Q g := by
  intro i
  induction i with
  | zero => simpa using h1
  | succ i ih =>
    intro x hx
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) fun a b ha hb => ?_
    · have e : g • (a * b) - a * b = g • a * (g • b - b) + (g • a - a) * b := by
        rw [smul_mul']; ring
      have : g • a ∈ Q ^ i := by
        simpa using add_mem (Ideal.pow_le_pow_right (Nat.le_succ i) (ih a ha)) ha
      rw [e]
      refine add_mem ?_ ?_
      · rw [add_assoc, pow_add]; exact Ideal.mul_mem_mul this (h2 b hb)
      · rw [pow_succ]; exact Ideal.mul_mem_mul (ih a ha) hb
    · rw [smul_add, add_sub_add_comm]; exact add_mem ha hb
lemma Unip.pow (h : Unip Q g) (j : ℕ) : Unip Q (g ^ j) := by
  induction j with
  | zero => intro i a _; simp
  | succ j ih =>
    intro i a ha
    have := add_mem (h i _ (ih.mem ha)) (ih i a ha)
    rwa [sub_add_sub_cancel, ← mul_smul, ← pow_succ'] at this
lemma Unip.fix [IsNoetherianRing R] [IsDomain R] [hQ : Q.IsMaximal] (h : Unip Q g) {r : ℕ}
    (hr : (r : R) ∉ Q) (hg : g ^ r = 1) (a : R) : g • a = a := by
  have : ∀ i, g • a - a ∈ Q ^ i := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      refine (Ideal.IsMaximal.mul_mem_pow Q (a := r) ?_).resolve_left hr
      have h1 := Ideal.sum_mem _ fun j (_ : j ∈ Finset.range r) => h.pow j i _ ih
      have h2 : ∑ j ∈ Finset.range r, g ^ j • (g • a - a) = 0 := by
        simp only [smul_sub, ← mul_smul, ← pow_succ]
        rw [Finset.sum_range_sub fun j => g ^ j • a, hg]; simp
      rw [Finset.sum_sub_distrib, h2] at h1
      simpa [mul_sub] using neg_mem h1
  have h1 : g • a - a ∈ ⨅ i, Q ^ i := Ideal.mem_iInf.2 this
  rw [Ideal.iInf_pow_eq_bot_of_isDomain _ hQ.ne_top] at h1
  exact sub_eq_zero.1 h1
end abs

section ded
variable {R : Type} [CommRing R] [IsDedekindDomain R] (v : HeightOneSpectrum R)
lemma val_div {x y : R} (hy : y ≠ 0) (h : v.intValuation x ≤ v.intValuation y) :
    ∃ a, ∃ b ∉ v.asIdeal, x * b = y * a := by
  let K := FractionRing R
  have hy' : algebraMap R K y ≠ 0 := by simpa using hy
  obtain ⟨a, b, e⟩ := v.exists_primeCompl_mul_eq_of_integer (K := K)
    (algebraMap R K x / algebraMap R K y) (by
      rw [map_div₀, v.valuation_of_algebraMap, v.valuation_of_algebraMap]
      exact div_le_one_of_le₀ h zero_le)
  refine ⟨a, b, b.2, FaithfulSMul.algebraMap_injective R K ?_⟩
  rw [map_mul, map_mul, ← e, ← mul_assoc, mul_div_cancel₀ _ hy']
lemma exists_unif {x : R} (h0 : x ≠ 0) (hx : x ∈ v.asIdeal) : ∃ e : ℕ, 0 < e ∧ ∃ π u, u ∉ v.asIdeal ∧
    π ^ e = x * u ∧ π ∈ v.asIdeal ∧ π ≠ 0 ∧ ∀ a ∈ v.asIdeal, ∃ c, ∃ b ∉ v.asIdeal, a * b = π * c := by
  obtain ⟨π, hπ⟩ := v.intValuation_exists_uniformizer
  obtain ⟨e, he⟩ : ∃ e : ℕ, v.intValuation x = exp (-(e : ℤ)) := ⟨_, v.intValuation_if_neg h0⟩
  have e0 : e ≠ 0 := by
    rintro rfl
    exact (v.intValuation_eq_one_iff.1 (by simpa using he)) hx
  have h1 : v.intValuation (π ^ e) = v.intValuation x := by
    rw [map_pow, hπ, he, ← exp_nsmul]; simp
  obtain ⟨a, b, hb, h⟩ := val_div v h0 h1.le
  have hb' := v.intValuation_eq_one_iff.2 hb
  have ha : v.intValuation a = 1 := by
    have := congrArg v.intValuation h
    rw [map_mul, map_mul, h1, hb'] at this
    exact (mul_left_cancel₀ (v.intValuation_ne_zero x h0) this).symm
  have h2 : v.intValuation (π * b) = exp (-1 : ℤ) := by rw [map_mul, hπ, hb', mul_one]
  have h3 : π * b ≠ 0 := fun z => by rw [z, map_zero] at h2; exact exp_ne_zero h2.symm
  refine ⟨e, Nat.pos_of_ne_zero e0, π * b, a * b ^ (e - 1), ?_, ?_, ?_, h3, fun y hy => ?_⟩
  · rw [← v.intValuation_eq_one_iff, map_mul, map_pow, ha, hb']; simp
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero e0
    rw [← mul_assoc, ← h]; simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]; ring
  · simpa using (v.intValuation_le_pow_iff_mem _ 1).1 h2.le
  · exact val_div v h3 (h2 ▸ (v.intValuation_le_pow_iff_mem y 1).2 (by simpa using hy))
end ded

theorem tame_lemma (N : Fld) [FiniteDimensional ℚ N] (P : Ideal Zb) [hP : P.IsMaximal] {p : ℕ}
    (hp : p.Prime) (hpP : (p : Zb) ∈ P) : ∃ e : ℕ, 0 < e ∧ ∀ α : Zb, α ^ e = p → ∀ σ ∈ Ine P,
      ∀ ζ : Zb, ζ - 1 ∈ P → σ • α = ζ * α → ∃ j : ℕ, σ ^ p ^ j ∈ Gal N := by
  obtain ⟨N', hN', hle, hn⟩ := exists_normal N
  have := nf N'
  have : IsGalois ℚ N' := (InfiniteGalois.normal_iff_isGalois N').1 ⟨fun n h g => hn g n h⟩
  let ρ : G →* (N' ≃ₐ[ℚ] N') := AlgEquiv.restrictNormalHom N'
  have hρ : ∀ (g : G) (x : 𝓞 N'), algebraMap _ Zb (ρ g • x) = g • algebraMap _ Zb x :=
    fun g x => NumberField.RingOfIntegers.ext (AlgEquiv.restrictNormal_commutes g N' x)
  let v := placeUnderMaximalIdeal₃ N' P
  have hv : ∀ a, a ∈ v.asIdeal ↔ algebraMap _ Zb a ∈ P := fun _ => Iff.rfl
  have := v.isMaximal
  obtain ⟨e, e0, π, u, hu, h1, hπ, π0, h2⟩ := exists_unif v (x := p) (by simpa using hp.ne_zero)
    ((nat_mem_under N' P p).2 hpP)
  refine ⟨e, e0, fun α hα σ hσ ζ hζ hs => ?_⟩
  have α0 : α ≠ 0 := by rintro rfl; rw [zero_pow e0.ne'] at hα; exact hp.ne_zero (by exact_mod_cast hα.symm)
  have α0' : (α : Qb) ≠ 0 := fun h => α0 (NumberField.RingOfIntegers.ext h)
  have h1' : algebraMap _ Zb π ^ e = α ^ e * algebraMap _ Zb u := by
    rw [← map_pow, h1, map_mul, map_natCast, hα]
  obtain ⟨y, hy, hy'⟩ : ∃ y : Zb, algebraMap _ Zb π = y * α ∧ y ^ e = algebraMap _ Zb u := by
    have h : ((algebraMap _ Zb π : Zb) / α : Qb) ^ e = (algebraMap _ Zb u : Zb) := by
      rw [div_pow, div_eq_iff (pow_ne_zero _ α0'), mul_comm]
      exact congrArg (fun x : Zb => (x : Qb)) h1'
    exact ⟨⟨_, IsIntegral.of_pow e0 (h ▸ (algebraMap _ Zb u).2)⟩,
      NumberField.RingOfIntegers.ext (div_mul_cancel₀ _ α0').symm, NumberField.RingOfIntegers.ext h⟩
  have yP : y ∉ P := fun h => hu ((hv u).2 (hy' ▸ P.pow_mem_of_mem h e e0))
  have k1 : ∀ a, ρ σ • a - a ∈ v.asIdeal := fun a => by rw [hv, map_sub, hρ]; exact hσ _
  have k2 : ρ σ • π - π ∈ v.asIdeal ^ 2 := by
    obtain ⟨c, b, hb, h⟩ := h2 _ (k1 π)
    have h' := congrArg (algebraMap _ Zb) h
    rw [map_mul, map_mul, map_sub, hρ, hy, smul_mul', hs] at h'
    have h3 : y * algebraMap _ Zb c = ((σ • y - y) * ζ + y * (ζ - 1)) * algebraMap _ Zb b :=
      mul_right_cancel₀ α0 (by linear_combination -h')
    have h4 : c ∈ v.asIdeal := (hP.isPrime.mem_or_mem (h3 ▸ P.mul_mem_right _
      (add_mem (P.mul_mem_right _ (hσ y)) (P.mul_mem_left _ hζ)))).resolve_left yP
    refine (Ideal.IsMaximal.mul_mem_pow v.asIdeal (a := b) ?_).resolve_left hb
    rw [mul_comm, h, sq]; exact Ideal.mul_mem_mul hπ h4
  have k3 : Unip v.asIdeal (ρ σ) := unip_of k1 fun a ha => by
    obtain ⟨c, b, hb, h⟩ := h2 _ ha
    have hb' : ρ σ • b ∉ v.asIdeal := fun h => hb (by simpa using sub_mem h (k1 b))
    refine (Ideal.IsMaximal.mul_mem_pow v.asIdeal (a := ρ σ • b) ?_).resolve_left hb'
    have h' := congrArg (ρ σ • ·) h
    simp only [smul_mul'] at h'
    have : ρ σ • b * (ρ σ • a - a) = (ρ σ • π - π) * ρ σ • c + π * (ρ σ • c - c) - a * (ρ σ • b - b) := by
      linear_combination h' - h
    rw [this, sq]
    exact sub_mem (add_mem (Ideal.mul_mem_right _ _ (sq v.asIdeal ▸ k2)) (Ideal.mul_mem_mul hπ (k1 c)))
      (Ideal.mul_mem_mul ha (k1 b))
  obtain ⟨j, r, hr, ho⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos (ρ σ)).ne' p hp.ne_one
  have k4 := (k3.pow (p ^ j)).fix (r := r) (fun h => hr (by
    exact_mod_cast (int_mem hp hP hpP r).1 (by simpa using (nat_mem_under N' P r).1 h)))
    (by rw [← pow_mul, ← ho, pow_orderOf_eq_one])
  refine ⟨j, Gal_anti hle (mem_Gal.2 fun x hx => ?_)⟩
  obtain ⟨a, b, hb, e⟩ := IsFractionRing.div_surjective (A := 𝓞 N') (⟨x, hx⟩ : N')
  have k5 : ∀ a : 𝓞 N', (σ ^ p ^ j) ((a : N') : Qb) = (a : N') := fun a => by
    have := hρ (σ ^ p ^ j) a
    rw [map_pow, k4] at this
    exact (congrArg (fun x : Zb => (x : Qb)) this).symm
  have e' : x = ((a : N') : Qb) / (b : N') := (congrArg (fun x : N' => (x : Qb)) e).symm
  rw [e', map_div₀, k5, k5]
end WeilDeligneTheory
end
section
open scoped NumberField Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement GaloisComparison IsDedekindDomain IntermediateField NumberField
namespace WeilDeligneTheory
variable {l : ℕ} [hl : Fact l.Prime] {k : Fld} {P : Ideal Zb}

lemma prim_pow_eq {ζ : Qb} {n : ℕ} (h : IsPrimitiveRoot ζ n) (hn : n ≠ 0) (a b : ℕ) :
    ζ ^ a = ζ ^ b ↔ (a : ZMod n) = b := by
  have h' := h.isUnit_unit hn
  rw [ZMod.natCast_eq_natCast_iff, h'.eq_orderOf, ← pow_eq_pow_iff_modEq, Units.ext_iff]; simp

noncomputable def padicCyclotomicCharacter₃ (l : ℕ) [Fact l.Prime] : G →* ℤ_[l]ˣ :=
  (cyclotomicCharacter Qb l).comp (MulSemiringAction.toRingAut G Qb)
lemma padicCyclotomicCharacter_spec (g : G) {n : ℕ} {z : Qb} (hz : z ^ l ^ n = 1) :
    g z = z ^ (PadicInt.toZModPow n (padicCyclotomicCharacter₃ l g).val).val := cyclotomicCharacter.spec l g.toRingEquiv z hz

lemma exists_tower (a : Qb) : ∃ α : ℕ → Qb, α 0 = a ∧ ∀ n, α (n + 1) ^ l = α n := by
  choose f hf using fun x : Qb => IsAlgClosed.exists_pow_nat_eq x hl.out.pos
  exact ⟨fun n => f^[n] a, rfl, fun n => by simp only [Function.iterate_succ_apply', hf]⟩
lemma exists_zeta : ∃ ζ : ℕ → Qb, (∀ n, IsPrimitiveRoot (ζ n) (l ^ n)) ∧ ∀ n, ζ (n + 1) ^ l = ζ n := by
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb l
  obtain ⟨α, h0, h⟩ := exists_tower (l := l) z
  have h1 : ∀ n, α n ^ l ^ n = z := fun n => by
    induction n with
    | zero => simpa using h0
    | succ n ih => rw [pow_succ', pow_mul, h, ih]
  refine ⟨fun n => Nat.casesOn n 1 α, fun n => ?_, fun n => ?_⟩
  · rcases n with _ | n
    · simp
    · change IsPrimitiveRoot (α n) _
      rw [← orderOf_eq_prime_pow (x := α n) (by rw [h1]; exact hz.ne_one hl.out.one_lt)
        (by rw [pow_succ, pow_mul, h1, hz.pow_eq_one])]
      exact IsPrimitiveRoot.orderOf _
  · rcases n with _ | n
    · change α 0 ^ l = 1
      rw [h0, hz.pow_eq_one]
    · exact h n

theorem exists_kappa (l : ℕ) [hl : Fact l.Prime] {p : ℕ} (hp : p ≠ 0) : ∃ (α : ℕ → Qb) (κ : G → ℤ_[l]),
    (∀ n, α n ^ l ^ n = p) ∧ Continuous κ ∧ (∀ g h, κ (g * h) = κ g + (padicCyclotomicCharacter₃ l g).val * κ h) ∧
    ∀ g n, PadicInt.toZModPow n (κ g) = 0 ↔ g (α n) = α n := by
  obtain ⟨α, h0, h⟩ := exists_tower (l := l) (p : Qb)
  obtain ⟨ζ, hζ, hζ'⟩ := exists_zeta (l := l)
  have l0 : ∀ n, l ^ n ≠ 0 := fun n => pow_ne_zero _ hl.out.ne_zero
  have h1 : ∀ n, α n ^ l ^ n = p := fun n => by
    induction n with
    | zero => simpa using h0
    | succ n ih => rw [pow_succ', pow_mul, h, ih]
  have p0 : (p : Qb) ≠ 0 := by exact_mod_cast hp
  have a0 : ∀ n, α n ≠ 0 := fun n e => p0 (by rw [← h1 n, e, zero_pow (l0 n)])
  have : ∀ (g : G) n, ∃ c : ℕ, g (α n) = ζ n ^ c * α n := fun g n => by
    have : NeZero (l ^ n) := ⟨l0 n⟩
    obtain ⟨c, -, e⟩ := (hζ n).eq_pow_of_pow_eq_one (ξ := g (α n) / α n) (by
      rw [div_pow, ← map_pow, h1, map_natCast, div_self p0])
    exact ⟨c, by rw [e, div_mul_cancel₀ _ (a0 n)]⟩
  choose c hc using this
  have hd : ∀ g i, (l : ℤ) ^ i ∣ (c g (i + 1) : ℤ) - c g i := fun g i => by
    have e := congrArg (· ^ l) (hc g (i + 1))
    rw [← map_pow, mul_pow, h, hc, pow_right_comm, hζ'] at e
    have := (prim_pow_eq (hζ i) (l0 i) _ _).1 (mul_right_cancel₀ (a0 i) e)
    exact_mod_cast (Nat.modEq_iff_dvd.1 ((ZMod.natCast_eq_natCast_iff _ _ _).1 this))
  let κ : G → ℤ_[l] := fun g => PadicInt.ofIntSeq _
    (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub (fun i => c g i) l (hd g))
  have hκ : ∀ g n (a : ℕ), PadicInt.toZModPow n (κ g) = a ↔ g (α n) = ζ n ^ a * α n := fun g n a => by
    rw [PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub _ _ (hd g), hc, mul_left_inj' (a0 n),
      prim_pow_eq (hζ n) (l0 n), Int.cast_natCast]
  have hκ' : ∀ g n, g (α n) = ζ n ^ (PadicInt.toZModPow n (κ g)).val * α n := fun g n => by
    have : NeZero (l ^ n) := ⟨l0 n⟩
    exact (hκ g n _).1 (by simp)
  have coc : ∀ g h, κ (g * h) = κ g + (padicCyclotomicCharacter₃ l g).val * κ h := fun g s => by
    refine PadicInt.ext_of_toZModPow.1 fun n => ?_
    have : NeZero (l ^ n) := ⟨l0 n⟩
    have := (hκ (g * s) n ((PadicInt.toZModPow n (κ g)).val +
      (PadicInt.toZModPow n (padicCyclotomicCharacter₃ l g).val).val * (PadicInt.toZModPow n (κ s)).val)).2 (by
        rw [AlgEquiv.mul_apply, hκ' s, map_mul, map_pow, hκ' g, padicCyclotomicCharacter_spec g (hζ n).pow_eq_one]; ring)
    simpa using this
  have z : ∀ g n, PadicInt.toZModPow n (κ g) = 0 ↔ g (α n) = α n := fun g n => by
    simpa using hκ g n 0
  refine ⟨α, κ, h1, continuous_iff_continuousAt.2 fun g => ?_, coc, z⟩
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt l hε
  have := fd_adjoin (α n)
  have ho : IsOpen ((fun s => g⁻¹ * s) ⁻¹' (Gal ℚ⟮α n⟯ : Set G)) :=
    (isOpen_Gal _).preimage (continuous_const.mul continuous_id)
  filter_upwards [ho.mem_nhds (by simp)] with s hs
  refine lt_of_le_of_lt ?_ hn
  rw [dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
    ← mul_inv_cancel_left g s, coc, add_sub_cancel_left, map_mul, (z _ n).2 (mem_Gal_adjoin.1 hs),
    mul_zero]

omit hl in
lemma root_int {z : Qb} {r p : ℕ} (hr : r ≠ 0) (hz : z ^ r = p) : ∃ y : Zb, (y : Qb) = z ∧ y ^ r = p :=
  ⟨⟨z, IsIntegral.of_pow (Nat.pos_of_ne_zero hr) (hz ▸ isIntegral_natCast p)⟩, rfl,
    RingOfIntegers.ext hz⟩
omit hl in
lemma inertia_fixes_rootOfUnity₄ [P.IsMaximal] {r : ℕ} (hr : (r : Zb) ∉ P) {z : Qb} (hz : z ^ r = 1) {g : G}
    (hg : g ∈ Ine P) : g z = z := by
  obtain ⟨y, rfl, hy⟩ := root_int (p := 1) (r := r) (z := z) (by rintro rfl; simp at hr) (by simpa using hz)
  exact congrArg (fun y : Zb => (y : Qb)) (inertia_smul_rootOfUnity₃ hr (by simpa using hy) hg)
omit hl in
lemma frob_root [hP : P.IsMaximal] {r : ℕ} (hr : (r : Zb) ∉ P) {z : Qb} (hz : z ^ r = 1) {g : G}
    (hg : IsFrob k P g) : g z = z ^ qq k P := by
  have r0 : r ≠ 0 := by rintro rfl; simp at hr
  obtain ⟨y, rfl, hy⟩ := root_int (p := 1) r0 (by simpa using hz)
  rw [Nat.cast_one] at hy
  refine congrArg (fun y : Zb => (y : Qb)) (kummer_eq hr (y := y ^ qq k P) (y' := g • y)
    (fun h => hP.ne_top ?_) ?_ (hg.2 y))
  · exact (Ideal.eq_top_iff_one _).2 (hy ▸ P.pow_mem_of_mem (hP.isPrime.mem_of_pow_mem _ h) _
      (Nat.pos_of_ne_zero r0))
  · rw [← smul_pow', pow_right_comm, hy, smul_one, one_pow]
omit hl in
lemma pow_notMem [hP : P.IsMaximal] (h : (l : Zb) ∉ P) (n : ℕ) : ((l ^ n : ℕ) : Zb) ∉ P :=
  fun c => h (hP.isPrime.mem_of_pow_mem n (by simpa using c))
lemma epsH_eq_one_of_mem_inertia [hP : P.IsMaximal] (h : (l : Zb) ∉ P) {g : G} (hg : g ∈ Ine P) : padicCyclotomicCharacter₃ l g = 1 :=
  TensorProductLifting.ST.cyclotomicCharacter_eq_one_of_mem_inertia₃ hP h hg
lemma padicCyclotomicCharacter_frobenius₂ [hP : P.IsMaximal] (h : (l : Zb) ∉ P) {g : G} (hg : IsFrob k P g) :
    (padicCyclotomicCharacter₃ l g).val = qq k P := by
  refine PadicInt.ext_of_toZModPow.1 fun n => ?_
  have l0 : l ^ n ≠ 0 := pow_ne_zero _ hl.out.ne_zero
  have : NeZero (l ^ n) := ⟨l0⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb (l ^ n)
  simpa using (prim_pow_eq hζ l0 _ _).1 ((padicCyclotomicCharacter_spec g hζ.pow_eq_one).symm.trans
    (frob_root (pow_notMem h n) hζ.pow_eq_one hg))

omit hl in
lemma dvd_ord_root [NumberField k] [P.IsMaximal] {r : ℕ} (hr : (r : Zb) ∉ P) (u : kˣ) {α : Qb}
    (hα : α ^ r = ((u : k) : Qb)) (hI : ∀ g ∈ LocalInertiaGroup k P, g α = α) : (r : ℤ) ∣ ord (placeUnderMaximalIdeal₃ k P) u := by
  have r0 : r ≠ 0 := by rintro rfl; simp at hr
  have : NeZero r := ⟨r0⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb r
  have u0 : ((u : k) : Qb) ≠ 0 := by exact_mod_cast u.ne_zero
  have hα0 : α ≠ 0 := by rintro rfl; exact u0 (by rw [← hα, zero_pow r0])
  have := fd_adjoin α; have := fd_adjoin ζ
  have hG : GalOver k (k ⊔ (ℚ⟮α⟯ ⊔ ℚ⟮ζ⟯)) := ⟨le_sup_left, fun g hg s hs => by
    simp only [Gal_sup, Subgroup.mem_inf, mem_Gal_adjoin] at hs ⊢
    refine ⟨mul_mem (mul_mem hg hs.1) (inv_mem hg), ?_⟩
    obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one (ξ := g⁻¹ α / α) (by
      rw [div_pow, ← map_pow, hα, mem_Gal.1 (inv_mem hg) _ (u : k).2, div_self u0])
    obtain ⟨j, -, hj⟩ := hζ.eq_pow_of_pow_eq_one (ξ := g⁻¹ ζ) (by
      rw [← map_pow, hζ.pow_eq_one, map_one])
    rw [eq_div_iff hα0] at hi
    have e1 : s (g⁻¹ α) = g⁻¹ α := by rw [← hi, map_mul, map_pow, hs.2.1, hs.2.2]
    have e2 : s (g⁻¹ ζ) = g⁻¹ ζ := by rw [← hj, map_pow, hs.2.2]
    simp only [AlgEquiv.mul_apply, e1, e2]
    simp⟩
  refine dvd_ord hG (fun g hg => ?_) u
    ((le_sup_left.trans le_sup_right : ℚ⟮α⟯ ≤ _) (mem_adjoin_simple_self ℚ α)) hα
  simp only [Gal_sup, Subgroup.mem_inf, mem_Gal_adjoin]
  exact ⟨hg.2, hI g hg, inertia_fixes_rootOfUnity₄ hr hζ.pow_eq_one hg.1⟩

structure IsKum (l : ℕ) [Fact l.Prime] (P : Ideal Zb) (t : G → ℤ_[l]) : Prop where
  cont : Continuous t
  coc : ∀ g h, t (g * h) = t g + (padicCyclotomicCharacter₃ l g).val * t h
  ne : ∀ (k : Fld), FiniteDimensional ℚ k → ∃ σ ∈ LocalInertiaGroup k P, t σ ≠ 0
  ker : ∀ σ ∈ Ine P, t σ = 0 → ∀ N : Fld, FiniteDimensional ℚ N → ∃ m : ℕ, ¬ l ∣ m ∧ σ ^ m ∈ Gal N

theorem exists_kummer_character₃ [hP : P.IsMaximal] (h : (l : Zb) ∉ P) : ∃ t, IsKum l P t := by
  obtain ⟨p, hp, hpP⟩ := exists_prime_under P
  obtain ⟨α, κ, h1, h2, h3, h4⟩ := exists_kappa l hp.ne_zero
  refine ⟨κ, h2, h3, fun k hk => ?_, fun σ hσ h0 N hN => ?_⟩
  · by_contra! c
    have := nf k
    let u : kˣ := Units.mk0 p (by exact_mod_cast hp.ne_zero)
    have hd : ∀ n, ((l ^ n : ℕ) : ℤ) ∣ ord (placeUnderMaximalIdeal₃ k P) u := fun n => dvd_ord_root (pow_notMem h n) u
      (by simpa [u] using h1 n) fun g hg => (h4 g n).1 (by rw [c g hg, map_zero])
    have h0 : ord (placeUnderMaximalIdeal₃ k P) u = 0 := by
      by_contra h0
      have := Nat.le_of_dvd (Int.natAbs_pos.2 h0) (Int.natCast_dvd.1 (hd (ord (placeUnderMaximalIdeal₃ k P) u).natAbs))
      exact absurd (Nat.lt_pow_self hl.out.one_lt) (not_lt.2 this)
    have h5 : (placeUnderMaximalIdeal₃ k P).valuation k (u : k) < 1 :=
      ((placeUnderMaximalIdeal₃ k P).valuation_lt_one_iff_mem (K := k) (p : 𝓞 k)).2 ((nat_mem_under k P p).2 hpP)
    have h6 : (placeUnderMaximalIdeal₃ k P).valuation k (u : k) ≠ 0 := by simp
    rw [← WithZero.exp_log h6, neg_eq_zero.1 h0] at h5
    simp at h5
  · obtain ⟨e, e0, he⟩ := tame_lemma N P hp hpP
    obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd e0.ne' l hl.out.ne_one
    have m0 : m ≠ 0 := by rintro rfl; simp at hm
    obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq (α a) (Nat.pos_of_ne_zero m0)
    obtain ⟨y, rfl, hy⟩ := root_int (z := β) (p := p) e0.ne' (by rw [mul_comm, pow_mul, hβ, h1])
    have y0 : (y : Qb) ≠ 0 := fun c => hp.ne_zero (by
      have := h1 a
      rw [← hβ, c, zero_pow m0, zero_pow (pow_ne_zero _ hl.out.ne_zero)] at this
      exact_mod_cast this.symm)
    obtain ⟨ζ, hζ, hζ'⟩ := root_int (z := σ y / y) (p := 1) m0 (by
      rw [div_pow, ← map_pow, hβ, (h4 σ a).1 (by rw [h0, map_zero]), ← hβ, div_self (pow_ne_zero _ y0)]
      simp)
    have e1 : σ • y = ζ * y := RingOfIntegers.ext (by
      change σ y = (ζ : Qb) * y
      rw [hζ, div_mul_cancel₀ _ y0])
    have e2 : ∀ i : ℕ, ∃ η : Zb, η - ζ ^ i ∈ P ∧ σ ^ i • y = η * y := fun i => by
      induction i with
      | zero => exact ⟨1, by simp, by simp⟩
      | succ i ih =>
        obtain ⟨η, a, b⟩ := ih
        refine ⟨σ • η * ζ, ?_, by rw [pow_succ', mul_smul, b, smul_mul', e1, mul_assoc]⟩
        rw [pow_succ, ← sub_mul, ← sub_add_sub_cancel _ η]
        exact P.mul_mem_right _ (add_mem (hσ η) a)
    obtain ⟨η, a, b⟩ := e2 m
    obtain ⟨j, hj⟩ := he y hy _ (pow_mem hσ m) η (by simpa [hζ'] using a) b
    refine ⟨m * p ^ j, fun c => ?_, by rwa [pow_mul]⟩
    rcases (Nat.Prime.dvd_mul hl.out).1 c with c | c
    · exact hm c
    · exact h ((Nat.prime_dvd_prime_iff_eq hl.out hp).1 (hl.out.dvd_of_dvd_pow c) ▸ hpP)

theorem kummer : GaloisComparison.Kummer := fun l _ k P hk hP h => by
  obtain ⟨t, ht⟩ := exists_kummer_character₃ h
  obtain ⟨σ, a, b⟩ := ht.ne k hk
  exact ⟨fun g => t g, (continuous_subtype_val.comp ht.cont).continuousOn, fun g => (t g).2,
    fun g _ s _ => congrArg Subtype.val (ht.coc g s), σ, a, fun c => b (Subtype.ext c)⟩

namespace IsKum
variable {t : G → ℤ_[l]} (ht : IsKum l P t)
include ht
lemma one : t 1 = 0 := by simpa using ht.coc 1 1
variable [P.IsMaximal] (h : (l : Zb) ∉ P)
include h
lemma add {a : G} (ha : a ∈ Ine P) (b : G) : t (a * b) = t a + t b := by simp [ht.coc, epsH_eq_one_of_mem_inertia h ha]
lemma conj (g : G) {a : G} (ha : a ∈ Ine P) : t (g * a * g⁻¹) = (padicCyclotomicCharacter₃ l g).val * t a := by
  have := ht.coc g g⁻¹
  rw [mul_inv_cancel, ht.one] at this
  rw [mul_assoc, ht.coc, ht.add h ha]; linear_combination -this
lemma pow {a : G} (ha : a ∈ Ine P) (n : ℕ) : t (a ^ n) = n * t a := by
  induction n with
  | zero => simpa using ht.one
  | succ n ih => rw [pow_succ', ht.add h ha, ih]; push_cast; ring
lemma inv {a : G} (ha : a ∈ Ine P) : t a⁻¹ = -t a := by
  have := ht.add h ha a⁻¹
  rw [mul_inv_cancel, ht.one] at this; linear_combination -this
end IsKum
end WeilDeligneTheory
end
