import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.FieldTheory.Resolvent.Eigenvector

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂
open Multiplicative Topology
theorem exists_valuationSubring_lying_over₂ {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (O : ValuationSubring L) :
    ∃ W : ValuationSubring Ω, (∀ a ∈ O, algebraMap L Ω a ∈ W) ∧ ∀ a, W.valuation (algebraMap L Ω a) = 1 → O.valuation a = 1 := by
  obtain ⟨W, h, o⟩ := IsLocalRing.exists_factor_valuationRing ((algebraMap L Ω).comp O.subtype)
  have e : ∀ a ∈ O, W.valuation (algebraMap L Ω a) = 1 → O.valuation a = 1 := fun a m v =>
    (O.valuation_eq_one_iff ⟨a, m⟩).1 (o.1 _ ((W.valuation_eq_one_iff ⟨_, h ⟨a, m⟩⟩).2 v))
  refine ⟨W, fun a m => h ⟨a, m⟩, fun a v => (O.mem_or_inv_mem a).elim (e a · v) fun m => ?_⟩
  simpa using e _ m (by simp [v])
theorem exists_algebraMap_eq_pow_of_fixed (kf : FixedRootsFiniteExtensions) {p : ℕ} [Fact p.Prime] {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] [Normal L Ω] (hp : (p : L) ≠ 0) (h : Ω) (o : ∀ s : Ω ≃ₐ[L] Ω, s h = h) :
    ∃ n a, algebraMap L Ω a = h ^ (p * n + 1) := by
  obtain ⟨n, c, a, e⟩ := ((kf p L Ω hp).1 inferInstance h o).1
  obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime c.symm (Fact.out : p.Prime).one_lt
  exact ⟨n * m / p, a ^ m, by rw [← hm, Nat.div_add_mod, map_pow, e, pow_mul]⟩
theorem unramifiedCharacters_of_hypotheses (kf : ProPGrothendieck.MarkedExtensions₂.FixedRootsFiniteExtensions) (fv : ProPGrothendieck.MarkedExtensions₂.FV) : ProPGrothendieck.MarkedExtensions₂.UnramifiedCharacters₃ := by
  intro p _ k Ω _ _ _ _ _ L _ A R hp fg hA hR
  classical
  have p0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : NeZero (p : k) := ⟨hp⟩
  have : IsAlgClosure L Ω := ⟨inferInstance, inferInstance⟩
  have hL : (p : L) ≠ 0 := by rw [← map_natCast (algebraMap k L)]; exact (map_ne_zero _).2 hp
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k p
  have hψ := AddChar.zmodChar_primitive_of_primitive_root p hζ
  generalize AddChar.zmodChar p hζ.pow_eq_one = ψ at hψ
  have ψi : ∀ a b, algebraMap k Ω (ψ a) = algebraMap k Ω (ψ b) → a = b := fun a b e => sub_eq_zero.1 ((hψ.zmod_char_eq_one_iff p _).1 (by
    rw [AddChar.map_sub_eq_div, (algebraMap k Ω).injective e, div_self (ψ.val_isUnit b).ne_zero]))
  have ψp : ∀ a, algebraMap k Ω (ψ a) ^ p = 1 := fun a => by rw [← map_pow, ← AddChar.map_nsmul_eq_pow]; simp
  have sk : ∀ (s : Ω ≃ₐ[L] Ω) c, s (algebraMap k Ω c) = algebraMap k Ω c := fun s c => s.commutes (algebraMap k L c)
  obtain ⟨T, hT⟩ := fv p k L (A.preimage (↑) Subtype.val_injective.injOn) hp ((IntermediateField.fg_top_iff).2 (IntermediateField.essFiniteType_iff.2 fg))
  refine (T.finite_toSet.biUnion (t := fun t => {l : (Ω ≃ₐ[L] Ω) →* Multiplicative (ZMod p) | ∃ y : Ω, y ≠ 0 ∧ y ^ p = t ∧ ∀ s, s y = algebraMap k Ω (ψ (l s).toAdd) * y})
    fun t _ => Set.Subsingleton.finite ?_).subset ?_
  · rintro l ⟨y, y0, y1, y2⟩ l' ⟨z, z0, z1, z2⟩
    obtain ⟨i, -, e⟩ := (hζ.map_of_injective (algebraMap k Ω).injective).eq_pow_of_pow_eq_one (ξ := y / z) (by rw [div_pow, y1, ← z1, div_self (pow_ne_zero _ z0)])
    refine MonoidHom.ext fun s => toAdd.injective (ψi _ _ (mul_right_cancel₀ y0 ?_))
    rw [← y2, (div_eq_iff z0).1 e.symm, map_mul, map_pow, sk, z2]
    ring
  rintro l ⟨l1, l2⟩
  obtain ⟨y, f, y0, y1, y2⟩ : ∃ (y : Ω) (f : L), y ≠ 0 ∧ y ^ p = f ∧ ∀ s, s y = algebraMap k Ω (ψ (l s).toAdd) * y := by
    obtain ⟨y, y0, y2⟩ := exists_resolvent_ne_zero₂ (((algebraMap k L : k →* L).comp ψ.toMonoidHom).toHomUnits.comp l)
      (Filter.mem_of_superset ((l1.isOpen_fiber 1).mem_nhds (map_one l)) fun s o => by simp [show l s = 1 from o])
    replace y2 : ∀ s, s y = algebraMap k Ω (ψ (l s).toAdd) * y := y2
    obtain ⟨n, a, e⟩ := exists_algebraMap_eq_pow_of_fixed kf hL (y ^ p) fun s => by rw [map_pow, y2, mul_pow, ψp, one_mul]
    refine ⟨y ^ (p * n + 1), a, pow_ne_zero _ y0, by rw [← pow_mul, mul_comm, pow_mul]; exact e.symm, fun s => ?_⟩
    rw [map_pow, y2, mul_pow, pow_succ (algebraMap k Ω _), pow_mul, ψp, one_pow, one_mul]
  suffices Kv p k (A.preimage (↑) Subtype.val_injective.injOn) f by
    obtain ⟨t, m, a, rfl⟩ := hT f this
    have a0 : (a : Ω) ≠ 0 := fun o => pow_ne_zero p y0 (by simp [y1, o, p0])
    refine Set.mem_biUnion m ⟨y / a, div_ne_zero y0 a0, by rw [div_pow, y1]; simp [a0], fun s => ?_⟩
    rw [map_div₀, y2, show s a = a from s.commutes a, mul_div_assoc]
  intro O O1 O2
  obtain ⟨W, W1, W2⟩ := exists_valuationSubring_lying_over₂ (Ω := Ω) O
  by_contra! no
  have ev : ∀ i ≠ (0 : ZMod p), ∀ w : Ω, (∀ s : Ω ≃ₐ[L] Ω, s w = algebraMap k Ω (ψ (i * (l s).toAdd)) * w) → W.valuation w ≠ 1 := fun i i0 w e v => by
    obtain ⟨n, a, ha⟩ := exists_algebraMap_eq_pow_of_fixed kf hL (w ^ (i⁻¹).val / y) fun s => by
      rw [map_div₀, map_pow, e, y2, mul_pow, ← map_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_zmod_val, inv_mul_cancel_left₀ i0,
        mul_div_mul_left _ _ ((map_ne_zero _).2 (ψ.val_isUnit _).ne_zero)]
    refine no (a * f ^ n) (W2 _ ?_)
    have : algebraMap L Ω ((a * f ^ n) ^ p * f) = (w ^ (i⁻¹).val) ^ ((p * n + 1) * p) := by
      simp only [map_mul, map_pow, ha, show algebraMap L Ω f = y ^ p from y1.symm]
      rw [← mul_pow, mul_assoc, ← pow_mul y, ← pow_succ, ← mul_pow, div_mul_cancel₀ _ y0, ← pow_mul]
    simp [this, v]
  have SL : Algebra.adjoin k (A : Set Ω) ≤ L.toSubalgebra := Algebra.adjoin_le hA
  have SW : ∀ x ∈ Algebra.adjoin k (A : Set Ω), x ∈ W := fun x hx => by
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact W1 ⟨x, hA x hx⟩ (O2 _ (by simpa using hx))
    | algebraMap c => exact W1 _ (O1 c)
    | add x y _ _ a b => exact add_mem a b
    | mul x y _ _ a b => exact mul_mem a b
  have RW : ∀ x ∈ R, x ∈ W := fun x hx => by
    obtain ⟨z, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (IsIntegral.map_of_comp_eq (T := W)
      ((Algebra.adjoin k (A : Set Ω)).val.toRingHom.codRestrict W fun x => SW x x.2) (RingHom.id Ω) rfl ((hR x).1 hx))
    exact z.2
  have st : ∀ s : Ω ≃ₐ[L] Ω, ∀ x ∈ R, s x ∈ R := fun s x hx =>
    (hR _).2 (IsIntegral.map_of_comp_eq (RingHom.id _) (s : Ω →+* Ω) (RingHom.ext fun a => by exact (s.commutes ⟨a.1, SL a.2⟩).symm) ((hR x).1 hx))
  have : IsInvariantSubring (Ω ≃ₐ[L] Ω) R := ⟨st⟩
  let u : k →+* R := (algebraMap k Ω).codRestrict R fun c => (hR _).2 (isIntegral_algebraMap (x := algebraMap k (Algebra.adjoin k (A : Set Ω)) c))
  obtain ⟨m, hm, le⟩ := Ideal.exists_le_maximal ((IsLocalRing.maximalIdeal W).comap (R.subtype.codRestrict W fun x => RW x x.2)) Ideal.IsPrime.ne_top'
  have ei := smul_sub_mem_of_eigenvectors_mem ((u : k →* R).compAddChar ψ) (hψ.compMulHom_of_isPrimitive u.injective) (fun s a => Subtype.ext (sk s _)) l m
    (fun o => hm.ne_top (m.eq_top_of_isUnit_mem o (map_natCast u p ▸ hp.isUnit.map u)))
    fun i i0 w e => le ((W.valuation_lt_one_iff ⟨w, RW _ w.2⟩).2 ((W.valuation_le_one ⟨w, RW _ w.2⟩).lt_of_ne (ev i i0 w fun s => congrArg Subtype.val (e s))))
  have rs : ∀ x : R, ∃ c, x - u c ∈ m := by
    obtain rfl : R = (integralClosure (Algebra.adjoin k (A : Set Ω)) Ω).toSubring := Subring.ext hR
    have : Algebra.FiniteType k (Algebra.adjoin k (A : Set Ω)) := (Subalgebra.fg_iff_finiteType _).1 ⟨A, rfl⟩
    exact @exists_sub_algebraMap_mem_maximal k (Algebra.adjoin k (A : Set Ω)) (integralClosure (Algebra.adjoin k (A : Set Ω)) Ω) _ _ _ _ _ _ _ _ m hm
  refine ev 1 one_ne_zero 1 (fun s => ?_) (map_one _)
  obtain ⟨t, t1, t2⟩ := exists_conj_primes_of_agree_on_invariants l.ker st (m.comap (MulSemiringAction.toRingHom _ R s⁻¹)) m fun z o =>
    let d := ei z (fun g a => Subtype.ext (o g a)) s⁻¹
    ⟨fun a : s⁻¹ • z ∈ m => by simpa using sub_mem a d, fun a => by simpa using add_mem d a⟩
  have a : l t = 1 := ψi (l t).toAdd 0 (mul_right_cancel₀ y0 (by rw [← y2, t1 y fun g o => by simp [y2, show l g = 1 from o]]; simp))
  have b := l2 m hm (t * s) fun x z e => by
    obtain ⟨c, o⟩ := rs x
    simpa using sub_mem (t2 (s • (x - u c)) (z - u c) (by
      change z.1 - algebraMap k Ω c = t (s (x.1 - algebraMap k Ω c))
      rw [map_sub, map_sub, sk, sk, e]; rfl) (by simpa using o)) o
  rw [map_mul, a, one_mul] at b
  simp [b]
end ProPGrothendieck.MarkedExtensions₂
