import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.ConstantFieldExtension.AlgebraicPointsStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.Main

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine.Z
open IntermediateField NumberField ProPGrothendieck.MeasureValuedCocycles Filter
variable {p : ℕ} [hp : Fact p.Prime]
theorem exists_compatible_prime_pow_roots₂ {F : Type} [Field F] [IsAlgClosed F] (x : F) : ∃ τ : ℕ → F, ∀ n, τ n ^ p ^ n = x ∧ τ (n + 1) ^ p = τ n := by
  choose r h using fun y : F => IsAlgClosed.exists_pow_nat_eq y hp.out.pos
  refine ⟨fun n => r^[n] x, fun n => ⟨?_, by simp only [Function.iterate_succ_apply', h]⟩⟩
  induction n with
  | zero => simp
  | succ n i => simp only [Function.iterate_succ_apply', pow_succ', pow_mul, h, i]
theorem exists_ep_of_isAlgClosed (F : Type) [Field F] [CharZero F] [IsAlgClosed F] : ∃ ε : ℕ → F, IsCompatiblePrimitiveRootSystem₅ p ε := by
  obtain ⟨ζ, z⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot F p
  obtain ⟨τ, h⟩ := exists_compatible_prime_pow_roots₂ (p := p) ζ
  refine ⟨fun n => Nat.casesOn n 1 τ, ?_⟩
  rintro (_ | n)
  · exact ⟨by simp, by simpa [← (h 0).1] using z.pow_eq_one⟩
  · have c : orderOf (τ n) = p ^ (n + 1) := orderOf_eq_prime_pow (by rw [(h n).1]; exact z.ne_one hp.out.one_lt) (by rw [pow_succ, pow_mul, (h n).1, z.pow_eq_one])
    exact ⟨c ▸ IsPrimitiveRoot.orderOf (τ n), (h n).2⟩
theorem primitiveRoot_pow_eq_pow_iff_zmod₄ {F : Type} [Field F] {z : F} {n i j : ℕ} (h : IsPrimitiveRoot z (p ^ n)) : z ^ i = z ^ j ↔ (i : ZMod (p ^ n)) = j := by
  rw [(h.isOfFinOrder (NeZero.ne _)).pow_eq_pow_iff_modEq, ← h.eq_orderOf, ZMod.natCast_eq_natCast_iff]
theorem natCast_appr_eq_toZModPow (a : ℤ_[p]) (n : ℕ) : (a.appr n : ZMod (p ^ n)) = PadicInt.toZModPow n a := rfl
theorem exists_continuous_kummer_exponent {k F : Type} [Field k] [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] {ε τ : ℕ → F} {x : F} (e : ∀ n, IsPrimitiveRoot (ε n) (p ^ n) ∧ ε (n + 1) ^ p = ε n)
    (h : ∀ n, τ n ^ p ^ n = x ∧ τ (n + 1) ^ p = τ n) (t0 : ∀ n, τ n ≠ 0) (f : ∀ γ : F ≃ₐ[k] F, γ x = x) :
    ∃ κ : (F ≃ₐ[k] F) → ℤ_[p], Continuous κ ∧ ∀ γ n, γ (τ n) = ε n ^ (κ γ).appr n * τ n := by
  have A : ∀ γ : F ≃ₐ[k] F, ∃ a : ℤ_[p], ∀ n, γ (τ n) = ε n ^ a.appr n * τ n := fun γ => by
    have : ∀ n, ∃ i : ℕ, γ (τ n) = ε n ^ i * τ n := fun n => by
      obtain ⟨c, c1, b⟩ := exists_rootOfUnity_apply_eq_mul₂ (a := γ) (y := τ n) (NeZero.ne (p ^ n)) (by rw [(h n).1, f])
      obtain ⟨i, -, rfl⟩ := (e n).1.eq_pow_of_pow_eq_one c1
      exact ⟨i, b⟩
    choose i b using this
    have d : ∀ n, (p : ℤ) ^ n ∣ (i (n + 1) : ℤ) - i n := fun n => by
      have := congrArg (· ^ p) (b (n + 1))
      simp only [← map_pow, mul_pow] at this
      rw [pow_right_comm, (h n).2, (e n).2, b n, mul_left_inj' (t0 n), primitiveRoot_pow_eq_pow_iff_zmod₄ (e n).1] at this
      rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff_dvd_sub]
      simpa using this
    refine ⟨PadicInt.ofIntSeq _ (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub (fun n => i n) p d), fun n => ?_⟩
    rw [b n, mul_left_inj' (t0 n), primitiveRoot_pow_eq_pow_iff_zmod₄ (e n).1, natCast_appr_eq_toZModPow, PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub _ _ d]
    simp
  choose κ b using A
  refine ⟨κ, continuous_iff_continuousAt.2 fun γ => Metric.continuousAt_iff'.2 fun r r0 => ?_, b⟩
  obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p r0
  filter_upwards [((stabilizer_isOpen_of_isIntegral (K := k) (τ n)).preimage (continuous_const_mul γ⁻¹)).mem_nhds (show γ⁻¹ * γ ∈ MulAction.stabilizer _ (τ n) by simp)] with δ m
  have : δ (τ n) = γ (τ n) := γ.symm_apply_eq.1 m
  rw [b, b, mul_left_inj' (t0 n), primitiveRoot_pow_eq_pow_iff_zmod₄ (e n).1, natCast_appr_eq_toZModPow, natCast_appr_eq_toZModPow] at this
  refine lt_of_le_of_lt ?_ hn
  rw [dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, this, sub_self]
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {t : Ω} [IsAlgClosed Ω] [Algebra.IsAlgebraic ℚ⟮t⟯ Ω] (ht : Transcendental ℚ t) {γ : Ω ≃ₐ[ℚ⟮t⟯] Ω}
include ht
theorem nt_fixes_primePowRoots (h : γ ∈ ThricePuncturedProPKernel p t) (y : Ω) (m : y ∈ primePowRoots p t) : γ y = y := map_eq_self_of_map_one_sub_eq (nt_fixes_kuB ht h _ ⟨0, by simpa using m⟩)
theorem central_fixes_primePowRoots (h : ∀ u ∈ Ge ℚ⟮t⟯, γ * u * γ⁻¹ * u⁻¹ ∈ ThricePuncturedProPKernel p t) : ∀ y ∈ primePowRoots p t, γ y = y := by
  have : CharZero Ω := algebraRat.charZero Ω
  have B : ∀ u ∈ Ge ℚ⟮t⟯, ∀ w ∈ kuB p t, γ (u w) = u (γ w) := fun u g w m => by simpa using nt_fixes_kuB ht (h u g) _ (apply_mem_kummer_roots (u * γ) m)
  have A : ∀ u ∈ Ge ℚ⟮t⟯, ∀ w ∈ primePowRoots p t, γ (u w) = u (γ w) := fun u g w m => by simpa using nt_fixes_primePowRoots ht (h u g) _ (apply_mem_primePowRoots (u * γ) m)
  have g1 : ∀ u ∈ Ge ℚ⟮t⟯, ∀ c, c ^ p = 1 → u c = c := fun u g c o => geometric_fix_rootsOfUnity (p := p) g 1 c (by simpa)
  have f : ∀ m c, c ^ p ^ m = 1 → γ c = c := fun m c o => by
    obtain ⟨v, a⟩ := IsAlgClosed.exists_pow_nat_eq t (NeZero.pos p)
    obtain ⟨r, g, n⟩ := exists_geometric_aut_moving_root ht (.inl a)
    obtain ⟨y, b⟩ := IsAlgClosed.exists_pow_nat_eq t (NeZero.pos (p ^ (m + 1)))
    obtain ⟨i, d⟩ := (iterate_moves_root_and_transitive_on_roots ht g (fun z e k => n (by simpa using apply_eq_mul_of_pow_eq (c := 1) (NeZero.ne p) (g1 r g) (a.trans e.symm) (by simpa))) b).2 (c * y) (by rw [mul_pow, b, pow_succ, pow_mul, o, one_pow, one_mul])
    have := A _ (pow_mem g i) y ⟨_, b⟩
    rw [apply_eq_mul_of_pow_eq (NeZero.ne _) (geometric_fix_rootsOfUnity (pow_mem g i) (m + 1)) (y := y) (z := γ y) (by rw [← map_pow, b, algEquiv_apply_adjoin_gen]) d.symm, ← d, map_mul] at this
    exact mul_right_cancel₀ (fun z => (HyperbolicCurves.transcendental_inv_and_one_sub ht).1 (by rw [← b, (map_eq_zero γ).1 z, zero_pow (NeZero.ne _)])) this
  rintro y ⟨m, e⟩
  obtain ⟨v, c⟩ := IsAlgClosed.exists_pow_nat_eq (1 - t) (NeZero.pos p)
  have N := HyperbolicCurves.exists_inertia_moving_root_of_coordinate p (HyperbolicCurves.transcendental_inv_and_one_sub ht).2.2 (HyperbolicCurves.adjoin_inv_and_one_sub_eq (L := ℚ⟮t⟯) rfl).2
  obtain ⟨V, pl, l⟩ := N.1 0
  obtain ⟨⟨s, g⟩, i, n⟩ := (N.2 v c).1 V pl (by simpa using l)
  have t1 : V.valuation t = 1 := by simpa using V.valuation.map_one_sub_of_lt l
  obtain ⟨w, a, b⟩ : ∃ w, (1 - w ^ p) ^ p ^ m = t ∧ s w ≠ w := by
    by_contra! h
    exact n (by simpa using apply_eq_pow_mul_of_prod_roots (NeZero.ne (p ^ m)) (NeZero.ne p) (g1 s g) (c := 1) (y := v) fun w o => by simpa using h w (by simpa [c] using o))
  have := pow_eq_pow_of_inertia_moves_roots (y := γ w) (w := w) (m := m) pl i t1 (by simpa [algEquiv_apply_adjoin_gen] using congrArg γ a) a (fun o => b (γ.injective ((B s g w ⟨1, m, by simpa⟩).trans o))) b
  simpa using apply_eq_mul_of_pow_eq (c := 1) (NeZero.ne _) (f m) (e.trans a.symm) (by simp [this])
omit ht [IsAlgClosed Ω] [Algebra.IsAlgebraic ℚ⟮t⟯ Ω] in
theorem mem_geometric_of_valuation_sub_lt_one (O : ValuationSubring Ω) (o : ∀ r : ℕ, r.Prime → (r : Ω)⁻¹ ∈ O) (h : ∀ c ∈ O, IsAlgebraic ℚ c → O.valuation (γ c - c) < 1) : γ ∈ Ge ℚ⟮t⟯ := by
  have n : ∀ r : ℕ, (r : Ω)⁻¹ ∈ O := fun r => by
    induction r using Nat.recOnMul with
    | zero => simp
    | one => simp
    | prime r a => exact o r a
    | mul a b c d => rw [Nat.cast_mul, mul_inv]; exact mul_mem c d
  have a : ∀ c, IsAlgebraic ℚ c → c ∈ O := fun c a => mem_valuationSubring_of_isIntegral_base O (fun q => by
    rw [← q.num_div_den, div_eq_mul_inv, map_mul, map_inv₀, map_intCast, map_natCast]
    exact mul_mem (intCast_mem _ _) (n _)) a.isIntegral
  exact (mem_Ge_iff_fixes_algebraic _ _).2 fun c b => sub_eq_zero.1 (((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).1 (h c (a c b) b)).resolve_right fun k => k (a _ ((b.algHom (γ : Ω →+* Ω).toRatAlgHom).sub b).inv))
omit ht hp in
theorem locallyGeometricPointAlgebraic_of (p : ℕ) [hp : Fact p.Prime] (ar : CyclotomicCocycleAlgebraicPoint p) : LocallyGeometricPointAlgebraic p := by
  intro Ω _ _ t _ S V e x o ht _ sc A dl se
  obtain ⟨X, j, go⟩ := statementsWithoutReductionTheory_holds.1.1 p Ω t o ht ‹_›
  have := isAlgClosure_algebraicClosure_rat Ω
  have := this.isAlgClosed
  have : IsAlgClosure ℚ⟮t⟯ Ω := ⟨inferInstance, inferInstance⟩
  have : IsGalois ℚ⟮t⟯ Ω := {}
  have : CompactSpace S := isCompact_iff_compactSpace.1 sc.1.isCompact
  obtain ⟨-, -, su, -⟩ := exists_section_commuting_on_inertia go sc
  have jπ := go.2.2.2.1
  obtain ⟨ε, ep⟩ := exists_ep_of_isAlgClosed (p := p) (algebraicClosure ℚ Ω)
  obtain ⟨τ, h⟩ := exists_compatible_prime_pow_roots₂ (p := p) t
  have t0 : ∀ n, τ n ≠ 0 := fun n z => (HyperbolicCurves.transcendental_inv_and_one_sub ht).1 (by rw [← (h n).1, z, zero_pow (NeZero.ne _)])
  have pr : ∀ n, IsPrimitiveRoot (ε n).1 (p ^ n) := fun n => (ep n).1.map_of_injective (algebraMap (algebraicClosure ℚ Ω) Ω).injective
  obtain ⟨κ, kc, k⟩ := exists_continuous_kummer_exponent (k := ℚ⟮t⟯) (ε := fun n => (ε n).1) (fun n => ⟨pr n, congrArg Subtype.val (ep n).2⟩) h t0 algEquiv_apply_adjoin_gen
  have un : ∀ γ (b : ℤ_[p]), (∀ n, γ (τ n) = (ε n).1 ^ b.appr n * τ n) → κ γ = b := fun γ b d => PadicInt.ext_of_toZModPow.1 fun n =>
    (primitiveRoot_pow_eq_pow_iff_zmod₄ (pr n)).1 (mul_right_cancel₀ (t0 n) ((k γ n).symm.trans (d n)))
  choose s s1 s2 using id su
  have ak : ∀ γ ∈ S, κ (s (X.M.π (j γ))) = κ γ := fun γ m => un _ _ fun n => by
    rw [← k]
    exact γ.symm_apply_eq.1 (nt_fixes_primePowRoots ht (sc.2.1.le ⟨S.mul_mem (S.inv_mem m) (s1 _), (mem_geometric_iff_map_projection_eq_one go _).2 (by rw [map_mul, map_mul, map_inv, map_inv, s2, inv_mul_cancel])⟩) _ ⟨n, (h n).1⟩)
  have z : ∀ γ : Ω ≃ₐ[ℚ⟮t⟯] Ω, (∀ y ∈ primePowRoots p t, γ y = y) → κ γ = 0 := fun γ d => un _ _ fun n => by
    rw [d _ ⟨n, (h n).1⟩, (primitiveRoot_pow_eq_pow_iff_zmod₄ (pr n) (j := 0)).2 (by simp [natCast_appr_eq_toZModPow]), pow_zero, one_mul]
  have ku : ∀ (l : ℕ) [Fact l.Prime] V e y, IsPadicPlaceAtPoint t V e y → LocalGaloisElements t V e ⊆ S → IsLocalKummerCocycle ε (fun g => κ (s g)) l y := by
    intro l _ V e y ⟨y0, _, he, tV, et⟩ dl
    have kv : ∀ z : algebraicClosure ℚ Ω, z.1 ∈ V := fun z => mem_place_of_isAlgebraic he (mem_algebraicClosure_iff.1 z.2)
    let ι := e.comp ((algebraMap (algebraicClosure ℚ Ω) Ω).codRestrict V kv)
    refine ⟨y0, ι, fun n => ?_⟩
    have m : τ n ∈ V := mem_valuationSubring_of_pow_mem₂ (NeZero.ne _) ((h n).1 ▸ tV)
    refine ⟨e ⟨_, m⟩, by rw [← map_pow, ← et]; exact congrArg e (Subtype.ext (h n).1), fun σ g d => ?_⟩
    obtain ⟨γ, hγ⟩ := exists_algEquiv_lifting_local_aut he tV σ (by rw [et, σ.commutes])
    obtain rfl : X.M.π (j γ) = g := AlgEquiv.ext fun z => ι.injective (((congrArg e (Subtype.ext (jπ γ z))).trans (hγ ⟨z.1, kv z⟩).2).trans (d z).symm)
    simp only [ak γ (dl ⟨σ, hγ⟩)]
    rw [← (hγ ⟨_, m⟩).2, ← map_pow]
    exact (congrArg e (Subtype.ext (k γ n))).trans (map_mul e ⟨_, kv (ε n ^ (κ γ).appr n)⟩ ⟨_, m⟩)
  have uz : ∀ l : ℕ, (∀ O : ValuationSubring Ω, (∀ n, l.Coprime n → (n : Ω)⁻¹ ∈ O) → ∀ γ ∈ S, (∀ c ∈ O, IsAlgebraic ℚ c → O.valuation (γ c - c) < 1) → ∀ y ∈ primePowRoots p t, γ y = y) → IsUnramifiedCocycleAt (fun g => κ (s g)) l := by
    intro l d w w1 w2 g i
    obtain ⟨O, o1, o2⟩ := exists_valuationSubring_over_prime₂ w w1
    obtain ⟨γ, c, rfl⟩ := su g
    refine (ak γ c).trans (z γ (d O (fun n a => o1 n fun b => ?_) γ c (o2 (γ : Ω →+* Ω) fun b => ⟨_, i b, (congrArg (· - b.1.1) (jπ γ b.1)).symm⟩)))
    obtain ⟨u, v, i⟩ := Nat.Coprime.cast (R := 𝓞 (algebraicClosure ℚ Ω)) a
    exact w1.ne_top ((Ideal.eq_top_iff_one _).2 (i ▸ add_mem (w.mul_mem_left _ w2) (w.mul_mem_left _ b)))
  obtain ⟨N, n0, hN⟩ := sc.2.2.2
  refine ar _ ε (fun g => κ (s g)) x o ep ⟨?_, fun g g' => ?_⟩ ((eventually_gt_atTop N).mono fun l b l1 => uz l fun O c γ m d =>
    central_fixes_primePowRoots ht (hN O (c N (l1.coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt n0.bot_lt b))) γ m d)) (fun l q n => (se l n).imp (fun ⟨V, e, y, a, b⟩ => ⟨y, ku l V e y a b⟩) fun b => uz l fun O c γ m d => ?_) (ku p V e x A dl)
  · have c : Continuous fun γ : S => X.M.π (j γ) := (X.M.π.continuous.comp go.1).comp continuous_subtype_val
    rw [(c.isClosedMap.isQuotientMap c fun g => ⟨⟨_, s1 g⟩, s2 g⟩).continuous_iff]
    exact (kc.comp continuous_subtype_val).congr fun γ => (ak γ γ.2).symm
  · obtain ⟨γ, c, rfl⟩ := su g
    obtain ⟨δ, d, rfl⟩ := su g'
    simp only [← map_mul, ak _ c, ak _ d, ak _ (mul_mem c d)]
    refine un _ _ fun n => ?_
    have a : γ (ε n).1 = (ε n).1 ^ (PadicInt.toZModPow n (cy p ℚ _ (X.M.π (j γ))).1).val := (jπ γ _).symm.trans (congrArg Subtype.val (cyclotomicCharacter.spec p (X.M.π (j γ)).toRingEquiv _ (ep n).1.pow_eq_one))
    rw [AlgEquiv.mul_apply, k δ, map_mul, map_pow, a, k γ, ← mul_assoc, ← pow_mul, ← pow_add, mul_left_inj' (t0 n), primitiveRoot_pow_eq_pow_iff_zmod₄ (pr n)]
    simp [natCast_appr_eq_toZModPow, add_comm]
  by_cases v : O.valuation l < 1
  · exact central_fixes_primePowRoots ht (b O v γ m d)
  refine nt_fixes_primePowRoots ht (sc.2.1.le ⟨m, mem_geometric_of_valuation_sub_lt_one O (fun r r1 => ?_) d⟩)
  obtain rfl | a := eq_or_ne l r
  · exact by_contra fun k => v ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ ..).2 (.inr k))
  exact c r ((Nat.coprime_primes q.out r1).2 a)
end ProPGrothendieck.FourPuncturedLine.Z
