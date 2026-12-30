import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.RootFixingStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.KummerCharacters.DecompositionGroupMovesRoot
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.KummerTheory.MaximalProPExtension

noncomputable section
namespace ProPGrothendieck.Birational₂
open PadicInt ProPGrothendieck.KummerCharacters₂
variable {l : ℕ} [Fact l.Prime] {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] {Y : ℕ → AddChar ℤ_[l] Ω} {g : Ω ≃ₐ[F] Ω} {a : Ω} {c c' : ℤ_[l]}
variable (Y g a c) in
def movesRootsBy : Prop := ∀ j r, r ^ l ^ j = a → g r = Y j c * r
omit [Fact l.Prime] in
theorem fixesPowerRootsOfUnity_pow (h : FixesPowerRootsOfUnity l g) (m : ℕ) : FixesPowerRootsOfUnity l ⇑(g ^ m) := fun n z e => by rw [AlgEquiv.coe_pow]; exact Function.iterate_fixed (h n z e) m
theorem kf_per [Algebra.IsAlgebraic F Ω] (g : Ω ≃ₐ[F] Ω) (a : Ω) : ∃ m > 0, (g ^ m) a = a := by
  obtain ⟨m, n, o, e⟩ := ((minpoly F a).rootSet_finite Ω).exists_lt_map_eq_of_forall_mem (f := fun n : ℕ => (g ^ n) a) fun n =>
    Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral a), by rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt o
  exact ⟨k + 1, k.succ_pos, (g ^ m).injective (by rw [e, add_assoc, pow_add g m]; rfl)⟩
theorem exists_compatible_prime_pow_roots₃ [IsAlgClosed Ω] (h : a ≠ 0) : ∃ r : ℕ → Ω, ∀ j, r j ≠ 0 ∧ r j ^ l ^ j = a ∧ r (j + 1) ^ l = r j := by
  have n := (Fact.out : l.Prime).pos
  choose s e using fun u : Ω => IsAlgClosed.exists_pow_nat_eq u n
  have q : ∀ j, s^[j + 1] a ^ l = s^[j] a := fun j => by rw [Function.iterate_succ_apply', e]
  have : ∀ j, s^[j] a ^ l ^ j = a := fun j => j.rec (by simp) fun j i => by rw [pow_succ', pow_mul, q, i]
  exact ⟨fun j => s^[j] a, fun j => ⟨fun z => h (by rw [← this j, show s^[j] a = 0 from z, zero_pow (pow_pos n j).ne']), this j, q j⟩⟩
variable (y : IsCompatibleRootCharacterSystem Y)
include y
theorem eq_of_forall_mul_root_eq {r : ℕ → Ω} (r0 : ∀ j, r j ≠ 0) (e : ∀ j, Y j c * r j = Y j c' * r j) : c = c' :=
  ext_of_toZModPow.1 fun j => toZModPow_eq_iff_pow_dvd_sub₄.2 ((compatibleRoot_eq_iff_pow_dvd_sub y).1 (mul_right_cancel₀ (r0 j) (e j)))
theorem kf_ex {r : ℕ → Ω} (h : ∀ j, r j ≠ 0 ∧ r j ^ l ^ j = a ∧ r (j + 1) ^ l = r j) (e : g a = a) : ∃ c, ∀ j, g (r j) = Y j c * r j := by
  have cl : ∀ j, IsClosed {c | Y j c * r j = g (r j)} := fun j => IsLocallyConstant.isClosed_fiber ((IsLocallyConstant.iff_eventually_eq _).2 fun a =>
    ((MeasureValuedCocycles.isLocallyConstant_toZModPow₉ j).eventually_eq a).mono fun b e => by rw [(compatibleRoot_eq_iff_pow_dvd_sub y).2 (toZModPow_eq_iff_pow_dvd_sub₄.1 e)]) _
  obtain ⟨c, m⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _ (fun j c m => show Y j c * r j = g (r j) by
    rw [← (h j).2.2, map_pow, ← show Y (j + 1) c * r (j + 1) = _ from m, mul_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, (y j).2.1])
    (fun j => ((y j).2.2 (g (r j) / r j) (by rw [div_pow, ← map_pow, (h j).2.1, e, ← (h j).2.1, div_self (pow_ne_zero _ (h j).1)])).imp fun c w => (eq_div_iff (h j).1).1 w) (cl 0).isCompact cl
  exact ⟨c, fun j => (Set.mem_iInter.1 m j).symm⟩
omit y in
theorem kf_all (cy : FixesPowerRootsOfUnity l g) {r : ℕ → Ω} (h : ∀ j, r j ≠ 0 ∧ r j ^ l ^ j = a ∧ r (j + 1) ^ l = r j) (e : ∀ j, g (r j) = Y j c * r j) : movesRootsBy Y g a c := fun j s o => by
  rw [← div_mul_cancel₀ s (h j).1, map_mul, e, cy j _ (by rw [div_pow, o, ← (h j).2.1, div_self (pow_ne_zero _ (h j).1)]), mul_left_comm]
theorem movesRootsBy_pow (cy : FixesPowerRootsOfUnity l g) (h : movesRootsBy Y g a c) (m : ℕ) : movesRootsBy Y (g ^ m) a (m * c) := fun j r o => by
  induction m with
  | zero => simp
  | succ m i => rw [pow_succ', AlgEquiv.mul_apply, i, map_mul, cy j _ (rootSystem_pow_prime_pow_eq_one y j _), h j r o, Nat.cast_succ, add_mul, one_mul, AddChar.map_add_eq_mul, mul_assoc]
variable [IsAlgClosed Ω]
theorem kf_act [CharZero Ω] (σ : Ω ≃+* Ω) (N a) : σ (Y N a) = Y N (cyclotomicCharacter Ω l σ * a) := by
  refine (cyclotomicCharacter.spec l σ _ (rootSystem_pow_prime_pow_eq_one y N a)).trans ?_
  rw [← AddChar.map_nsmul_eq_pow, compatibleRoot_eq_iff_pow_dvd_sub y, ← toZModPow_eq_iff_pow_dvd_sub₄]; simp
theorem kf_eq (n : a ≠ 0) (h : movesRootsBy Y g a c) (h' : movesRootsBy Y g a c') : c = c' :=
  (exists_compatible_prime_pow_roots₃ (l := l) n).elim fun _ r => eq_of_forall_mul_root_eq y (fun j => (r j).1) fun j => (h j _ (r j).2.1).symm.trans (h' j _ (r j).2.1)
theorem exists_movesRootsBy (cy : FixesPowerRootsOfUnity l g) (n : a ≠ 0) (e : g a = a) : ∃ c, movesRootsBy Y g a c := (exists_compatible_prime_pow_roots₃ (l := l) n).elim fun _ r => (kf_ex y r e).imp fun _ => kf_all cy r
variable [Algebra.IsAlgebraic F Ω]
theorem kf_some (cy : FixesPowerRootsOfUnity l g) (n : a ≠ 0) : ∃ m > 0, ∃ c, movesRootsBy Y (g ^ m) a c := (kf_per g a).imp fun m o => ⟨o.1, exists_movesRootsBy y (fixesPowerRootsOfUnity_pow cy m) n o.2⟩
theorem kf_f : ∃ f : (Ω ≃ₐ[F] Ω) → Ω → ℚ_[l], ∀ g, f g 0 = 0 ∧ ∀ a ≠ 0, FixesPowerRootsOfUnity l g → ∀ (m : ℕ) c, movesRootsBy Y (g ^ m) a c → m * f g a = c := by
  have : ∀ (g : Ω ≃ₐ[F] Ω) a, ∃ q : ℚ_[l], (a = 0 → q = 0) ∧ (a ≠ 0 → FixesPowerRootsOfUnity l g → ∀ (m : ℕ) c, movesRootsBy Y (g ^ m) a c → m * q = c) := fun g a => by
    by_cases o : a ≠ 0 ∧ FixesPowerRootsOfUnity l g
    · obtain ⟨k, k0, d, e⟩ := kf_some y o.2 o.1
      refine ⟨d / k, fun z => (o.1 z).elim, fun _ _ m c h => ?_⟩
      have := congrArg (↑· : ℤ_[l] → ℚ_[l]) (kf_eq y o.1 ((show (g ^ k) ^ m = (g ^ m) ^ k by rw [← pow_mul, ← pow_mul, mul_comm]) ▸ movesRootsBy_pow y (fixesPowerRootsOfUnity_pow o.2 k) e m) (movesRootsBy_pow y (fixesPowerRootsOfUnity_pow o.2 m) h k))
      push_cast at this
      rw [← mul_div_assoc, this, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 k0.ne')]
    · exact ⟨0, fun _ => rfl, fun u v => (o ⟨u, v⟩).elim⟩
  choose f f1 f2 using this
  exact ⟨f, fun g => ⟨f1 g 0 rfl, f2 g⟩⟩
omit y
theorem kf_holds : ProPGrothendieck.Birational₂.KummerCharacterExists₂ := by
  intro l _ F Ω _ _ _ _ _
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap F Ω).injective
  obtain ⟨ε, he⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.exists_compatible_primitiveRoots (p := l) Ω
  obtain ⟨Y, y, -⟩ := exists_zc_eq_root_pow_toZModPow he
  obtain ⟨f, hf⟩ := kf_f (F := F) y
  have nz : ∀ {m : ℕ}, 0 < m → (m : ℚ_[l]) ≠ 0 := fun o => Nat.cast_ne_zero.2 o.ne'
  have l0 := (Fact.out : l.Prime).pos
  refine ⟨f, fun g a b cy a0 b0 => ?_, fun g a m cy => ?_, fun g b n cy e => ?_, fun g a cy => ?_, fun g h c a cy e => ?_, fun a => ?_⟩
  · obtain ⟨m, m0, c, u⟩ := kf_some y cy a0
    obtain ⟨k, k0, d, v⟩ := kf_some y (fixesPowerRootsOfUnity_pow cy m) b0
    replace u := movesRootsBy_pow y (fixesPowerRootsOfUnity_pow cy m) u k
    rw [← pow_mul] at u v
    obtain ⟨r, hr⟩ := exists_compatible_prime_pow_roots₃ (l := l) a0
    refine mul_left_cancel₀ (nz (mul_pos m0 k0)) ?_
    rw [mul_add, (hf g).2 a a0 cy _ _ u, (hf g).2 b b0 cy _ _ v, (hf g).2 _ (mul_ne_zero a0 b0) cy _ (k * c + d) fun j s o => ?_, PadicInt.coe_add]
    rw [← mul_div_cancel₀ s (hr j).1, map_mul, u j _ (hr j).2.1, v j _ (by rw [div_pow, o, (hr j).2.1, mul_div_cancel_left₀ _ a0]), AddChar.map_add_eq_mul]
    ring
  · rcases eq_or_ne a 0 with rfl | a0
    · simp [(hf _).1]
    obtain ⟨k, k0, c, u⟩ := kf_some y (fixesPowerRootsOfUnity_pow cy m) a0
    refine mul_left_cancel₀ (nz k0) ?_
    rw [(hf _).2 a a0 (fixesPowerRootsOfUnity_pow cy m) _ _ u, ← (hf g).2 a a0 cy _ _ (pow_mul g m k ▸ u)]
    push_cast; ring
  · rcases eq_or_ne b 0 with rfl | b0
    · simp [(hf _).1]
    obtain ⟨c, u⟩ := exists_movesRootsBy y cy (pow_ne_zero _ b0) e
    have q := (hf g).2 b b0 cy (l ^ n) c fun j r o => by
      rw [movesRootsBy_pow y cy u _ (n + j) r (by rw [pow_add, pow_mul', o]), ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow, compatibleRoot_add_pow y]
    rw [u n b rfl, mul_eq_right₀ b0, (y n).1]
    refine ⟨fun ⟨d, o⟩ => ?_, fun o => ⟨⟨_, o⟩, Subtype.ext (q.symm.trans (congrArg (· * f g b) (show _ = (((l : ℤ_[l]) ^ n : ℤ_[l]) : ℚ_[l]) by simp)))⟩⟩
    rw [show f g b = d from mul_left_cancel₀ (nz (pow_pos l0 n)) (by rw [q, o]; simp)]
    exact d.2
  · rcases eq_or_ne a 0 with rfl | a0
    · exact iff_of_true (hf g).1 ⟨1, one_pos, fun n b o => by simp [pow_eq_zero_iff (pow_pos l0 n).ne' |>.1 o]⟩
    refine ⟨fun o => ?_, fun ⟨m, m0, o⟩ => (mul_eq_zero.1 ((hf g).2 a a0 cy m 0 fun j r e => by simpa [AlgEquiv.coe_pow] using o j r e)).resolve_left (nz m0)⟩
    obtain ⟨m, m0, c, u⟩ := kf_some y cy a0
    obtain rfl : c = 0 := Subtype.ext (by simpa [o] using ((hf g).2 a a0 cy m c u).symm)
    exact ⟨m, m0, fun n b e => by simpa [AlgEquiv.coe_pow] using u n b e⟩
  · rcases eq_or_ne a 0 with rfl | a0
    · simp [(hf _).1]
    obtain ⟨m, m0, d, u⟩ := kf_some y cy a0
    have e' : ∀ x, c ((g ^ m) x) = (h ^ m) (c x) := by
      rw [AlgEquiv.coe_pow, AlgEquiv.coe_pow]; exact Function.Semiconj.iterate_right (f := c) e m
    refine mul_left_cancel₀ (nz m0) ?_
    rw [mul_left_comm, (hf g).2 a a0 cy m d u, (hf h).2 _ ((map_ne_zero c).2 a0) (fun n z o => ?_) m (cyclotomicCharacter Ω l c * d) fun j r o => ?_, PadicInt.coe_mul]
    · obtain ⟨z, rfl⟩ := c.surjective z
      rw [← e, cy n z (c.injective (by rw [map_pow, o, map_one]))]
    · obtain ⟨r, rfl⟩ := c.surjective r
      rw [← e', u j r (c.injective (by rw [map_pow, o])), map_mul, kf_act y]
  rcases eq_or_ne a 0 with rfl | a0
  · exact ⟨0, continuousOn_const, fun g _ => ⟨fun _ => (hf g).1.symm, by simp⟩⟩
  obtain ⟨r, hr⟩ := exists_compatible_prime_pow_roots₃ (l := l) a0
  choose! κ hκ using fun g : Ω ≃ₐ[F] Ω => kf_ex (g := g) y hr
  refine ⟨fun g => κ g, continuous_subtype_val.comp_continuousOn (f := κ) fun g o => Metric.tendsto_nhds.2 fun δ d0 => ?_, fun g o =>
    ⟨fun cy => by simpa using ((hf g).2 a a0 cy 1 _ (by simpa using kf_all cy hr (hκ g o))).symm, fun h o' => ?_⟩⟩
  · obtain ⟨j, q⟩ := PadicInt.exists_pow_neg_lt l d0
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (((stabilizer_isOpen_of_isIntegral (K := F) (r j)).preimage (continuous_const_mul g⁻¹)).mem_nhds (x := g) (by simp))] with h o' w
    have : h (r j) = g (r j) := g.symm_apply_eq.1 w
    rw [hκ h o', hκ g o, mul_left_inj' (hr j).1, compatibleRoot_eq_iff_pow_dvd_sub y] at this
    exact (dist_eq_norm _ _).trans_lt (((norm_le_pow_iff_mem_span_pow _ _).2 (Ideal.mem_span_singleton.2 this)).trans_lt q)
  · rw [← PadicInt.coe_mul, ← PadicInt.coe_add]
    refine congrArg _ (eq_of_forall_mul_root_eq y (fun j => (hr j).1) fun j => ?_)
    rw [← hκ _ (show (g * h) a = a by rw [AlgEquiv.mul_apply, o', o]), AlgEquiv.mul_apply, hκ h o', map_mul, hκ g o, AddChar.map_add_eq_mul, ← kf_act y, mul_left_comm, mul_assoc]
    rfl
end ProPGrothendieck.Birational₂
