import Gln.AnabelianGeometry.Foundations.TraceFormula.CocycleTrace.GeometricIndexFinite
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.FrobeniusOrbits
open HE HR LocalFrobenius ComapCoprimePartFixed GeometricIndexFinite
variable {l p : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K] {H H₁ : Subgroup (GK K)} {Z : ValuationSubringSet K} {d n : ℕ}
  {f : MatrixValuedFunction (GK K) (PadicAlgClosure₃ l) d} {F g a : GK K} {s : ClosureValuationSubring K}
theorem ev (x : Cl K) : IsLocallyConstant fun g : GK K => g x :=
  (IsLocallyConstant.iff_exists_open _).2 fun g => ⟨(fun y => g⁻¹ * y) ⁻¹' (MulAction.stabilizer (GK K) x),
    (stabilizer_isOpen_of_isIntegral x).preimage (by fun_prop), by simp, fun y hy => by
      have : g⁻¹ (y x) = x := hy
      conv_rhs => rw [← this, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]⟩
theorem isClosed_setOf_apply (x : Cl K) (P : Cl K → Prop) : IsClosed {g : GK K | P (g x)} :=
  ⟨ev x {y | ¬ P y}⟩
theorem pow_pow_mul_eq_self₇ {x : Cl K} {m : ℕ} (h : x ^ p ^ m = x) (k : ℕ) : x ^ p ^ (m * k) = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]
theorem gal (hB : IsFunctionFieldCharPrimeToEll l p ka K) {r M : ℕ} (hr : 1 ≤ r) (hM : 1 ≤ M) (hg : ∀ x : Cl K, x ^ p ^ r = x → g x = x) :
    ∃ j, ∀ x : Cl K, x ^ p ^ M = x → g x = x ^ p ^ (r * j) := by
  have := chp hB
  have : CharP K p := (algebraMap K (Cl K)).charP (algebraMap K (Cl K)).injective p
  have : Fact p.Prime := ⟨hB.1⟩
  have cd : ∀ a, 1 ≤ a → Nat.card {x : Cl K // x ^ p ^ a = x} = p ^ a := fun a ha => AffineCurveCorrespondences.card_fixed_pow_prime_pow p a ha
  let E : ℕ → Subfield (Cl K) := fun m => (iterateFrobenius (Cl K) p m).eqLocusField (RingHom.id _)
  have hE : ∀ m x, x ∈ E m ↔ x ^ p ^ m = x := fun _ _ => Iff.rfl
  have hle : E r ≤ E (r * M) := fun x hx => pow_pow_mul_eq_self₇ hx M
  let _ : Algebra (E r) (E (r * M)) := (Subfield.inclusion hle).toAlgebra
  have : Finite (E (r * M)) := Nat.finite_of_card_ne_zero ((cd _ (Nat.mul_pos hr hM)).trans_ne (pow_ne_zero _ hB.1.ne_zero))
  have : Finite (E r) := Nat.finite_of_card_ne_zero ((cd _ hr).trans_ne (pow_ne_zero _ hB.1.ne_zero))
  let φ : E (r * M) →ₐ[E r] E (r * M) := ⟨((g : Cl K →+* Cl K).comp (E (r * M)).subtype).codRestrict (E (r * M)) fun x => (hE _ _).2 (by
    show g x ^ _ = g x
    rw [← map_pow, (hE _ _).1 x.2]), fun c => Subtype.ext (hg c c.2)⟩
  obtain ⟨j, hj⟩ := FiniteField.exists_forall_apply_eq_pow (E r) p (E (r * M)) (AlgEquiv.ofBijective φ (Finite.injective_iff_bijective.1 φ.toRingHom.injective))
  refine ⟨j, fun x hx => ?_⟩
  have := congrArg Subtype.val (hj ⟨x, (hE _ _).2 (mul_comm M r ▸ pow_pow_mul_eq_self₇ hx r)⟩)
  rw [show Nat.card (E r) = p ^ r from cd r hr, ← pow_mul] at this
  exact this
def IsConstantFieldFrobeniusLift (p : ℕ) (H : Subgroup (GK K)) (r : ℕ) (F : GK K) : Prop := 1 ≤ r ∧ Nat.card {x // x ∈ kSet (K := K) p ∧ ∀ g ∈ H, g x = x} = p ^ r ∧
  (∀ g ∈ H, ∀ j, ActsOnConstantsAsFrobeniusPow p g j → r ∣ j) ∧ F ∈ H ∧ (∀ n, ActsOnConstantsAsFrobeniusPow p (F ^ n) (r * n)) ∧ ∀ g ∈ H, ∀ x : Cl K, x ^ p ^ r = x → g x = x
theorem cs (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hH : IsOpenGaloisSubgroup₂ H) : ∃ r F, IsConstantFieldFrobeniusLift p H r F := by
  obtain ⟨r, h1, h2, h3, F, h4, h5⟩ := ConstantFieldCardinality.cst hB H hH
  refine ⟨r, F, h1, h2, h3, h4, h5, fun g hg x hx => ?_⟩
  have := chp hB
  have : CharP K p := (algebraMap K (Cl K)).charP (algebraMap K (Cl K)).injective p
  have : Fact p.Prime := ⟨hB.1⟩
  have cd : Nat.card {x : Cl K // x ^ p ^ r = x} = p ^ r := AffineCurveCorrespondences.card_fixed_pow_prime_pow p r h1
  have := Nat.finite_of_card_ne_zero (cd.trans_ne (pow_ne_zero _ hB.1.ne_zero))
  obtain ⟨y, hy⟩ := (Function.Injective.bijective_of_nat_card_le (f := Subtype.map (p := fun x => x ∈ kSet (K := K) p ∧ ∀ g ∈ H, g x = x)
    (q := fun x : Cl K => x ^ p ^ r = x) id fun x hx => by
      have := h5 1 x hx.1
      rw [pow_one, mul_one, hx.2 F h4] at this; exact this.symm) (Subtype.map_injective _ Function.injective_id) (by rw [cd, h2])).2 ⟨x, hx⟩
  obtain rfl : y.1 = x := congrArg Subtype.val hy
  exact y.2.2 g hg
theorem actsAsFrobeniusPow_pow₂ (h : ActsOnConstantsAsFrobeniusPow p g n) (k : ℕ) : ActsOnConstantsAsFrobeniusPow p (g ^ k) (n * k) := by
  induction k with
  | zero => intro x _; simp
  | succ k ih => rw [pow_succ, Nat.mul_succ]; exact actsAsFrobeniusPow_mul₂ ih h
theorem act_pow (h : act g s = s) (k : ℕ) : act (g ^ k) s = s := by
  induction k with
  | zero => rw [pow_zero, act_one]
  | succ k ih => rw [pow_succ, act_mul, h, ih]
theorem orb (hB : IsFunctionFieldCharPrimeToEll l p ka K) (hH : IsOpenGaloisSubgroup₂ H) {r e : ℕ} (hC : IsConstantFieldFrobeniusLift p H r F) (he : 0 < e) (ha : a ∈ H) (as : act a s = s) (ap : ActsOnConstantsAsFrobeniusPow p a (r * e))
    (hg : g ∈ H) : ∃ i < e, ∃ b ∈ GeometricGaloisSubgroup₇ p H, act b (act (F ^ i) s) = act g s := by
  have : CompactSpace (GK K) := absoluteGaloisCompact_holds K
  obtain ⟨c1, -, -, c4, c5, c6⟩ := hC
  let C : ℕ → Set (GK K) := fun N => (H ∩ ⋃ i ∈ Finset.range e, ⋂ x, {δ | δ x ∈ act (F ^ i) s ↔ x ∈ s}) ∩ ⋂ x, {δ | x ^ p ^ N.factorial = x → δ x = g x}
  have hc : ∀ N, IsClosed (C N) := fun N => ((H.isClosed_of_isOpen hH).inter (isClosed_biUnion_finset fun i _ =>
    isClosed_iInter fun x => isClosed_setOf_apply x fun y => y ∈ act (F ^ i) s ↔ x ∈ s)).inter (isClosed_iInter fun x => isClosed_setOf_apply x fun y => x ^ p ^ N.factorial = x → y = g x)
  have hne : ∀ N, (C N).Nonempty := fun N => by
    obtain ⟨j, hj⟩ := gal hB c1 N.factorial_pos (c6 g hg)
    refine ⟨F ^ (j % e) * a ^ (j / e), ⟨H.mul_mem (H.pow_mem c4 _) (H.pow_mem ha _), ?_⟩, Set.mem_iInter.2 fun x hx => ?_⟩
    · refine Set.mem_iUnion₂.2 ⟨j % e, Finset.mem_range.2 (Nat.mod_lt _ he), Set.mem_iInter.2 fun x => ?_⟩
      show _ ↔ _
      rw [mem_act, ← AlgEquiv.mul_apply, inv_mul_cancel_left, act_iff.1 (act_pow as _)]
    · rw [hj x hx, actsAsFrobeniusPow_mul₂ (c5 _) (actsAsFrobeniusPow_pow₂ ap _) x ⟨_, N.factorial_pos, hx⟩, mul_assoc, ← mul_add, Nat.mod_add_div]
  obtain ⟨δ, hδ⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C (fun N δ h => ⟨h.1, Set.mem_iInter.2 fun x hx =>
    Set.mem_iInter.1 h.2 x (by rw [Nat.factorial_succ, mul_comm]; exact pow_pow_mul_eq_self₇ hx _)⟩) hne (hc 0).isCompact hc
  · rw [Set.mem_iInter] at hδ
    obtain ⟨⟨h1, h2⟩, -⟩ := hδ 0
    simp only [Set.mem_iUnion, Set.mem_iInter, Finset.mem_range, Set.mem_setOf_eq] at h2
    obtain ⟨i, hi, h2⟩ := h2
    have e1 : act δ s = act (F ^ i) s := by
      ext x; rw [mem_act, ← h2, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
    refine ⟨i, hi, g * δ⁻¹, mem_ge.2 ⟨H.mul_mem hg (H.inv_mem h1), fun x hx => ?_⟩, by rw [← e1, act_mul, act_inv]⟩
    obtain ⟨N, hN, hx⟩ := ks δ⁻¹ hx
    obtain ⟨k, hk⟩ := Nat.dvd_factorial hN le_rfl
    rw [AlgEquiv.mul_apply, ← Set.mem_iInter.1 (hδ N).2 _ (hk ▸ pow_pow_mul_eq_self₇ hx k), ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.FrobeniusOrbits
