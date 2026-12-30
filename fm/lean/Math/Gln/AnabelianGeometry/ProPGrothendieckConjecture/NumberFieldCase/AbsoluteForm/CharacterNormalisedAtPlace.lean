import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Punctures.PunctureUniqueness
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.PuncturedCurves.TripodFreeFactor.DecompositionGroupSection
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.NonabelianOpenSubgroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HomConjecture.AlgebraicSubextensionFinite

noncomputable section
namespace ProPGrothendieck.NumberFieldCase₂.W
open IntermediateField
variable {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] {F : IntermediateField ℚ Ω} [Algebra.IsAlgebraic F Ω] {V : ValuationSubring Ω} {p : ℕ} [Fact p.Prime]
omit [IsAlgClosed Ω] in
theorem eq_zero_of_isAlgebraic_of_valuation_lt_one₂ (v : IsPlaceTrivialOnConstants ℚ V) {c : Ω} (a : IsAlgebraic ℚ c) (l : V.valuation c < 1) : c = 0 := ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ V c).1 l).resolve_right fun n => n (v.2 _ a.inv)
theorem exists_pow_fix_of_fg {M : IntermediateField ℚ Ω} (f : M.FG) (s : Ω ≃ₐ[F] Ω) : ∃ k ≠ 0, ∀ x ∈ M, (s ^ k) x = x := by
  obtain ⟨H, o, w⟩ := klO (L := F) f
  have := isGalois_of_isAlgClosed_of_charZero F
  have := H.quotient_finite_of_isOpen o
  obtain ⟨k, a, -, b⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (H := H) Subgroup.index_ne_zero_of_finite s
  exact ⟨k, a.ne', w _ b⟩
theorem exists_finiteDimensional_algebraic_subfield_of_fg {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {F : IntermediateField k Ω} (f : F.FG) : ∃ K ≤ F, FiniteDimensional k K ∧ ∀ x ∈ F, IsAlgebraic k x → x ∈ K := by
  have le : F ⊓ algebraicClosure k Ω ≤ F := inf_le_left
  have : Algebra.IsAlgebraic k (F ⊓ algebraicClosure k Ω :) := ⟨fun x => isAlgebraic_iff.2 (mem_algebraicClosure_iff.1 x.2.2)⟩
  have : Algebra.EssFiniteType k (extendScalars le) := essFiniteType_iff.2 f
  exact ⟨_, le, finite_of_isAlgebraic_of_essFiniteType k _ (extendScalars le), fun x u v => ⟨u, mem_algebraicClosure_iff.2 v⟩⟩
omit [IsAlgClosed Ω] [Algebra.IsAlgebraic F Ω] in
theorem exists_exponent_rootsOfUnity_of_fg (f : F.FG) : ∃ w ≠ 0, ∀ x ∈ F, ∀ k ≠ 0, x ^ k = 1 → x ^ w = 1 := by
  obtain ⟨K, -, fd, h⟩ := exists_finiteDimensional_algebraic_subfield_of_fg f
  have : NumberField K := { to_finiteDimensional := fd }
  have fi : {x : K | ∃ k ≠ 0, x ^ k = 1}.Finite := (NumberField.Embeddings.finite_of_norm_le _ ℂ 1).subset fun x ⟨k, a, b⟩ =>
    ⟨.of_pow (Nat.pos_of_ne_zero a) (b ▸ isIntegral_one), fun φ => (Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, b, map_one]) a).le⟩
  refine ⟨∏ x ∈ fi.toFinset, orderOf x, Finset.prod_ne_zero_iff.2 fun x m => ?_, fun x m k a b => ?_⟩
  · obtain ⟨k, a, b⟩ := fi.mem_toFinset.1 m
    exact (isOfFinOrder_iff_pow_eq_one.2 ⟨k, Nat.pos_of_ne_zero a, b⟩).orderOf_pos.ne'
  · let y : K := ⟨x, h x m (.of_pow (Nat.pos_of_ne_zero a) (b ▸ isAlgebraic_one))⟩
    exact congrArg (fun y : K => y.1) (orderOf_dvd_iff_pow_eq_one.1 (Finset.dvd_prod_of_mem _ (fi.mem_toFinset.2 (show y ∈ _ from ⟨k, a, Subtype.ext b⟩))))
theorem mem_of_isAlgebraic_of_fixed_by_stabilizer (H : ∀ s : Ω ≃ₐ[F] Ω, ∃ e, e * s⁻¹ ∈ Ge F ∧ ∀ x, e x ∈ V ↔ x ∈ V) {c : Ω} (a : IsAlgebraic ℚ c) (h : ∀ e : Ω ≃ₐ[F] Ω, (∀ x, e x ∈ V ↔ x ∈ V) → e c = c) : c ∈ F := by
  have := isGalois_of_isAlgClosed_of_charZero F
  obtain ⟨x, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) c).2 fun s => by
    obtain ⟨e, u, w⟩ := H s
    exact ((hs_mem _).1 u _ (a.algHom (s.toAlgHom.restrictScalars ℚ))).symm.trans ((congrArg e (s.symm_apply_apply c)).trans (h e w))
  exact x.2
theorem exists_isAlgebraic_valuation_sub_lt_one (d : Algebra.trdeg ℚ F = 1) (v : IsPlaceTrivialOnConstants ℚ V) {x : Ω} (m : x ∈ V) : ∃ c, IsAlgebraic ℚ c ∧ V.valuation (x - c) < 1 :=
  let ⟨b, h⟩ := HyperbolicCurves.exists_valuation_sub_algebraicClosure_lt_one d v x m; ⟨b, mem_algebraicClosure_iff.1 b.2, h⟩
omit [CharZero Ω] [IsAlgClosed Ω] in
theorem valuation_mul_sub_mul_lt_one₃ {a b c d : Ω} (u : V.valuation (a - c) < 1) (w : V.valuation (b - d) < 1) (m : V.valuation b ≤ 1) (n : V.valuation c ≤ 1) : V.valuation (a * b - c * d) < 1 := by
  rw [show a * b - c * d = (a - c) * b + (b - d) * c by ring]
  refine V.valuation.map_add_lt ?_ ?_ <;> rw [map_mul]
  exacts [(mul_le_of_le_one_right' m).trans_lt u, (mul_le_of_le_one_right' n).trans_lt w]
theorem character_eq_one_on_inertia (f : F.FG) (d : Algebra.trdeg ℚ F = 1) (v : IsPlaceTrivialOnConstants ℚ V) (H : ∀ s : Ω ≃ₐ[F] Ω, ∃ e, e * s⁻¹ ∈ Ge F ∧ ∀ x, e x ∈ V ↔ x ∈ V)
    (z : (Ω ≃ₐ[F] Ω) →* Multiplicative ℤ_[p]) (c : Continuous z) {g : Ω ≃ₐ[F] Ω} (m : g ∈ Ge F) (h : ∀ x, g x ∈ V ↔ x ∈ V) : z g = 1 := by
  obtain ⟨w, w0, hw⟩ := exists_exponent_rootsOfUnity_of_fg f
  have gv := FinitelyGeneratedFields.valuation_map_eq_of_stabilizes₂ V g h
  have fn : ∀ (s : Ω ≃ₐ[F] Ω) x, ∃ k ≠ 0, (s ^ k) x = x := fun s x => let ⟨k, a, b⟩ := exists_pow_fix_of_fg (fg_adjoin_of_finite (F := ℚ) (Set.finite_singleton x)) s; ⟨k, a, b x (mem_adjoin_simple_self _ x)⟩
  have u1 : ∀ e : Ω ≃ₐ[F] Ω, (∀ x, e x ∈ V ↔ x ∈ V) → ∀ x ≠ 0, V.valuation (e x / x) = 1 := fun e q x n => by rw [map_div₀, FinitelyGeneratedFields.valuation_map_eq_of_stabilizes₂ V e q, div_self (by simpa using n)]
  have key : ∀ x ≠ 0, (∀ s, z s = 1 → s x = x) → ∀ i, V.valuation (((g ^ w) ^ i) x / x - 1) < 1 := fun x n k i => by
    obtain ⟨θ, a, l⟩ := exists_isAlgebraic_valuation_sub_lt_one d v ((V.valuation_le_one_iff _).1 (u1 g h x n).le)
    have pw : ∀ j, V.valuation ((g ^ j) x / x - θ ^ j) < 1 := fun j => by
      induction j with
      | zero => simp [n]
      | succ j ih =>
        rw [← gv, map_sub, (hs_mem g).1 m _ (a.pow j)] at ih
        have := valuation_mul_sub_mul_lt_one₃ ih l (u1 g h x n).le ((V.valuation_le_one_iff _).2 (v.2 _ (a.pow j)))
        rwa [map_div₀, div_mul_div_cancel₀ (by simpa using n), ← pow_succ, ← AlgEquiv.mul_apply, ← pow_succ'] at this
    have mF : θ ∈ F := mem_of_isAlgebraic_of_fixed_by_stabilizer H a fun e q => by
      have e1 := u1 e q x n
      obtain ⟨b, b1, b2⟩ := exists_isAlgebraic_valuation_sub_lt_one d v ((V.valuation_le_one_iff _).1 e1.le)
      have b3 := V.valuation.map_sub_lt (gv _ ▸ b2) b2
      rw [map_sub g, (hs_mem g).1 m _ b1, sub_sub_sub_cancel_right] at b3
      have n' : e x ≠ 0 := by simpa using n
      have b4 : V.valuation (g (e x / x) / (e x / x) - 1) < 1 := by rwa [div_sub_one (div_ne_zero n' n), map_div₀, e1, div_one]
      have b5 := valuation_mul_sub_mul_lt_one₃ b4 l (u1 g h x n).le (map_one _).le
      have cm : g (e x) = e (g x) := by
        have := congrArg (e * g) (k ((e * g)⁻¹ * (g * e)) (by simp [mul_comm (z g)]))
        rwa [← AlgEquiv.mul_apply, mul_inv_cancel_left] at this
      have gn : g x ≠ 0 := by simpa using n
      rw [one_mul, show g (e x / x) / (e x / x) * (g x / x) = e (g x / x) by rw [map_div₀, map_div₀, cm]; field_simp] at b5
      have b6 := V.valuation.map_sub_lt b5 (FinitelyGeneratedFields.valuation_map_eq_of_stabilizes₂ V e q _ ▸ l)
      rw [map_sub e, sub_sub_sub_cancel_left] at b6
      exact sub_eq_zero.1 (eq_zero_of_isAlgebraic_of_valuation_lt_one₂ v ((a.algHom (e.toAlgHom.restrictScalars ℚ)).sub a) b6)
    obtain ⟨N, N0, hN⟩ := fn g x
    have := pw N
    rw [hN, div_self n] at this
    have := pw (w * i)
    rwa [pow_mul θ, hw θ mF N N0 (sub_eq_zero.1 (eq_zero_of_isAlgebraic_of_valuation_lt_one₂ v (isAlgebraic_one.sub (a.pow N)) ‹V.valuation (1 - _) < 1›)).symm, one_pow, pow_mul] at this
  have := isGalois_of_isAlgClosed_of_charZero F
  rw [← pow_eq_one_iff_left w0, ← map_pow]
  generalize g ^ w = s at key
  refine (InfiniteGalois.fixingSubgroup_fixedField ⟨z.ker, isClosed_singleton.preimage c⟩).le ((mem_fixingSubgroup_iff _ _).2 fun x k => by_contra fun n => ?_)
  replace k : ∀ s, z s = 1 → s x = x := (mem_fixedField_iff _ _).1 k
  obtain ⟨N, N0, hN⟩ := fn s x
  have := V.valuation.map_sum_lt (s := Finset.range N) one_ne_zero fun i _ => key _ (sub_ne_zero.2 n) (fun r q => by
    have := congrArg s (k (s⁻¹ * (r * s)) (by simp [q]))
    rw [← AlgEquiv.mul_apply, mul_inv_cancel_left] at this
    rw [map_sub, k r q, ← AlgEquiv.mul_apply, this]) i
  simp only [map_sub, ← AlgEquiv.mul_apply, ← pow_succ] at this
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_range_sub fun i => (s ^ i) x, hN] at this
  exact N0 (Nat.cast_eq_zero.1 (eq_zero_of_isAlgebraic_of_valuation_lt_one₂ v (isAlgebraic_natCast N) (by simpa using this)))
theorem exists_character_trivial_on_stabilizer (f : F.FG) (d : Algebra.trdeg ℚ F = 1) (v : IsPlaceTrivialOnConstants ℚ V) (H : ∀ s : Ω ≃ₐ[F] Ω, ∃ e, e * s⁻¹ ∈ Ge F ∧ ∀ x, e x ∈ V ↔ x ∈ V)
    (z : (Ω ≃ₐ[F] Ω) →* Multiplicative ℤ_[p]) (c : Continuous z) : ∃ y : (Ω ≃ₐ[F] Ω) →* Multiplicative ℤ_[p], Continuous y ∧ (∀ s ∈ Ge F, y s = z s) ∧ ∀ s, (∀ x, s x ∈ V ↔ x ∈ V) → y s = 1 := by
  have := isGalois_of_isAlgClosed_of_charZero F
  have i := fun g => character_eq_one_on_inertia f d v H z c (g := g)
  choose τ t1 t2 using H
  have wd : ∀ s e, e * s⁻¹ ∈ Ge F → (∀ x, e x ∈ V ↔ x ∈ V) → z (τ s) = z e := fun s e a b => by
    have := i (τ s * e⁻¹) (by simpa using mul_mem (t1 s) (inv_mem a)) fun x => (t2 s _).trans ((b _).symm.trans (iff_of_eq (congrArg (· ∈ V) (e.apply_symm_apply x))))
    rwa [map_mul, map_inv, mul_inv_eq_one] at this
  let ψ : (Ω ≃ₐ[F] Ω) →* Multiplicative ℤ_[p] := .mk' (fun s => z (τ s)) fun s t => (wd _ (τ s * τ t) (by simpa [mul_assoc] using mul_mem ((Ge_normal₃ F).conj_mem _ (t1 t) (τ s)) (t1 s))
    fun x => (t2 s _).trans (t2 t x)).trans (map_mul ..)
  have cD : IsClosed {e : Ω ≃ₐ[F] Ω | ∀ x, e x ∈ V ↔ x ∈ V} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun x => (HigherDimensionalSources.isClopen_apply_mem x {y | y ∈ V ↔ x ∈ V}).isClosed
  have cψ : Continuous ψ := continuous_iff_isClosed.2 fun C h => by
    convert ((((isClosed_Ge F).preimage (f := fun x : (Ω ≃ₐ[F] Ω) × (Ω ≃ₐ[F] Ω) => x.2 * x.1⁻¹) (by fun_prop)).inter ((cD.inter (h.preimage c)).preimage continuous_snd)).isCompact.image continuous_fst).isClosed using 1
    refine Set.ext fun s => ⟨fun m => ⟨(s, τ s), ⟨t1 s, t2 s, m⟩, rfl⟩, ?_⟩
    rintro ⟨x, ⟨a, b, e⟩, rfl⟩
    exact Set.mem_of_eq_of_mem (s := C) (wd _ _ a b) e
  refine ⟨z / ψ, c.div' cψ, fun s m => ?_, fun s m => div_eq_one.2 (wd s s (by simp) m).symm⟩
  show z s / z (τ s) = z s
  rw [wd s 1 (by simpa using m) fun _ => .rfl, map_one, div_one]
end ProPGrothendieck.NumberFieldCase₂.W
