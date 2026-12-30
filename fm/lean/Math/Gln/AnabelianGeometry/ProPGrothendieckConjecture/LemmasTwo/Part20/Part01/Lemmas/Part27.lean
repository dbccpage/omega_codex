import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.DeterminantStatements

namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S
open Module Function LinearMap ProPGrothendieck.AbsoluteGenusZero.N Submodule
open scoped Quaternion
variable {p : ℕ} [Fact p.Prime] {E W A : Type} [AddCommGroup E] [Module ℚ_[p] E] [AddCommGroup W] [Module ℚ_[p] W] [Fintype A]
noncomputable def qb (I : Fin 2 → End ℚ_[p] E) : Fin 4 → End ℚ_[p] E := ![1, I 0, I 1, I 0 * I 1]
theorem isFractionRing_int_rationals : IsFractionRing ℤ (RationalSubfieldOfPadics p) := .of_field _ _ fun ⟨z, h⟩ => by
  obtain ⟨q, rfl⟩ := (Subfield.bot_eq_of_charZero (K := ℚ_[p])).le h
  exact ⟨q.num, q.den, Subtype.ext (by simp [Rat.cast_def])⟩
theorem exists_basis_over_rational_quaternions {I : Fin 2 → End ℚ_[p] E} {m n : ℤ} (hm : I 0 * I 0 = m) (hn : I 1 * I 1 = n) (ac : I 0 * I 1 = -(I 1 * I 0)) (hu : ∀ c : Fin 4 → ℤ, c ≠ 0 → IsUnit (c 0 • 1 + c 1 • I 0 + c 2 • I 1 + c 3 • (I 0 * I 1)))
    (L : Submodule (RationalSubfieldOfPadics p) (W →ₗ[ℚ_[p]] E)) {N : ℕ} (fd : ∀ {T : Type} [Fintype T] (x : T → W →ₗ[ℚ_[p]] E), (∀ i, x i ∈ L) → LinearIndependent (RationalSubfieldOfPadics p) x → Fintype.card T ≤ N) (st : ∀ j ∈ L, ∀ i, I i ∘ₗ j ∈ L) :
    ∃ (g : ℕ) (j : Fin g → W →ₗ[ℚ_[p]] E), (∀ a, j a ∈ L) ∧ LinearIndependent (RationalSubfieldOfPadics p) (fun x : Fin g × Fin 4 => qb I x.2 ∘ₗ j x.1) ∧ L = span _ (Set.range fun x : Fin g × Fin 4 => qb I x.2 ∘ₗ j x.1) := by
  classical
  have := isFractionRing_int_rationals (p := p)
  have q4 (U : Submodule (RationalSubfieldOfPadics p) (W →ₗ[ℚ_[p]] E)) (h : ∀ j ∈ U, ∀ i, I i ∘ₗ j ∈ U) (c) : ∀ j ∈ U, qb I c ∘ₗ j ∈ U := fun j o => by fin_cases c; exacts [o, h j o 0, h j o 1, h _ (h j o 1) 0]
  let P (g : ℕ) := ∃ j : Fin g → W →ₗ[ℚ_[p]] E, (∀ a, j a ∈ L) ∧ LinearIndependent (RationalSubfieldOfPadics p) fun x : Fin g × Fin 4 => qb I x.2 ∘ₗ j x.1
  obtain ⟨j, a, b⟩ : P (N.findGreatest P) := Nat.findGreatest_spec N.zero_le ⟨Fin.elim0, (·.elim0), linearIndependent_empty_type⟩
  refine ⟨_, j, a, b, le_antisymm (fun y o => by_contra fun u => ?_) (span_le.2 (by rintro _ ⟨x, rfl⟩; exact q4 L st _ _ (a _)))⟩
  suffices h : P (N.findGreatest P + 1) from Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (h.elim fun j t => by have := fd _ (fun x => q4 L st _ _ (t.1 _)) t.2; simp at this; omega) h
  generalize N.findGreatest P = g at *
  generalize e : span (RationalSubfieldOfPadics p) (Set.range fun x : Fin g × Fin 4 => qb I x.2 ∘ₗ j x.1) = U at u
  have mu (x : Fin g × Fin 4) : qb I x.2 ∘ₗ j x.1 ∈ U := e ▸ subset_span ⟨x, rfl⟩
  have : FiniteDimensional (RationalSubfieldOfPadics p) U := e ▸ .span_of_finite _ (Set.finite_range _)
  have su : ∀ z ∈ U, ∀ i, I i ∘ₗ z ∈ U := fun z o i => (e.ge.trans (span_le (p := U.comap ((llcomp ℚ_[p] _ _ _ (I i)).restrictScalars _)) |>.2 (by
    rintro _ ⟨⟨s, c⟩, rfl⟩
    obtain ⟨d, c', v⟩ : ∃ (d : ℤ) (c' : _), I i * qb I c = d • qb I c' := by
      fin_cases i <;> fin_cases c
      exacts [⟨1, 1, by simp [qb]⟩, ⟨m, 0, by simp [qb, hm]⟩, ⟨1, 3, by simp [qb]⟩, ⟨m, 2, by simp [qb, ← mul_assoc, hm]⟩, ⟨1, 2, by simp [qb]⟩, ⟨-1, 3, by simp [qb, ac]⟩, ⟨n, 0, by simp [qb, hn]⟩, ⟨-n, 1, by simp [qb, ac, ← mul_assoc, hn]⟩]
    exact show (I i * qb I c) ∘ₗ j s ∈ U from v ▸ zsmul_mem (mu (s, c')) d))) o
  refine ⟨Fin.cons y j, Fin.cases o a, Fintype.linearIndependent_iff.2 fun c h => ?_⟩
  rw [Fintype.sum_prod_type, Fin.sum_univ_succ, ← Fintype.sum_prod_type'] at h
  let X : End (RationalSubfieldOfPadics p) (W →ₗ[ℚ_[p]] E) := ∑ i, c (0, i) • (llcomp ℚ_[p] _ _ _ (qb I i)).restrictScalars _
  have hX (z) : X z = ∑ i, c (0, i) • qb I i ∘ₗ z := LinearMap.sum_apply ..
  have z (i) : c (0, i) = 0 := by_contra fun t => u (by
    have xi : Injective X := (injective_iff_map_eq_zero _).2 fun z v => by_contra fun w => t (Fintype.linearIndependent_iff.1 ((LinearIndependent.iff_fractionRing ℤ (RationalSubfieldOfPadics p)).1 (Fintype.linearIndependent_iff.2 fun d s =>
      congrFun (by_contra fun r => w (LinearMap.ext fun x => ((End.isUnit_iff _).1 (hu d r)).1 (by simpa [qb, Fin.sum_univ_four] using LinearMap.congr_fun s x))))) _ ((hX z).symm.trans v) i)
    obtain ⟨w, v⟩ := injective_iff_surjective.1 (show Injective (X.restrict fun z (o : z ∈ U) => hX z ▸ sum_mem fun i _ => U.smul_mem _ (q4 U su i z o)) from fun s t r => Subtype.ext (xi (congrArg Subtype.val r)))
      ⟨X y, hX y ▸ (eq_neg_of_add_eq_zero_left h).symm ▸ neg_mem (sum_mem fun x _ => U.smul_mem _ (mu x))⟩
    exact xi (congrArg Subtype.val v) ▸ w.2)
  simp only [z, zero_smul, Finset.sum_const_zero, zero_add] at h
  exact fun ⟨s, i⟩ => s.cases (z i) fun s => Fintype.linearIndependent_iff.1 b (fun x => c (x.1.succ, x.2)) h (s, i)
variable {m n : ℚ_[p]} (m0 : m ≠ 0) (n0 : n ≠ 0)
include m0 n0
theorem quaternion_eq_zero_of_re_mul_eq_zero {x : ℍ[ℚ_[p], m, 0, n]} (h : ∀ q : ℍ[ℚ_[p], m, 0, n], (q * x).re = 0) : x = 0 :=
  QuaternionAlgebra.ext (by simpa using h 1) (by simpa [m0] using h ⟨0, 1, 0, 0⟩) (by simpa [n0] using h ⟨0, 0, 1, 0⟩) (by simpa [m0, n0] using h ⟨0, 0, 0, 1⟩)
theorem submodule_eq_top_of_annihilator_finiteDimensional (φ : ℍ[ℚ_[p], m, 0, n] →ₐ[ℚ_[p]] End ℚ_[p] E) (inf : ¬ FiniteDimensional ℚ_[p] E) (D : Submodule ℚ_[p] (A → ℍ[ℚ_[p], m, 0, n])) (st : ∀ q, ∀ r ∈ D, (fun a => q * r a) ∈ D) (T : Submodule ℚ_[p] (A → E)) [FiniteDimensional ℚ_[p] T]
    (h : ∀ x, (∀ r ∈ D, ∑ a, φ (r a) (x a) = 0) → x ∈ T) : D = ⊤ := by_contra fun ne => inf (by
  let B : (A → ℍ[ℚ_[p], m, 0, n]) →ₗ[ℚ_[p]] Dual ℚ_[p] D := mk₂ _ (fun β r => (QuaternionAlgebra.reₗ _ _ _) (∑ a, r.1 a * β a)) (fun _ _ _ => by rw [← map_add, ← Finset.sum_add_distrib]; simp only [Pi.add_apply, mul_add]) (fun c β r => by rw [← map_smul, Finset.smul_sum]; simp)
    (fun _ _ _ => by rw [← map_add, ← Finset.sum_add_distrib]; simp only [Submodule.coe_add, Pi.add_apply, add_mul]) fun c β r => by rw [← map_smul, Finset.smul_sum]; simp
  obtain ⟨β, b1, b0⟩ := (Submodule.ne_bot_iff _).1 (ker_ne_bot_of_finrank_lt (f := B) (Subspace.dual_finrank_eq.trans_lt (finrank_lt ne)))
  obtain ⟨a, b0⟩ := ne_iff.1 b0
  obtain ⟨q, b0⟩ := not_forall.1 fun o => b0 (quaternion_eq_zero_of_re_mul_eq_zero m0 n0 o)
  have k (e) : φ (β a) e ∈ T.map (proj a) := ⟨_, h (fun a => φ (β a) e) fun r o => by
    have := quaternion_eq_zero_of_re_mul_eq_zero m0 n0 (x := ∑ a, r a * β a) fun q => by rw [Finset.mul_sum]; simp only [← mul_assoc]; exact LinearMap.congr_fun b1 ⟨_, st q r o⟩
    simpa using congrArg (φ · e) this, rfl⟩
  let u : Fin 4 → ℍ[ℚ_[p], m, 0, n] := ![1, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]
  have e (y : ℍ[ℚ_[p], m, 0, n]) : (4 * m * n * y.re) • (1 : ℍ[ℚ_[p], m, 0, n]) = ∑ i, ![m * n, n, m, -1] i • (u i * y * u i) := by ext <;> simp [u, Fin.sum_univ_four] <;> ring
  refine Module.finite_def.2 ((eq_top_iff.2 fun x _ => ?_ : ⨆ i, (T.map (proj a)).map (φ (u i * q)) = ⊤) ▸ Module.Finite.iff_fg.1 inferInstance)
  rw [← smul_mem_iff _ (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℚ_[p]) ≠ 0) m0) n0) b0), show ∀ c : ℚ_[p], c • x = φ (c • 1) x by simp, e, map_sum, LinearMap.sum_apply]
  exact sum_mem fun i _ => mem_iSup_of_mem i (by rw [map_smul]; exact smul_mem _ _ ⟨_, k (φ (u i) x), by simp⟩))
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.S
