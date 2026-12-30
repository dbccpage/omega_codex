import Gln.ArtinConjecture.GaloisFields.Statements.LocalZetaIntegrals.GodementJacquet
set_option autoImplicit false
open MeasureTheory Matrix Complex LocalCorrespondence ArtinGalois.AutZ
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GodementJacquetCases
variable {x : LF}

theorem q_two : 2 ≤ x.q := by
  have := NumberField.HeightOneSpectrum.one_lt_absNorm x.v
  exact this

theorem q0 : (x.q : ℂ) ≠ 0 := by
  have := q_two (x := x)
  exact_mod_cast (show x.q ≠ 0 by omega)

theorem quot_congr {P f g e : ℂ → ℂ} (h : ArtinGalois.Z.Far f g) (q : Quot x P g e) : Quot x P f e := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨hp, c', hc'⟩ := q
  refine ⟨hp, max c c', fun s hs => ?_⟩
  rw [hc s (lt_of_le_of_lt (le_max_left _ _) hs)]
  exact hc' s (lt_of_le_of_lt (le_max_right _ _) hs)

theorem quot_zero {P : ℂ → ℂ} : Quot x P 0 0 :=
  ⟨⟨0, 0, fun s => by simp⟩, 0, fun s _ => by simp⟩

theorem quot_add {P f g e e₂ : ℂ → ℂ} (a : Quot x P f e) (b : Quot x P g e₂) : Quot x P (f + g) (e + e₂) := by
  obtain ⟨⟨p, N, hp⟩, c, hc⟩ := a
  obtain ⟨⟨p₂, N₂, hp₂⟩, c₂, hc₂⟩ := b
  refine ⟨⟨p * Polynomial.X ^ N₂ + p₂ * Polynomial.X ^ N, N + N₂, fun s => ?_⟩, max c c₂, fun s hs => ?_⟩
  · simp only [Pi.add_apply, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, ← hp s, ← hp₂ s, pow_add]
    ring
  · simp only [Pi.add_apply, hc s (lt_of_le_of_lt (le_max_left _ _) hs), hc₂ s (lt_of_le_of_lt (le_max_right _ _) hs)]
    ring

theorem quot_smul {P f e : ℂ → ℂ} (r : ℂ) (a : Quot x P f e) : Quot x P (r • f) (r • e) := by
  obtain ⟨⟨p, N, hp⟩, c, hc⟩ := a
  refine ⟨⟨Polynomial.C r * p, N, fun s => ?_⟩, c, fun s hs => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_C, ← hp s]
    ring
  · simp only [Pi.smul_apply, smul_eq_mul, hc s hs]
    ring

theorem quot_uniq {P f e e₂ : ℂ → ℂ} (a : Quot x P f e) (b : Quot x P f e₂) : e = e₂ := by
  obtain ⟨⟨p, N, hp⟩, c, hc⟩ := a
  obtain ⟨⟨p₂, N₂, hp₂⟩, c₂, hc₂⟩ := b
  have key : p * Polynomial.X ^ N₂ - p₂ * Polynomial.X ^ N = 0 := by
    obtain ⟨M, hM⟩ := exists_nat_gt (max c c₂)
    refine Polynomial.eq_zero_of_infinite_isRoot _
      (Set.infinite_of_injective_forall_mem (f := fun k : ℕ => (x.q : ℂ) ^ (k + M)) ?_ ?_)
    · intro i j h
      simp only at h
      have h' : x.q ^ (i + M) = x.q ^ (j + M) := by exact_mod_cast h
      have := Nat.pow_right_injective q_two h'
      omega
    · intro k
      have hk : max c c₂ < ((k + M : ℕ) : ℂ).re := by
        rw [natCast_re]
        push_cast
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith
      have e1 := hp ((k + M : ℕ) : ℂ)
      have e2 := hp₂ ((k + M : ℕ) : ℂ)
      rw [hc _ (lt_of_le_of_lt (le_max_left _ _) hk), cpow_natCast] at e1
      rw [hc₂ _ (lt_of_le_of_lt (le_max_right _ _) hk), cpow_natCast] at e2
      simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, ← e1, ← e2]
      ring
  funext s
  have h := congr_arg (Polynomial.eval ((x.q : ℂ) ^ s)) (sub_eq_zero.1 key)
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, ← hp s, ← hp₂ s] at h
  refine mul_right_cancel₀ (pow_ne_zero (N + N₂) (cpow_ne_zero_iff.2 (Or.inl q0)) : ((x.q : ℂ) ^ s) ^ (N + N₂) ≠ 0) ?_
  rw [pow_add, ← mul_assoc, h]
  ring

def Rel (P Pd ε : ℂ → ℂ) (Ψ : (ℂ → ℂ) × (ℂ → ℂ)) : Prop :=
  ∃ e e', Quot x P Ψ.1 e ∧ Quot x Pd Ψ.2 e' ∧ ∀ s, e' (1 - s) = ε s * e s

theorem rel_span {P Pd ε : ℂ → ℂ} {S : Set ((ℂ → ℂ) × (ℂ → ℂ))} (h : ∀ Ψ ∈ S, Rel (x := x) P Pd ε Ψ)
    {Φ : (ℂ → ℂ) × (ℂ → ℂ)} (hΦ : Φ ∈ Submodule.span ℂ S) : Rel (x := x) P Pd ε Φ := by
  induction hΦ using Submodule.span_induction with
  | mem y hy => exact h y hy
  | zero => exact ⟨0, 0, quot_zero, quot_zero, fun s => by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨e, e', a, b, r⟩ := hy
    obtain ⟨e₂, e₂', a₂, b₂, r₂⟩ := hz
    exact ⟨e + e₂, e' + e₂', quot_add a a₂, quot_add b b₂, fun s => by simp only [Pi.add_apply, r s, r₂ s, mul_add]⟩
  | smul c y _ hy =>
    obtain ⟨e, e', a, b, r⟩ := hy
    exact ⟨c • e, c • e', quot_smul c a, quot_smul c b, fun s => by simp only [Pi.smul_apply, smul_eq_mul, r s]; ring⟩

theorem lift_fst {M : Type*} [AddCommMonoid M] [Module ℂ M] {S : Set (M × M)} {f : M}
    (h : f ∈ Submodule.span ℂ (Prod.fst '' S)) : ∃ Φ ∈ Submodule.span ℂ S, Φ.1 = f := by
  have e : Submodule.span ℂ (Prod.fst '' S) = (Submodule.span ℂ S).map (LinearMap.fst ℂ M M) :=
    Submodule.span_image (LinearMap.fst ℂ M M)
  rw [e] at h
  exact h

theorem lift_snd {M : Type*} [AddCommMonoid M] [Module ℂ M] {S : Set (M × M)} {f : M}
    (h : f ∈ Submodule.span ℂ (Prod.snd '' S)) : ∃ Φ ∈ Submodule.span ℂ S, Φ.2 = f := by
  have e : Submodule.span ℂ (Prod.snd '' S) = (Submodule.span ℂ S).map (LinearMap.snd ℂ M M) :=
    Submodule.span_image (LinearMap.snd ℂ M M)
  rw [e] at h
  exact h

theorem functionalEquation_transfer_of_span {P Pd ε : ℂ → ℂ} {S T : Set ((ℂ → ℂ) × (ℂ → ℂ))} (hS : HasLocalFactors x S P Pd ε)
    (hA : ∀ Ψ ∈ T, ∃ Φ ∈ Submodule.span ℂ S, ArtinGalois.Z.Far Ψ.1 Φ.1 ∧ ArtinGalois.Z.Far Ψ.2 Φ.2)
    (hB : ∀ Φ ∈ S, ∃ Ψ ∈ Submodule.span ℂ T, ArtinGalois.Z.Far Ψ.1 Φ.1) : HasLocalFactors x T P Pd ε := by
  obtain ⟨⟨f, hf, qf⟩, ⟨g, hg, qg⟩, hr⟩ := hS
  have rT : ∀ Ψ ∈ T, Rel (x := x) P Pd ε Ψ := by
    intro Ψ hΨ
    obtain ⟨Φ, hΦ, f1, f2⟩ := hA Ψ hΨ
    obtain ⟨e, e', a, b, r⟩ := rel_span hr hΦ
    exact ⟨e, e', quot_congr f1 a, quot_congr f2 b, r⟩
  have back : ∀ Φ ∈ Submodule.span ℂ S, ∃ Ψ ∈ Submodule.span ℂ T, ArtinGalois.Z.Far Ψ.1 Φ.1 := by
    intro Φ hΦ
    induction hΦ using Submodule.span_induction with
    | mem y hy => exact hB y hy
    | zero => exact ⟨0, zero_mem _, 0, fun _ _ => rfl⟩
    | add y z _ _ hy hz =>
      obtain ⟨a, ha, c, hc⟩ := hy
      obtain ⟨b, hb, c₂, hc₂⟩ := hz
      exact ⟨a + b, add_mem ha hb, max c c₂, fun s hs => by
        simp only [Prod.fst_add, Pi.add_apply, hc s (lt_of_le_of_lt (le_max_left _ _) hs),
          hc₂ s (lt_of_le_of_lt (le_max_right _ _) hs)]⟩
    | smul r y _ hy =>
      obtain ⟨a, ha, c, hc⟩ := hy
      exact ⟨r • a, Submodule.smul_mem _ r ha, c, fun s hs => by simp only [Prod.smul_fst, Pi.smul_apply, hc s hs]⟩
  refine ⟨?_, ?_, rT⟩
  · obtain ⟨Φ, hΦ, rfl⟩ := lift_fst hf
    obtain ⟨Ψ, hΨ, h1⟩ := back Φ hΦ
    refine ⟨Ψ.1, ?_, quot_congr h1 qf⟩
    rw [show Submodule.span ℂ (Prod.fst '' T) = (Submodule.span ℂ T).map (LinearMap.fst ℂ _ _) from
      Submodule.span_image (LinearMap.fst ℂ _ _)]
    exact ⟨Ψ, hΨ, rfl⟩
  · obtain ⟨Φ, hΦ, rfl⟩ := lift_snd hg
    obtain ⟨e, e', a, b, r⟩ := rel_span hr hΦ
    obtain ⟨Ψ, hΨ, h1⟩ := back Φ hΦ
    obtain ⟨e₂, e₂', a₂, b₂, r₂⟩ := rel_span rT hΨ
    have u1 := quot_uniq b qg
    have u2 := quot_uniq a₂ (quot_congr h1 a)
    have u3 : e₂' = 1 := funext fun s => by
      have h := r₂ (1 - s)
      rw [u2, ← r (1 - s), u1] at h
      simpa using h
    refine ⟨Ψ.2, ?_, u3 ▸ b₂⟩
    rw [show Submodule.span ℂ (Prod.snd '' T) = (Submodule.span ℂ T).map (LinearMap.snd ℂ _ _) from
      Submodule.span_image (LinearMap.snd ℂ _ _)]
    exact ⟨Ψ, hΨ, rfl⟩

theorem local_factors_tensor_trivial_parameter {n : ℕ} (V V' : WD x n) (T : WD x 1) (hρ : ∀ w, T.ρ w = 1) (hN : T.N = 0) (hd : V.IsDual V') (l : ℕ)
    (hl : l = n) : ∃ U U' : WD x l, V.IsTensorProductWD T U ∧ U.IsDual U' ∧
      ∀ (E : EpsilonFactorFunction) (Φ : x.W) (ψ : AddChar x.K Circle),
        U.WeilDeligneLFactorInv Φ = V.WeilDeligneLFactorInv Φ ∧ U'.WeilDeligneLFactorInv Φ = V'.WeilDeligneLFactorInv Φ ∧ U.eps E Φ ψ = V.eps E Φ ψ := by
  subst hl
  refine ⟨V, V', ⟨(Nat.mul_one _).symm, LinearMap.mk₂ ℂ (fun a b => b 0 • a) ?_ ?_ ?_ ?_, ?_, ?_⟩, hd,
    fun E Φ ψ => ⟨rfl, rfl, rfl⟩⟩
  · intro a b c; simp [smul_add]
  · intro r a c; exact smul_comm _ _ _
  · intro a b c; simp [add_smul]
  · intro r a c; simp [mul_smul]
  · refine eq_top_iff.2 fun a _ => Submodule.subset_span ⟨a, 1, ?_⟩
    simp
  · intro a b
    refine ⟨?_, fun w => ?_⟩
    · simp [hN, Matrix.mulVec_smul]
    · simp [hρ w, Matrix.mulVec_smul]

theorem weilDeligne_one_trivial_of_det_eq_one (T : WD x 1) (hd : ∀ w, (T.ρ w).det = 1) : (∀ w, T.ρ w = 1) ∧ T.N = 0 := by
  refine ⟨fun w => ?_, ?_⟩
  · ext i j
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    simpa [det_fin_one] using hd w
  · obtain ⟨k, hk⟩ := T.nil
    have h : (T.N 0 0) ^ k = 0 := by
      have := congr_arg Matrix.det hk
      rwa [det_pow, det_fin_one, det_fin_one] at this
    ext i j
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    simpa using (pow_eq_zero_iff'.1 h).1

end ArtinGaloisProofs.GodementJacquetCases
