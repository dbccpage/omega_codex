import Mathlib
open Matrix Polynomial
namespace ArtinSoluble.X.A12.Int
variable {R n X : Type} [CommRing R] [Fintype n] [DecidableEq n]

theorem exists_det_notMem (nat : ∀ m : ℕ, m ≠ 0 → IsUnit (m : R)) {δ : R} (u : IsUnit δ) (s : Matrix n n R) (I : Ideal R) [I.IsPrime] :
    ∃ t : ℕ, ((t + δ) • 1 + (t - δ) • s).det ∉ I := by
  obtain ⟨P, e⟩ : ∃ P : R[X], ∀ t, P.eval t = ((t + δ) • 1 + (t - δ) • s).det :=
    ⟨det (of fun i j => (.X + C δ) * C ((1 : Matrix n n R) i j) + (.X - C δ) * C (s i j)), fun t =>
      ((evalRingHom t).map_det _).trans (congrArg det (by ext; simp))⟩
  have : CharZero (R ⧸ I) := charZero_of_inj_zero fun m e => by_contra fun h => ((nat m h).map (Ideal.Quotient.mk I)).ne_zero e
  by_contra! h
  have z : P.map (Ideal.Quotient.mk I) = 0 := eq_zero_of_infinite_isRoot _ (Set.infinite_of_injective_forall_mem Nat.cast_injective fun t =>
    (eval_natCast_map ..).trans (by rw [e, Ideal.Quotient.eq_zero_iff_mem]; exact h t))
  have v : IsUnit (P.eval δ) := by
    rw [e, sub_self, zero_smul, add_zero, det_smul, det_one, mul_one, ← two_mul]; exact ((nat 2 two_ne_zero).mul u).pow _
  exact (v.map (Ideal.Quotient.mk I)).ne_zero (by rw [← eval₂_hom, ← eval_map, z, eval_zero])

theorem h90 (c : R →+* R) (cc : ∀ x, c (c x) = x) (nat : ∀ m : ℕ, m ≠ 0 → IsUnit (m : R)) {δ : R} (u : IsUnit δ) (cδ : c δ = -δ)
    (clean : ∀ x : R, ∃ e, e * e = e ∧ x ∣ e ∧ 1 - x ∣ 1 - e) {s : Matrix n n R} (hs : s * s.map c = 1) : ∃ A : GL n R, s * A.1.map c = A := by
  have lin (a b : R) (A B : Matrix n n R) : s * (a • A + b • B).map c = c a • (s * A.map c) + c b • (s * B.map c) := by
    rw [← Matrix.mul_smul, ← Matrix.mul_smul, ← mul_add]; congr 1; ext; simp
  let I : Ideal R :=
    { carrier := {x | ∃ (e : R) (A B : Matrix n n R), e * e = e ∧ c e = e ∧ s * A.map c = A ∧ A * B = e • 1 ∧ x * e = x}
      zero_mem' := ⟨0, 0, 0, by simp⟩
      smul_mem' := fun a x ⟨e, A, B, h1, h2, h3, h4, h5⟩ => ⟨e, A, B, h1, h2, h3, h4, by simp [mul_assoc, h5]⟩
      add_mem' := by
        rintro x y ⟨e, A, B, h1, h2, h3, h4, h5⟩ ⟨f, A', B', k1, k2, k3, k4, k5⟩
        refine ⟨e + f - e * f, e • A + (1 - e) • A', e • B + (1 - e) • B', by linear_combination (1 - f) ^ 2 * h1 + (1 - e) * k1,
          by simp [h2, k2], by rw [lin]; simp [h2, h3, k3], ?_, by linear_combination (1 - f) * h5 + (1 - e) * k5⟩
        simp only [add_mul, mul_add, smul_mul_smul_comm, h4, k4]
        linear_combination (norm := module) h1 • ((e + 1 + f) • (1 : Matrix n n R) - A * B' - A' * B) }
  suffices h : I = ⊤ by
    obtain ⟨e, A, B, -, -, a, b, k⟩ := I.eq_top_iff_one.1 h
    rw [← one_mul e, k, one_smul] at b
    exact ⟨⟨A, B, b, mul_eq_one_comm.1 b⟩, a⟩
  by_contra h
  obtain ⟨M, max, le⟩ := I.exists_le_maximal h
  obtain ⟨t, ht⟩ := exists_det_notMem nat u s M
  obtain ⟨A, hA, ht⟩ : ∃ A : Matrix n n R, s * A.map c = A ∧ A.det ∉ M := ⟨_, by rw [lin, hs, add_comm]; simp [cδ, ← sub_eq_add_neg], ht⟩
  obtain ⟨a, m, hm, eq⟩ := max.exists_inv ht
  obtain ⟨e, h1, h2, h3⟩ := clean (a * A.det)
  replace h2 := dvd_of_mul_left_dvd h2
  have k1 : c e * c e = c e := by rw [← c.map_mul, h1]
  have d : c A.det ∣ A.det := Dvd.intro_left s.det (by rw [c.map_det, ← det_mul]; exact congrArg det hA)
  obtain ⟨b, hb⟩ := (h2.add (cc A.det ▸ _root_.map_dvd c (d.trans h2))).sub (h2.mul_right (c e))
  have mem : e ∈ M := le ⟨e + c e - e * c e, A, b • A.adjugate, by linear_combination (1 - c e) ^ 2 * h1 + (1 - e) * k1, by simp [cc]; ring, hA,
    by rw [Matrix.mul_smul, mul_adjugate, smul_smul, hb, mul_comm], by linear_combination (1 - c e) * h1⟩
  exact max.ne_top (M.eq_top_iff_one.2 (by simpa using add_mem (M.mem_of_dvd h3 (by rwa [← eq, add_sub_cancel_left])) mem))

theorem hilbert90_functions [StarRing R] (nat : ∀ m : ℕ, m ≠ 0 → IsUnit (m : R)) {δ : R} (u : IsUnit δ) (cδ : star δ = -δ) (U : Set R)
    (clean : ∀ x : R, ∃ a ∈ U, ∃ b ∈ U, x * a * (x * a) = x * a ∧ 1 - x * a = (1 - x) * b) (B : Subring (X → R))
    (const : ∀ r, (fun _ => r) ∈ B) (bdd : ∀ f, (∀ x, f x ∈ U) → f ∈ B) (st : ∀ f ∈ B, star f ∈ B)
    (s : X → Matrix n n R) (hs : ∀ x, s x * (s x).map star = 1) (mem : ∀ i j, (s · i j) ∈ B) :
    ∃ A : X → GL n R, (∀ x, s x * (A x).1.map star = A x) ∧ (∀ i j, (fun x => (A x).1 i j) ∈ B) ∧ ∀ i j, (fun x => (A x)⁻¹.1 i j) ∈ B := by
  let k : R →+* B := (Pi.constRingHom X R).codRestrict B const
  let c : B →+* B := (starRingEnd (X → R)).restrict B B st
  let ev (x) : B →+* R := (Pi.evalRingHom _ x).comp B.subtype
  let S : Matrix n n B := of fun i j => ⟨_, mem i j⟩
  choose a ha b hb e₁ e₂ using clean
  obtain ⟨A, h⟩ := h90 c (fun _ => Subtype.ext (star_star _)) (fun m h => by simpa using (nat m h).map k) (u.map k) (Subtype.ext (funext fun _ => cδ))
    (fun f => ⟨f * ⟨a ∘ f.1, bdd _ fun _ => ha _⟩, Subtype.ext (funext fun _ => e₁ _), Dvd.intro _ rfl,
      ⟨b ∘ f.1, bdd _ fun _ => hb _⟩, Subtype.ext (funext fun _ => e₂ _)⟩) (s := S) (Matrix.ext fun i j => Subtype.ext (funext fun x =>
        congrFun₂ (((ev x).mapMatrix.map_mul S (S.map c)).trans ((hs x).trans (ev x).mapMatrix.map_one.symm)) i j))
  exact ⟨fun x => GeneralLinearGroup.map (ev x) A, fun x => ((ev x).mapMatrix.map_mul _ _).symm.trans (congrArg _ h), fun i j => (A.1 i j).2, fun i j => (A⁻¹.1 i j).2⟩

open Pointwise in
theorem hilbert90_compact [StarRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] [ContinuousStar R] (nat : ∀ m : ℕ, m ≠ 0 → IsUnit (m : R))
    {δ : R} (u : IsUnit δ) (cδ : star δ = -δ) {U C : Set R} (hU : IsCompact U) (hC : IsCompact C)
    (clean : ∀ x : R, ∃ a ∈ U, ∃ b ∈ U, x * a * (x * a) = x * a ∧ 1 - x * a = (1 - x) * b) :
    ∃ K : Set (GL n R), IsCompact K ∧ ∀ s : Matrix n n R, s * s.map star = 1 → (∀ i j, s i j ∈ C) → ∃ A ∈ K, s * A.1.map star = A.1 := by
  let B : Subring ({s : Matrix n n R // s * s.map star = 1 ∧ ∀ i j, s i j ∈ C} → R) :=
    { carrier := {f | ∃ K, IsCompact K ∧ ∀ x, f x ∈ K}
      zero_mem' := ⟨{0}, by simp⟩
      one_mem' := ⟨{1}, by simp⟩
      neg_mem' := fun ⟨_, a, b⟩ => ⟨_, a.neg, fun x => Set.neg_mem_neg.2 (b x)⟩
      add_mem' := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, a.add c, fun x => Set.add_mem_add (b x) (d x)⟩
      mul_mem' := fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, a.mul c, fun x => Set.mul_mem_mul (b x) (d x)⟩ }
  obtain ⟨A, e, a, b⟩ := hilbert90_functions nat u cδ U clean B (fun r => ⟨{r}, by simp⟩) (fun _ h => ⟨U, hU, h⟩)
    (fun _ ⟨_, a, b⟩ => ⟨_, a.image continuous_star, fun x => ⟨_, b x, rfl⟩⟩) (·.1) (·.2.1) fun i j => ⟨C, hC, (·.2.2 i j)⟩
  have key {f : _ → Matrix n n R} (h : ∀ i j, (f · i j) ∈ B) : ∃ K : Set (Matrix n n R), IsCompact K ∧ ∀ x, f x ∈ K := by
    choose K a b using h
    exact ⟨_, isCompact_pi_infinite fun i => isCompact_pi_infinite (a i), fun x i j => b i j x⟩
  obtain ⟨_, c, a⟩ := key a
  obtain ⟨_, d, b⟩ := key b
  exact ⟨_, Units.isClosedEmbedding_embedProduct.isCompact_preimage (c.prod (d.image MulOpposite.continuous_op)), fun s h k =>
    ⟨A ⟨s, h, k⟩, ⟨a _, _, b _, rfl⟩, e ⟨s, h, k⟩⟩⟩

def moderate (T : Type) [NormedField T] {h : X → ℝ} (two : ∀ x, 2 ≤ h x) : Subring (X → T) where
  carrier := {f | ∃ d : ℕ, ∀ x, ‖f x‖ ≤ h x ^ d}
  zero_mem' := ⟨0, by simp⟩
  one_mem' := ⟨0, by simp⟩
  neg_mem' := by simp
  mul_mem' := fun ⟨d, a⟩ ⟨e, b⟩ => ⟨d + e, fun x => (norm_mul_le_of_le (a x) (b x)).trans (pow_add ..).ge⟩
  add_mem' := fun ⟨d, a⟩ ⟨e, b⟩ => ⟨d + e + 1, fun x => (norm_add_le_of_le (a x) (b x)).trans (by
    have o := one_le_two.trans (two x)
    rw [pow_succ]
    nlinarith [two x, pow_le_pow_right₀ o (d.le_add_right e), pow_le_pow_right₀ o (e.le_add_left d), one_le_pow₀ (n := d + e) o])⟩

theorem mem_moderate {T : Type} [NormedField T] {h : X → ℝ} (two : ∀ x, 2 ≤ h x) {f : X → T} {M} (b : ∀ x, ‖f x‖ ≤ M) : f ∈ moderate T two :=
  (pow_unbounded_of_one_lt M one_lt_two).imp fun _ lt x => ((b x).trans lt.le).trans (pow_le_pow_left₀ zero_le_two (two x) _)

theorem hilbert90_moderate {h : X → ℝ} (two : ∀ x, 2 ≤ h x) (s : X → Matrix n n ℂ) (hs : ∀ x, s x * (s x).map star = 1) (le : ∀ i j x, ‖s x i j‖ ≤ h x) :
    ∃ A : X → GL n ℂ, (∀ x, s x * (A x).1.map star = A x) ∧ (∀ i j, (fun x => (A x).1 i j) ∈ moderate ℂ two) ∧
      ∀ i j, (fun x => (A x)⁻¹.1 i j) ∈ moderate ℂ two := by
  refine hilbert90_functions (by simp) Complex.I_ne_zero.isUnit Complex.conj_I {z | ‖z‖ ≤ 2} (fun x => ?_) _ (fun _ => mem_moderate two fun _ => le_rfl)
    (fun _ => mem_moderate two) (fun _ ⟨d, a⟩ => ⟨d, by simpa⟩) s hs fun i j => ⟨1, by simpa using le i j⟩
  have key {z : ℂ} (h : 2⁻¹ ≤ ‖z‖) : z ≠ 0 ∧ ‖z⁻¹‖ ≤ 2 := ⟨norm_pos_iff.1 (by linarith), (norm_inv z).trans_le (inv_le_of_inv_le₀ two_pos h)⟩
  obtain a | a := le_total 2⁻¹ ‖x‖
  · exact ⟨_, (key a).2, 0, by simp [(key a).1]⟩
  · have b := key (z := 1 - x) (by linarith [norm_sub_norm_le 1 x, norm_one (α := ℂ)])
    exact ⟨0, by simp, _, b.2, by simp [b.1]⟩

end ArtinSoluble.X.A12.Int
