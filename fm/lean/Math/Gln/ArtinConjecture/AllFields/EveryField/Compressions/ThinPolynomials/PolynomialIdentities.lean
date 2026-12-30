import Gln.ArtinConjecture.AllFields.EveryField.Compressions.ThinPolynomials.RankOneElements
noncomputable section
namespace ArtinAllFields.EF.Rat.ThinPolynomials
open IsLocalRing
open MonoidAlgebra (single)
variable {M B : Type*} [Monoid M] {U R : Type} [CommRing U] [CommRing R] [Ring B] [Algebra R B]

def same (v : B →ₗ[R] R) : RingCon B where
  r a b := ∀ x y, v (x * a * y) = v (x * b * y)
  iseqv := ⟨fun _ _ _ => rfl, fun h _ _ => (h _ _).symm, fun h k _ _ => (h _ _).trans (k _ _)⟩
  add' h k x y := by simp only [mul_add, add_mul, map_add, h x y, k x y]
  mul' {a b c d} h k x y := by have i := h x (c * y); have j := k (x * b) y; simp only [mul_assoc] at i j ⊢; exact i.trans j
theorem form_same {v : B →ₗ[R] R} {g T T'} (h : same v T T') : form v g T = form v g T' := congrArg (· * _) (h g g)
theorem same_of {v : MonoidAlgebra R M →ₗ[R] R} {a b} (h : ∀ T T', v (single T 1 * a * single T' 1) = v (single T 1 * b * single T' 1)) : same v a b := fun x y => by
  induction x using MonoidAlgebra.induction_on with
  | of T =>
    induction y using MonoidAlgebra.induction_on with
    | of T' => exact h T T'
    | add _ _ a b => simp only [mul_add, map_add, a, b]
    | smul r _ a => simp only [mul_smul_comm, map_smul, a]
  | add _ _ a b => simp only [map_add, add_mul, a, b]
  | smul r _ a => simp only [map_smul, smul_mul_assoc, a]

theorem mp_fix (φ : U →+* U) {F : MonoidAlgebra U M} : mp φ F = F ↔ ∀ T, φ (F.coeff T) = F.coeff T := ⟨fun h T => by rw [← coeff_mp, h], fun h => by ext; simp [h]⟩
theorem comm_aeval (x : U →+* R) (f : M) (Q : Polynomial U) (Q' : Polynomial R) :
    Commute (mp x (Polynomial.aeval (single f (1 : U)) Q)) (Polynomial.aeval (single f (1 : R)) Q') := by
  rw [mp_aeval, mp_single, map_one]; exact (Commute.all _ _).map _
theorem ev_form (x : U →+* R) {v : MonoidAlgebra R M →ₗ[R] R} {g a} {c : M → U} (h : ∀ T, a * form v g (single T 1) = x (c T)) (F) : x (ev c F) = a * form v g (mp x F) := by
  induction F using MonoidAlgebra.induction_on with
  | of T => simp [h]
  | add _ _ a b => simp only [map_add, form_add, mul_add, a, b]
  | smul r _ a => rw [map_smul, smul_eq_mul, map_mul, a, mp_smul, form_smul, mul_left_comm]

section
variable [IsLocalRing R] {x : U →+* R} {𝔭 : Ideal U} (q : 𝔭.IsPrime) {s t r : R}
include q
theorem frac_mul (h : ∃ u ∉ 𝔭, ∃ v ∉ 𝔭, x u * s - x v ∈ maximalIdeal R) (k : ∃ u ∉ 𝔭, ∃ v ∉ 𝔭, x u * t - x v ∈ maximalIdeal R) (e : residue R r = residue R s * residue R t) :
    ∃ u ∉ 𝔭, ∃ v ∉ 𝔭, x u * r - x v ∈ maximalIdeal R := by
  obtain ⟨⟨_, a, _, b, i⟩, _, c, _, d, j⟩ := And.intro h k
  refine ⟨_, q.mul_notMem a c, _, q.mul_notMem b d, ?_⟩
  simp only [← residue_eq_zero_iff, map_sub, map_mul, sub_eq_zero] at i j ⊢
  rw [← i, ← j, e]; ring
theorem frac_unit (l : (maximalIdeal R).comap x ≤ 𝔭) {a c} (ne : c ∉ 𝔭) (e : residue R (x a) = residue R (x c) * residue R s) :
    (∃ u ∉ 𝔭, ∃ v ∉ 𝔭, x u * s - x v ∈ maximalIdeal R) ↔ a ∉ 𝔭 := by
  simp only [← residue_eq_zero_iff, map_sub, map_mul, sub_eq_zero]
  refine ⟨fun ⟨u, _, v, n, h⟩ m => q.mul_notMem ne n ((𝔭.sub_mem_iff_right (𝔭.mul_mem_left u m)).1 (l ?_)), fun h => ⟨c, ne, a, h, e.symm⟩⟩
  simp only [Ideal.mem_comap, ← residue_eq_zero_iff, map_sub, map_mul, e, ← h]; ring
end

variable {Ω Γ : Type*} [Ring Ω] {P : Subring Ω}
theorem exists_same {s} (e : P = .closure s) {R : Γ → Type} [∀ γ, CommRing (R γ)] (x : ∀ γ, U →+* R γ) (v : ∀ γ, Ω →+ R γ) (K : Subring (MonoidAlgebra U P))
    (h : ∀ T : P, T.1 ∈ s → single T 1 ∈ K ∨ ∃ a, single 1 a ∈ K ∧ ∀ γ y z, v γ (y * T.1 * z) = x γ a * v γ (y * z)) {F : MonoidAlgebra U P}
    (hF : ∀ T, single 1 (F.coeff T) ∈ K) : ∃ G ∈ K, ∀ γ, same (ev fun T : P => v γ T.1) (mp (x γ) G) (mp (x γ) F) := by
  obtain ⟨c, hc⟩ : ∃ c : RingCon (MonoidAlgebra U P), ∀ G F, c.mk' G = c.mk' F ↔ ∀ γ, same (ev fun T : P => v γ T.1) (mp (x γ) G) (mp (x γ) F) :=
    ⟨⨅ γ, (same (ev fun T : P => v γ T.1)).comap (mp (x γ)), fun G F => (RingCon.eq _).trans (by simp)⟩
  let ρ : P →+* c.Quotient := .mk' (c.mk'.toMonoidHom.comp (MonoidAlgebra.of U P)) fun a b =>
    ((hc (single (a + b) 1) (single a 1 + single b 1)).2 fun γ => same_of fun _ _ => by simp [mul_add, add_mul]).trans (map_add ..)
  have l : Subring.closure (Subtype.val ⁻¹' s) ≤ (K.map c.mk').comap ρ := Subring.closure_le.2 fun T m => (h T m).elim (⟨_, ·, rfl⟩) fun ⟨a, m, k⟩ =>
    ⟨_, m, (hc _ (single T 1)).2 fun γ => same_of fun _ _ => by simp [k]⟩
  rw [show Subring.closure (Subtype.val ⁻¹' s : Set P) = ⊤ by rw [e]; exact top_unique fun f _ => let ⟨g, m, e⟩ := (Subring.closure_le (t := (Subring.closure (Subtype.val ⁻¹' s)).map (Subring.closure s).subtype)).2 (fun f m => ⟨⟨f, Subring.subset_closure m⟩, Subring.subset_closure m, rfl⟩) f.2; (Subtype.ext e : g = f) ▸ m] at l
  simp only [← hc]
  change c.mk' F ∈ K.map c.mk'
  rw [← F.sum_coeff_single, map_finsuppSum]
  refine sum_mem fun T _ => ?_
  have : c.mk' (single 1 (F.coeff T) * single T 1) ∈ K.map c.mk' := (K.map c.mk').mul_mem ⟨_, hF T, rfl⟩ (l (x := T) trivial)
  simpa only [MonoidAlgebra.single_mul_single, one_mul, mul_one] using this

theorem exists_mates (N : Subring P) (φ : U →+* U) (x₁ x₂ : U →+* R) {I : Ideal R} {c₁ c₂ : P → U} {a₁ a₂} (h : ∀ T ∈ N, x₁ (c₁ T) * a₂ - x₂ (c₂ T) * a₁ ∈ I) :
    ∃ K : Subring (MonoidAlgebra U P), (∀ T ∈ N, single T 1 ∈ K) ∧ (∀ r, (∃ r', φ r' = r' ∧ x₂ r' = x₁ r) → single 1 r ∈ K) ∧
      ∀ F ∈ K, ∃ F', mp φ F' = F' ∧ x₁ (ev c₁ F) * a₂ - x₂ (ev c₂ F') * a₁ ∈ I ∧ ∀ T ∈ N,
        a₁ * (x₁ (ev c₁ (F * single T 1 * F)) * x₂ (ev c₂ (F' * F')) - x₂ (ev c₂ (F' * single T 1 * F')) * x₁ (ev c₁ (F * F))) ∈ I := by
  obtain ⟨C, _, π₁, π₂, e, su⟩ : ∃ (C : Type) (_ : CommRing C) (π₁ π₂ : C →+* U), (∀ a, φ (π₂ a) = π₂ a ∧ x₂ (π₂ a) = x₁ (π₁ a)) ∧ ∀ r, (∃ r', φ r' = r' ∧ x₂ r' = x₁ r) → ∃ a, π₁ a = r :=
    let C := (φ.comp (.snd U U)).eqLocus (.snd U U) ⊓ (x₂.comp (.snd U U)).eqLocus (x₁.comp (.fst U U))
    ⟨C, inferInstance, .comp (.fst U U) C.subtype, .comp (.snd U U) C.subtype, (·.2), fun r ⟨r', h⟩ => ⟨⟨(r, r'), h⟩, rfl⟩⟩
  obtain ⟨ι, hι⟩ : ∃ ι : MonoidAlgebra C N →+* MonoidAlgebra C P, ∀ T a, ι (single T a) = single T.1 a := ⟨MonoidAlgebra.mapDomainRingHom C N.subtype.toMonoidHom, by simp⟩
  have k (H) : x₁ (ev c₁ (mp π₁ (ι H))) * a₂ - x₂ (ev c₂ (mp π₂ (ι H))) * a₁ ∈ I := by
    induction H using MonoidAlgebra.induction_linear with
    | zero => simp
    | add _ _ a b => simpa only [map_add, add_mul, add_sub_add_comm] using add_mem a b
    | single T a => simpa [hι, e, mul_sub, mul_assoc] using I.mul_mem_left (x₁ (π₁ a)) (h _ T.2)
  refine ⟨((mp π₁).comp ι).range, fun T m => ⟨single ⟨T, m⟩ 1, by simp [hι]⟩, fun r m => (su r m).elim fun a e => ⟨single 1 a, by simp [hι, e]⟩, ?_⟩
  rintro _ ⟨H, rfl⟩
  refine ⟨mp π₂ (ι H), by simp [mp_fix, e], k H, fun T m => ?_⟩
  convert sub_mem (I.mul_mem_left (x₁ (ev c₁ (mp π₁ (ι (H * H))))) (k (H * single ⟨T, m⟩ 1 * H))) (I.mul_mem_left (x₁ (ev c₁ (mp π₁ (ι (H * single ⟨T, m⟩ 1 * H))))) (k (H * H))) using 1
  simp only [RingHom.map_mul, hι, mp_single, RingHom.map_one, RingHom.comp_apply]; ring

end ArtinAllFields.EF.Rat.ThinPolynomials
