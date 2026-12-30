import Mathlib
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.SystemDescentConjugation
variable {E : Type} [Field E] {d : ℕ} {W : Type} [Group W]
theorem sn (π π' : W →* GL (Fin d) E) (hs : Submodule.span E (Set.range fun w => (π w).val) = ⊤) (hs' : Submodule.span E (Set.range fun w => (π' w).val) = ⊤)
    (h : ∀ w, (π' w).val.trace = (π w).val.trace) : ∃ P : GL (Fin d) E, ∀ w, π' w = P * π w * P⁻¹ := by
  let L := fun π : W →* GL (Fin d) E => MonoidAlgebra.lift E _ W ((Units.coeHom _).comp π)
  have hP : ∀ π w, L π (MonoidAlgebra.of E W w) = (π w).val := fun j w => by simp [L]
  have su : ∀ π : W →* GL (Fin d) E, Submodule.span E (Set.range fun w => (π w).val) = ⊤ → Function.Surjective (L π) := fun j hs y => by
    have : y ∈ LinearMap.range (L j).toLinearMap := by
      refine (Submodule.span_le.2 ?_ : Submodule.span E (Set.range fun w => (j w).val) ≤ _) (by rw [hs]; trivial)
      rintro _ ⟨w, rfl⟩; exact ⟨_, hP j w⟩
    exact this
  have h2 : ∀ x, (L π' x).trace = (L π x).trace := fun x => by
    induction x using MonoidAlgebra.induction_on with
    | of w => rw [hP, hP, h]
    | add a b ha hb => simp [ha, hb]
    | smul r a ha => simp [ha]
  have hk : ∀ x, L π x = 0 → L π' x = 0 := fun x hx => Matrix.ext_iff_trace_mul_right.2 fun y => by
    obtain ⟨y, rfl⟩ := su _ hs' y
    rw [← map_mul, h2, map_mul, hx]; simp
  have hg := su _ hs
  let u : Matrix (Fin d) (Fin d) E →ₐ[E] Matrix (Fin d) (Fin d) E :=
    (Ideal.Quotient.liftₐ (RingHom.ker (L π)) (L π') hk).comp (Ideal.quotientKerAlgEquivOfSurjective hg).symm.toAlgHom
  have hu : ∀ y, u (L π y) = L π' y := fun y => by
    have : (Ideal.quotientKerAlgEquivOfSurjective hg).symm (L π y) = Ideal.Quotient.mk _ y := by
      rw [AlgEquiv.symm_apply_eq]; rfl
    simp [u, this]; rfl
  have h3 : Function.Surjective u := fun z => by obtain ⟨y, rfl⟩ := su _ hs' z; exact ⟨_, hu y⟩
  have hb : Function.Bijective u := ⟨(LinearMap.injective_iff_surjective (f := u.toLinearMap)).2 h3, h3⟩
  let e := (Matrix.toLinAlgEquiv' : Matrix (Fin d) (Fin d) E ≃ₐ[E] _)
  obtain ⟨T, hT⟩ := (e.symm.trans ((AlgEquiv.ofBijective u hb).trans e)).eq_linearEquivConjAlgEquiv
  refine ⟨⟨e.symm T, e.symm T.symm, by rw [← map_mul, ← map_one e.symm]; congr 1; ext; simp, by rw [← map_mul, ← map_one e.symm]; congr 1; ext; simp⟩, fun w => Units.ext (e.injective ?_)⟩
  have := congr($hT (e (π w).val))
  simp only [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, AlgEquiv.ofBijective_apply] at this
  rw [← hP π', ← hu, hP, this]
  show _ = e (e.symm T * _ * e.symm T.symm)
  simp only [map_mul, AlgEquiv.apply_symm_apply]; rfl
def Z : Eˣ →* GL (Fin d) E := Units.map (algebraMap E (Matrix (Fin d) (Fin d) E)).toMonoidHom
theorem Z_mul (a : Eˣ) (A : GL (Fin d) E) : (Z a * A).val = a.val • A.val := (Algebra.smul_def _ _).symm
theorem Z_comm (a : Eˣ) (A : GL (Fin d) E) : Commute (Z a) A := Units.ext (Algebra.commutes _ _)
theorem schur_exists_scalar_pow_mul [IsAlgClosed E] (hd : 1 ≤ d) (π : W →* GL (Fin d) E) (hs : Submodule.span E (Set.range fun w => (π w).val) = ⊤) (A B : GL (Fin d) E)
    (h : ∀ w, A * π w * A⁻¹ = B * π w * B⁻¹) {k : ℕ} (hk : 1 ≤ k) : ∃ a, B = Z (a ^ k) * A := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have h1 : ∀ y : Matrix (Fin d) (Fin d) E, y * (A⁻¹ * B).val = (A⁻¹ * B).val * y := fun y => by
    have hy : y ∈ Submodule.span E (Set.range fun w => (π w).val) := by rw [hs]; trivial
    generalize hQ : A⁻¹ * B = Q
    induction hy using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨w, rfl⟩ := hx
      rw [← Units.val_mul, ← Units.val_mul, ← hQ]; congr 1
      calc _ = A⁻¹ * (A * π w * A⁻¹) * B := by group
        _ = _ := by rw [h]; group
    | zero => simp
    | add a b _ _ ha hb => rw [add_mul, mul_add, ha, hb]
    | smul r a _ ha => rw [smul_mul_assoc, mul_smul_comm, ha]
  obtain ⟨r, hr⟩ := Matrix.mem_range_scalar_iff_commute_single'.2 fun i j => h1 (Matrix.single i j 1)
  obtain ⟨a, rfl⟩ := IsAlgClosed.exists_pow_nat_eq r hk
  have ha : a ≠ 0 := by rintro rfl; exact (A⁻¹ * B).ne_zero (by rw [← hr, zero_pow (by omega), map_zero])
  refine ⟨Units.mk0 a ha, ?_⟩
  rw [(Z_comm _ _).eq, ← inv_mul_eq_iff_eq_mul]
  exact Units.ext hr.symm
theorem cj {G M : Type} [Group G] [Group M] (H N : Subgroup G) [hN : N.Normal] (hl : N ≤ H) (Φ : G) (ρ : H →* M) (P : M)
    (h1 : ∀ x y : H, x.1 ∈ N → y.1 = Φ * x * Φ⁻¹ → ρ y = P * ρ x * P⁻¹) (i : ℕ) : ∀ x y : H, x.1 ∈ N → y.1 = Φ ^ i * x * (Φ ^ i)⁻¹ → ρ y = P ^ i * ρ x * (P ^ i)⁻¹ := by
  induction i with
  | zero => intro x y _ e; rw [Subtype.ext (e.trans (by simp) : y.1 = x.1)]; simp
  | succ i ih =>
    intro x y hx e
    have m := hN.conj_mem _ hx (Φ ^ i)
    rw [h1 ⟨_, hl m⟩ y m (by rw [e, pow_succ']; group), ih x _ hx rfl, pow_succ']; group
theorem ext {G M : Type} [Group G] [Group M] (H B : Subgroup G) [hH : H.Normal] (Φ : G) (ρ : H →* M) (P : M)
    (h1 : ∀ x y : H, y.1 = Φ * x * Φ⁻¹ → ρ y = P * ρ x * P⁻¹) (h2 : ∀ (i : ℕ) (x : H), x.1 = Φ ^ i → ρ x = P ^ i) (h3 : ∀ g : B, ∃ (x : H) (i : ℕ), g.1 = x * Φ ^ i) :
    ∃ τ : B →* M, ∀ (g : B) (x : H) (i : ℕ), g.1 = x * Φ ^ i → τ g = ρ x * P ^ i := by
  have u : ∀ (x y : H) (i k : ℕ), x * Φ ^ i = y * Φ ^ (k + i) → ρ x * P ^ i = ρ y * P ^ (k + i) := fun x y i k e => by
    rw [pow_add, ← mul_assoc, mul_left_inj, ← inv_mul_eq_iff_eq_mul] at e ⊢
    rw [← map_inv, ← map_mul]; exact h2 _ _ e
  have u' : ∀ (x y : H) (i j : ℕ), x * Φ ^ i = y * Φ ^ j → ρ x * P ^ i = ρ y * P ^ j := fun x y i j e => by
    rcases le_total i j with h | h <;> obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h
    exacts [u _ _ _ _ e, (u _ _ _ _ e.symm).symm]
  choose x i hx using h3
  refine ⟨MonoidHom.mk' (fun g => ρ (x g) * P ^ i g) fun a b => ?_, fun g y j e => u' _ _ _ _ ((hx g).symm.trans e)⟩
  have m := hH.conj_mem _ (x b).2 (Φ ^ i a)
  rw [u' _ (x a * ⟨_, m⟩) _ (i a + i b) (by rw [← hx, Subgroup.coe_mul, Subgroup.coe_mul, pow_add]; conv_lhs => rw [hx a, hx b]
                                            group),
    map_mul, cj H H le_rfl Φ ρ P (fun x y _ => h1 x y) (i a) (x b) ⟨_, m⟩ (x b).2 rfl, pow_add]
  simp only [mul_assoc, inv_mul_cancel_left]
end PadicSections.G.FunctionFieldLanglands.SystemDescentConjugation
