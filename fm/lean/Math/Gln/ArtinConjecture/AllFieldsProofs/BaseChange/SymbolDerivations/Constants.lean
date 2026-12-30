import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.SymbolDerivations.DerivationExtension
import Gln.ArtinConjecture.AllFields.Monodromy.CharacterPoints
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.DerivationDualNumbers
open IsLocalRing ArtinSoluble Iwasawa ArtinAllFields

theorem der_natCast {A R : Type} [CommRing A] [CommRing R] (f : A →+* R) (δ : A →+ R) (hδ : ∀ a b, δ (a * b) = f a * δ b + f b * δ a) (n : ℕ) :
    δ n = 0 := by
  have h := hδ 1 1
  rw [map_one, one_mul, one_mul, left_eq_add] at h
  simpa [h] using map_nsmul δ n 1

theorem der_coef {p : ℕ} [Fact p.Prime] {O R : Type} [CommRing O] [IsCoef p O] [CommRing R] [IsLocalRing R] [IsHausdorff (maximalIdeal R) R]
    (hp : (p : R) ∈ maximalIdeal R) (f : O →+* R) (δ : O →+ R) (hδ : ∀ a b, δ (a * b) = f a * δ b + f b * δ a) : δ = 0 := by
  have pw (b : O) : ∀ k : ℕ, δ (b ^ k) = (k : R) * f b ^ (k - 1) * δ b := by
    intro k
    induction k with
    | zero => simpa using der_natCast f δ hδ 1
    | succ k ih =>
      rw [pow_succ, hδ, ih, map_pow]
      obtain _ | k := k
      · simp
      · simp only [Nat.add_sub_cancel, pow_succ, Nat.cast_add, Nat.cast_one]; ring
  have key : ∀ k a, δ a ∈ maximalIdeal R ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro a
      obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (residue O a) (Fact.out : p.Prime).pos
      obtain ⟨b, rfl⟩ := residue_surjective c
      obtain ⟨a₁, ha₁⟩ : (p : O) ∣ a - b ^ p := by
        rw [← Ideal.mem_span_singleton, ← IsCoef.maximalIdeal_eq, ← residue_eq_zero_iff, map_sub, map_pow, hc, sub_self]
      have e : δ a = (p : R) * (f b ^ (p - 1) * δ b + δ a₁) := by
        rw [eq_add_of_sub_eq' ha₁, map_add, pw, hδ, der_natCast f δ hδ, map_natCast]; ring
      rw [e, pow_succ']
      exact Ideal.mul_mem_mul hp (Ideal.add_mem _ (Ideal.mul_mem_left _ _ (ih b)) (ih a₁))
  ext a
  exact IsHausdorff.haus (I := maximalIdeal R) inferInstance _ fun k => by
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]; exact key k a

theorem exists_isClosed_kills {p : ℕ} [Fact p.Prime] {A B R Γ : Type} [CommRing A] [CA.IsCNL A] [CommRing B] [IsLocalRing B] [CommRing R]
    [CommGroup Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [IsFiniteZpModule p Γ]
    (ξ : Derivation ℤ A A) (f : A →+* R) (j : A →+* B) (hj : j.Finite) (hp : (p : B) ∈ maximalIdeal B) (g : B →+* R) (hg : g.comp j = f)
    (δ : B →+ R) (hδ : ∀ a b, δ (a * b) = g a * δ b + g b * δ a) (hξ : ∀ a, δ (j a) = f (ξ a))
    (χ : Γ →* Bˣ) (hχ : ∀ a, (χ a : B) - 1 ∈ maximalIdeal B) :
    ∃ E : Subgroup Γ, IsClosed (E : Set Γ) ∧ ∀ a, a ∈ E ↔ δ (χ a) = 0 := by
  let E : Subgroup Γ :=
    { carrier := {a | δ (χ a : B) = 0}
      one_mem' := by simpa using der_natCast g δ hδ 1
      mul_mem' := fun {a b} (ha : δ _ = 0) (hb : δ _ = 0) => show δ _ = 0 by rw [map_mul, Units.val_mul, hδ, ha, hb]; simp
      inv_mem' := fun {a} (ha : δ _ = 0) => show δ _ = 0 by
        have h := hδ (χ a⁻¹ : B) (χ a)
        rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, ha, mul_zero, zero_add, Units.val_one] at h
        have h1 : δ (1 : B) = 0 := by simpa using der_natCast g δ hδ 1
        rw [h1] at h
        exact ((χ a).isUnit.map g).mul_right_eq_zero.1 h.symm }
  refine ⟨E, ?_, fun a => Iff.rfl⟩
  algebraize [j, f]
  have finB : Module.Finite A B := hj
  obtain ⟨s, hs⟩ := finB.fg_top
  let N : Submodule A R := Submodule.span A (g '' s ∪ δ '' s)
  have : Module.Finite A N := Module.Finite.span_of_finite A ((s.finite_toSet.image _).union (s.finite_toSet.image _))
  have sm (a : A) (y : B) : g (a • y) = a • g y ∧ δ (a • y) = a • δ y + f (ξ a) * g y := by
    have e : g (j a) = f a := RingHom.congr_fun hg a
    constructor
    · rw [Algebra.smul_def, map_mul, Algebra.smul_def]; exact congrArg (· * g y) e
    · rw [Algebra.smul_def, hδ, Algebra.smul_def]
      show g (j a) * δ y + g y * δ (j a) = f a * δ y + f (ξ a) * g y
      rw [e, hξ]; ring
  have mem (y : B) : g y ∈ N ∧ δ y ∈ N := by
    have hy : y ∈ Submodule.span A (s : Set B) := hs ▸ Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem y h => exact ⟨Submodule.subset_span (.inl ⟨y, h, rfl⟩), Submodule.subset_span (.inr ⟨y, h, rfl⟩)⟩
    | zero => simp
    | add y z _ _ hy hz => rw [map_add, map_add]; exact ⟨add_mem hy.1 hz.1, add_mem hy.2 hz.2⟩
    | smul a y _ hy =>
      rw [(sm a y).1, (sm a y).2]
      exact ⟨N.smul_mem a hy.1, add_mem (N.smul_mem a hy.2) (N.smul_mem (ξ a) hy.1)⟩
  let δN : B →+ N := δ.codRestrict N fun y => (mem y).2
  set m := maximalIdeal A
  have low : ∀ k, ∀ a ∈ m ^ (k + 1), ξ a ∈ m ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro a ha
      rw [pow_succ] at ha
      refine Submodule.mul_induction_on ha (fun x hx y hy => ?_) (fun x y hx hy => by rw [Derivation.map_add]; exact Ideal.add_mem _ hx hy)
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hx) (pow_succ' m k ▸ Ideal.mul_mem_mul hy (ih x hx))
  have small (k : ℕ) : ∀ b ∈ (m ^ (k + 1)).map j, δN b ∈ m ^ k • (⊤ : Submodule A N) := by
    intro b hb
    have hb' : b ∈ (m ^ (k + 1)) • (⊤ : Submodule A B) := by rw [Ideal.smul_top_eq_map]; exact hb
    refine Submodule.smul_induction_on hb' (fun a ha y _ => ?_) (fun x y hx hy => by rw [map_add]; exact add_mem hx hy)
    have e : δN (a • y) = a • δN y + ξ a • ⟨g y, (mem y).1⟩ := Subtype.ext ((sm a y).2.trans rfl)
    rw [e]
    exact add_mem (Submodule.smul_mem_smul (Ideal.pow_le_pow_right k.le_succ ha) trivial) (Submodule.smul_mem_smul (low k a ha) trivial)
  obtain ⟨M, hM⟩ : ∃ M : ℕ, maximalIdeal B ^ M ≤ m.map j := by
    have : IsNoetherianRing B := IsNoetherianRing.of_finite A B
    refine Ideal.exists_pow_le_of_le_radical_of_fg ?_ (maximalIdeal B).fg_of_isNoetherianRing
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun P ⟨hP, hprime⟩ => ?_
    have : (P.under A).IsMaximal := by
      have hle : m ≤ P.under A := Ideal.map_le_iff_le_comap.1 hP
      rw [← (maximalIdeal.isMaximal A).eq_of_le (Ideal.IsPrime.ne_top inferInstance) hle]; exact maximalIdeal.isMaximal A
    have := Ideal.isMaximal_of_isIntegral_of_isMaximal_under P this
    exact (eq_maximalIdeal this).ge
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro a (ha : ¬ δ (χ a : B) = 0)
  have haN : δN (χ a : B) ≠ 0 := fun h => ha (congrArg Subtype.val h)
  obtain ⟨k, hk⟩ : ∃ k, δN (χ a : B) ∉ m ^ k • (⊤ : Submodule A N) := by
    by_contra! h
    exact haN (IsHausdorff.haus (I := m) inferInstance _ fun k => SModEq.zero.2 (h k))
  obtain ⟨U, hU⟩ := AdicCont.of_sub_one_mem (p := p) (χ := χ) hp hχ (M * (k + 1))
  have hnhds : {x | a⁻¹ * x ∈ U} ∈ nhds a := (U.isOpen.preimage (continuous_const_mul a⁻¹)).mem_nhds (by simp)
  refine Filter.mem_of_superset hnhds fun x hx (he : δ (χ x : B) = 0) => hk ?_
  have hu : (χ (a⁻¹ * x) : B) - 1 ∈ (m ^ (k + 1)).map j := by
    rw [Ideal.map_pow]
    exact Ideal.pow_right_mono hM _ (by rw [← pow_mul]; exact hU _ hx)
  have e : δN (χ a : B) = δN (χ x : B) - δN ((χ a : B) * ((χ (a⁻¹ * x) : B) - 1)) := by
    rw [mul_sub, ← Units.val_mul, ← map_mul, mul_inv_cancel_left, mul_one, map_sub]; abel
  rw [e, show δN (χ x : B) = 0 from Subtype.ext he, zero_sub, neg_mem_iff]
  exact small k _ (Ideal.mul_mem_left _ _ hu)

theorem der_root {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (D : Derivation ℤ R R) (r : ι → R)
    (hc : ∀ k, D ((∏ i, (Polynomial.X - Polynomial.C (r i))).coeff k) = 0) (hr : ∀ i l, i ≠ l → IsUnit (r i - r l)) (i : ι) : D (r i) = 0 := by
  set f := ∏ l, (Polynomial.X - Polynomial.C (r l)) with hf
  have z : f.eval (r i) = 0 := by rw [hf, Polynomial.eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have e : D (f.eval (r i)) = f.derivative.eval (r i) * D (r i) := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum, map_sum, Polynomial.derivative_eval, Polynomial.sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Derivation.leibniz, hc, Derivation.leibniz_pow, smul_zero, add_zero, smul_eq_mul, smul_eq_mul, nsmul_eq_mul]; ring
  have u : IsUnit (f.derivative.eval (r i)) := by
    rw [hf, Polynomial.derivative_prod_finset, Polynomial.eval_finsetSum, Finset.sum_eq_single i]
    · simp only [Polynomial.derivative_X_sub_C, mul_one, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact IsUnit.prod_iff.2 fun l hl => hr i l (Finset.ne_of_mem_erase hl).symm
    · intro l _ hl
      simp only [Polynomial.eval_mul, Polynomial.eval_prod]
      rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hl.symm, Finset.mem_univ i⟩) (by simp), zero_mul]
    · simp
  rw [z, map_zero] at e
  exact (u.mul_right_eq_zero).1 e.symm

end ArtinAllFieldsProofs.DerivationDualNumbers
