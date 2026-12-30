import Gln.AnabelianGeometry.Foundations.Statements.ProductFormula.CoefficientRings
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TameInertia.TraceIdentity

noncomputable section
open Matrix
namespace PadicSections.G.AveragedTraces
open FunctionFieldLanglands FunctionFieldLanglands.ProductFormulaTraceTheory
variable {l : ℕ} [Fact l.Prime] {d : ℕ} {G : Type} [Group G]

theorem card (N : Subgroup G) [N.Normal] [Fintype (G ⧸ N)] (h : ∀ a : G, ∃ m, ¬ l ∣ m ∧ a ^ m ∈ N) :
    ¬ l ∣ Fintype.card (G ⧸ N) := fun hd => by
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card l hd
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨m, h1, h2⟩ := h a
  refine h1 (hx ▸ orderOf_dvd_of_pow_eq_one ?_)
  rw [← QuotientGroup.mk_pow]; exact (QuotientGroup.eq_one_iff _).2 h2

theorem unit {n : ℕ} (h : ¬ l ∣ n) : ∃ c : PadicAlgClosureIntegers₅ l, (c : PadicAlgClosure₃ l) * n = 1 := by
  have : IsUnit (n : ℤ_[l]) := PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2
    ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 h))
  obtain ⟨c, hc⟩ := (this.map (algebraMap ℤ_[l] (PadicAlgClosureIntegers₅ l))).exists_left_inv
  exact ⟨c, by simpa using congrArg (Subtype.val : PadicAlgClosureIntegers₅ l → PadicAlgClosure₃ l) hc⟩

theorem avg (N : Subgroup G) [N.Normal] [Fintype (G ⧸ N)] (F : G →* Matrix (Fin d) (Fin d) (PadicAlgClosure₃ l))
    (hF : N ≤ F.ker) (a : G) :
    F a * ∑ x : G ⧸ N, F x.out = ∑ x : G ⧸ N, F x.out ∧ (∑ x : G ⧸ N, F x.out) * F a = ∑ x : G ⧸ N, F x.out := by
  have e : ∀ x : G ⧸ N, F x.out = QuotientGroup.lift N F hF x := fun x => by
    rw [← QuotientGroup.lift_mk N hF, QuotientGroup.out_eq']
  simp only [e, Finset.mul_sum, Finset.sum_mul, ← QuotientGroup.lift_mk N hF a, ← map_mul]
  exact ⟨Equiv.sum_comp (Equiv.mulLeft (a : G ⧸ N)) _, Equiv.sum_comp (Equiv.mulRight (a : G ⧸ N)) _⟩

theorem fix [TopologicalSpace G] {H I P : Subgroup G} {τ : G} (hH : IsClosed (H : Set G)) (hI : I ≤ H) (hP : P ≤ I)
    (hτ : τ ∈ I) (hS : ∀ S : Subgroup G, IsClosed (S : Set G) → P ≤ S → τ ∈ S → I ≤ S)
    {f : MatrixValuedFunction G (PadicAlgClosure₃ l) d} (hf : IsMultiplicativeOn₄ H f) (hc : ContinuousOn f H) (v : Fin d → PadicAlgClosure₃ l) :
    (∀ g ∈ I, (f g).mulVec v = v) ↔ (∀ g ∈ P, (f g).mulVec v = v) ∧ (f τ).mulVec v = v := by
  refine ⟨fun h => ⟨fun g hg => h g (hP hg), h τ hτ⟩, fun h g hg => ?_⟩
  let S : Subgroup G :=
    { carrier := (H : Set G) ∩ f ⁻¹' {X | X.mulVec v = v}
      one_mem' := ⟨H.one_mem, by simp [hf.1]⟩
      mul_mem' := fun {a b} ha hb => ⟨H.mul_mem ha.1 hb.1, by
        show (f (a * b)).mulVec v = v
        rw [hf.2 a ha.1 b hb.1, ← Matrix.mulVec_mulVec, hb.2, ha.2]⟩
      inv_mem' := fun {a} ha => ⟨H.inv_mem ha.1, by
        show (f a⁻¹).mulVec v = v
        conv_lhs => rw [← ha.2]
        rw [Matrix.mulVec_mulVec, ← hf.2 _ (H.inv_mem ha.1) a ha.1, inv_mul_cancel, hf.1, Matrix.one_mulVec]⟩ }
  exact (hS S (hc.preimage_isClosed_of_isClosed hH (isClosed_eq (by fun_prop) continuous_const))
    (fun a ha => ⟨hI (hP ha), h.1 a ha⟩) ⟨hI hτ, h.2⟩ hg).2

theorem hpow {H : Subgroup G} {f : MatrixValuedFunction G (PadicAlgClosure₃ l) d} (hf : IsMultiplicativeOn₄ H f) {g : G} (hg : g ∈ H) (n : ℕ) : f (g ^ n) = f g ^ n := by
  induction n with
  | zero => simp [hf.1]
  | succ n ih => rw [pow_succ, pow_succ, hf.2 _ (H.pow_mem hg n) g hg, ih]

theorem pow_mul_eq_mul_pow_of_mul_eq {e : ℕ} {F : Matrix (Fin d) (Fin d) (PadicAlgClosure₃ l)} {b : Matrix (Fin d) (Fin e) (PadicAlgClosure₃ l)}
    {A : Matrix (Fin e) (Fin e) (PadicAlgClosure₃ l)} (h : F * b = b * A) (n : ℕ) : F ^ n * b = b * A ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]

theorem isUnit_and_mul_eq_mul_inv_of_intertwining {e : ℕ} {F F' : Matrix (Fin d) (Fin d) (PadicAlgClosure₃ l)} {b : Matrix (Fin d) (Fin e) (PadicAlgClosure₃ l)}
    {A : Matrix (Fin e) (Fin e) (PadicAlgClosure₃ l)} (hb : Function.Injective b.mulVec) (hF : F * F' = 1) (h : F' * b = b * A) :
    IsUnit A ∧ F * b = b * A⁻¹ := by
  have e1 : F * b * A = b := by rw [Matrix.mul_assoc, ← h, ← Matrix.mul_assoc, hF, Matrix.one_mul]
  have hu : IsUnit A := Matrix.mulVec_injective_iff_isUnit.1 fun x y hxy => hb (by
    rw [← e1, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hxy])
  refine ⟨hu, ?_⟩
  conv_rhs => rw [← e1]
  rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det A).1 hu), Matrix.mul_one]

theorem core {ι : Type} [Fintype ι] {H P : Subgroup G} {τ φ : G} {Q : ℕ} (hP : P ≤ H) (hτ : τ ∈ H) (hφ : φ ∈ H)
    (hn : ∀ g, g = τ ∨ g = φ → ∀ a ∈ P, g⁻¹ * a * g ∈ P ∧ g * a * g⁻¹ ∈ P)
    (hQ : (τ ^ Q)⁻¹ * (φ * τ * φ⁻¹) ∈ P) (r : ι → P) (c : PadicAlgClosure₃ l) (hc : c * Fintype.card ι = 1)
    {f : MatrixValuedFunction G (PadicAlgClosure₃ l) d} (hf : IsMultiplicativeOn₄ H f)
    (ha : ∀ a ∈ P, f a * ∑ x, f (r x) = ∑ x, f (r x) ∧ (∑ x, f (r x)) * f a = ∑ x, f (r x)) {e e' : ℕ}
    (b : Matrix (Fin d) (Fin e) (PadicAlgClosure₃ l)) (A : Matrix (Fin e) (Fin e) (PadicAlgClosure₃ l)) (hb : Function.Injective b.mulVec)
    (hr : ∀ v, v ∈ Set.range b.mulVec ↔ (∀ g ∈ P, (f g).mulVec v = v) ∧ (f τ).mulVec v = v) (hA : f φ * b = b * A)
    (b' : Matrix (Fin d) (Fin e') (PadicAlgClosure₃ l)) (A' : Matrix (Fin e') (Fin e') (PadicAlgClosure₃ l)) (hb' : Function.Injective b'.mulVec)
    (hr' : ∀ v, v ∈ Set.range b'.mulVec ↔ (∀ g ∈ P, (f g)ᵀ.mulVec v = v) ∧ (f τ)ᵀ.mulVec v = v)
    (hA' : (f φ)ᵀ * b' = b' * A') :
    ∑ x, (c * (f (φ * r x)).trace - ∑ i ∈ Finset.range Q, c * (f (τ ^ i * φ * r x)).trace) =
      A'.trace - Q * A.trace := by
  obtain ⟨E, hE⟩ : ∃ E, E = c • ∑ x, f (r x) := ⟨_, rfl⟩
  have l1 : ∀ a ∈ P, f a * E = E := fun a h => by rw [hE, Matrix.mul_smul, (ha a h).1]
  have r1 : ∀ a ∈ P, E * f a = E := fun a h => by rw [hE, Matrix.smul_mul, (ha a h).2]
  have l2 : ∀ X : Matrix (Fin d) (Fin d) (PadicAlgClosure₃ l), (∀ a ∈ P, f a * X = X) → E * X = X := fun X h => by
    rw [hE, Matrix.smul_mul, Finset.sum_mul, Finset.sum_congr rfl fun x _ => h _ (r x).2, Finset.sum_const,
      ← Nat.cast_smul_eq_nsmul (PadicAlgClosure₃ l), smul_smul, Finset.card_univ, hc, one_smul]
  have r2 : ∀ X : Matrix (Fin d) (Fin d) (PadicAlgClosure₃ l), (∀ a ∈ P, X * f a = X) → X * E = X := fun X h => by
    rw [hE, Matrix.mul_smul, Finset.mul_sum, Finset.sum_congr rfl fun x _ => h _ (r x).2, Finset.sum_const,
      ← Nat.cast_smul_eq_nsmul (PadicAlgClosure₃ l), smul_smul, Finset.card_univ, hc, one_smul]
  have cm : ∀ g ∈ H, g = τ ∨ g = φ → f g * E = E * f g := fun g hg h => by
    have a1 := l2 (f g * E) fun a ha => by
      rw [← mul_assoc, ← hf.2 a (hP ha) g hg, show a * g = g * (g⁻¹ * a * g) by group,
        hf.2 g hg _ (hP (hn g h a ha).1), mul_assoc (f g), l1 _ (hn g h a ha).1]
    have a2 := r2 (E * f g) fun a ha => by
      rw [mul_assoc, ← hf.2 g hg a (hP ha), show g * a = (g * a * g⁻¹) * g by group,
        hf.2 _ (hP (hn g h a ha).2) g hg, ← mul_assoc E, r1 _ (hn g h a ha).2]
    rw [← a1, ← mul_assoc, a2]
  have hF := cm φ hφ (Or.inr rfl)
  have v1 : ∀ v, (∀ g ∈ P, (f g).mulVec v = v) ↔ E.mulVec v = v := fun v =>
    ⟨fun h => by
      rw [hE, Matrix.smul_mulVec, Matrix.sum_mulVec, Finset.sum_congr rfl fun x _ => h _ (r x).2, Finset.sum_const,
        ← Nat.cast_smul_eq_nsmul (PadicAlgClosure₃ l), smul_smul, Finset.card_univ, hc, one_smul],
     fun h g hg => by rw [← h, Matrix.mulVec_mulVec, l1 g hg]⟩
  have v2 : ∀ v, (∀ g ∈ P, (f g)ᵀ.mulVec v = v) ↔ Eᵀ.mulVec v = v := fun v =>
    ⟨fun h => by
      rw [hE, Matrix.transpose_smul, Matrix.transpose_sum, Matrix.smul_mulVec, Matrix.sum_mulVec,
        Finset.sum_congr rfl fun x _ => h _ (r x).2, Finset.sum_const,
        ← Nat.cast_smul_eq_nsmul (PadicAlgClosure₃ l), smul_smul, Finset.card_univ, hc, one_smul],
     fun h g hg => by rw [← h, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, r1 g hg]⟩
  have hm := TraceIdentity.main (f τ) (f φ) E Q (l2 E l1) (cm τ hτ (Or.inl rfl)) hF (by
      rw [← hf.2 φ hφ τ hτ, show φ * τ = τ ^ Q * ((τ ^ Q)⁻¹ * (φ * τ * φ⁻¹) * φ) by group,
        hf.2 _ (H.pow_mem hτ Q) _ (H.mul_mem (hP hQ) hφ), hf.2 _ (hP hQ) φ hφ, hpow hf hτ, mul_assoc (f τ ^ Q),
        mul_assoc (f τ ^ Q), mul_assoc _ (f φ), hF, ← mul_assoc _ E, l1 _ hQ])
    b A hb (fun v => by rw [hr, v1]) hA b' A' hb' (fun v => by rw [hr', v2]) hA'
  have t : ∀ g ∈ H, ∑ x, c * (f (g * r x)).trace = (f g * E).trace := fun g hg => by
    rw [hE, Matrix.mul_smul, Matrix.trace_smul, Finset.mul_sum, Matrix.trace_sum, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [hf.2 g hg _ (hP (r x).2)]
  rw [← hm, Finset.sum_sub_distrib, Finset.sum_comm, t φ hφ]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by
    rw [t _ (H.mul_mem (H.pow_mem hτ i) hφ), hf.2 _ (H.pow_mem hτ i) φ hφ, hpow hf hτ]

end PadicSections.G.AveragedTraces
