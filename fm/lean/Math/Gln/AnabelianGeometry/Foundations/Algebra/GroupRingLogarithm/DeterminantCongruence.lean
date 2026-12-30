import Gln.AnabelianGeometry.Foundations.Algebra.MagnusExpansion.LengthDerivation
noncomputable section
open Classical PadicSections.G.FunctionFieldLanglands.GroupRingUnramifiedFrobenius MonoidAlgebra PadicSections.G.LengthDerivation PadicSections.G.AugmentationDecomposition
namespace PadicSections.G.TraceCharacterCongruence
variable {O K G : Type} [CommRing O] [Field K] [Algebra O K] [Group G]
theorem eq_mul_trace_of_map_mul_comm {d : ℕ} [NeZero d] (f : Matrix (Fin d) (Fin d) K →ₗ[K] K) (hf : ∀ a b, f (a * b) = f (b * a)) (a : Matrix (Fin d) (Fin d) K) :
    f a = f (Matrix.single 0 0 1) * a.trace := by
  induction a using Matrix.induction_on' with
  | h_zero => simp
  | h_add a b ha hb => rw [map_add, Matrix.trace_add, mul_add, ← ha, ← hb]
  | h_std_basis i j x =>
    have := hf (Matrix.single i 0 x) (Matrix.single 0 j 1)
    rw [Matrix.single_mul_single_same, mul_one] at this
    rw [this]
    by_cases h : j = i
    · subst h
      rw [Matrix.single_mul_single_same, Matrix.trace_single_eq_same, mul_comm _ x, mul_comm _ x, ← smul_eq_mul x (f _), ← map_smul,
        Matrix.smul_single, smul_eq_mul]
    · rw [Matrix.single_mul_single_of_ne _ _ _ _ h, Matrix.trace_single_eq_of_ne _ _ _ (Ne.symm h)]; simp
variable (K G) in
theorem chars [IsAlgClosed K] [CharZero K] [Finite G] : ∃ (n : ℕ) (d : Fin n → ℕ) (τ : ∀ i, G →* GL (Fin (d i)) K), ∀ h : G → K,
    (∀ a b, h (a * b) = h (b * a)) → ∃ c : Fin n → K, ∀ g, h g = ∑ i, c i * (τ i g).val.trace := by
  have : NeZero (Nat.card G : K) := ⟨by exact_mod_cast Nat.card_pos.ne'⟩
  obtain ⟨n, d, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed K (MonoidAlgebra K G)
  refine ⟨n, d, fun i => (((Pi.evalMonoidHom (fun i => Matrix (Fin (d i)) (Fin (d i)) K) i).comp e.toMulEquiv.toMonoidHom).comp (of K G)).toHomUnits, fun h hh => ?_⟩
  let L := (basis G K).constr K h
  have hL : ∀ g, L (single g 1) = h g := fun g => by rw [← basis_apply]; exact (basis G K).constr_basis K h g
  let f := fun i => L ∘ₗ e.symm.toLinearMap ∘ₗ LinearMap.single K (fun i => Matrix (Fin (d i)) (Fin (d i)) K) i
  refine ⟨fun i => f i (Matrix.single 0 0 1), fun g => ?_⟩
  rw [← hL, ← e.symm_apply_apply (single g 1), ← Finset.univ_sum_single (e _), map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => eq_mul_trace_of_map_mul_comm (f i) (fun a b => ?_) _
  show L (e.symm (Pi.single i (a * b))) = L (e.symm (Pi.single i (b * a)))
  rw [Pi.single_mul, Pi.single_mul, map_mul e.symm, map_mul e.symm]
  exact kill L (fun a b => by rw [hL, hL, hh]) _ _
theorem trd (S : Subalgebra O K) {d : ℕ} {N N' : Matrix (Fin d) (Fin d) K} (hN : ∀ i j, N i j ∈ S) (hN' : ∀ i j, N' i j ∈ S) {t : K} (ht : t ∈ S)
    (h0 : t ≠ 0) (h : (1 + t • N).det = (1 + t • N').det) : ∃ x ∈ S, N.trace - N'.trace = t * x := by
  have key : ∀ N : Matrix (Fin d) (Fin d) K, (∀ i j, N i j ∈ S) → ∃ x ∈ S, (1 + t • N).det = 1 + N.trace * t + x * t ^ 2 := by
    intro N hN
    let A : Matrix (Fin d) (Fin d) S := Matrix.of fun i j => ⟨N i j, hN i j⟩
    obtain ⟨x, hx⟩ : ∃ x : S, (1 + (⟨t, ht⟩ : S) • A).det = 1 + A.trace * ⟨t, ht⟩ + x * ⟨t, ht⟩ ^ 2 := ⟨_, Matrix.det_one_add_smul (⟨t, ht⟩ : S) A⟩
    have h1 := congrArg S.val hx
    rw [AlgHom.map_det] at h1
    refine ⟨x, x.2, ?_⟩
    convert h1 using 2
    · rw [map_add, map_one]; rfl
    · simp [Matrix.trace, A]
  obtain ⟨x, hx, e⟩ := key N hN
  obtain ⟨y, hy, e'⟩ := key N' hN'
  refine ⟨y - x, sub_mem hy hx, mul_left_cancel₀ h0 ?_⟩
  rw [e, e'] at h
  linear_combination h
theorem cong [IsAlgClosed K] [CharZero K] [Finite G] (S : Subalgebra O K) (p : O) (hp : algebraMap O K p ≠ 0)
    (hd : ∀ s : Set K, s.Finite → ∃ b : ℕ, ∀ x ∈ s, p ^ b • x ∈ S) (hv : ∀ (N : ℕ) (a : O), ∀ x ∈ S, algebraMap O K a = p ^ N • x → p ^ N ∣ a) :
    ∃ b : ℕ, ∀ (N : ℕ) (y y' : MonoidAlgebra O G), (∀ d (τ : G →* GL (Fin d) K), (monoidAlgebraLiftUnits O τ (1 + p ^ (N + b) • y)).det = (monoidAlgebraLiftUnits O τ (1 + p ^ (N + b) • y')).det) →
      ∃ z, y - y' - p ^ N • z ∈ CommutatorSubmodule O (MonoidAlgebra O G) := by
  obtain ⟨n, d, τ, h⟩ := chars K G
  choose c hc using fun g₀ : G => h (fun g => if rep g = g₀ then 1 else 0) fun a b => by rw [rep_mul]
  obtain ⟨b, hb⟩ := hd _ (Set.finite_range fun q : G × Σ i, Fin (d i) × Fin (d i) => (τ q.2.1 q.1).val q.2.2.1 q.2.2.2)
  obtain ⟨e, he⟩ := hd _ (Set.finite_range fun q : G × Fin n => c q.1 q.2)
  have h1 : ∀ i y r s, (p ^ b • monoidAlgebraLiftUnits O (τ i) y) r s ∈ S := fun i y r s => by
    induction y using induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, smul_add]; exact add_mem ha hb
    | single g a => rw [monoidAlgebraLiftUnits_single, smul_comm]; exact S.smul_mem (hb _ ⟨⟨g, i, r, s⟩, rfl⟩) a
  have h2 : ∀ g y, algebraMap O K ((pj O y).coeff g) = ∑ i, c g i * (monoidAlgebraLiftUnits O (τ i) y).trace := fun g y => by
    induction y using induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, coeff_add, Finsupp.add_apply, ha, hb, Matrix.trace_add, mul_add, Finset.sum_add_distrib]
    | single w a =>
      simp only [classProjection_single, monoidAlgebraLiftUnits_single, Matrix.trace_smul, mul_smul_comm, ← Finset.smul_sum, ← hc, coeff_single, Finsupp.single_apply]
      split_ifs <;> simp [Algebra.smul_def]
  refine ⟨e + b + b, fun N y y' hy => ?_⟩
  have h3 : ∀ i y, monoidAlgebraLiftUnits O (τ i) (1 + p ^ (N + (e + b + b)) • y) = 1 + algebraMap O K (p ^ (N + e + b)) • p ^ b • monoidAlgebraLiftUnits O (τ i) y := fun i y => by
    rw [map_add, map_one, map_smul, algebraMap_smul, smul_smul, ← pow_add]; simp only [add_assoc]
  choose x hx ex using fun i => trd S (h1 i y) (h1 i y') (S.algebraMap_mem _) (by rw [map_pow]; exact pow_ne_zero _ hp)
    (by rw [← h3, ← h3]; exact hy _ _)
  have h4 : ∀ g, p ^ N ∣ (pj O (y - y')).coeff g := fun g => by
    refine hv N _ (∑ i, p ^ e • c g i * x i) (sum_mem fun i _ => mul_mem (he _ ⟨⟨g, i⟩, rfl⟩) (hx i)) ?_
    rw [h2, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => mul_left_cancel₀ (pow_ne_zero b hp) ?_
    have := ex i
    simp only [Matrix.trace_smul, map_sub, Matrix.trace_sub] at this ⊢
    simp only [Algebra.smul_def, map_pow] at this ⊢
    linear_combination c g i * this
  choose z hz using h4
  refine ⟨ofCoeff (Finsupp.equivFunOnFinite.symm z), ?_⟩
  convert sub_classProjection_mem_commutator (y - y') using 2
  ext g
  rw [hz]; simp
end PadicSections.G.TraceCharacterCongruence
