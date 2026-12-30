import Gln.Functoriality.Statements.CentreFiniteness.Defs
section
open NumberField Matrix MvPolynomial
open scoped ContDiff Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.Z.E
open AutomorphicRepresentation AutomorphicRepComparison.Z
section sy
variable {T : Type} [Fintype T] {n : ℕ}

def BlockElementarySymmetricAlgebra (T : Type) (n : ℕ) : Subalgebra ℂ (MvPolynomial (T × Fin n) ℂ) :=
  Algebra.adjoin ℂ {q | ∃ τ k, k ≤ n ∧ q = rename (Prod.mk τ) (esymm (Fin n) ℂ k)}

theorem sym_mem (τ : T) (p : MvPolynomial (Fin n) ℂ) (hp : p.IsSymmetric) : rename (Prod.mk τ) p ∈ BlockElementarySymmetricAlgebra T n := by
  obtain ⟨q, hq⟩ := esymmAlgHom_fin_surjective (m := n) (n := n) ℂ le_rfl ⟨p, hp⟩
  have e : p = aeval (fun i : Fin n => esymm (Fin n) ℂ (i + 1)) q := by
    rw [← esymmAlgHom_apply, hq]
  rw [e]
  clear e hq hp p
  induction q using MvPolynomial.induction_on with
  | C a => simpa using (BlockElementarySymmetricAlgebra T n).algebraMap_mem a
  | add p q hp hq => simpa only [map_add] using (BlockElementarySymmetricAlgebra T n).add_mem hp hq
  | mul_X p i hp =>
    simp only [map_mul, aeval_X]
    exact (BlockElementarySymmetricAlgebra T n).mul_mem hp (Algebra.subset_adjoin ⟨τ, i + 1, i.2, rfl⟩)

theorem sum_sym (f : MvPolynomial (Fin n) ℂ) : (∑ π : Equiv.Perm (Fin n), rename π f).IsSymmetric := by
  intro e
  rw [map_sum]
  simp only [rename_rename]
  exact Fintype.sum_equiv (Equiv.mulLeft e) _ _ fun π => rfl

def Ren (σ : T → Equiv.Perm (Fin n)) : MvPolynomial (T × Fin n) ℂ →ₐ[ℂ] MvPolynomial (T × Fin n) ℂ :=
  rename fun i => (i.1, σ i.1 i.2)

theorem sum_perm_rename_prod (f : T → MvPolynomial (Fin n) ℂ) : ∑ σ : T → Equiv.Perm (Fin n), Ren σ (∏ τ, rename (Prod.mk τ) (f τ)) =
    ∏ τ, rename (Prod.mk τ) (∑ π : Equiv.Perm (Fin n), rename π (f τ)) := by
  simp only [map_sum]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun τ _ => ?_
  simp only [Ren, rename_rename]
  rfl

theorem sum_perm_monomial_mem_blockSymmetric (s : T × Fin n →₀ ℕ) : ∑ σ : T → Equiv.Perm (Fin n), Ren σ (monomial s (1 : ℂ)) ∈ BlockElementarySymmetricAlgebra T n := by
  have e : monomial s (1 : ℂ) = ∏ τ, rename (Prod.mk τ) (∏ a, (X a : MvPolynomial (Fin n) ℂ) ^ s (τ, a)) := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_prod_type]
    simp [map_prod, map_pow, rename_X]
  rw [e, sum_perm_rename_prod]
  exact Subalgebra.prod_mem _ fun τ _ => sym_mem τ _ (sum_sym _)

theorem sum_perm_mem_blockSymmetric (r : MvPolynomial (T × Fin n) ℂ) : ∑ σ : T → Equiv.Perm (Fin n), Ren σ r ∈ BlockElementarySymmetricAlgebra T n := by
  induction r using MvPolynomial.induction_on' with
  | monomial s a =>
    have e : monomial s a = a • monomial s (1 : ℂ) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [e]
    simp only [map_smul, ← Finset.smul_sum]
    exact (BlockElementarySymmetricAlgebra T n).smul_mem (sum_perm_monomial_mem_blockSymmetric s) a
  | add p q hp hq =>
    simp only [map_add, Finset.sum_add_distrib]
    exact (BlockElementarySymmetricAlgebra T n).add_mem hp hq

end sy
end AutomorphicRepComparison.Z.E
end
end
section
open NumberField Matrix MvPolynomial
open scoped ContDiff Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.Z.E
open AutomorphicRepresentation AutomorphicRepComparison.Z
section ge
variable {B : Type} [Ring B] [Algebra ℂ B] {T : Type} [Fintype T] {n : ℕ} {A : Type} [CommRing A] [Algebra ℝ A]
  {χ : T → A →ₐ[ℝ] ℂ} {E : T → Fin n → Fin n → B} {L : Matrix (Fin n) (Fin n) A → B}

theorem dual (hs : Split χ) (τ : T) : ∃ (m : ℕ) (c : Fin m → ℂ) (x : Fin m → A),
    ∀ τ', ∑ k, c k * χ τ' (x k) = if τ' = τ then 1 else 0 := by
  have h : (Pi.single τ 1 : T → ℂ) ∈ Submodule.span ℂ (Set.range fun (x : A) (τ : T) => χ τ x) := by
    rw [hs.1]; trivial
  obtain ⟨m, c, g, e⟩ := Submodule.mem_span_set'.1 h
  choose x hx using fun k => (g k).2
  refine ⟨m, c, x, fun τ' => ?_⟩
  have := congrFun e τ'
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hx] at this
  rw [this, Pi.single_apply]

theorem coef {M : Type} [AddCommGroup M] [Module ℂ M] {τ : T} {m : ℕ} {c : Fin m → ℂ} {x : Fin m → A}
    (hc : ∀ τ', ∑ k, c k * χ τ' (x k) = if τ' = τ then 1 else 0) (v : T → M) :
    ∑ k, c k • ∑ ρ, χ ρ (x k) • v ρ = v τ := by
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, hc]
  simp

theorem Lsingle (H : ∀ Y, L Y = ∑ τ, ∑ a, ∑ b, χ τ (Y a b) • E τ a b) (a b : Fin n) (y : A) :
    L (single a b y) = ∑ τ, χ τ y • E τ a b := by
  rw [H]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
  · simp
  · intro d _ hd; simp [Matrix.single_apply, hd.symm]
  · simp
  · intro c _ hc; refine Finset.sum_eq_zero fun d _ => ?_
    simp [Matrix.single_apply, hc.symm]
  · simp

theorem Lzero (H : ∀ Y, L Y = ∑ τ, ∑ a, ∑ b, χ τ (Y a b) • E τ a b) : L 0 = 0 := by
  rw [H]; simp

theorem Lsub (H : ∀ Y, L Y = ∑ τ, ∑ a, ∑ b, χ τ (Y a b) • E τ a b) (Y Y' : Matrix (Fin n) (Fin n) A) :
    L (Y - Y') = L Y - L Y' := by
  simp only [H, ← Finset.sum_sub_distrib, Matrix.sub_apply, map_sub, sub_smul]

theorem br1 (H : ∀ Y, L Y = ∑ τ, ∑ a, ∑ b, χ τ (Y a b) • E τ a b)
    (H2 : ∀ Y Y', L Y * L Y' - L Y' * L Y = L (Y * Y' - Y' * Y)) (a b c d : Fin n) (y z : A) :
    L (single a b y) * L (single c d z) - L (single c d z) * L (single a b y) =
      (if b = c then ∑ ρ, χ ρ (y * z) • E ρ a d else 0) - (if d = a then ∑ ρ, χ ρ (y * z) • E ρ c b else 0) := by
  rw [H2, Lsub H]
  have e1 : L (single a b y * single c d z) = if b = c then ∑ ρ, χ ρ (y * z) • E ρ a d else 0 := by
    by_cases h : b = c
    · subst h; rw [Matrix.single_mul_single_same, Lsingle H, if_pos rfl]
    · rw [Matrix.single_mul_single_of_ne _ _ _ _ h, Lzero H, if_neg h]
  have e2 : L (single c d z * single a b y) = if d = a then ∑ ρ, χ ρ (y * z) • E ρ c b else 0 := by
    by_cases h : d = a
    · subst h; rw [Matrix.single_mul_single_same, Lsingle H, if_pos rfl, mul_comm]
    · rw [Matrix.single_mul_single_of_ne _ _ _ _ h, Lzero H, if_neg h]
  rw [e1, e2]

theorem matrixUnit_operator_eq_sum_smul (H : ∀ Y, L Y = ∑ τ, ∑ a, ∑ b, χ τ (Y a b) • E τ a b) {τ : T} {m : ℕ} {c : Fin m → ℂ} {x : Fin m → A}
    (hc : ∀ τ', ∑ k, c k * χ τ' (x k) = if τ' = τ then 1 else 0) (a b : Fin n) :
    E τ a b = ∑ k, c k • L (single a b (x k)) := by
  simp only [Lsingle H]
  exact (coef hc fun ρ => E ρ a b).symm

end ge
end AutomorphicRepComparison.Z.E
end
end
section
open NumberField Matrix MvPolynomial
open scoped ContDiff Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.Z.E
open AutomorphicRepresentation AutomorphicRepComparison.Z
section ge
variable {B : Type} [Ring B] [Algebra ℂ B] {T : Type} [Fintype T] {n : ℕ} {A : Type} [CommRing A] [Algebra ℝ A]
  {χ : T → A →ₐ[ℝ] ℂ} {E : T → Fin n → Fin n → B} {L : Matrix (Fin n) (Fin n) A → B}

theorem gl1 (H : ∀ Y, L Y = ∑ τ, ∑ a, ∑ b, χ τ (Y a b) • E τ a b)
    (H2 : ∀ Y Y', L Y * L Y' - L Y' * L Y = L (Y * Y' - Y' * Y)) {τ : T} {m : ℕ} {c : Fin m → ℂ} {x : Fin m → A}
    (hc : ∀ τ', ∑ k, c k * χ τ' (x k) = if τ' = τ then 1 else 0) (a b p q : Fin n) (z : A) :
    E τ a b * L (single p q z) - L (single p q z) * E τ a b =
      (if b = p then χ τ z • E τ a q else 0) - (if q = a then χ τ z • E τ p b else 0) := by
  have e := matrixUnit_operator_eq_sum_smul H hc a b
  calc E τ a b * L (single p q z) - L (single p q z) * E τ a b
      = ∑ k, c k • (L (single a b (x k)) * L (single p q z) - L (single p q z) * L (single a b (x k))) := by
        conv_lhs => rw [e]
        simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_sub, Finset.sum_sub_distrib]
    _ = ∑ k, c k • ∑ ρ, χ ρ (x k) • ((if b = p then χ ρ z • E ρ a q else 0) - (if q = a then χ ρ z • E ρ p b else 0)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [br1 H H2]
        congr 1
        by_cases h1 : b = p <;> by_cases h2 : q = a <;>
          simp [h1, h2, map_mul, smul_smul, smul_sub, Finset.sum_sub_distrib]
    _ = _ := coef hc fun ρ => (if b = p then χ ρ z • E ρ a q else 0) - (if q = a then χ ρ z • E ρ p b else 0)

theorem gl2 (H : ∀ Y, L Y = ∑ τ, ∑ a, ∑ b, χ τ (Y a b) • E τ a b)
    (H2 : ∀ Y Y', L Y * L Y' - L Y' * L Y = L (Y * Y' - Y' * Y)) (hs : Split χ) (τ τ' : T) (a b p q : Fin n) :
    E τ a b * E τ' p q - E τ' p q * E τ a b =
      if τ = τ' then (if b = p then E τ a q else 0) - (if q = a then E τ p b else 0) else 0 := by
  obtain ⟨m, c, x, hc⟩ := dual hs τ
  obtain ⟨m', c', x', hc'⟩ := dual hs τ'
  have e := matrixUnit_operator_eq_sum_smul H hc' p q
  calc E τ a b * E τ' p q - E τ' p q * E τ a b
      = ∑ l, c' l • (E τ a b * L (single p q (x' l)) - L (single p q (x' l)) * E τ a b) := by
        conv_lhs => rw [e]
        simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_sub, Finset.sum_sub_distrib]
    _ = ∑ l, (c' l * χ τ (x' l)) • ((if b = p then E τ a q else 0) - (if q = a then E τ p b else 0)) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [gl1 H H2 hc, mul_smul]
        congr 1
        by_cases h1 : b = p <;> by_cases h2 : q = a <;> simp [h1, h2, smul_sub]
    _ = _ := by
        rw [← Finset.sum_smul, hc']
        by_cases h : τ = τ' <;> simp [h]

theorem conj_apply (h h' : Matrix (Fin n) (Fin n) A) (a b p q : Fin n) (x : A) :
    (h * single a b x * h') p q = h p a * x * h' b q := by
  rw [Matrix.mul_apply, Finset.sum_eq_single b]
  · rw [Matrix.mul_single_apply_same]
  · intro e _ he
    rw [Matrix.mul_single_apply_of_ne (hbj := he), zero_mul]
  · simp

theorem operator_mul_single_mul_eq_sum (H : ∀ Y, L Y = ∑ τ, ∑ a, ∑ b, χ τ (Y a b) • E τ a b) (h h' : Matrix (Fin n) (Fin n) A) (a b : Fin n) (x : A) :
    L (h * single a b x * h') = ∑ ρ, χ ρ x • ∑ p, ∑ q, (χ ρ (h p a) * χ ρ (h' b q)) • E ρ p q := by
  rw [H]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  simp only [conj_apply, map_mul, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  congr 1
  ring

theorem conj_of (H : ∀ Y, L Y = ∑ τ, ∑ a, ∑ b, χ τ (Y a b) • E τ a b) (hs : Split χ) (h : GL (Fin n) A) (r : B)
    (hr : ∀ Y, r * L Y = L (h.val * Y * h⁻¹.val) * r) : Conj χ E h r := by
  intro τ a b
  obtain ⟨m, c, x, hc⟩ := dual hs τ
  calc r * E τ a b = ∑ k, c k • (r * L (single a b (x k))) := by
        rw [matrixUnit_operator_eq_sum_smul H hc a b, Finset.mul_sum]
        simp only [mul_smul_comm]
    _ = (∑ k, c k • L (h.val * single a b (x k) * h⁻¹.val)) * r := by
        simp only [hr, Finset.sum_mul, smul_mul_assoc]
    _ = _ := by
        simp only [operator_mul_single_mul_eq_sum H]
        rw [coef hc fun ρ => ∑ p, ∑ q, (χ ρ (h.val p a) * χ ρ (h⁻¹.val b q)) • E ρ p q]

end ge
end AutomorphicRepComparison.Z.E
end
end
section
open NumberField Matrix MvPolynomial
open scoped ContDiff Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.Z
open AutomorphicRepresentation AutomorphicRepComparison.Z.E

theorem zE : GeneratorsFromRealLieAlgebra := by
  intro B _ _ T _ n A _ _ χ E L hs H H2
  refine ⟨fun τ a b p q => ?_, fun i j => ?_, fun h r hr => conj_of H hs h r hr, fun τ => ?_⟩
  · rw [gl2 H H2 hs, if_pos rfl]
  · obtain ⟨τ, a, b⟩ := i
    obtain ⟨τ', p, q⟩ := j
    change E τ a b * E τ' p q - E τ' p q * E τ a b ∈ _
    rw [gl2 H H2 hs]
    have g : ∀ (t : T) (u v : Fin n), E t u v ∈ Submodule.span ℂ (Set.range (unc E)) :=
      fun t u v => Submodule.subset_span ⟨(t, u, v), rfl⟩
    split_ifs <;> (try simp only [sub_zero, zero_sub, sub_self]) <;>
      first
        | exact Submodule.zero_mem _
        | exact g _ _ _
        | exact Submodule.neg_mem _ (g _ _ _)
        | exact Submodule.sub_mem _ (g _ _ _) (g _ _ _)
  · obtain ⟨m, c, x, hc⟩ := dual hs τ
    exact ⟨m, c, x, hc, fun a b => matrixUnit_operator_eq_sum_smul H hc a b⟩

theorem z1a : Z1a := by
  intro T _ n r hr
  have e : ∑ σ : T → Equiv.Perm (Fin n), Ren σ r = (Fintype.card (T → Equiv.Perm (Fin n)) : ℂ) • r := by
    have : ∀ σ : T → Equiv.Perm (Fin n), Ren σ r = r := hr
    simp only [this, Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
  have h0 : (Fintype.card (T → Equiv.Perm (Fin n)) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have h := (BlockElementarySymmetricAlgebra T n).smul_mem (sum_perm_mem_blockSymmetric r) (Fintype.card (T → Equiv.Perm (Fin n)) : ℂ)⁻¹
  rw [e, smul_smul, inv_mul_cancel₀ h0, one_smul] at h
  exact h

end AutomorphicRepComparison.Z
end
end
