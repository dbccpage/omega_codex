import Gln.Functoriality.Statements.CentreFiniteness.Defs
open NumberField Matrix MvPolynomial
open scoped ContDiff Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison.Z
namespace S
section gen
variable {A : Type} [Ring A] [Algebra ℂ A] {ι : Type}

theorem span_pow_le (g : ι → A) (d : ℕ) :
    Submodule.span ℂ (Set.range g) ^ d ≤
      Submodule.span ℂ {a | ∃ w : List ι, w.length = d ∧ a = (w.map g).prod} := by
  induction d with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    exact Submodule.subset_span ⟨[], rfl, by simp⟩
  | succ d ih =>
    rw [pow_succ']
    refine (Submodule.mul_le.2 fun m hm n hn => Submodule.mul_mem_mul hm (ih hn)).trans ?_
    rw [Submodule.span_mul_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨i :: w, by simp [hw], by simp⟩

theorem prod_mem_pow (g : ι → A) (w : List ι) :
    (w.map g).prod ∈ Submodule.span ℂ (Set.range g) ^ w.length := by
  induction w with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.length_nil, pow_zero]
    exact Submodule.one_le.1 le_rfl
  | cons i w ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    exact Submodule.mul_mem_mul (Submodule.subset_span ⟨i, rfl⟩) ih

theorem low_mono (e : ι → A) {i j : ℕ} (h : i ≤ j) : Low e i ≤ Low e j :=
  iSup₂_le fun k hk => le_iSup₂_of_le k (hk.trans_le h) le_rfl

theorem pow_le_low (e : ι → A) (k : ℕ) : Submodule.span ℂ (Set.range e) ^ k ≤ Low e (k + 1) :=
  le_iSup₂_of_le k (Nat.lt_succ_self k) le_rfl

theorem low_mul (e : ι → A) (i j : ℕ) :
    Low e i * Submodule.span ℂ (Set.range e) ^ j ≤ Low e (i + j) := by
  simp only [Low, Submodule.iSup_mul]
  refine iSup₂_le fun k hk => ?_
  rw [← pow_add]
  exact le_iSup₂_of_le (k + j) (by omega) le_rfl

theorem mul_low (e : ι → A) (i j : ℕ) :
    Submodule.span ℂ (Set.range e) ^ i * Low e j ≤ Low e (i + j) := by
  simp only [Low, Submodule.mul_iSup]
  refine iSup₂_le fun k hk => ?_
  rw [← pow_add]
  exact le_iSup₂_of_le (i + k) (by omega) le_rfl

theorem gen_mul_mem (e : ι → A) (x : ι) {k : ℕ} {y : A} (hy : y ∈ Low e k) :
    e x * y ∈ Low e (k + 1) := by
  have h := mul_low e 1 k (Submodule.mul_mem_mul
    (by rw [pow_one]; exact Submodule.subset_span ⟨x, rfl⟩) hy)
  rwa [add_comm] at h

theorem perm_sub_mem (e : ι → A) (hb : Br e) {l₁ l₂ : List ι} (h : l₁.Perm l₂) :
    (l₁.map e).prod - (l₂.map e).prod ∈ Low e l₁.length := by
  induction h with
  | nil => simp
  | cons x _ ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [← mul_sub]
    exact gen_mul_mem e x ih
  | swap x y l =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    have h1 := Submodule.mul_mem_mul (hb y x) (prod_mem_pow e l)
    rw [← pow_succ'] at h1
    have h2 := pow_le_low e _ h1
    rw [sub_mul, mul_assoc, mul_assoc] at h2
    exact h2
  | trans h₁ h₂ ih₁ ih₂ =>
    have h := add_mem ih₁ (by rw [h₁.length_eq]; exact ih₂)
    simpa using h

def sym (e : ι → A) : MvPolynomial ι ℂ →ₗ[ℂ] A :=
  (MvPolynomial.basisMonomials ι ℂ).constr ℂ fun m => ((Finsupp.toMultiset m).toList.map e).prod

theorem sym_monomial (e : ι → A) (m : ι →₀ ℕ) :
    sym e (monomial m 1) = ((Finsupp.toMultiset m).toList.map e).prod := by
  have h := (MvPolynomial.basisMonomials ι ℂ).constr_basis ℂ
    (fun m => ((Finsupp.toMultiset m).toList.map e).prod) m
  simpa [sym, MvPolynomial.coe_basisMonomials] using h

theorem list_X (w : List ι) : ∃ m, (w.map (X : ι → MvPolynomial ι ℂ)).prod = monomial m 1 ∧
    Finsupp.toMultiset m = (w : Multiset ι) := by
  induction w with
  | nil => exact ⟨0, by simp [MvPolynomial.monomial_zero', MvPolynomial.C_1], by simp⟩
  | cons i w ih =>
    obtain ⟨m, h1, h2⟩ := ih
    refine ⟨Finsupp.single i 1 + m, ?_, ?_⟩
    · rw [List.map_cons, List.prod_cons, h1, X, monomial_mul, one_mul]
    · rw [map_add, h2, Finsupp.toMultiset_single, one_smul]
      simp

theorem sym_prod (e : ι → A) (hb : Br e) (w : List ι) :
    (w.map e).prod - sym e (w.map (X : ι → MvPolynomial ι ℂ)).prod ∈ Low e w.length := by
  obtain ⟨m, h1, h2⟩ := list_X w
  rw [h1, sym_monomial, h2]
  exact perm_sub_mem e hb (Multiset.coe_eq_coe.1 (Multiset.coe_toList _)).symm

omit [Algebra ℂ A] in
theorem pair_prod {C : Type} [Monoid C] (g : ι → A) (h : ι → C) (w : List ι) :
    (w.map fun i => (g i, h i)).prod = ((w.map g).prod, (w.map h).prod) := by
  induction w with
  | nil => rfl
  | cons i w ih => simp [ih]

theorem sub_symmetrization_mem_filtration (e : ι → A) (hb : Br e) (d : ℕ) {b : A} {p : MvPolynomial ι ℂ}
    (h : (b, p) ∈ GeneratorSymbolSpan e ^ d) : b - sym e p ∈ Low e d := by
  let φ : (A × MvPolynomial ι ℂ) →ₗ[ℂ] A :=
    LinearMap.fst ℂ A _ - (sym e).comp (LinearMap.snd ℂ A _)
  have h1 : GeneratorSymbolSpan e ^ d ≤ (Low e d).comap φ := by
    refine (span_pow_le (fun i => (e i, (X i : MvPolynomial ι ℂ))) d).trans
      (Submodule.span_le.2 ?_)
    rintro _ ⟨w, rfl, rfl⟩
    rw [pair_prod]
    simpa [φ] using sym_prod e hb w
  simpa [φ] using h1 h

end gen

section der
variable {R : Type} [CommRing R] [Algebra ℂ R] {ι : Type} (e : ι → Module.End ℂ R)

theorem der_one (hd : ∀ i f g, e i (f * g) = f * e i g + e i f * g) (i : ι) : e i 1 = 0 := by
  have h := hd i 1 1
  simpa using h

theorem der_nat (hd : ∀ i f g, e i (f * g) = f * e i g + e i f * g) (i : ι) (c : ℕ) :
    e i (c : R) = 0 := by
  rw [← nsmul_one, map_nsmul, der_one e hd, smul_zero]

theorem der_pow (hd : ∀ i f g, e i (f * g) = f * e i g + e i f * g) (i : ι) (f : R) (m : ℕ) :
    e i (f ^ (m + 1)) = ((m + 1 : ℕ) : R) * f ^ m * e i f := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ f (m + 1), hd, ih]
    push_cast
    ring

theorem list_apply (hd : ∀ i f g, e i (f * g) = f * e i g + e i f * g) (f : R) (d : ℕ)
    (w : List ι) (hw : w.length ≤ d) :
    ∃ r, (w.map e).prod (f ^ d) = (d.descFactorial w.length : R) * f ^ (d - w.length) *
      (w.map fun i => e i f).prod + f ^ (d - w.length + 1) * r := by
  induction w with
  | nil => exact ⟨0, by simp⟩
  | cons i w ih =>
    have hl : w.length + 1 ≤ d := by simpa using hw
    obtain ⟨r, hr⟩ := ih (by omega)
    obtain ⟨m, hm⟩ : ∃ m, d - w.length = m + 1 := ⟨d - w.length - 1, by omega⟩
    have hm' : d - (w.length + 1) = m := by omega
    refine ⟨(d.descFactorial w.length : R) * e i (w.map fun i => e i f).prod + f * e i r +
      ((m + 2 : ℕ) : R) * e i f * r, ?_⟩
    simp only [List.length_cons, List.map_cons, List.prod_cons, Module.End.mul_apply]
    rw [hr, hm', Nat.descFactorial_succ, hm]
    simp only [map_add, hd, der_pow e hd, der_nat e hd]
    push_cast
    ring

def phi (ε : R →ₐ[ℂ] ℂ) (x : R) : Module.End ℂ R →ₗ[ℂ] ℂ where
  toFun b := ε (b x)
  map_add' a b := by simp
  map_smul' t a := by simp

def psi (ε : R →ₐ[ℂ] ℂ) (x : R) (c : ℂ) (ξ : ι → ℂ) :
    (Module.End ℂ R × MvPolynomial ι ℂ) →ₗ[ℂ] ℂ where
  toFun a := ε (a.1 x) - c * eval ξ a.2
  map_add' a b := by simp; ring
  map_smul' t a := by simp [MvPolynomial.smul_eval]; ring

theorem low_eval (hd : ∀ i f g, e i (f * g) = f * e i g + e i f * g) (ε : R →ₐ[ℂ] ℂ) (f : R)
    (hf : ε f = 0) (d : ℕ) {b : Module.End ℂ R} (hb : b ∈ Low e d) : ε (b (f ^ d)) = 0 := by
  have h : Low e d ≤ LinearMap.ker (phi ε (f ^ d)) := by
    refine iSup₂_le fun k hk => (span_pow_le e k).trans (Submodule.span_le.2 ?_)
    rintro _ ⟨w, rfl, rfl⟩
    obtain ⟨r, hr⟩ := list_apply e hd f d w hk.le
    have h0 : d - w.length ≠ 0 := by omega
    simp [phi, hr, hf, zero_pow h0]
  exact h hb

theorem top_eval (hd : ∀ i f g, e i (f * g) = f * e i g + e i f * g) (ε : R →ₐ[ℂ] ℂ) (f : R)
    (hf : ε f = 0) (w : List ι) :
    ε ((w.map e).prod (f ^ w.length)) =
      (w.length.factorial : ℂ) * (w.map fun i => ε (e i f)).prod := by
  obtain ⟨r, hr⟩ := list_apply e hd f w.length w le_rfl
  simp [hr, hf, map_list_prod, List.map_map, Nat.descFactorial_self, Function.comp_def]

theorem faith (ε : R →ₐ[ℂ] ℂ) (hd : ∀ i f g, e i (f * g) = f * e i g + e i f * g)
    (h : ∀ ξ : ι → ℂ, ∃ f, ε f = 0 ∧ ∀ i, ε (e i f) = ξ i) : IsSymbolFaithful e := by
  intro d b p hbp hb
  refine MvPolynomial.funext fun ξ => ?_
  obtain ⟨f, hf, hξ⟩ := h ξ
  have h0 := low_eval e hd ε f hf d hb
  have h1 : GeneratorSymbolSpan e ^ d ≤ LinearMap.ker (psi ε (f ^ d) (d.factorial : ℂ) ξ) := by
    refine (span_pow_le (fun i => (e i, (X i : MvPolynomial ι ℂ))) d).trans
      (Submodule.span_le.2 ?_)
    rintro _ ⟨w, rfl, rfl⟩
    rw [pair_prod]
    have h2 := top_eval e hd ε f hf w
    simp only [hξ] at h2
    simp [psi, h2, map_list_prod, List.map_map, Function.comp_def]
  have h3 := h1 hbp
  simp only [LinearMap.mem_ker, psi, LinearMap.coe_mk, AddHom.coe_mk, h0, zero_sub,
    neg_eq_zero, mul_eq_zero, Nat.cast_eq_zero, Nat.factorial_ne_zero, false_or] at h3
  simpa using h3

end der
end S

theorem z3a : Z3a := fun _ _ _ _ _ e hb d b h => by
  simpa using S.sub_symmetrization_mem_filtration e hb d h

theorem z3b : Z3b := fun _ _ _ _ e ε hd h => S.faith e ε hd h

end AutomorphicRepComparison.Z
end
