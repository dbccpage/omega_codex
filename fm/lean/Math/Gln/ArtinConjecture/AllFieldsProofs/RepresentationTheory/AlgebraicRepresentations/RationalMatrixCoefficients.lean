import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KoszulComplexModel.Defs
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix

namespace ArtinAllFieldsLemmas.LeviRepPolynomial

variable {c : Type} [Fintype c] {a b : ℕ}

abbrev PointSpace (c : Type) (a b : ℕ) := (c → GL (Fin a) ℂ) × (c → GL (Fin b) ℂ)

def pointCoordinates₃ (z : PointSpace c a b) : (c × Fin a × Fin a) ⊕ (c × Fin b × Fin b) → ℂ :=
  Sum.elim (fun v => (z.1 v.1).val v.2.1 v.2.2) (fun v => (z.2 v.1).val v.2.1 v.2.2)

def IsPolynomialFunction₂ (f : PointSpace c a b → ℂ) : Prop :=
  ∃ P : MvPolynomial ((c × Fin a × Fin a) ⊕ (c × Fin b × Fin b)) ℂ, ∀ z, f z = MvPolynomial.eval (pointCoordinates₃ z) P

def DeterminantProduct (z : PointSpace c a b) : ℂ := ∏ τ, (z.1 τ).val.det * (z.2 τ).val.det

def IsRegularFunction (f : PointSpace c a b → ℂ) : Prop := ∃ e : ℕ, IsPolynomialFunction₂ fun z => f z * DeterminantProduct z ^ e

omit [Fintype c] in
theorem IsPolynomialFunction₂.mul {f g : PointSpace c a b → ℂ} (hf : IsPolynomialFunction₂ f) (hg : IsPolynomialFunction₂ g) : IsPolynomialFunction₂ fun z => f z * g z := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hg
  exact ⟨P * Q, fun z => by simp only [map_mul, hP, hQ]⟩

omit [Fintype c] in
theorem IsPolynomialFunction₂.pow {f : PointSpace c a b → ℂ} (hf : IsPolynomialFunction₂ f) (n : ℕ) : IsPolynomialFunction₂ fun z => f z ^ n := by
  obtain ⟨P, hP⟩ := hf
  exact ⟨P ^ n, fun z => by simp only [map_pow, hP]⟩

omit [Fintype c] in
theorem IsPolynomialFunction₂.one : IsPolynomialFunction₂ (fun _ : PointSpace c a b => (1 : ℂ)) := ⟨1, fun _ => by simp⟩

omit [Fintype c] in
theorem IsPolynomialFunction₂.prod {ι : Type} (s : Finset ι) {f : ι → PointSpace c a b → ℂ} (h : ∀ i ∈ s, IsPolynomialFunction₂ (f i)) :
    IsPolynomialFunction₂ fun z => ∏ i ∈ s, f i z := by
  induction s using Finset.induction_on with
  | empty => simpa using IsPolynomialFunction₂.one
  | @insert i s his ih =>
    simp only [Finset.prod_insert his]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

omit [Fintype c] in
theorem IsPolynomialFunction₂.det₁ (τ : c) : IsPolynomialFunction₂ fun z : PointSpace c a b => (z.1 τ).val.det := by
  refine ⟨(Matrix.of fun i j => MvPolynomial.X (Sum.inl (τ, i, j))).det, fun z => ?_⟩
  simp only [RingHom.map_det]
  refine congrArg Matrix.det ?_
  ext i j
  simp [pointCoordinates₃]

omit [Fintype c] in
theorem IsPolynomialFunction₂.det₂ (τ : c) : IsPolynomialFunction₂ fun z : PointSpace c a b => (z.2 τ).val.det := by
  refine ⟨(Matrix.of fun i j => MvPolynomial.X (Sum.inr (τ, i, j))).det, fun z => ?_⟩
  simp only [RingHom.map_det]
  refine congrArg Matrix.det ?_
  ext i j
  simp [pointCoordinates₃]

theorem IsPolynomialFunction₂.isPolynomial_determinantProduct : IsPolynomialFunction₂ (DeterminantProduct : PointSpace c a b → ℂ) :=
  IsPolynomialFunction₂.prod _ fun τ _ => (IsPolynomialFunction₂.det₁ τ).mul (IsPolynomialFunction₂.det₂ τ)

theorem IsRegularFunction.mul {f g : PointSpace c a b → ℂ} (hf : IsRegularFunction f) (hg : IsRegularFunction g) : IsRegularFunction fun z => f z * g z := by
  obtain ⟨e, he⟩ := hf
  obtain ⟨e', he'⟩ := hg
  refine ⟨e + e', ?_⟩
  convert he.mul he' using 1
  funext z
  ring

theorem IsRegularFunction.prod {ι : Type} (s : Finset ι) {f : ι → PointSpace c a b → ℂ} (h : ∀ i ∈ s, IsRegularFunction (f i)) :
    IsRegularFunction fun z => ∏ i ∈ s, f i z := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simpa using IsPolynomialFunction₂.one⟩
  | @insert i s his ih =>
    simp only [Finset.prod_insert his]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem IsRegularFunction.fst {d : ℕ} (ξ : GL (Fin a) ℂ →* WeilDeligneTheory.Mat d ℂ) (lam : Fin a → ℤ) (hw : DefiniteUnitaryGroup.IsHighestWeightRep lam ξ) (τ : c)
    (i j : Fin d) : IsRegularFunction fun z : PointSpace c a b => ξ (z.1 τ) i j := by
  obtain ⟨⟨N, P, hP⟩, -, -⟩ := hw
  have h1 : IsPolynomialFunction₂ fun z : PointSpace c a b => ξ (z.1 τ) i j * (z.1 τ).val.det ^ N :=
    ⟨MvPolynomial.rename (fun p => Sum.inl (τ, p.1, p.2)) (P i j), fun z => by
      rw [MvPolynomial.eval_rename]; exact hP (z.1 τ) i j⟩
  have h2 : IsPolynomialFunction₂ fun z : PointSpace c a b => ((z.2 τ).val.det *
      ∏ σ ∈ Finset.univ.erase τ, ((z.1 σ).val.det * (z.2 σ).val.det)) ^ N :=
    ((IsPolynomialFunction₂.det₂ τ).mul (IsPolynomialFunction₂.prod _ fun σ _ => (IsPolynomialFunction₂.det₁ σ).mul (IsPolynomialFunction₂.det₂ σ))).pow N
  refine ⟨N, ?_⟩
  convert h1.mul h2 using 1
  funext z
  rw [ArtinAllFieldsLemmas.LeviRepPolynomial.DeterminantProduct, ← Finset.mul_prod_erase _ _ (Finset.mem_univ τ)]
  simp only [mul_pow]
  ring

theorem IsRegularFunction.snd {d : ℕ} (ξ : GL (Fin b) ℂ →* WeilDeligneTheory.Mat d ℂ) (lam : Fin b → ℤ) (hw : DefiniteUnitaryGroup.IsHighestWeightRep lam ξ) (τ : c)
    (i j : Fin d) : IsRegularFunction fun z : PointSpace c a b => ξ (z.2 τ) i j := by
  obtain ⟨⟨N, P, hP⟩, -, -⟩ := hw
  have h1 : IsPolynomialFunction₂ fun z : PointSpace c a b => ξ (z.2 τ) i j * (z.2 τ).val.det ^ N :=
    ⟨MvPolynomial.rename (fun p => Sum.inr (τ, p.1, p.2)) (P i j), fun z => by
      rw [MvPolynomial.eval_rename]; exact hP (z.2 τ) i j⟩
  have h2 : IsPolynomialFunction₂ fun z : PointSpace c a b => ((z.1 τ).val.det *
      ∏ σ ∈ Finset.univ.erase τ, ((z.1 σ).val.det * (z.2 σ).val.det)) ^ N :=
    ((IsPolynomialFunction₂.det₁ τ).mul (IsPolynomialFunction₂.prod _ fun σ _ => (IsPolynomialFunction₂.det₁ σ).mul (IsPolynomialFunction₂.det₂ σ))).pow N
  refine ⟨N, ?_⟩
  convert h1.mul h2 using 1
  funext z
  rw [ArtinAllFieldsLemmas.LeviRepPolynomial.DeterminantProduct, ← Finset.mul_prod_erase _ _ (Finset.mem_univ τ)]
  simp only [mul_pow]
  ring

theorem isAlgebraicLeviRep_of_regular_entries {m : Type} [Fintype m] [DecidableEq m] (ρ : PointSpace c a b →* Matrix m m ℂ)
    (h : ∀ p q, IsRegularFunction fun z => ρ z p q) : ArtinAllFieldsProofs.P3_11.KosG.IsAlgebraicLeviRep ρ := by
  choose e he using h
  let M := Finset.univ.sup fun pq : m × m => e pq.1 pq.2
  have hM : ∀ p q, IsPolynomialFunction₂ fun z => ρ z p q * DeterminantProduct z ^ M := fun p q => by
    have hle : e p q ≤ M := Finset.le_sup (f := fun pq : m × m => e pq.1 pq.2) (Finset.mem_univ (p, q))
    convert (he p q).mul ((IsPolynomialFunction₂.isPolynomial_determinantProduct (c := c) (a := a) (b := b)).pow (M - e p q)) using 1
    funext z
    rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hle]
  choose P hP using hM
  exact ⟨M, P, fun z p q => hP p q z⟩

end ArtinAllFieldsLemmas.LeviRepPolynomial
