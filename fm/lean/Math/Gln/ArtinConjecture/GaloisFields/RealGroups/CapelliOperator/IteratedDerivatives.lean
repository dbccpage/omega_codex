import Gln.ArtinConjecture.GaloisFields.RealGroups.CapelliOperator.ExponentialConjugation
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Matrix Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ArchCapelliSobolev
open ArtinGalois.AdelicMeasuresSpectralDensities
variable {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] {r : ℕ}

theorem lie_J1 (p : InfinitePlace k) (cj : Bool) (a b : Fin r) (F : RamanujanSelberg.G k r → ℂ) (g : RamanujanSelberg.G k r) :
    RamanujanSelberg.lie (Jof p cj) (single a b (1 : ℂ)) F g = RamanujanSelberg.lie (complexPlaceInclusion₂ p) (single a b (1 : ℂ)) F g := by
  cases cj
  · rfl
  · unfold RamanujanSelberg.lie
    congr 1
    funext t
    simp only [Jof, if_true, MonoidHom.comp_apply]
    rw [map_conj_exp, unit_congr (B := (t : ℂ) • single a b (1 : ℂ))]
    congr 1
    ext i j
    simp [single_apply]

theorem lie_single_I_eq_sign_mul (p : InfinitePlace k) (cj : Bool) (a b : Fin r) (F : RamanujanSelberg.G k r → ℂ) (g : RamanujanSelberg.G k r) :
    RamanujanSelberg.lie (Jof p cj) (single a b I) F g = (if cj then -1 else 1) * RamanujanSelberg.lie (complexPlaceInclusion₂ p) (single a b I) F g := by
  cases cj
  · simp only [Bool.false_eq_true, if_false, one_mul]; rfl
  · simp only [if_true, neg_mul, one_mul]
    unfold RamanujanSelberg.lie
    have e : (fun t : ℝ => F (g * (Jof p true) (Matrix.isUnit_exp ((t : ℂ) • single a b I)).unit)) =
        fun t => (fun s : ℝ => F (g * complexPlaceInclusion₂ p (Matrix.isUnit_exp ((s : ℂ) • single a b I)).unit)) (-t) := by
      funext t
      simp only [Jof, if_true, MonoidHom.comp_apply]
      rw [map_conj_exp, unit_congr (B := ((-t : ℝ) : ℂ) • single a b I)]
      ext i j
      simp [single_apply]
    rw [e]
    have h := deriv_comp_neg (f := fun s : ℝ => F (g * complexPlaceInclusion₂ p (Matrix.isUnit_exp ((s : ℂ) • single a b I)).unit)) (x := 0)
    rw [neg_zero] at h
    exact h

theorem wirtinger_derivative_eq (p : InfinitePlace k) (cj : Bool) (a b : Fin r) (F : RamanujanSelberg.G k r → ℂ) (g : RamanujanSelberg.G k r) :
    RamanujanSelberg.elementaryLieDerivative (Jof p cj) a b F g = (1 / 2 : ℂ) * RamanujanSelberg.lie (complexPlaceInclusion₂ p) (single a b (1 : ℂ)) F g +
      (-(if cj then -1 else 1) * I / 2) * RamanujanSelberg.lie (complexPlaceInclusion₂ p) (single a b I) F g := by
  unfold RamanujanSelberg.elementaryLieDerivative
  rw [RCLike.I_to_complex, lie_J1, lie_single_I_eq_sign_mul, Complex.finrank_real_complex]
  push_cast
  ring

def lt (p : InfinitePlace k) (a b : Fin r) (c : Bool) : LieAlgebraBasisIndex k r := (p, a, b, c)

theorem lie_ev {N : ℕ} {f : RamanujanSelberg.G k r → ℂ} (hf : Dif N f) (O : List (ℂ × List (LieAlgebraBasisIndex k r)))
    (hO : ∀ q ∈ O, q.2.length < N) (a : LieAlgebraBasisIndex k r) (g : RamanujanSelberg.G k r) :
    RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X (ev O f) g = ev (O.map fun q => (q.1, a :: q.2)) f g := by
  rw [lie_eq]; exact (hasDeriv_ev hf O hO a g).deriv

theorem ev_append (O₁ O₂ : List (ℂ × List (LieAlgebraBasisIndex k r))) (f : RamanujanSelberg.G k r → ℂ) (g : RamanujanSelberg.G k r) :
    ev (O₁ ++ O₂) f g = ev O₁ f g + ev O₂ f g := by simp [ev]

theorem ev_scale (c : ℂ) (h : List (LieAlgebraBasisIndex k r) → List (LieAlgebraBasisIndex k r)) (O : List (ℂ × List (LieAlgebraBasisIndex k r)))
    (f : RamanujanSelberg.G k r → ℂ) (g : RamanujanSelberg.G k r) :
    ev (O.map fun q => (c * q.1, h q.2)) f g = c * ev (O.map fun q => (q.1, h q.2)) f g := by
  induction O with
  | nil => simp [ev]
  | cons q O ih => simp only [List.map_cons, ev_cons] at ih ⊢; rw [ih]; ring

theorem ev_id (O : List (ℂ × List (LieAlgebraBasisIndex k r))) (f : RamanujanSelberg.G k r → ℂ) (g : RamanujanSelberg.G k r) :
    ev (O.map fun q => (q.1, id q.2)) f g = ev O f g := by simp [ev]

def sg (cj : Bool) : ℂ := if cj then -1 else 1

def derivativeStepWords (p : InfinitePlace k) (cj : Bool) (a b : Fin r) (c : ℂ) (O : List (ℂ × List (LieAlgebraBasisIndex k r))) :
    List (ℂ × List (LieAlgebraBasisIndex k r)) :=
  O.map (fun q => ((1 / 2 : ℂ) * q.1, lt p a b false :: q.2)) ++
    (O.map (fun q => ((-sg cj * I / 2) * q.1, lt p a b true :: q.2)) ++ O.map (fun q => (c * q.1, id q.2)))

theorem length_derivativeStepWords_le (p : InfinitePlace k) (cj : Bool) (a b : Fin r) (c : ℂ) (O : List (ℂ × List (LieAlgebraBasisIndex k r))) (m : ℕ)
    (hO : ∀ q ∈ O, q.2.length ≤ m) : ∀ q ∈ derivativeStepWords p cj a b c O, q.2.length ≤ m + 1 := by
  intro q hq
  simp only [derivativeStepWords, List.mem_append, List.mem_map] at hq
  rcases hq with ⟨q', h', rfl⟩ | ⟨q', h', rfl⟩ | ⟨q', h', rfl⟩ <;> · have := hO q' h'; simp; omega

theorem step_eq {N : ℕ} {f : RamanujanSelberg.G k r → ℂ} (hf : Dif N f) (p : InfinitePlace k) (cj : Bool) (a b : Fin r) (c : ℂ)
    (O : List (ℂ × List (LieAlgebraBasisIndex k r))) (hO : ∀ q ∈ O, q.2.length < N) (g : RamanujanSelberg.G k r) :
    RamanujanSelberg.elementaryLieDerivative (Jof p cj) a b (ev O f) g + c * ev O f g = ev (derivativeStepWords p cj a b c O) f g := by
  have h1 : RamanujanSelberg.lie (complexPlaceInclusion₂ p) (single a b (1 : ℂ)) (ev O f) g = ev (O.map fun q => (q.1, lt p a b false :: q.2)) f g :=
    lie_ev hf O hO (lt p a b false) g
  have h2 : RamanujanSelberg.lie (complexPlaceInclusion₂ p) (single a b I) (ev O f) g = ev (O.map fun q => (q.1, lt p a b true :: q.2)) f g :=
    lie_ev hf O hO (lt p a b true) g
  rw [wirtinger_derivative_eq, derivativeStepWords, ev_append, ev_append, ev_scale, ev_scale, ev_scale, ev_id, h1, h2, sg]
  ring

def cf (σ : Equiv.Perm (Fin r)) (u : ℂ) (b : Fin r) : ℂ := if σ b = b then u + ((r : ℂ) - 1) / 2 - b.val else 0

def permutationDerivativeWords (p : InfinitePlace k) (cj : Bool) (σ : Equiv.Perm (Fin r)) (u : ℂ) (bs : List (Fin r)) :
    List (ℂ × List (LieAlgebraBasisIndex k r)) :=
  bs.foldr (fun b O => derivativeStepWords p cj (σ b) b (cf σ u b) O) [((1 : ℂ), ([] : List (LieAlgebraBasisIndex k r)))]

theorem length_permutationDerivativeWords_le (p : InfinitePlace k) (cj : Bool) (σ : Equiv.Perm (Fin r)) (u : ℂ) :
    ∀ bs : List (Fin r), ∀ q ∈ permutationDerivativeWords p cj σ u bs, q.2.length ≤ bs.length
  | [] => by simp [permutationDerivativeWords]
  | b :: bs => length_derivativeStepWords_le p cj (σ b) b (cf σ u b) _ bs.length (length_permutationDerivativeWords_le p cj σ u bs)

theorem fold_eq {N : ℕ} {f : RamanujanSelberg.G k r → ℂ} (hf : Dif N f) (p : InfinitePlace k) (cj : Bool) (σ : Equiv.Perm (Fin r))
    (u : ℂ) : ∀ bs : List (Fin r), bs.length ≤ N →
    bs.foldr (fun b F x => RamanujanSelberg.elementaryLieDerivative (Jof p cj) (σ b) b F x +
      if σ b = b then (u + ((r : ℂ) - 1) / 2 - b.val) * F x else 0) f = ev (permutationDerivativeWords p cj σ u bs) f
  | [], _ => by funext g; simp [permutationDerivativeWords, ev, der_nil]
  | b :: bs, h => by
      have hl : bs.length < N := by simp at h; omega
      rw [List.foldr_cons, fold_eq hf p cj σ u bs hl.le]
      funext g
      rw [show permutationDerivativeWords p cj σ u (b :: bs) = derivativeStepWords p cj (σ b) b (cf σ u b) (permutationDerivativeWords p cj σ u bs) from rfl,
        ← step_eq hf p cj (σ b) b (cf σ u b) _ (fun q hq => lt_of_le_of_lt (length_permutationDerivativeWords_le p cj σ u bs q hq) hl) g]
      simp only [cf]
      split_ifs <;> simp

def capelliWeightedWords (p : InfinitePlace k) (cj : Bool) (u : ℂ) : List (ℂ × List (LieAlgebraBasisIndex k r)) :=
  (Finset.univ : Finset (Equiv.Perm (Fin r))).toList.flatMap fun σ =>
    (permutationDerivativeWords p cj σ u (List.finRange r)).map fun q => (((σ.sign : ℤ) : ℂ) * q.1, id q.2)

theorem length_capelliWeightedWords (p : InfinitePlace k) (cj : Bool) (u : ℂ) : ∀ q ∈ capelliWeightedWords (r := r) p cj u, q.2.length ≤ r := by
  intro q hq
  simp only [capelliWeightedWords, List.mem_flatMap, List.mem_map] at hq
  obtain ⟨σ, -, q', h', rfl⟩ := hq
  simpa using length_permutationDerivativeWords_le p cj σ u (List.finRange r) q' h'

theorem ev_flatMap {ι : Type} (L : List ι) (G : ι → List (ℂ × List (LieAlgebraBasisIndex k r))) (f : RamanujanSelberg.G k r → ℂ) (g : RamanujanSelberg.G k r) :
    ev (L.flatMap G) f g = (L.map fun i => ev (G i) f g).sum := by
  induction L with
  | nil => simp [ev]
  | cons i L ih => rw [List.flatMap_cons, ev_append, ih, List.map_cons, List.sum_cons]

theorem capelli_eq {f : RamanujanSelberg.G k r → ℂ} (hf : Dif r f) (p : InfinitePlace k) (cj : Bool) (u : ℂ) :
    RamanujanSelberg.capelli (Jof p cj) u f = ev (capelliWeightedWords p cj u) f := by
  funext g
  unfold RamanujanSelberg.capelli
  rw [capelliWeightedWords, ev_flatMap, Finset.sum_map_toList]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [ev_scale, ev_id, fold_eq hf p cj σ u (List.finRange r) (by simp)]

end ArtinGaloisProofs.ArchCapelliSobolev
