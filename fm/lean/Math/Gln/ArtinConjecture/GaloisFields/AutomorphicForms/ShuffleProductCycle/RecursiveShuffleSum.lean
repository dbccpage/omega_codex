import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ShuffleProductCycle.AffineSimplex
import Gln.ArtinConjecture.GaloisFields.Analysis.ThetaSeries.TermDerivative
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K ArtinGalois.Z
open scoped Classical ContDiff ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.z6cyc2

def ShuffleSumRecursive : Prop := ∀ (V V' : Type) (q q' : ℕ) (F : List (V × V') → ℂ) (f' : ℕ → V) (f : ℕ → V'),
  ∑ A ∈ Finset.powersetCard q (Finset.range (q + q')),
    (-1) ^ ((Finset.range (q + q') \ A) ×ˢ A |>.filter fun s => s.1 < s.2).card *
      F (List.ofFn fun k : Fin (q + q' + 1) => (f' (A.filter (· < k.val)).card, f (k.val - (A.filter (· < k.val)).card))) =
  ArtinGaloisProofs.EilenbergZilberSlant.sh (List.ofFn fun i : Fin (q + 1) => f' i) (List.ofFn fun j : Fin (q' + 1) => f j) F

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem ray_congr {J : Type} [Fintype J] [DecidableEq J] (j₀ : J) (α : Frac J) (H : J → J → ℂ)
    (A A' : J → J → J → ℂ) (h : ∀ i, i ≠ j₀ → A i = A' i) : ray j₀ α H A = ray j₀ α H A' := by
  unfold ray
  congr 1
  funext r
  congr 1
  funext i
  by_cases hi : i = j₀
  · subst hi; simp
  · simp [Function.update_of_ne hi, h i hi]

theorem eb_symm_none (X : Setup K N) (b : X.ι ≃ Fin X.q ⊕ Fin X.q' ⊕ Unit) : (eb X b).symm none = j0 X b := by
  rw [Equiv.symm_apply_eq]
  simp [eb, rayFormSlotEquiv, j0]

theorem sh_congr' {V V' A : Type} [AddCommGroup A] (pr : V × V' → Prop) (X : List V) : ∀ (Y : List V')
    (c d : List (V × V') → A), (∀ x ∈ X, ∀ y ∈ Y, pr (x, y)) →
    (∀ l : List (V × V'), l.length + 1 = X.length + Y.length → (∀ p ∈ l, pr p) → c l = d l) →
    ArtinGaloisProofs.EilenbergZilberSlant.sh X Y c = ArtinGaloisProofs.EilenbergZilberSlant.sh X Y d := by
  induction X with
  | nil => intro Y c d _ _; simp [ArtinGaloisProofs.EilenbergZilberSlant.sh_nil_left]
  | cons x xs ihx =>
    intro Y
    induction Y with
    | nil => intro c d _ _; simp [ArtinGaloisProofs.EilenbergZilberSlant.sh_nil_right]
    | cons y ys ihy =>
      intro c d hXY h
      have hxy : pr (x, y) := hXY x (by simp) y (by simp)
      rw [ArtinGaloisProofs.EilenbergZilberSlant.sh_cons, ArtinGaloisProofs.EilenbergZilberSlant.sh_cons,
        ihx (y :: ys) (fun l => c ((x, y) :: l)) (fun l => d ((x, y) :: l))
          (fun x' hx' y' hy' => hXY x' (by simp [hx']) y' hy')
          (fun l hn hl => h _ (by simp only [List.length_cons] at hn ⊢; omega)
            (by intro p hp; simp at hp; rcases hp with rfl | hp; exacts [hxy, hl p hp])),
        ihy (fun l => c ((x, y) :: l)) (fun l => d ((x, y) :: l))
          (fun x' hx' y' hy' => hXY x' hx' y' (by simp [hy']))
          (fun l hn hl => h _ (by simp only [List.length_cons] at hn ⊢; omega)
            (by intro p hp; simp at hp; rcases hp with rfl | hp; exacts [hxy, hl p hp]))]
      split_ifs
      · rename_i hh
        rw [h [(x, y)] (by simp [hh.1, hh.2]) (by simp [hxy])]
      · rfl

def pullbackSign (X : Setup K N) : ℤˣ := (-1) ^ (X.Φ.card * (N * (N - 1) / 2))

theorem sgn_eq (X : Setup K N) : sgn X = ((pullbackSign X : ℤ) : ℂ) := by
  simp [sgn, pullbackSign]

def κΦ (hG : ∀ (J : Type) [Fintype J] [DecidableEq J] (n : ℕ) (e : J ≃ Option (Fin n)) (o : J ≃ Fin (n + 1)), ∃ κ : ℤˣ,
    ∀ α : Frac J, Good α → ∀ V : Fin (n + 1) → J → J → ℂ, (∀ k, V k ∈ Dom J) →
      ∫ u in Setup.simp n, ray (e.symm none) α (affineSimplexMap V u) (fun i => (e i).elim 0 fun m => V m.succ - V 0) =
        (κ : ℂ) * gauss (fun i => Matrix.of (V (o i))) α)
    (Φ : Finset (K →+* ℂ)) (q q' : ℕ) (b : (Φ × Fin N × Fin N) ≃ Fin q ⊕ Fin q' ⊕ Unit)
    (o : (Φ × Fin N × Fin N) ≃ Fin (q + q' + 1)) : ℤˣ :=
  Classical.choose (hG (Φ × Fin N × Fin N) (q + q') (rayFormSlotEquiv b) o)

theorem κΦ_congr (hG : ∀ (J : Type) [Fintype J] [DecidableEq J] (n : ℕ) (e : J ≃ Option (Fin n)) (o : J ≃ Fin (n + 1)), ∃ κ : ℤˣ,
    ∀ α : Frac J, Good α → ∀ V : Fin (n + 1) → J → J → ℂ, (∀ k, V k ∈ Dom J) →
      ∫ u in Setup.simp n, ray (e.symm none) α (affineSimplexMap V u) (fun i => (e i).elim 0 fun m => V m.succ - V 0) =
        (κ : ℂ) * gauss (fun i => Matrix.of (V (o i))) α)
    (Φ Φ' : Finset (K →+* ℂ)) (q q' r r' : ℕ) (b : (Φ × Fin N × Fin N) ≃ Fin q ⊕ Fin r ⊕ Unit)
    (b' : (Φ' × Fin N × Fin N) ≃ Fin q' ⊕ Fin r' ⊕ Unit) (o : (Φ × Fin N × Fin N) ≃ Fin (q + r + 1))
    (o' : (Φ' × Fin N × Fin N) ≃ Fin (q' + r' + 1)) (hΦ : Φ = Φ') (hq : q = q') (hr : r = r') (hb : HEq b b')
    (ho : HEq o o') : κΦ hG Φ q r b o = κΦ hG Φ' q' r' b' o' := by
  subst hΦ hq hr
  cases hb
  cases ho
  rfl

end ArtinGaloisProofs.z6cyc2
