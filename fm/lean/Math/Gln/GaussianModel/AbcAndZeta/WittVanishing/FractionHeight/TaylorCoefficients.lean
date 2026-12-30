import Gln.GaussianModel.AbcAndZeta.WittVanishing.Interpolant.Defs
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open NumberField Finset Function Matrix ParabolicBundle ModP SpectralMeasure

noncomputable section

namespace FractionHeight

variable {R ι γ : Type} [CommRing R] [Fintype ι] [LinearOrder ι] [Fintype γ] {d n : ℕ}

omit [LinearOrder ι] in
theorem degree_mono : Monotone (degree : BoxExponent ι d → ℕ) := fun _ _ le =>
  sum_le_sum fun i _ => le i

variable (ι d n) in
abbrev LowExponent : Type := {e : BoxExponent ι d // degree e < n}

theorem card_lowExponent_le : Fintype.card (LowExponent ι d n) ≤ (Fintype.card ι + 2) ^ n := by
  let homogenise (e : LowExponent ι d n) (i : Option ι) : ℕ := i.elim (n - degree e.1) (e.1 ·)
  have mem (e) : homogenise e ∈ piAntidiag univ n := by
    simpa [homogenise] using! Nat.sub_add_cancel e.2.le
  have injective : Injective homogenise := fun _ _ eq =>
    Subtype.ext (funext fun i => Fin.ext (congrFun eq i))
  calc _ ≤ #(piAntidiag univ n) := card_le_card_of_injOn _ (fun e _ => mem e) injective.injOn
    _ ≤ (∑ _ : Option ι, 1) ^ n := by
        rw [sum_pow_eq_sum_piAntidiag, card_eq_sum_ones]
        exact sum_le_sum fun _ _ => by simpa using! Nat.multinomial_pos ..
    _ ≤ _ := Nat.pow_le_pow_left (by simp) n

variable (d) in
abbrev coordsAt (i : ι) : PolynomialCoords (BoxExponent ι d) :=
  ⟨_, d, (Equiv.prodComm ..).trans (Equiv.funSplitAt i _).symm⟩

theorem degree_upper (i : ι) (x) :
    degree ((coordsAt d i).upper x) = degree ((coordsAt d i).lower x) + 1 := by
  have coord (l) : degree ((coordsAt d i).coord (x.1, l)) = l + ∑ j, (x.1 j : ℕ) := by
    rw [degree, Fintype.sum_eq_add_sum_subtype_ne _ i]
    simpa [Equiv.funSplitAt] using sum_congr rfl fun j _ => by rw [if_neg j.2]
  rw [PolynomialCoords.lower, PolynomialCoords.upper, coord, coord, Fin.val_succ, add_right_comm,
    Fin.val_castSucc]

theorem chart_taylorMatrix_mulVec (g : ι → R) (i : ι) (s : R) (c : BoxExponent ι d → R) :
    (coordsAt d i).chart (.some s) (taylorMatrix (update g i 0) *ᵥ c) =
      taylorMatrix (update g i s) *ᵥ c := by
  refine funext ((coordsAt d i).coord.surjective.forall.2 fun (e, l) => ?_)
  let exponent (m : Fin (d + 1)) : BoxExponent ι d := (coordsAt d i).coord (e, m)
  have at_i : exponent l i = l := by simp [exponent, Equiv.funSplitAt]
  have update_eq (m) : update (exponent l) i m = exponent m := by
    ext1 x
    by_cases x = i <;> simp [exponent, Equiv.funSplitAt, update_apply, *]
  calc _ = ∑ m : Fin (d + 1), (m : ℕ).choose l * s ^ (m - l : ℕ) *
          (taylorMatrix (update g i 0) *ᵥ c) (exponent m) := by
        rw [PolynomialCoords.chart_coord]
        simp only [jetMatrix_coe_apply, mul_comm (s ^ _), exponent]
    _ = (taylorMatrix (update g i s) *ᵥ c) (exponent l) := by
        simp only [taylorMatrix_update_mulVec g i s, at_i, update_eq]

variable (q : ι → ℕ) (Ψ : γ → BoxExponent ι d → ℤ) (g : ι → R)

abbrev generators : LowExponent ι d n ⊕ γ → BoxExponent ι d → ℤ := Sum.elim (Pi.single · 1) Ψ

def jets : (LowExponent ι d n ⊕ γ → R) →ₗ[R] BoxExponent ι d → R :=
  (taylorMatrix g).mulVecLin ∘ₗ .pi fun e =>
    (∏ i, (q i : R) ^ ((e i).rev : ℕ)) • ∑ x, (generators Ψ x e : R) • .proj x

theorem jets_apply (v : LowExponent ι d n ⊕ γ → R) : jets q Ψ g v = taylorMatrix g *ᵥ fun e =>
    (∏ i, (q i : R) ^ ((e i).rev : ℕ)) * ∑ x, generators Ψ x e * v x :=
  congrArg (_ *ᵥ ·) (funext fun _ => by simp [-Fintype.sum_sum_type])

theorem exists_le_of_jets_ne_zero [DecidableEq γ] {e x}
    (ne : (jets (n := n) q Ψ g).toMatrix' e x ≠ 0) : ∃ e' ≥ e, generators Ψ x e' ≠ 0 := by
  rw [LinearMap.toMatrix'_apply, jets_apply] at ne
  obtain ⟨e', -, ne⟩ := exists_ne_zero_of_sum_ne_zero ne
  exact ⟨e', le_of_taylorMatrix_ne_zero g (left_ne_zero_of_mul ne), fun zero => ne <| by
    simp [Pi.single_apply, zero, -Fintype.sum_sum_type]⟩

def lowJets : Module.End R (LowExponent ι d n ⊕ γ → R) :=
  .pi <| Sum.elim (fun e => .proj e.1 ∘ₗ jets q Ψ g) (.proj <| .inr ·)

theorem det_lowJets_ne_zero [IsDomain R] [CharZero R] (pos : ∀ i, 0 < q i) :
    (lowJets (n := n) q Ψ g).det ≠ 0 := by
  classical
  let i : LowExponent ι d n ↪ _ := .subtype _
  have blocks : (lowJets q Ψ g).toMatrix' = fromBlocks ((taylorMatrix g).submatrix i i *
      diagonal fun e => ∏ l, (q l : R) ^ ((i e l).rev : ℕ))
        (lowJets q Ψ g).toMatrix'.toBlocks₁₂ 0 1 := by
    ext (_ | _) (_ | _) <;> simp [i, toBlocks₁₂, lowJets, jets_apply, mulVec, dotProduct, Pi.single_apply,
      Matrix.one_apply]
  rw [← LinearMap.det_toMatrix', blocks]
  simp [det_submatrix_taylorMatrix, prod_eq_zero_iff, (pos _).ne']

end FractionHeight
