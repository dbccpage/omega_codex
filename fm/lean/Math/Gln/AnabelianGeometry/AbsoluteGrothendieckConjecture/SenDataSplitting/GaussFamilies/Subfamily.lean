import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFamilies.FirstMember

noncomputable section

namespace AbsoluteGrothendieck.W71.GaussFamilies

open AbsoluteGrothendieck.GaussFields.HyodoTheorem

variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC] {p : ℕ} [Fact p.Prime]

def gh_B (K : Subfield CC) (U : Set CC) : Subfield CC :=
  gh_Ab (Subfield.closure ((K : Set CC) ∪ U)).topologicalClosure

theorem gh_Ab_min (hp : ‖(p : CC)‖ = (p : ℝ)⁻¹) {K L : Subfield CC} (h : K ≤ gh_Ab L) :
    gh_Ab K ≤ gh_Ab L := fun _ hx =>
  closure_minimal (fun y hy => gh_Ab_mem L hp y
    (AbsoluteGrothendieck.GaussFieldAbelConverse.ArithmeticForms₂.ho_Alg_mono h (gh_alg_of K y (mem_algebraicClosure_iff.1 hy)))) (gh_Ab_closed L) hx

theorem gh_B_mem (K : Subfield CC) (U : Set CC) {x : CC} (hx : x ∈ (K : Set CC) ∪ U) : x ∈ gh_B K U :=
  gh_le_Ab _ (Subfield.le_topologicalClosure _ (Subfield.subset_closure hx))

theorem gh_B_mono (hp : ‖(p : CC)‖ = (p : ℝ)⁻¹) (K : Subfield CC) {U V : Set CC} (h : U ⊆ V) :
    gh_B K U ≤ gh_B K V := by
  refine gh_Ab_min hp fun x hx => ?_
  have h1 : Subfield.closure ((K : Set CC) ∪ U) ≤ gh_B K V :=
    Subfield.closure_le.2 fun y hy => gh_B_mem K V (Set.union_subset_union_right _ h hy)
  exact closure_minimal h1 (gh_Ab_closed _) hx

theorem isGaussElementOver_compl_of_isGaussFamilyOver (hp : ‖(p : CC)‖ = (p : ℝ)⁻¹) {k : ℕ} (K : Subfield CC) (w : Fin k → CC) (h : isGaussFamilyOver K w)
    (j : Fin k) : isGaussElementOver (gh_B K (w '' {j}ᶜ)) (w j) := by
  cases k with
  | zero => exact j.elim0
  | succ k =>
    have h1 := gh_A1 K (w ∘ Equiv.swap 0 j) (isGaussFamilyOver_comp_of_injective h _ (Equiv.swap 0 j).injective)
    have e0 : (w ∘ Equiv.swap 0 j) 0 = w j := by simp
    rw [e0] at h1
    have hsub : w '' {j}ᶜ ⊆ Set.range (Fin.tail (w ∘ Equiv.swap 0 j)) := by
      rintro _ ⟨i, hi, rfl⟩
      have hne : Equiv.swap 0 j i ≠ 0 := fun h0 => hi (by
        have := congrArg (Equiv.swap 0 j) h0
        rw [Equiv.swap_apply_self, Equiv.swap_apply_left] at this
        exact this)
      obtain ⟨i', hi'⟩ := Fin.exists_succ_eq_of_ne_zero hne
      refine ⟨i', ?_⟩
      change w (Equiv.swap 0 j i'.succ) = w i
      rw [hi', Equiv.swap_apply_self]
    have h2 : isGaussElementOver (Subfield.closure ((K : Set CC) ∪ w '' {j}ᶜ)) (w j) := fun Q hQ =>
      h1 Q fun i => Subfield.closure_mono (Set.union_subset_union_right _ hsub) (hQ i)
    exact isGaussElementOver_closure_algebraicClosure _ (Subfield.isClosed_topologicalClosure _) hp (isGaussElementOver_topologicalClosure h2)

theorem gh_gen (hp : ‖(p : CC)‖ = (p : ℝ)⁻¹) {k : ℕ} (K : Subfield CC) (w : Fin k → CC) (h : isGaussFamilyOver K w) :
    ∀ (n : ℕ) (e : Fin n → Fin k), Function.Injective e →
      isGaussFamilyOver (gh_B K (w '' (Set.range e)ᶜ)) (w ∘ e) := by
  intro n
  induction n with
  | zero =>
    intro e _ P _
    rw [MvPolynomial.eq_C_of_isEmpty P, MvPolynomial.eval_C, mvPolynomialGaussNorm_C]
  | succ n ih =>
    intro e he P hP
    have ih1 := ih (e ∘ Fin.succ) (he.comp (Fin.succ_injective _))
    have hle1 : gh_B K (w '' (Set.range e)ᶜ) ≤ gh_B K (w '' (Set.range (e ∘ Fin.succ))ᶜ) :=
      gh_B_mono hp K (Set.image_mono (Set.compl_subset_compl.2 (Set.range_comp_subset_range _ _)))
    have hle2 : gh_B K (w '' (Set.range e)ᶜ) ≤ gh_B K (w '' {e 0}ᶜ) :=
      gh_B_mono hp K (Set.image_mono (Set.compl_subset_compl.2 (Set.singleton_subset_iff.2 ⟨0, rfl⟩)))
    have hy := isGaussElementOver_compl_of_isGaussFamilyOver hp K w h (e 0)
    have hc : ∀ (i : ℕ) (m : Fin n →₀ ℕ),
        ((MvPolynomial.finSuccEquiv CC n P).coeff i).coeff m = P.coeff (m.cons i) := fun i m =>
      MvPolynomial.finSuccEquiv_coeff_coeff m P i
    have hK : ∀ i, hasCoeffsInSubfield (gh_B K (w '' (Set.range e)ᶜ)) ((MvPolynomial.finSuccEquiv CC n P).coeff i) :=
      fun i m => by rw [hc]; exact hP _
    have e1 := MvPolynomial.eval_eq_eval_mv_eval' (w ∘ e ∘ Fin.succ) (w (e 0)) P
    have e2 : (Fin.cons (w (e 0)) (w ∘ e ∘ Fin.succ) : Fin (n + 1) → CC) = w ∘ e :=
      Fin.cons_self_tail (w ∘ e)
    rw [e2] at e1
    have hs : ∀ i, (w ∘ e ∘ Fin.succ) i ∈ gh_B K (w '' {e 0}ᶜ) := fun i =>
      gh_B_mem K _ (Or.inr ⟨e i.succ, fun h0 => Fin.succ_ne_zero i (he h0), rfl⟩)
    have hn : ∀ i, ‖(Polynomial.map (MvPolynomial.eval (w ∘ e ∘ Fin.succ))
        (MvPolynomial.finSuccEquiv CC n P)).coeff i‖ = mvPolynomialGaussNorm₂ ((MvPolynomial.finSuccEquiv CC n P).coeff i) :=
      fun i => by rw [Polynomial.coeff_map]; exact ih1 _ (hasCoeffsInSubfield_mono hle1 (hK i))
    rw [e1, hy _ (fun i => by
      rw [Polynomial.coeff_map]; exact eval_mem_of_hasCoeffsInSubfield _ _ (hasCoeffsInSubfield_mono hle2 (hK i)) _ hs)]
    apply le_antisymm
    · refine polynomialGaussNorm_le_of_coeff_le _ fun i => ?_
      rw [hn]
      exact mvPolynomialGaussNorm_le_of_coeff_le _ fun m => by rw [hc]; exact norm_coeff_le_mvPolynomialGaussNorm₃ P _
    · refine mvPolynomialGaussNorm_le_of_coeff_le _ fun m => ?_
      refine le_trans ?_ (norm_coeff_le_polynomialGaussNorm _ (m 0))
      rw [hn, ← Finsupp.cons_tail m, ← hc, Finsupp.cons_zero]
      exact norm_coeff_le_mvPolynomialGaussNorm₃ _ _

end AbsoluteGrothendieck.W71.GaussFamilies
