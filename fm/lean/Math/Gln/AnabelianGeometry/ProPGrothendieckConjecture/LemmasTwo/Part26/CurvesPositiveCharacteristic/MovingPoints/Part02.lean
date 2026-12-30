import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.FullFibre

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion.C Finsupp Matrix
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv LL dm)
open scoped Classical
section
variable {k : Type} [Field k] [IsAlgClosed k] {Y : Fn k}
theorem matrix_bound_of_sub_principal_divisor {r : ℕ} {M : Place k Y.F → Matrix (Fin r) (Fin r) Y.F} {E : Dv k Y.F} {f : Y.F} (f0 : f ≠ 0) (h : Bd M (E - dv k f)) : Bd M E := by
  obtain ⟨v, v0, h⟩ := h
  refine ⟨f⁻¹ • v, smul_ne_zero (inv_ne_zero f0) v0, fun V i => or_iff_not_imp_left.2 fun o => ?_⟩
  rw [mulVec_smul, Pi.smul_apply, smul_eq_mul] at o ⊢
  have := (h V i).resolve_left (right_ne_zero_of_mul o)
  rw [Finsupp.sub_apply, principalDivisor_apply₂] at this
  rw [ord_mul _ (inv_ne_zero f0) (right_ne_zero_of_mul o), ord_inv]
  omega
theorem exists_common_divisor_deg_eq_forall_not_sub {B : Dv k Y.F → Prop} (h : ∀ c P, ¬ B (c - single P 1) → {P | B (c - single P 1)}.Finite) {I : Type} [Finite I] (n : ℕ) :
    ∀ c Z : I → Dv k Y.F, (∀ i, 0 ≤ Z i ∧ deg (Z i) = n ∧ ¬ B (c i - Z i)) → ∃ z, deg z = n ∧ ∀ i, ¬ B (c i - z) := by
  induction n with
  | zero => exact fun c Z o => ⟨0, deg_zero, fun i => eq_of_le_of_deg (o i).1 ((o i).2.1.trans deg_zero.symm).le ▸ (o i).2.2⟩
  | succ n t =>
    intro c Z o
    have := infinite_places (k := k) (F := Y.F)
    choose P q using fun i => DFunLike.ne_iff.1 (show Z i ≠ 0 from fun e => by have := (o i).2.1; rw [e, deg_zero] at this; omega)
    obtain ⟨Q, u⟩ := (Set.finite_iUnion fun i => h (c i - (Z i - single (P i) 1)) (P i) (by rw [sub_sub, sub_add_cancel]; exact (o i).2.2)).infinite_compl.nonempty
    have l : ∀ i, single (P i) 1 ≤ Z i := fun i V => by
      have : 0 ≤ Z i V := (o i).1 V
      have : Z i (P i) ≠ 0 := q i
      rw [Finsupp.single_apply]
      split_ifs with e
      · subst e; omega
      · assumption
    obtain ⟨z, a, b⟩ := t (fun i => c i - single Q 1) (fun i => Z i - single (P i) 1) fun i => ⟨sub_nonneg.2 (l i), by rw [deg_sub, (o i).2.1, deg_single]; simp,
      fun w => u (Set.mem_iUnion.2 ⟨i, by rwa [sub_right_comm] at w⟩)⟩
    exact ⟨single Q 1 + z, by rw [deg_add, a, deg_single]; push_cast; ring, fun i => sub_sub (c i) _ z ▸ b i⟩
end
theorem sc_of (_ : CurvePullbackStatement) (mn : SingleMinorStatement) : FinitelyManyTranslatesGood := by
  intro p _ k _ _ _ Y d x e r M E₀ S b g s
  obtain ⟨γ, G, -⟩ := riemann (k := k) (F := Y.F)
  obtain ⟨P⟩ := exists_place (k := k) (F := Y.F)
  choose f f0 hf using fun E : S => (riemannRochDim_pos_iff (single P (γ.toNat : ℤ) + E.1)).1 (by have := G (single P (γ.toNat : ℤ) + E.1); rw [deg_add, deg_single, s _ E.2] at this; omega)
  obtain ⟨z, a, c⟩ := exists_common_divisor_deg_eq_forall_not_sub (B := Bd M) (fun c Q o => by
      obtain ⟨_, t⟩ := mn p k Y d x e r M (deg c) b
      simpa [PushforwardPlaceDivisor] using (t Y 1 (fun _ => ⟨.id _ _, id, fun _ _ => Iff.rfl⟩) c Q (fun _ _ _ => Subsingleton.elim _ _) rfl (by simpa [PushforwardPlaceDivisor] using o)).1)
    γ.toNat (fun E : S => E₀ + (single P (γ.toNat : ℤ) + E.1)) (fun E => single P (γ.toNat : ℤ) + E.1 + dv k (f E)) fun E =>
      ⟨fun V => neg_le_iff_add_nonneg'.1 (hf E V), by rw [deg_add, deg_add, deg_principal_divisor_eq_zero₃, deg_single, s _ E.2, add_zero, add_zero], fun o => g (matrix_bound_of_sub_principal_divisor (f0 E) (by rwa [add_comm E₀, add_sub_add_left_eq_sub] at o))⟩
  exact ⟨E₀ + single P (γ.toNat : ℤ) - z, by rw [deg_sub, deg_add, deg_single, a, add_sub_cancel_right], fun E m => by rw [sub_add_eq_add_sub, add_assoc]; exact c ⟨E, m⟩⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
