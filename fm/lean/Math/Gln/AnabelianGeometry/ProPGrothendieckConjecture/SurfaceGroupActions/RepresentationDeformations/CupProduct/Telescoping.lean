import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CupProduct.Properties
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.IntegralFamilies.SeriesLinearity

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.B
open Matrix

section
variable {G : Type} [Group G]

theorem cv_coboundary_eq_zero {M : Type} [AddCommGroup M] {g : ℕ} (k : G → M) (a b : Fin g → G) (h : rel a b = 1) :
    cv (fun x y => k (x * y) - k x - k y) a b = 0 := by
  have e : ∀ i : Fin g, k (a i * b i) - k (a i) - k (b i) - (k (b i * a i) - k (b i) - k (a i)) -
      (k (cm a b i * (b i * a i)) - k (cm a b i) - k (b i * a i)) + (k (pf a b i * cm a b i) - k (pf a b i) - k (cm a b i)) =
      k ((List.ofFn (cm a b)).take (i.1 + 1)).prod - k ((List.ofFn (cm a b)).take i.1).prod := by
    intro i
    rw [take_succ_ofFn _ _ i.2, List.prod_append, List.prod_singleton, show cm a b i * (b i * a i) = a i * b i by simp only [cm]; group]
    simp only [pf, Fin.eta]; abel
  simp only [cv]
  refine (Finset.sum_congr rfl fun i _ => e i).trans ?_
  refine (Fin.sum_univ_eq_sum_range (fun j => k ((List.ofFn (cm a b)).take (j + 1)).prod - k ((List.ofFn (cm a b)).take j).prod) g).trans ?_
  refine (Finset.sum_range_sub (fun j => k ((List.ofFn (cm a b)).take j).prod) g).trans ?_
  rw [List.take_of_length_le (by simp), List.take_zero, List.prod_nil, show (List.ofFn (cm a b)).prod = 1 from h, sub_self]

theorem cv_const_mul {R : Type} [CommRing R] {g : ℕ} (s : R) (c : G → G → R) (a b : Fin g → G) :
    cv (fun x y => s * c x y) a b = s * cv c a b := by
  simp only [cv, Finset.mul_sum, mul_sub, mul_add]

variable {A n : Type} [CommRing A] [Fintype n] [DecidableEq n] (r : G →* Matrix n n A) {D D' : G → Matrix n n A}

theorem cup_trace_eq_coboundary_of_inner_left (hD' : ∀ x y, D' (x * y) = D' x * r y + r x * D' y) (s : A) (Z : Matrix n n A)
    (hZ : ∀ q, s • D q = Z * r q - r q * Z) (x y : G) :
    s * (D x * D' y * r (x * y)⁻¹).trace = (Z * D' (x * y) * r (x * y)⁻¹).trace - (Z * D' x * r x⁻¹).trace -
      (Z * D' y * r y⁻¹).trace := by
  have e1 : r y * r (x * y)⁻¹ = r x⁻¹ := by rw [← map_mul]; congr 1; group
  have e2 : r (x * y)⁻¹ * r x = r y⁻¹ := by rw [← map_mul]; congr 1; group
  rw [← smul_eq_mul, ← Matrix.trace_smul, ← smul_mul_assoc, ← smul_mul_assoc, hZ, hD' x y]
  simp only [sub_mul, mul_add, add_mul, Matrix.trace_sub, Matrix.trace_add, mul_assoc]
  rw [e1, Matrix.trace_mul_comm (r x)]
  simp only [mul_assoc]
  rw [e2]; abel

theorem cup_trace_eq_coboundary_of_inner_right (hD : ∀ x y, D (x * y) = D x * r y + r x * D y) (s : A) (Z : Matrix n n A)
    (hZ : ∀ q, s • D' q = Z * r q - r q * Z) (x y : G) :
    s * (D x * D' y * r (x * y)⁻¹).trace = -(D (x * y) * Z * r (x * y)⁻¹).trace - -(D x * Z * r x⁻¹).trace -
      -(D y * Z * r y⁻¹).trace := by
  have e1 : r y * r (x * y)⁻¹ = r x⁻¹ := by rw [← map_mul]; congr 1; group
  have e2 : r (x * y)⁻¹ * r x = r y⁻¹ := by rw [← map_mul]; congr 1; group
  rw [← smul_eq_mul, ← Matrix.trace_smul, ← smul_mul_assoc, ← mul_smul_comm, hZ, hD x y]
  simp only [sub_mul, mul_sub, mul_add, add_mul, Matrix.trace_sub, Matrix.trace_add, mul_assoc]
  rw [e1, Matrix.trace_mul_comm (r x)]
  simp only [mul_assoc]
  rw [e2]; abel

end

section
variable {p : ℕ} [Fact p.Prime] {σ n V : Type} [Fintype n] [DecidableEq n] [Group V] [TopologicalSpace V]

theorem continuous_coeff_matrix_mul {M N : V → Matrix n n (PS p σ)} (hM : ∀ k l I, Continuous fun v => M v k l I)
    (hN : ∀ k l I, Continuous fun v => N v k l I) : ∀ k l I, Continuous fun v => (M v * N v) k l I := by
  intro k l I
  show Continuous fun v => MvPowerSeries.coeff I (∑ j, M v k j * N v j l)
  simp only [map_sum]
  exact continuous_finset_sum _ fun j _ => ProPGrothendieck.SurfaceGroupOuterActions.M.mk_cm (fun I => hM k j I) (fun I => hN j l I) I

theorem continuous_coeff_trace {M : V → Matrix n n (PS p σ)} (hM : ∀ k l I, Continuous fun v => M v k l I) (I : σ →₀ ℕ) :
    Continuous fun v => MvPowerSeries.coeff I (M v).trace := by
  simp only [Matrix.trace, Matrix.diag, map_sum]
  exact continuous_finset_sum _ fun k _ => hM k k I
end

theorem cu : CupProductAlgebra → SecondCohomologyAction → DerivationCupProduct := by
  intro hck hcc p _ X σ n _ _ _ _ ρ hρ D D' hD hD'
  have hz : X.z = Sum.elim X.a X.b := rfl
  have form : ∀ a b : Fin X.g → X.Q, rel a b = 1 → cup (ρ ∘ Sum.elim a b) (D ∘ Sum.elim a b) (D' ∘ Sum.elim a b) =
      cv (fun x y => (D x * D' y * ρ (x * y)⁻¹).trace) a b :=
    fun a b h => ((hck (PS p σ) n X.g).2.2 X.Q a b ρ D D' h hD.2 hD'.2).2
  have r1 : rel X.a X.b = 1 := X.sf.2.1
  refine ⟨fun hi => ?_, fun e => ?_⟩
  · rw [hz, form _ _ r1]
    rcases hi with ⟨s, Z, hs, hZ⟩ | ⟨s, Z, hs, hZ⟩
    · have h0 : s * cv (fun x y => (D x * D' y * ρ (x * y)⁻¹).trace) X.a X.b = 0 := by
        rw [← cv_const_mul, funext₂ (cup_trace_eq_coboundary_of_inner_left ρ hD'.2 s Z hZ)]
        exact cv_coboundary_eq_zero (fun y => (Z * D' y * ρ y⁻¹).trace) X.a X.b r1
      exact (mul_eq_zero.1 h0).resolve_left hs
    · have h0 : s * cv (fun x y => (D x * D' y * ρ (x * y)⁻¹).trace) X.a X.b = 0 := by
        rw [← cv_const_mul, funext₂ (cup_trace_eq_coboundary_of_inner_right ρ hD.2 s Z hZ)]
        exact cv_coboundary_eq_zero (fun y => -(D y * Z * ρ y⁻¹).trace) X.a X.b r1
      exact (mul_eq_zero.1 h0).resolve_left hs
  · have r2 : rel (X.κ e ∘ X.a) (X.κ e ∘ X.b) = 1 := by
      have := ProSigmaSurfaceGroups.map_surfaceRel (X.κ e).toMonoidHom X.a X.b
      rw [r1, map_one] at this; exact this.symm
    have hk : ∀ {β : Type} (F : X.Q → β), F ∘ X.κ e ∘ X.z = F ∘ Sum.elim (X.κ e ∘ X.a) (X.κ e ∘ X.b) := by
      intro β F; funext i; cases i <;> rfl
    rw [hk, hk, hk, form _ _ r2, hz, form _ _ r1]
    ext I
    rw [MvPowerSeries.coeff_smul]
    have key : ∀ a b : Fin X.g → X.Q, MvPowerSeries.coeff I (cv (fun x y => (D x * D' y * ρ (x * y)⁻¹).trace) a b) =
        cv (fun x y => MvPowerSeries.coeff I (D x * D' y * ρ (x * y)⁻¹).trace) a b := by
      intro a b; simp only [cv, map_sum, map_sub, map_add]
    rw [key, key]
    refine hcc p X _ ?_ ?_ e
    · have h1 : ∀ k l I, Continuous fun v : X.Q × X.Q => D v.1 k l I := fun k l I => (hD.1 k l I).comp continuous_fst
      have h2 : ∀ k l I, Continuous fun v : X.Q × X.Q => D' v.2 k l I := fun k l I => (hD'.1 k l I).comp continuous_snd
      have h3 : ∀ k l I, Continuous fun v : X.Q × X.Q => ρ (v.1 * v.2)⁻¹ k l I :=
        fun k l I => (hρ k l I).1.comp (continuous_fst.mul continuous_snd).inv
      exact continuous_coeff_trace (continuous_coeff_matrix_mul (continuous_coeff_matrix_mul h1 h2) h3) I
    · intro x y z
      have := congrArg (MvPowerSeries.coeff I) (cy_trace_cup_product ρ hD.2 hD'.2 x y z)
      simpa only [map_add] using this

end ProPGrothendieck.SurfaceGroupOuterActions.B
