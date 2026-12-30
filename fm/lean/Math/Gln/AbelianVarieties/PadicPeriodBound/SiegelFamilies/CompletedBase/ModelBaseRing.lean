import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.CompletedBase.MatrixOfLift
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.CompletedBase.ConstantsAndDenominators
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Derivations.HeatEquation
import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TorsionTower.ValueHomomorphism
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.CoordinateIndependence

open Polynomial Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.K

def locS {P F : Type} [CommRing P] [CommRing F] (ψ : P →+* F) (d : P) : Subring F where
  carrier := {f | ∃ (k : ℕ) (B : P), ψ d ^ k * f = ψ B}
  mul_mem' := fun ⟨m, B, a⟩ ⟨k, D, b⟩ => ⟨m + k, B * D, by rw [map_mul, ← a, ← b]; ring⟩
  add_mem' := fun ⟨m, B, a⟩ ⟨k, D, b⟩ => ⟨m + k, B * d ^ k + d ^ m * D, by simp only [map_add, map_mul, map_pow, ← a, ← b]; ring⟩
  neg_mem' := fun ⟨m, B, a⟩ => ⟨m, -B, by rw [map_neg, ← a]; ring⟩
  one_mem' := ⟨0, 1, by simp⟩
  zero_mem' := ⟨0, 0, by simp⟩

theorem poly_mem {R S : Type} [CommRing R] [CommRing S] {n : ℕ} (ψ : (MP (Fin n) R)[X] →+* S) (U : Subring S)
    (h1 : ∀ c, ψ (C (MvPolynomial.C c)) ∈ U) (h2 : ∀ i, ψ (C (MvPolynomial.X i)) ∈ U) :
    (∀ p, ψ (C p) ∈ U) ∧ (ψ X ∈ U → ∀ B, ψ B ∈ U) := by
  have h : ∀ p, ψ (C p) ∈ U := fun p => by
    induction p using MvPolynomial.induction_on with
    | C c => exact h1 c
    | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [map_mul, map_mul]; exact mul_mem hp (h2 i)
  refine ⟨h, fun h3 B => ?_⟩
  induction B using Polynomial.induction_on' with
  | add p q a b => rw [map_add]; exact add_mem a b
  | monomial k c => rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]; exact mul_mem (h c) (pow_mem h3 k)

theorem ev_psi {R S : Type} [CommRing R] [CommRing S] (ψ : R[X] →+* S) (B : R[X]) : B.eval₂ (ψ.comp C) (ψ X) = ψ B := by
  rw [← hom_eval₂, eval₂_C_X]

theorem int_of {R S : Type} [CommRing R] [CommRing S] {n q : ℕ} [Fact q.Prime] (ψ : (MP (Fin n) R)[X] →+* S) {A u w d}
    (r : ψ A = 0) (bz : u * A + w * derivative A = C d) (un : IsUnit (ψ (C d))) (gen : ∀ x, x ∈ locS ψ (C d)) (τ : S →+* PS n q)
    (h0 : ∀ x, ‖MvPowerSeries.constantCoeff (τ x)‖ ≤ 1) (h1 : ∀ c, τ (ψ (C (MvPolynomial.C c))) ∈ IntS q n)
    (h2 : ∀ i, τ (ψ (C (MvPolynomial.X i))) ∈ IntS q n) (x) : τ x ∈ IntS q n := by
  have k : ∀ y, IsUnit y → ‖MvPowerSeries.constantCoeff (τ y)‖ = 1 := fun y hy => by
    obtain ⟨v, hv⟩ := hy.exists_right_inv
    have := congrArg (fun y => ‖MvPowerSeries.constantCoeff (τ y)‖) hv
    simp only [map_mul, map_one, norm_mul, norm_one] at this
    exact le_antisymm (h0 y) (this ▸ mul_le_of_le_one_right (norm_nonneg _) (h0 v))
  obtain ⟨p1, p2⟩ := poly_mem (τ.comp ψ) (IntS q n) h1 h2
  have e : ∀ B : (MP (Fin n) R)[X], (B.map ((τ.comp ψ).comp C)).eval (τ (ψ X)) = τ (ψ B) := fun B =>
    (eval_map _ _).trans (ev_psi (τ.comp ψ) B)
  replace p2 := p2 (hensel_int _ (A.map ((τ.comp ψ).comp C)) (fun i => by rw [coeff_map]; exact p1 _)
    ((e A).trans (by rw [r, map_zero])) (h0 _) (by
      rw [derivative_map]
      refine (congrArg (‖MvPowerSeries.constantCoeff ·‖) (e _)).trans (k _ ?_)
      rw [← bz, map_add, map_mul, r, mul_zero, zero_add, map_mul] at un
      exact isUnit_of_mul_isUnit_right un))
  obtain ⟨v, hv⟩ := un.exists_left_inv
  have hv' : τ v ∈ IntS q n := hensel_int _ ((C d * X - 1).map ((τ.comp ψ).comp C)) (fun i => by rw [coeff_map]; exact p1 _)
    (by
      rw [eval_map, eval₂_sub, eval₂_mul, eval₂_C, eval₂_X, eval₂_one, sub_eq_zero, mul_comm]
      exact (map_mul τ _ _).symm.trans (by rw [hv, map_one])) (h0 _) (by simpa using k _ un)
  obtain ⟨m, B, h⟩ := gen x
  rw [show x = v ^ m * ψ B by rw [← h, ← mul_assoc, ← mul_pow, hv, one_pow, one_mul], map_mul, map_pow]
  exact mul_mem (pow_mem hv' m) (p2 B)

variable {K₀ K : IntermediateField ℚ ℂ} {n g l b : ℕ} {Φ : Raw K₀ n g} {Z : Lin n g} {c : Fin g → ℕ}

theorem tot_onto (hS : Std Φ Z c) (h : Φ.Fam l) (τ : Φ.T) : ∃ x, ∀ i, Φ.Ψ i x τ 0 ≠ 0 := by
  obtain ⟨o, b, hb⟩ := Q.transl hS h
  obtain ⟨Θ, -, -, -, -, e⟩ := h.klein τ τ.2
  obtain ⟨i, hi⟩ : ∃ i, Φ.θ i τ 0 ≠ 0 := by simpa [e] using Θ.nz 0
  have k : ∀ i x, Φ.Ψ i x τ 0 ≠ 0 ↔ Φ.θ i τ (Φ.P τ *ᵥ x) ≠ 0 := fun i x => by simp [Raw.Ψ]
  have k' : ∀ i x, Φ.Ψ i x τ 0 ≠ 0 ↔ Φ.Ψ o (x + b i) τ 0 ≠ 0 := fun i x => by simp [hb τ τ.2 i x]
  have an : ∀ i, AnalyticOnNhd ℂ (Φ.θ i τ) Set.univ := fun i z _ => Q.function_is_analytic h τ.2 i z
  haveI : CompleteSpace (Set.univ : Set (Fin g → ℂ)) := isClosed_univ.completeSpace_coe
  haveI : Nonempty (Set.univ : Set (Fin g → ℂ)) := ⟨⟨0, trivial⟩⟩
  obtain ⟨v, hv⟩ := (dense_iInter_of_isOpen (fun i => open_ne (an i)) fun j => dense_ne isOpen_univ isPreconnected_univ (an j)
    ⟨_, trivial, (k j (0 + b i - b j)).1 ((k' _ _).2 (by rw [sub_add_cancel, ← k', k]; simpa using hi))⟩).nonempty
  obtain ⟨x, hx⟩ := Q.onto h τ.2 v
  exact ⟨rc x, fun i => (k i _).2 (by rw [hx]; exact Set.mem_iInter.1 hv i)⟩

theorem taylorSeries_derivative_eq_pderiv (h : Φ.Fam l) (z : Φ.T) {q : ℕ} [Fact q.Prime] (j : ℂ →+* ℂ_[q]) (ν) (f : AnalyticFunctionRing h) :
    MvPowerSeries.pderiv (R := ℂ_[q]) ν (MvPowerSeries.map j (serHom h z f))
      = MvPowerSeries.map j (serHom h z ⟨_, coordDeriv_mem_analyticSubring h (Finsupp.single ν 1) f.2⟩) := by
  ext β
  have := congrFun (coordinateDeriv_coordinateDeriv h β (Finsupp.single ν 1) f.2) z
  rw [coordDeriv_eq_factorial_mul_coeff, coordDeriv_eq_factorial_mul_coeff, Nat.cast_prod, Nat.cast_prod, prod_factorial_add_single] at this
  rw [MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_map, MvPowerSeries.coeff_map, ← map_natCast j, ← map_one j, ← map_add, ← map_mul]
  refine congrArg j (mul_left_cancel₀ (prod_factorial_cast_ne_zero β) (Eq.trans ?_ this.symm))
  change _ * (MvPowerSeries.coeff _ (Φ.ser z (ext Φ f.1)) * _) = _
  rw [chartSeries_eq_taylorSeries]
  ring

theorem model_psi {A : Subring (Tot Φ Φ.T → ℂ)} {X : Dat A n g Φ.ι} (m : Model Φ Φ.T (IntegersAwayFrom₂ K b) id A X) (h : Φ.Fam l)
    (o : IntegersAwayFrom₂ K₀ Φ.b ≤ IntegersAwayFrom₂ K b) : ∃ ψ : (MP (Fin n) (IntegersAwayFrom₂ K b))[X] →+* X.L, (∀ B w, (ψ B).1.1 w = ev (Φ.y w.1.1) (Φ.a w.1.1) B) ∧
      IsUnit (ψ (C (MvPolynomial.map (Subring.inclusion o) Φ.d))) ∧ ∀ x, x ∈ locS ψ (C (MvPolynomial.map (Subring.inclusion o) Φ.d)) := by
  let p : (MP (Fin n) (IntegersAwayFrom₂ K b))[X] →+* (Tot Φ Φ.T → ℂ) := Pi.ringHom fun w => ev (Φ.y w.1.1) (Φ.a w.1.1)
  have pc : ∀ c, p (C (MvPolynomial.C c)) = fun _ => c.1 := fun c => funext fun w => (ev_C _ _ _).trans (MvPolynomial.aeval_C _ _)
  have py : ∀ i, p (C (MvPolynomial.X i)) = fun w => Φ.y w.1.1 i := fun i => funext fun w =>
    (ev_C _ _ _).trans (MvPolynomial.aeval_X _ _)
  have pa : p Polynomial.X = fun w => Φ.a w.1.1 := funext fun w => eval₂_X _ _
  have pd : p (C (MvPolynomial.map (Subring.inclusion o) Φ.d)) * (fun w => (MvPolynomial.aeval (Φ.y w.1.1) Φ.d)⁻¹) = 1 :=
    _root_.funext fun w => by
      change ev _ _ _ * _ = (1 : ℂ)
      rw [ev_C, aeval_incl]; exact mul_inv_cancel₀ (h.dom.2.2 _ w.2.1)
  have r : ∀ f ∈ Φ.Reg, (fun w : Tot Φ Φ.T => f w.1.1) ∈ X.L.map A.subtype := fun f hf =>
    m.L_eq ▸ Subring.subset_closure (.inr ⟨f, hf, rfl⟩)
  have mem := (poly_mem p (X.L.map A.subtype) (fun c => m.L_eq ▸ Subring.subset_closure (.inl ⟨c, c.2, pc c⟩))
    fun i => py i ▸ r (fun τ => Φ.y τ i) (Algebra.subset_adjoin (.inr (.inr ⟨i, rfl⟩)))).2 (pa ▸ r _ (Algebra.subset_adjoin (.inl rfl)))
  let e := X.L.equivMapOfInjective A.subtype Subtype.val_injective
  let ψ := e.symm.toRingHom.comp (p.codRestrict _ mem)
  have hψ : ∀ B, (ψ B).1.1 = p B := fun B => congrArg Subtype.val (e.apply_symm_apply _)
  have z : ∀ B, p B ∈ locS p (C (MvPolynomial.map (Subring.inclusion o) Φ.d)) := fun B => ⟨0, B, by simp⟩
  refine ⟨ψ, fun B => congrFun (hψ B), ?_, fun x => ?_⟩
  · obtain ⟨v, hv, e⟩ := r (fun τ => (MvPolynomial.aeval (Φ.y τ) Φ.d)⁻¹) (Algebra.subset_adjoin (.inr (.inl rfl)))
    refine IsUnit.of_mul_eq_one ⟨v, hv⟩ (Subtype.ext (Subtype.ext (Eq.trans ?_ pd)))
    rw [← hψ, ← e]; rfl
  · have : X.L.map A.subtype ≤ locS p (C (MvPolynomial.map (Subring.inclusion o) Φ.d)) := m.L_eq ▸ Subring.closure_le.2 (by
      rintro _ (⟨c, hc, rfl⟩ | ⟨f, hf, rfl⟩)
      · exact pc ⟨c, hc⟩ ▸ z _
      induction hf using Algebra.adjoin_induction with
      | mem f hf =>
        rcases hf with rfl | rfl | ⟨i, rfl⟩
        exacts [pa ▸ z _, ⟨1, 1, by rw [pow_one, map_one]; exact pd⟩, py i ▸ z _]
      | algebraMap c => have := z (C (MvPolynomial.C ⟨c, o c.2⟩)); rw [pc] at this; exact this
      | add a b _ _ ha hb => exact Subring.add_mem _ ha hb
      | mul a b _ _ ha hb => exact Subring.mul_mem _ ha hb)
    obtain ⟨k, B, e⟩ := this ⟨x, x.2, rfl⟩
    refine ⟨k, B, Subtype.ext (Subtype.ext ?_)⟩
    rw [hψ, ← e, ← hψ]; rfl

end MumfordTateTateForms.LG.LevelRing.K
