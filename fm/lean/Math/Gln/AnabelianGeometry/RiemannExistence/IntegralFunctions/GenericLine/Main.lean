import Gln.AnabelianGeometry.RiemannExistence.IntegralFunctions.GenericLine.PulledBackCoverings
import Gln.AnabelianGeometry.RiemannExistence.IntegralFunctions.GenericLine.Integrality
import Gln.AnabelianGeometry.RiemannExistence.IntegralFunctions.Extension
import Gln.AnabelianGeometry.RiemannExistence.IntegralFunctions.FibreCardinality
import Gln.AnabelianGeometry.RiemannExistence.OneVariableStatement

noncomputable section

namespace NonPolarizableAndCovers

open scoped Classical
open Polynomial

variable {n : ℕ}

def A5σ (x w : Fin (n + 1) → ℂ) : Fin n → ℂ := fun i => (w i.succ - x i.succ) / (w 0 - x 0)

theorem continuousOn_lineSlope (x : Fin (n + 1) → ℂ) : ContinuousOn (A5σ x) {w | w 0 ≠ x 0} :=
  continuousOn_pi.2 (fun i => ContinuousOn.div ((continuous_apply _).sub continuous_const).continuousOn
    ((continuous_apply _).sub continuous_const).continuousOn (fun w hw => sub_ne_zero.2 hw))

theorem linePoint_lineSlope (x w : Fin (n + 1) → ℂ) (hw : w 0 ≠ x 0) : A5ℓ x (A5σ x w) (w 0 - x 0) = w := by
  have hu : w 0 - x 0 ≠ 0 := sub_ne_zero.2 hw
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [A5ℓ]
  · simp only [A5ℓ, Fin.cons_succ, A5σ]; field_simp; ring

theorem linePoint_zero_coord (x : Fin (n + 1) → ℂ) (σ : Fin n → ℂ) (z : ℂ) : A5ℓ x σ z 0 - x 0 = z := by
  simp [A5ℓ]

theorem lineSlope_linePoint (x : Fin (n + 1) → ℂ) (σ : Fin n → ℂ) {z : ℂ} (hz : z ≠ 0) : A5σ x (A5ℓ x σ z) = σ := by
  funext i; simp only [A5σ, linePoint_zero_coord]; simp only [A5ℓ, Fin.cons_succ]; field_simp; ring

theorem exists_eval_lineSlope_eq_div_pow (x : Fin (n + 1) → ℂ) (m : MvPolynomial (Fin n) ℂ) :
    ∃ (mh : MvPolynomial (Fin (n + 1)) ℂ) (N : ℕ), ∀ w, w 0 ≠ x 0 →
      MvPolynomial.eval (A5σ x w) m = MvPolynomial.eval w mh / (w 0 - x 0) ^ N := by
  induction m using MvPolynomial.induction_on with
  | C a => exact ⟨MvPolynomial.C a, 0, fun w _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨P, N, hP⟩ := hp
    obtain ⟨Q, M, hQ⟩ := hq
    refine ⟨P * (MvPolynomial.X 0 - MvPolynomial.C (x 0)) ^ M + Q * (MvPolynomial.X 0 - MvPolynomial.C (x 0)) ^ N,
      N + M, fun w hw => ?_⟩
    have hu : w 0 - x 0 ≠ 0 := sub_ne_zero.2 hw
    rw [map_add, hP w hw, hQ w hw]; simp only [map_add, map_mul, map_pow, map_sub, MvPolynomial.eval_X,
      MvPolynomial.eval_C]
    field_simp; ring
  | mul_X p i hp =>
    obtain ⟨P, N, hP⟩ := hp
    refine ⟨P * (MvPolynomial.X i.succ - MvPolynomial.C (x i.succ)), N + 1, fun w hw => ?_⟩
    have hu : w 0 - x 0 ≠ 0 := sub_ne_zero.2 hw
    rw [map_mul, hP w hw, MvPolynomial.eval_X]; simp only [map_mul, map_sub, MvPolynomial.eval_X,
      MvPolynomial.eval_C, A5σ]
    field_simp; ring

theorem exists_ge_eval_lineSlope_eq_div_pow (x : Fin (n + 1) → ℂ) (m : MvPolynomial (Fin n) ℂ) (M0 : ℕ) :
    ∃ (mh : MvPolynomial (Fin (n + 1)) ℂ) (N : ℕ), M0 ≤ N ∧ ∀ w, w 0 ≠ x 0 →
      MvPolynomial.eval (A5σ x w) m = MvPolynomial.eval w mh / (w 0 - x 0) ^ N := by
  obtain ⟨mh, N, h⟩ := exists_eval_lineSlope_eq_div_pow x m
  refine ⟨mh * (MvPolynomial.X 0 - MvPolynomial.C (x 0)) ^ M0, N + M0, by omega, fun w hw => ?_⟩
  have hu : w 0 - x 0 ≠ 0 := sub_ne_zero.2 hw
  rw [h w hw]; simp only [map_mul, map_pow, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
  field_simp; ring

theorem exists_polynomial_eval_linePoint (x : Fin (n + 1) → ℂ) (s : Fin n → ℂ) (q : MvPolynomial (Fin (n + 1)) ℂ) :
    ∃ g : ℂ[X], ∀ z, g.eval z = MvPolynomial.eval (A5ℓ x s z) q := by
  refine ⟨MvPolynomial.aeval (fun i => C (x i) + X * C ((Fin.cons 1 s : Fin (n + 1) → ℂ) i)) q, fun z => ?_⟩
  rw [← Polynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  have : (fun i => Polynomial.aeval z (C (x i) + X * C ((Fin.cons 1 s : Fin (n + 1) → ℂ) i))) = A5ℓ x s z := by
    funext i; simp [A5ℓ]; try ring
  rw [this]; rfl

section Line

variable (h : MvPolynomial (Fin (n + 1)) ℂ) (x : Fin (n + 1) → ℂ) (s : Fin n → ℂ)

def LineZeroSet : Set ℂ := {z | MvPolynomial.eval (A5ℓ x s z) h = 0}

def A5V : Set (NonvanishingLocus₃ h) := {w | (w : Fin (n + 1) → ℂ) = A5ℓ x s ((w : Fin (n + 1) → ℂ) 0 - x 0)}

theorem lineZeroSet_finite (hx : MvPolynomial.eval x h ≠ 0) : (LineZeroSet h x s).Finite := by
  obtain ⟨g, hg⟩ := exists_polynomial_eval_linePoint x s h
  have hg0 : g ≠ 0 := fun h0 => hx (by have := hg 0; rw [h0, eval_zero, linePoint_zero] at this; exact this.symm)
  exact (Polynomial.finite_setOf_isRoot hg0).subset (fun z hz => by
    show g.IsRoot z; rw [IsRoot, hg]; exact hz)

theorem coord_sub_notMem_lineZeroSet (w : ↑(A5V h x s)) : (w.1 : Fin (n + 1) → ℂ) 0 - x 0 ∉ LineZeroSet h x s := by
  have h1 := w.1.2
  rw [w.2] at h1
  exact h1

theorem linePoint_mem_of_base (z : Base (LineZeroSet h x s)) : (⟨A5ℓ x s z, z.2⟩ : NonvanishingLocus₃ h) ∈ A5V h x s := by
  show A5ℓ x s z = A5ℓ x s (A5ℓ x s z 0 - x 0); rw [linePoint_zero_coord]

def LineHomeomorph : ↑(A5V h x s) ≃ₜ Base (LineZeroSet h x s) where
  toFun w := ⟨(w.1 : Fin (n + 1) → ℂ) 0 - x 0, coord_sub_notMem_lineZeroSet h x s w⟩
  invFun z := ⟨⟨A5ℓ x s z, z.2⟩, linePoint_mem_of_base h x s z⟩
  left_inv w := Subtype.ext (Subtype.ext w.2.symm)
  right_inv z := Subtype.ext (linePoint_zero_coord x s z)
  continuous_toFun := Continuous.subtype_mk (((continuous_apply 0).comp
    (continuous_subtype_val.comp continuous_subtype_val)).sub continuous_const) _
  continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk
    ((continuous_linePoint x).comp (continuous_const.prodMk continuous_subtype_val)) _) _

theorem lineHomeomorph_val (w : ↑(A5V h x s)) : ((LineHomeomorph h x s w : Base (LineZeroSet h x s)) : ℂ) = (w.1 : Fin (n + 1) → ℂ) 0 - x 0 :=
  rfl

theorem lineHomeomorph_symm (z : Base (LineZeroSet h x s)) : (((LineHomeomorph h x s).symm z).1 : Fin (n + 1) → ℂ) = A5ℓ x s z := rfl

variable {Y : Type} [TopologicalSpace Y] (p : Y → NonvanishingLocus₃ h)

def CoveringOverLine : ↑(p ⁻¹' A5V h x s) → Base (LineZeroSet h x s) := LineHomeomorph h x s ∘ (A5V h x s).restrictPreimage p

theorem coveringOverLine_val (y : ↑(p ⁻¹' A5V h x s)) : ((CoveringOverLine h x s p y : Base (LineZeroSet h x s)) : ℂ) =
    (p y.1 : Fin (n + 1) → ℂ) 0 - x 0 := rfl

theorem coveringOverLine_eq (y : ↑(p ⁻¹' A5V h x s)) : (p y.1 : Fin (n + 1) → ℂ) = A5ℓ x s (CoveringOverLine h x s p y) := by
  rw [coveringOverLine_val]; exact y.2

theorem cov_coveringOverLine (hp : IsCoveringMap p) (hfin : ∀ w, (p ⁻¹' {w}).Finite) (hx : MvPolynomial.eval x h ≠ 0) :
    Cov (LineZeroSet h x s) ↑(p ⁻¹' A5V h x s) (CoveringOverLine h x s p) := by
  refine ⟨lineZeroSet_finite h x s hx, (hp.restrictPreimage _).homeomorph_comp _, fun w => ?_⟩
  refine ((hfin ((LineHomeomorph h x s).symm w).1).preimage Subtype.val_injective.injOn).subset ?_
  intro y hy
  have h1 : (A5V h x s).restrictPreimage p y = (LineHomeomorph h x s).symm w := (LineHomeomorph h x s).eq_symm_apply.2 hy
  exact congrArg Subtype.val h1

theorem card_fibre_coveringOverLine (w : Base (LineZeroSet h x s)) :
    Nat.card ↑(CoveringOverLine h x s p ⁻¹' {w}) = Nat.card ↑(p ⁻¹' {((LineHomeomorph h x s).symm w).1}) := by
  refine Nat.card_congr ⟨fun y => ⟨y.1.1, ?_⟩, fun y => ⟨⟨y.1, ?_⟩, ?_⟩, fun y => rfl, fun y => rfl⟩
  · have h1 : (A5V h x s).restrictPreimage p y.1 = (LineHomeomorph h x s).symm w := (LineHomeomorph h x s).eq_symm_apply.2 y.2
    exact congrArg Subtype.val h1
  · show p y.1 ∈ A5V h x s
    rw [show p y.1 = ((LineHomeomorph h x s).symm w).1 from y.2]; exact ((LineHomeomorph h x s).symm w).2
  · show LineHomeomorph h x s ((A5V h x s).restrictPreimage p ⟨y.1, _⟩) = w
    apply (LineHomeomorph h x s).symm.injective
    rw [Homeomorph.symm_apply_apply]; exact Subtype.ext y.2

end Line

def FibreLabelling {m : ℕ} {h : MvPolynomial (Fin m) ℂ} {Y : Type} (p : Y → NonvanishingLocus₃ h) (hfin : ∀ w, (p ⁻¹' {w}).Finite)
    (y : Y) : ℕ :=
  haveI := (hfin (p y)).to_subtype
  ((Finite.equivFin (p ⁻¹' {p y})) ⟨y, rfl⟩ : ℕ) + 1

theorem fibreLabelling_eq {m : ℕ} {h : MvPolynomial (Fin m) ℂ} {Y : Type} (p : Y → NonvanishingLocus₃ h)
    (hfin : ∀ w, (p ⁻¹' {w}).Finite) (w : NonvanishingLocus₃ h) (y : Y) (hy : p y = w) :
    haveI := (hfin w).to_subtype
    FibreLabelling p hfin y = ((Finite.equivFin (p ⁻¹' {w})) ⟨y, hy⟩ : ℕ) + 1 := by
  subst hy; rfl

theorem fibreLabelling_inj {m : ℕ} {h : MvPolynomial (Fin m) ℂ} {Y : Type} (p : Y → NonvanishingLocus₃ h)
    (hfin : ∀ w, (p ⁻¹' {w}).Finite) {y y' : Y} (hpp : p y = p y') (hl : FibreLabelling p hfin y = FibreLabelling p hfin y') :
    y = y' := by
  haveI := (hfin (p y')).to_subtype
  rw [fibreLabelling_eq p hfin (p y') y hpp, fibreLabelling_eq p hfin (p y') y' rfl] at hl
  have := (Finite.equivFin (p ⁻¹' {p y'})).injective (Fin.ext (Nat.add_right_cancel hl))
  exact congrArg Subtype.val this

theorem monicOfCoeffs_coeff_eq {R : Type*} [CommRing R] {d : ℕ} {q : R[X]} (hq : q.Monic) (hd : q.natDegree = d) :
    MonicOfCoeffs₂ (fun j : Fin d => q.coeff j) = q := by
  subst hd; exact (eq_monicOfCoeffs_of_monic hq).symm

def FinsetCharPoly {T : Type} (f : T → ℂ) (S : Finset T) : ℂ[X] := (S.val.map (fun y => X - C (f y))).prod

theorem finsetCharPoly_monic {T : Type} (f : T → ℂ) (S : Finset T) : (FinsetCharPoly f S).Monic :=
  monic_multiset_prod_of_monic _ _ (fun y _ => monic_X_sub_C (f y))

theorem map_X_sub_C_eq_map_map {T : Type} (f : T → ℂ) (S : Finset T) :
    S.val.map (fun y => X - C (f y)) = (S.val.map f).map (fun a => X - C a) := by
  rw [Multiset.map_map]; rfl

theorem finsetCharPoly_natDegree {T : Type} (f : T → ℂ) (S : Finset T) : (FinsetCharPoly f S).natDegree = S.card := by
  rw [FinsetCharPoly, map_X_sub_C_eq_map_map, natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map, Finset.card_val]

theorem finsetCharPoly_eval_eq_zero {T : Type} (f : T → ℂ) (S : Finset T) {y : T} (hy : y ∈ S) : (FinsetCharPoly f S).eval (f y) = 0 := by
  rw [FinsetCharPoly, eval_multiset_prod]
  refine Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨X - C (f y), Multiset.mem_map.2 ⟨y, hy, rfl⟩, ?_⟩)
  simp

theorem finsetCharPoly_discr_ne_zero {T : Type} (f : T → ℂ) (S : Finset T) (hf : Set.InjOn f S) (hS : 0 < S.card) :
    (MonicOfCoeffs₂ (fun j : Fin S.card => (FinsetCharPoly f S).coeff j)).discr ≠ 0 := by
  rw [monicOfCoeffs_coeff_eq (finsetCharPoly_monic f S) (finsetCharPoly_natDegree f S)]
  have hroots : (FinsetCharPoly f S).roots = S.val.map f := by
    rw [FinsetCharPoly, map_X_sub_C_eq_map_map, roots_multiset_prod_X_sub_C]
  have hnd : (FinsetCharPoly f S).roots.Nodup := by
    rw [hroots]; exact Multiset.Nodup.map_on (fun a ha b hb hab => hf ha hb hab) S.nodup
  have hsep : (FinsetCharPoly f S).Separable :=
    (nodup_roots_iff_of_splits (finsetCharPoly_monic f S).ne_zero (IsAlgClosed.splits _)).1 hnd
  have hres := resultant_ne_zero _ _ hsep
  rw [natDegree_derivative, finsetCharPoly_natDegree] at hres
  have h2 : 0 < (FinsetCharPoly f S).degree := by
    rw [degree_eq_natDegree (finsetCharPoly_monic f S).ne_zero, finsetCharPoly_natDegree]; exact_mod_cast hS
  have h3 := resultant_deriv h2
  rw [finsetCharPoly_natDegree, (finsetCharPoly_monic f S).leadingCoeff, mul_one] at h3
  intro h0; apply hres; rw [h3, h0, mul_zero]

theorem finsetCharPoly_discr_ne_zero_of_card_eq {T : Type} (f : T → ℂ) (S : Finset T) (hf : Set.InjOn f S) {d : ℕ} (hd : S.card = d)
    (hS : 0 < d) : (MonicOfCoeffs₂ (fun j : Fin d => (FinsetCharPoly f S).coeff j)).discr ≠ 0 := by
  subst hd; exact finsetCharPoly_discr_ne_zero f S hf hS

theorem finsetCharPoly_natCast {T : Type} (g : T → ℕ) (S : Finset T) :
    FinsetCharPoly (fun y => ((g y : ℕ) : ℂ)) S = ((S.val.map (fun y => X - C ((g y : ℤ)))).prod).map (Int.castRingHom ℂ) := by
  rw [FinsetCharPoly, Polynomial.map_multiset_prod, Multiset.map_map]
  congr 1; refine Multiset.map_congr rfl (fun y _ => ?_)
  simp

theorem exists_function_eq_fibreLabelling (hP8 : P8P) (h : MvPolynomial (Fin (n + 1)) ℂ) {Y : Type} [TopologicalSpace Y]
    (p : Y → NonvanishingLocus₃ h) (hp : IsCoveringMap p) (hfin : ∀ w, (p ⁻¹' {w}).Finite) (x : Fin (n + 1) → ℂ)
    (hx : MvPolynomial.eval x h ≠ 0) (s : Fin n → ℂ) (k : Subfield ℂ) (hY : Nonempty Y) (Z : Finset ℂ) :
    ∃ (d D : ℕ) (c : Fin d → ℕ → ℂ) (f : ↑(p ⁻¹' A5V h x s) → ℂ), 0 < d ∧ Continuous f ∧
      (∀ j, c j 0 ∈ k) ∧ (MonicOfCoeffs₂ (fun j => c j 0)).discr ≠ 0 ∧
      (∀ y, (MonicOfCoeffs₂ (fun j => ∑ l ∈ Finset.range (D + 1),
        c j l * ((CoveringOverLine h x s p y : Base (LineZeroSet h x s)) : ℂ) ^ l)).eval (f y) = 0) ∧
      (∀ y, ((CoveringOverLine h x s p y : Base (LineZeroSet h x s)) : ℂ) ∈ insert 0 Z → f y = (FibreLabelling p hfin y.1 : ℂ)) := by
  have hcov := cov_coveringOverLine h x s p hp hfin hx
  obtain ⟨f, hfc, hfZ, a, ha⟩ := hP8 (CoveringOverLine h x s p) hcov (insert 0 Z) (fun y => (FibreLabelling p hfin y.1 : ℂ))
  obtain ⟨d, hd⟩ := fibreCard_const h p hp
  have hcard : ∀ w : Base (LineZeroSet h x s), (hcov.fib w).toFinset.card = d := by
    intro w
    rw [← Nat.card_eq_card_finite_toFinset (hcov.fib w), card_fibre_coveringOverLine, hd]
  have hdpos : 0 < d := by
    obtain ⟨y⟩ := hY
    haveI := (hfin (p y)).to_subtype
    haveI : Nonempty ↑(p ⁻¹' {p y}) := ⟨⟨y, rfl⟩⟩
    rw [← hd (p y)]; exact Nat.card_pos
  set D := (Finset.univ : Finset (Fin d)).sup (fun j => (a j).natDegree)
  have hev : ∀ (j : Fin d) (z : ℂ), (a j).eval z = ∑ l ∈ Finset.range (D + 1), (a j).coeff l * z ^ l := by
    intro j z
    exact eval_eq_sum_range' (Nat.lt_succ_of_le (Finset.le_sup (f := fun j : Fin d => (a j).natDegree)
      (Finset.mem_univ j))) z
  have hchi : ∀ w : Base (LineZeroSet h x s),
      MonicOfCoeffs₂ (fun j : Fin d => (a j).eval (w : ℂ)) = FinsetCharPoly f (hcov.fib w).toFinset := by
    intro w
    rw [← monicOfCoeffs_coeff_eq (finsetCharPoly_monic f _) ((finsetCharPoly_natDegree f _).trans (hcard w))]
    congr 1; funext j; exact (ha w j).symm
  have h0SL : (0 : ℂ) ∉ LineZeroSet h x s := by
    show ¬ (MvPolynomial.eval (A5ℓ x s 0) h = 0); rw [linePoint_zero]; exact hx
  set w0 : Base (LineZeroSet h x s) := ⟨0, h0SL⟩
  have hS0 : ∀ y ∈ (hcov.fib w0).toFinset, f y = (FibreLabelling p hfin y.1 : ℂ) := by
    intro y hy
    have hy' : CoveringOverLine h x s p y = w0 := ((hcov.fib w0).mem_toFinset).1 hy
    exact hfZ y (by rw [hy']; exact Finset.mem_insert_self 0 Z)
  have hchi0 : FinsetCharPoly f (hcov.fib w0).toFinset = FinsetCharPoly (fun y => ((FibreLabelling p hfin y.1 : ℕ) : ℂ)) (hcov.fib w0).toFinset := by
    unfold FinsetCharPoly; congr 1; exact Multiset.map_congr rfl (fun y hy => by rw [hS0 y hy])
  have hyp373 : ∀ j : Fin d, (a j).coeff 0 = (FinsetCharPoly f (hcov.fib w0).toFinset).coeff j := by
    intro j; rw [coeff_zero_eq_eval_zero]; exact (ha w0 j).symm
  refine ⟨d, D, fun j l => (a j).coeff l, f, hdpos, hfc, fun j => ?_, ?_, fun y => ?_, hfZ⟩
  · show (a j).coeff 0 ∈ k
    rw [hyp373, hchi0, finsetCharPoly_natCast, coeff_map, eq_intCast]
    exact intCast_mem k _
  · have : (fun j : Fin d => (a j).coeff 0) = fun j : Fin d => (FinsetCharPoly f (hcov.fib w0).toFinset).coeff j :=
      funext hyp373
    simp only [this]
    refine finsetCharPoly_discr_ne_zero_of_card_eq f _ (fun y hy y' hy' hyy => ?_) (hcard w0) hdpos
    rw [hS0 y hy, hS0 y' hy'] at hyy
    have hp1 : CoveringOverLine h x s p y = w0 := ((hcov.fib w0).mem_toFinset).1 hy
    have hp2 : CoveringOverLine h x s p y' = w0 := ((hcov.fib w0).mem_toFinset).1 hy'
    have hpp : p y.1 = p y'.1 := Subtype.ext (by rw [coveringOverLine_eq, coveringOverLine_eq, hp1, hp2])
    exact Subtype.ext (fibreLabelling_inj p hfin hpp (Nat.cast_injective hyy))
  · have : (fun j : Fin d => ∑ l ∈ Finset.range (D + 1), (a j).coeff l * ((CoveringOverLine h x s p y : Base (LineZeroSet h x s)) : ℂ) ^ l) =
        fun j : Fin d => (a j).eval ((CoveringOverLine h x s p y : Base (LineZeroSet h x s)) : ℂ) := funext fun j => (hev j _).symm
    rw [this, hchi]
    exact finsetCharPoly_eval_eq_zero f _ (((hcov.fib _).mem_toFinset).2 rfl)

theorem eval_lineSlope_eq_div_pow_of_le (x : Fin (n + 1) → ℂ) (m : MvPolynomial (Fin n) ℂ) (mh : MvPolynomial (Fin (n + 1)) ℂ)
    (N : ℕ) (hm : ∀ w, w 0 ≠ x 0 → MvPolynomial.eval (A5σ x w) m = MvPolynomial.eval w mh / (w 0 - x 0) ^ N)
    (M : ℕ) (hNM : N ≤ M) : ∀ w, w 0 ≠ x 0 → MvPolynomial.eval (A5σ x w) m =
      MvPolynomial.eval w (mh * (MvPolynomial.X 0 - MvPolynomial.C (x 0)) ^ (M - N)) / (w 0 - x 0) ^ M := by
  intro w hw
  have hu : w 0 - x 0 ≠ 0 := sub_ne_zero.2 hw
  rw [hm w hw]; simp only [map_mul, map_pow, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
  rw [show M = N + (M - N) by omega, pow_add]; field_simp
  congr 1; congr 1; omega

theorem genericLineReduction_proof : GenericLineReduction := by
  intro hP8 n h hh Y _ p hp hfin x k hxk hhk s hs hs' Z hZ0 hZU
  set x0 : Fin (n + 1) → ℂ := (x : Fin (n + 1) → ℂ) with hyp514
  rcases isEmpty_or_nonempty Y with hY | hY
  · exact ⟨fun _ => 0, ⟨continuous_const, 1, 0, fun _ => 0, fun t => isEmptyElim t⟩, fun _ _ y => isEmptyElim y⟩
  have hx : MvPolynomial.eval x0 h ≠ 0 := x.2
  obtain ⟨d, D, c, f, hd, hfc, hc0, hsep, hroot, hfZ⟩ := exists_function_eq_fibreLabelling hP8 h p hp hfin x0 hx s k hY Z
  obtain ⟨δ, e, a, Qc, HA, HB, G, K, θ, hδs, he, hθ, hcs, hS, hSτ⟩ :=
    exists_spreading_out hs hs' h hhk x0 hxk hx hd D c hc0 hsep
  let U : A5Data n d D h x0 (fun j => c j 0) := ⟨δ, e, a, Qc, HA, HB, G, K, he, fun σ hσ => (hS σ hσ).1,
    fun σ hσ => (hS σ hσ).2.1, fun σ hσ => (hS σ hσ).2.2, fun σ hσ τ hτ => (hSτ σ hσ τ hτ).1,
    fun σ hσ τ hτ => (hSτ σ hσ τ hτ).2⟩
  have hθ' : (U.SpecialisedPolynomial s).eval θ = 0 := hθ
  have hδs' : MvPolynomial.eval s U.δ ≠ 0 := hδs
  set R0 := (U.SpecialisedPolynomial s).roots.toFinset.erase θ
  let gs : ℂ[X] := C (∏ τ ∈ R0, (θ - τ))⁻¹ * ∏ τ ∈ R0, (X - C τ)
  have hg1 : gs.eval θ = 1 := by
    simp only [gs, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
    exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 (fun τ hτ => sub_ne_zero.2 (Finset.ne_of_mem_erase hτ).symm))
  have hg0 : ∀ τ, (U.SpecialisedPolynomial s).eval τ = 0 → τ ≠ θ → gs.eval τ = 0 := by
    intro τ hτ hne
    simp only [gs, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
    rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hne, Multiset.mem_toFinset.2 ((mem_roots (U.Qf_ne_zero s)).2 hτ)⟩)
      (sub_self τ), mul_zero]
  have hVmem : ∀ t : U.PulledBackCovering p, t.1.1.1.1 = s → p t.1.2 ∈ A5V h x0 s := by
    intro t ht
    show (p t.1.2 : Fin (n + 1) → ℂ) = A5ℓ x0 s ((p t.1.2 : Fin (n + 1) → ℂ) 0 - x0 0)
    rw [← t.2]
    show A5ℓ x0 t.1.1.1.1 t.1.1.1.2 = A5ℓ x0 s (A5ℓ x0 t.1.1.1.1 t.1.1.1.2 0 - x0 0)
    rw [linePoint_zero_coord, ht]
  let F : U.PulledBackCovering p → ℂ := fun t => if ht : p t.1.2 ∈ A5V h x0 s then f ⟨t.1.2, ht⟩ else 0
  have hFv : ∀ (t : U.PulledBackCovering p) (ht : p t.1.2 ∈ A5V h x0 s), F t = f ⟨t.1.2, ht⟩ := fun t ht => dif_pos ht
  have hpLt : ∀ (t : U.PulledBackCovering p) (ht : p t.1.2 ∈ A5V h x0 s), ((CoveringOverLine h x0 s p ⟨t.1.2, ht⟩ : Base (LineZeroSet h x0 s)) : ℂ) = t.1.1.1.2 := by
    intro t ht; rw [coveringOverLine_val, ← t.2]; exact linePoint_zero_coord x0 _ _
  let cf : Y → ℂ := fun y => (FibreLabelling p hfin y : ℂ)
  have hLift : U.Lift p cf s θ F := by
    refine ⟨?_, fun t ht => ?_, fun t ht hz => ?_⟩
    · rw [continuousOn_iff_continuous_restrict]
      show Continuous (fun t : {t : U.PulledBackCovering p | t.1.1.1.1 = s} => F t.1)
      have : (fun t : {t : U.PulledBackCovering p | t.1.1.1.1 = s} => F t.1) = fun t => f ⟨t.1.1.2, hVmem t.1 t.2⟩ :=
        funext fun t => hFv _ _
      rw [this]
      exact hfc.comp (Continuous.subtype_mk (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)) _)
    · rw [hFv t (hVmem t ht)]
      have h1 := hroot ⟨t.1.2, hVmem t ht⟩
      rw [hpLt] at h1
      have hPf : U.SpreadPolynomial s θ t.1.1.1.2 = MonicOfCoeffs₂ (fun j => ∑ l ∈ Finset.range (D + 1), c j l * t.1.1.1.2 ^ l) := by
        unfold A5Data.SpreadPolynomial A5Data.SpreadPolynomialCoeff; congr 1; funext j; refine Finset.sum_congr rfl (fun l hl => ?_)
        rw [show MvPolynomial.eval (Fin.cons θ s) (U.G j l) / MvPolynomial.eval s U.δ ^ U.K j l = c j l from
          hcs j l (by rw [Finset.mem_range] at hl; omega)]
      rw [hPf]; exact h1
    · rw [hFv t (hVmem t ht)]
      exact hfZ _ (by rw [hpLt, hz]; exact Finset.mem_insert_self 0 Z)
  set u0 : MvPolynomial (Fin (n + 1)) ℂ := MvPolynomial.X 0 - MvPolynomial.C (x0 0) with hu0
  have hu0e : ∀ w : Fin (n + 1) → ℂ, MvPolynomial.eval w u0 = w 0 - x0 0 := fun w => by simp [hu0]
  obtain ⟨δh, Nδ, hδh⟩ := exists_eval_lineSlope_eq_div_pow x0 U.δ
  obtain ⟨HBh, NB, hHBh⟩ := exists_eval_lineSlope_eq_div_pow x0 U.HB
  choose HAh NA hHAh using fun i : Fin U.a => exists_eval_lineSlope_eq_div_pow x0 (U.HA i)
  set M := NB + ∑ i, NA i with hMdef
  have hNBM : NB ≤ M := Nat.le_add_right _ _
  have hNAM : ∀ i, NA i ≤ M := fun i =>
    le_add_left (Finset.single_le_sum (fun j _ => Nat.zero_le (NA j)) (Finset.mem_univ i))
  have hHB' := eval_lineSlope_eq_div_pow_of_le x0 U.HB HBh NB hHBh M hNBM
  have hHA' := fun i => eval_lineSlope_eq_div_pow_of_le x0 (U.HA i) (HAh i) (NA i) (hHAh i) M (hNAM i)
  set HB' := HBh * u0 ^ (M - NB) with hHB'def
  set HA' := fun i => HAh i * u0 ^ (M - NA i) with hHA'def
  set ηh : MvPolynomial (Fin (n + 1)) ℂ := HB' * u0 ^ U.a + ∑ i : Fin U.a, HA' i * u0 ^ (i : ℕ) with hηhdef
  have hηrel : ∀ w : Fin (n + 1) → ℂ, w 0 ≠ x0 0 → MvPolynomial.eval (A5σ x0 w) U.HB ≠ 0 →
      (U.ηf (A5σ x0 w)).eval (w 0 - x0 0) * (MvPolynomial.eval (A5σ x0 w) U.HB * (w 0 - x0 0) ^ M) =
        MvPolynomial.eval w ηh := by
    intro w hw hB
    have hu : w 0 - x0 0 ≠ 0 := sub_ne_zero.2 hw
    have e1 : MvPolynomial.eval w HB' = MvPolynomial.eval (A5σ x0 w) U.HB * (w 0 - x0 0) ^ M := by
      rw [hHB' w hw]; field_simp
    have e2 : ∀ i, MvPolynomial.eval w (HA' i) = MvPolynomial.eval (A5σ x0 w) (U.HA i) * (w 0 - x0 0) ^ M :=
      fun i => by rw [hHA' i w hw, div_mul_cancel₀ _ (pow_ne_zero _ hu)]
    rw [A5Data.ηf, monicOfCoeffs_eval, hηhdef, map_add, map_mul, map_pow, hu0e, e1, map_sum, add_mul, Finset.sum_mul]
    congr 1
    · ring
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [map_mul, map_pow, hu0e, e2 i]; field_simp
  set q := u0 * δh * ηh with hqdef
  have hq_mem : ∀ w : Fin (n + 1) → ℂ, MvPolynomial.eval w q ≠ 0 → w 0 ≠ x0 0 ∧
      MvPolynomial.eval (A5σ x0 w) U.δ ≠ 0 ∧ (U.ηf (A5σ x0 w)).eval (w 0 - x0 0) ≠ 0 := by
    intro w hw
    rw [hqdef, map_mul, map_mul] at hw
    have h1 := left_ne_zero_of_mul (left_ne_zero_of_mul hw)
    have h2 := right_ne_zero_of_mul (left_ne_zero_of_mul hw)
    have h3 := right_ne_zero_of_mul hw
    rw [hu0e] at h1
    have hw0 : w 0 ≠ x0 0 := sub_ne_zero.1 h1
    have hδσ : MvPolynomial.eval (A5σ x0 w) U.δ ≠ 0 := by
      rw [hδh w hw0]; exact div_ne_zero h2 (pow_ne_zero _ h1)
    refine ⟨hw0, hδσ, ?_⟩
    have := hηrel w hw0 (U.hB _ hδσ)
    rw [← this] at h3
    exact left_ne_zero_of_mul h3
  have hηs_ne : U.ηf s ≠ 0 := (monicOfCoeffs_monic _).ne_zero
  obtain ⟨z1, hz1⟩ := (((Polynomial.finite_setOf_isRoot hηs_ne).union (Set.finite_singleton (0 : ℂ)))).exists_notMem
  have hz10 : z1 ≠ 0 := fun h0 => hz1 (Or.inr h0)
  have hz1η : (U.ηf s).eval z1 ≠ 0 := fun h0 => hz1 (Or.inl h0)
  have hw1 : A5ℓ x0 s z1 0 ≠ x0 0 := by
    intro h0; apply hz10; have := linePoint_zero_coord x0 s z1; rw [h0, sub_self] at this; exact this.symm
  have hσ1 : A5σ x0 (A5ℓ x0 s z1) = s := lineSlope_linePoint x0 s hz10
  have hq1 : MvPolynomial.eval (A5ℓ x0 s z1) q ≠ 0 := by
    rw [hqdef, map_mul, map_mul, hu0e, linePoint_zero_coord]
    have hδw : MvPolynomial.eval (A5ℓ x0 s z1) δh ≠ 0 := by
      intro h0; apply hδs'; have := hδh _ hw1; rw [hσ1, h0, zero_div] at this; exact this
    have hηw : MvPolynomial.eval (A5ℓ x0 s z1) ηh ≠ 0 := by
      rw [← hηrel _ hw1 (by rw [hσ1]; exact U.hB s hδs'), hσ1, linePoint_zero_coord]
      exact mul_ne_zero hz1η (mul_ne_zero (U.hB s hδs') (pow_ne_zero _ hz10))
    exact mul_ne_zero (mul_ne_zero hz10 hδw) hηw
  have hq0 : q ≠ 0 := fun h0 => hq1 (by rw [h0, map_zero])
  have hE : ∀ y : {y : Y // MvPolynomial.eval (p y : Fin (n + 1) → ℂ) q ≠ 0},
      (A5σ x0 (p y.1), (p y.1 : Fin (n + 1) → ℂ) 0 - x0 0) ∈ U.ParameterSet :=
    fun y => ⟨(hq_mem _ y.2).2.1, (hq_mem _ y.2).2.2⟩
  let tY : {y : Y // MvPolynomial.eval (p y : Fin (n + 1) → ℂ) q ≠ 0} → U.PulledBackCovering p := fun y =>
    ⟨(⟨(A5σ x0 (p y.1), (p y.1 : Fin (n + 1) → ℂ) 0 - x0 0), hE y⟩, y.1),
      Subtype.ext (linePoint_lineSlope x0 _ (hq_mem _ y.2).1)⟩
  have hwc : Continuous (fun y : {y : Y // MvPolynomial.eval (p y : Fin (n + 1) → ℂ) q ≠ 0} =>
      (p y.1 : Fin (n + 1) → ℂ)) := continuous_subtype_val.comp (hp.continuous.comp continuous_subtype_val)
  have htYc : Continuous tY :=
    Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk (Continuous.prodMk
      ((continuousOn_lineSlope x0).comp_continuous hwc (fun y => (hq_mem _ y.2).1))
      (((continuous_apply 0).comp hwc).sub continuous_const)) _) continuous_subtype_val) _
  have hΦc := U.Phi_continuous p hp cf gs
  set ψ : MvPolynomial (Fin (n + 1)) ℂ →+* ({y : Y // MvPolynomial.eval (p y : Fin (n + 1) → ℂ) q ≠ 0} → ℂ) :=
    Pi.ringHom (fun y => MvPolynomial.eval (p y.1 : Fin (n + 1) → ℂ)) with hψdef
  have hψ : ∀ m (y : {y : Y // MvPolynomial.eval (p y : Fin (n + 1) → ℂ) q ≠ 0}),
      ψ m y = MvPolynomial.eval (p y.1 : Fin (n + 1) → ℂ) m := fun m y => rfl
  set Dv := ψ (u0 * δh) with hDvdef
  have hDv : ψ.IsIntegralElem Dv := RingHom.isIntegralElem_map ψ
  have hIψ : ∀ m, A5IntD ψ Dv (ψ m) := fun m => A5IntD.of_int (RingHom.isIntegralElem_map ψ)
  have hσI : ∀ i, A5IntD ψ Dv (fun y => A5σ x0 (p y.1) i) := by
    intro i
    refine ⟨1, ?_⟩
    have : Dv ^ 1 * (fun y => A5σ x0 (p y.1) i) =
        ψ (δh * (MvPolynomial.X i.succ - MvPolynomial.C (x0 i.succ))) := by
      funext y
      have hu := sub_ne_zero.2 (hq_mem _ y.2).1
      rw [pow_one, Pi.mul_apply, hDvdef, hψ, hψ, map_mul, map_mul, hu0e]
      simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, A5σ]
      field_simp
    rw [this]; exact RingHom.isIntegralElem_map ψ
  have hpolyσ : ∀ m : MvPolynomial (Fin n) ℂ, A5IntD ψ Dv (fun y => MvPolynomial.eval (A5σ x0 (p y.1)) m) := by
    intro m
    induction m using MvPolynomial.induction_on with
    | C a0 =>
      have : (fun y : {y : Y // MvPolynomial.eval (p y : Fin (n + 1) → ℂ) q ≠ 0} =>
          MvPolynomial.eval (A5σ x0 (p y.1)) (MvPolynomial.C a0)) = ψ (MvPolynomial.C a0) := by
        funext y; rw [hψ]; simp
      rw [this]; exact hIψ _
    | add p1 p2 h1 h2 =>
      have : (fun y : {y : Y // MvPolynomial.eval (p y : Fin (n + 1) → ℂ) q ≠ 0} =>
          MvPolynomial.eval (A5σ x0 (p y.1)) (p1 + p2)) = (fun y => MvPolynomial.eval (A5σ x0 (p y.1)) p1) +
          (fun y => MvPolynomial.eval (A5σ x0 (p y.1)) p2) := by funext y; simp
      rw [this]; exact h1.add hDv h2
    | mul_X p1 i h1 =>
      have : (fun y : {y : Y // MvPolynomial.eval (p y : Fin (n + 1) → ℂ) q ≠ 0} =>
          MvPolynomial.eval (A5σ x0 (p y.1)) (p1 * MvPolynomial.X i)) =
          (fun y => MvPolynomial.eval (A5σ x0 (p y.1)) p1) * (fun y => A5σ x0 (p y.1) i) := by funext y; simp
      rw [this]; exact h1.mul (hσI i)
  have hδinv : A5IntD ψ Dv (fun y => (MvPolynomial.eval (A5σ x0 (p y.1)) U.δ)⁻¹) := by
    refine ⟨1, ?_⟩
    have : Dv ^ 1 * (fun y => (MvPolynomial.eval (A5σ x0 (p y.1)) U.δ)⁻¹) = ψ (u0 ^ (Nδ + 1)) := by
      funext y
      have hw0 := (hq_mem _ y.2).1
      have hu := sub_ne_zero.2 hw0
      have hδh0 : MvPolynomial.eval (p y.1 : Fin (n + 1) → ℂ) δh ≠ 0 := by
        intro h0; apply (hq_mem _ y.2).2.1; rw [hδh _ hw0, h0, zero_div]
      rw [pow_one, Pi.mul_apply, hDvdef, hψ, hψ, map_mul, map_pow, hu0e, hδh _ hw0]
      field_simp
      ring
    rw [this]; exact RingHom.isIntegralElem_map ψ
  have hzI : A5IntD ψ Dv (fun y => (p y.1 : Fin (n + 1) → ℂ) 0 - x0 0) := by
    have : (fun y : {y : Y // MvPolynomial.eval (p y : Fin (n + 1) → ℂ) q ≠ 0} =>
        (p y.1 : Fin (n + 1) → ℂ) 0 - x0 0) = ψ u0 := funext fun y => by rw [hψ, hu0e]
    rw [this]; exact hIψ _
  have hQy : ∀ y : {y : Y // MvPolynomial.eval (p y : Fin (n + 1) → ℂ) q ≠ 0},
      (U.SpecialisedPolynomial (A5σ x0 (p y.1))).discr ≠ 0 := fun y => U.hQ _ (hq_mem _ y.2).2.1
  choose rt hrti hrtr using fun y : {y : Y // MvPolynomial.eval (p y : Fin (n + 1) → ℂ) q ≠ 0} =>
    exists_injective_roots_of_separable (U.SpecialisedPolynomial (A5σ x0 (p y.1))) (monicOfCoeffs_monic _) (monicOfCoeffs_natDegree _) (hQy y)
  have hrtI : ∀ j, A5IntD ψ Dv (fun y => rt y j) := by
    intro j
    refine A5IntD.root hDv (fun i y => MvPolynomial.eval (A5σ x0 (p y.1)) (U.Qc i)) (fun i => hpolyσ _) _ ?_
    funext y
    have := hrtr y j
    rw [A5Data.SpecialisedPolynomial, monicOfCoeffs_eval] at this
    simpa [Finset.sum_apply, Pi.mul_apply, Pi.pow_apply] using this
  have hpolyτ : ∀ (j : Fin U.e) (G' : MvPolynomial (Fin (n + 1)) ℂ),
      A5IntD ψ Dv (fun y => MvPolynomial.eval (Fin.cons (rt y j) (A5σ x0 (p y.1))) G') := by
    intro j G'
    induction G' using MvPolynomial.induction_on with
    | C a0 =>
      have : (fun y : {y : Y // MvPolynomial.eval (p y : Fin (n + 1) → ℂ) q ≠ 0} =>
          MvPolynomial.eval (Fin.cons (rt y j) (A5σ x0 (p y.1))) (MvPolynomial.C a0)) = ψ (MvPolynomial.C a0) := by
        funext y; rw [hψ]; simp
      rw [this]; exact hIψ _
    | add p1 p2 h1 h2 =>
      have : (fun y : {y : Y // MvPolynomial.eval (p y : Fin (n + 1) → ℂ) q ≠ 0} =>
          MvPolynomial.eval (Fin.cons (rt y j) (A5σ x0 (p y.1))) (p1 + p2)) =
          (fun y => MvPolynomial.eval (Fin.cons (rt y j) (A5σ x0 (p y.1))) p1) +
          (fun y => MvPolynomial.eval (Fin.cons (rt y j) (A5σ x0 (p y.1))) p2) := by funext y; simp
      rw [this]; exact h1.add hDv h2
    | mul_X p1 i h1 =>
      have hX : A5IntD ψ Dv (fun y => (Fin.cons (rt y j) (A5σ x0 (p y.1)) : Fin (n + 1) → ℂ) i) := by
        refine Fin.cases ?_ (fun i' => ?_) i
        · simp only [Fin.cons_zero]; exact hrtI j
        · simp only [Fin.cons_succ]; exact hσI i'
      have : (fun y : {y : Y // MvPolynomial.eval (p y : Fin (n + 1) → ℂ) q ≠ 0} =>
          MvPolynomial.eval (Fin.cons (rt y j) (A5σ x0 (p y.1))) (p1 * MvPolynomial.X i)) =
          (fun y => MvPolynomial.eval (Fin.cons (rt y j) (A5σ x0 (p y.1))) p1) *
          (fun y => (Fin.cons (rt y j) (A5σ x0 (p y.1)) : Fin (n + 1) → ℂ) i) := by funext y; simp
      rw [this]; exact h1.mul hX
  have hPcI : ∀ (j : Fin U.e) (j' : Fin d),
      A5IntD ψ Dv (fun y => U.SpreadPolynomialCoeff (A5σ x0 (p y.1)) (rt y j) ((p y.1 : Fin (n + 1) → ℂ) 0 - x0 0) j') := by
    intro j j'
    have : (fun y : {y : Y // MvPolynomial.eval (p y : Fin (n + 1) → ℂ) q ≠ 0} =>
        U.SpreadPolynomialCoeff (A5σ x0 (p y.1)) (rt y j) ((p y.1 : Fin (n + 1) → ℂ) 0 - x0 0) j') =
        ∑ l ∈ Finset.range (D + 1), (fun y => MvPolynomial.eval (Fin.cons (rt y j) (A5σ x0 (p y.1))) (U.G j' l)) *
          (fun y => (MvPolynomial.eval (A5σ x0 (p y.1)) U.δ)⁻¹) ^ (U.K j' l) *
          (fun y => (p y.1 : Fin (n + 1) → ℂ) 0 - x0 0) ^ l := by
      funext y
      simp only [A5Data.SpreadPolynomialCoeff, Finset.sum_apply, Pi.mul_apply, Pi.pow_apply, div_eq_mul_inv, inv_pow]
    rw [this]
    exact A5IntD.sum hDv _ _ (fun l _ => ((hpolyτ j _).mul (hδinv.pow _)).mul (hzI.pow _))
  have hφI : ∀ j : Fin U.e, A5IntD ψ Dv (fun y => U.pinnedLift p cf (A5σ x0 (p y.1)) (rt y j) (tY y)) := by
    intro j
    refine A5IntD.root hDv (Fin.cons 0 (fun j' y => U.SpreadPolynomialCoeff (A5σ x0 (p y.1)) (rt y j)
      ((p y.1 : Fin (n + 1) → ℂ) 0 - x0 0) j')) (fun i => ?_) _ ?_
    · refine Fin.cases ?_ (fun j' => ?_) i
      · simp only [Fin.cons_zero]; exact A5IntD.of_int (RingHom.isIntegralElem_zero _)
      · simp only [Fin.cons_succ]; exact hPcI j j'
    · funext y
      set φv := U.pinnedLift p cf (A5σ x0 (p y.1)) (rt y j) (tY y) with hφv
      have key : φv * (U.SpreadPolynomial (A5σ x0 (p y.1)) (rt y j) ((p y.1 : Fin (n + 1) → ℂ) 0 - x0 0)).eval φv = 0 := by
        by_cases hI : ∃ φ, U.Lift p cf (A5σ x0 (p y.1)) (rt y j) φ
        · rw [(U.pinnedLift_lift p cf hI).2.1 (tY y) rfl, mul_zero]
        · have : φv = 0 := by rw [hφv, A5Data.pinnedLift, dif_neg hI]
          rw [this, zero_mul]
      rw [A5Data.SpreadPolynomial, monicOfCoeffs_eval, mul_add, Finset.mul_sum] at key
      simp only [Pi.add_apply, Pi.pow_apply, Finset.sum_apply, Pi.mul_apply, Pi.zero_apply, Fin.sum_univ_succ,
        Fin.cons_zero, Fin.cons_succ, zero_mul, zero_add]
      refine Eq.trans ?_ key
      congr 1
      · ring
      · refine Finset.sum_congr rfl (fun j' _ => ?_); simp only [Fin.val_succ]; ring
  have hgsI : ∀ j : Fin U.e, A5IntD ψ Dv (fun y => gs.eval (rt y j)) := by
    intro j
    have : (fun y : {y : Y // MvPolynomial.eval (p y : Fin (n + 1) → ℂ) q ≠ 0} => gs.eval (rt y j)) =
        ∑ i ∈ Finset.range (gs.natDegree + 1), ψ (MvPolynomial.C (gs.coeff i)) * (fun y => rt y j) ^ i := by
      funext y
      rw [eval_eq_sum_range, Finset.sum_apply]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Pi.mul_apply, hψ, MvPolynomial.eval_C, Pi.pow_apply]
    rw [this]
    exact A5IntD.sum hDv _ _ (fun i _ => (hIψ _).mul ((hrtI j).pow _))
  have hΦsum : (fun y => U.Phi p cf gs (tY y)) =
      ∑ j : Fin U.e, (fun y => gs.eval (rt y j)) * (fun y => U.pinnedLift p cf (A5σ x0 (p y.1)) (rt y j) (tY y)) := by
    funext y
    have himg : (U.SpecialisedPolynomial (A5σ x0 (p y.1))).roots.toFinset = Finset.univ.image (rt y) := by
      ext w
      rw [Multiset.mem_toFinset, mem_roots (U.Qf_ne_zero _), Finset.mem_image]
      constructor
      · intro hw
        obtain ⟨j, hj⟩ := root_mem_range_of_injective_roots _ (monicOfCoeffs_monic _) (monicOfCoeffs_natDegree _) _ (hrti y) (hrtr y) w hw
        exact ⟨j, Finset.mem_univ _, hj.symm⟩
      · rintro ⟨j, -, rfl⟩; exact hrtr y j
    rw [Finset.sum_apply]
    show ∑ τ ∈ (U.SpecialisedPolynomial (A5σ x0 (p y.1))).roots.toFinset, gs.eval τ * U.pinnedLift p cf (A5σ x0 (p y.1)) τ (tY y) = _
    rw [himg, Finset.sum_image (fun i _ j _ hij => hrti y hij)]
    rfl
  have hΦI : A5IntD ψ Dv (fun y => U.Phi p cf gs (tY y)) := by
    rw [hΦsum]; exact A5IntD.sum hDv _ _ (fun j _ => (hgsI j).mul (hφI j))
  obtain ⟨N0, P, hPm, hP⟩ := hΦI
  set bY := Dv ^ N0 * (fun y => U.Phi p cf gs (tY y)) with hbYdef
  have hbYv : ∀ y, bY y = MvPolynomial.eval (p y.1 : Fin (n + 1) → ℂ) (u0 * δh) ^ N0 * U.Phi p cf gs (tY y) :=
    fun y => rfl
  have hPy : ∀ y, bY y ^ P.natDegree + ∑ i : Fin P.natDegree,
      MvPolynomial.eval (p y.1 : Fin (n + 1) → ℂ) (P.coeff i) /
        MvPolynomial.eval (p y.1 : Fin (n + 1) → ℂ) h ^ 0 * bY y ^ (i : ℕ) = 0 := by
    intro y
    have h1 := congrFun hP y
    rw [hPm.as_sum, eval₂_add, eval₂_X_pow, eval₂_finset_sum] at h1
    simp only [eval₂_mul, eval₂_C, eval₂_X_pow, Pi.add_apply, Finset.sum_apply, Pi.mul_apply, Pi.pow_apply,
      Pi.zero_apply, hψ] at h1
    rw [Finset.sum_range (fun i => MvPolynomial.eval (p y.1 : Fin (n + 1) → ℂ) (P.coeff i) * bY y ^ i)] at h1
    simp only [pow_zero, div_one]
    exact h1
  let b0 : Y → ℂ := fun y => if hy : MvPolynomial.eval (p y : Fin (n + 1) → ℂ) q ≠ 0 then bY ⟨y, hy⟩ else 0
  have hb0v : ∀ y (hy : MvPolynomial.eval (p y : Fin (n + 1) → ℂ) q ≠ 0), b0 y = bY ⟨y, hy⟩ := fun y hy => dif_pos hy
  have hbYc : Continuous bY := by
    have : bY = fun y => MvPolynomial.eval (p y.1 : Fin (n + 1) → ℂ) (u0 * δh) ^ N0 * U.Phi p cf gs (tY y) :=
      funext hbYv
    rw [this]
    exact (((MvPolynomial.continuous_eval _).comp hwc).pow _).mul (hΦc.comp htYc)
  have hb0c : ContinuousOn b0 {y | MvPolynomial.eval (p y : Fin (n + 1) → ℂ) q ≠ 0} := by
    rw [continuousOn_iff_continuous_restrict]
    show Continuous (fun y : {y : Y | MvPolynomial.eval (p y : Fin (n + 1) → ℂ) q ≠ 0} => b0 y.1)
    have : (fun y : {y : Y | MvPolynomial.eval (p y : Fin (n + 1) → ℂ) q ≠ 0} => b0 y.1) = bY :=
      funext fun y => hb0v y.1 y.2
    rw [this]; exact hbYc
  have hb0i : IntegralOverLocalizationAway h (fun y : {y : Y // MvPolynomial.eval (p y : Fin (n + 1) → ℂ) q ≠ 0} =>
      (p y.1 : Fin (n + 1) → ℂ)) (fun y => b0 y.1) :=
    ⟨P.natDegree, 0, fun i => P.coeff i, fun y => by beta_reduce; rw [hb0v y.1 y.2]; exact hPy y⟩
  obtain ⟨b', hb'B, hb'eq⟩ := extend h p hp hfin q hq0 b0 hb0c hb0i
  obtain ⟨gq, hgq⟩ := exists_polynomial_eval_linePoint x0 s q
  have hgq0 : gq ≠ 0 := fun h0 => hq1 (by rw [← hgq, h0, eval_zero])
  have hdenseC : Dense {z : ℂ | gq.eval z ≠ 0} := by
    have h2 : {z : ℂ | gq.eval z ≠ 0} = {z | gq.IsRoot z}ᶜ := by ext z; simp [IsRoot]
    rw [h2]; exact (Polynomial.finite_setOf_isRoot hgq0).countable.dense_compl ℝ
  have hSLopen : IsOpen {z : ℂ | z ∉ LineZeroSet h x0 s} := (lineZeroSet_finite h x0 s hx).isClosed.isOpen_compl
  have hdense1 : Dense {w : Base (LineZeroSet h x0 s) | gq.eval (w : ℂ) ≠ 0} :=
    hdenseC.preimage hSLopen.isOpenMap_subtype_val
  have hcovL := cov_coveringOverLine h x0 s p hp hfin hx
  have hset : {yL : ↑(p ⁻¹' A5V h x0 s) | MvPolynomial.eval (p yL.1 : Fin (n + 1) → ℂ) q ≠ 0} =
      CoveringOverLine h x0 s p ⁻¹' {w | gq.eval (w : ℂ) ≠ 0} := by
    ext yL; simp only [Set.mem_setOf_eq, Set.mem_preimage]; rw [hgq, ← coveringOverLine_eq]
  have hdense : Dense {yL : ↑(p ⁻¹' A5V h x0 s) | MvPolynomial.eval (p yL.1 : Fin (n + 1) → ℂ) q ≠ 0} := by
    rw [hset]; exact hdense1.preimage hcovL.cov.isLocalHomeomorph.isOpenMap
  have hbL : (fun yL : ↑(p ⁻¹' A5V h x0 s) => b' yL.1) =
      fun yL => MvPolynomial.eval (p yL.1 : Fin (n + 1) → ℂ) (u0 * δh) ^ N0 * f yL := by
    refine Continuous.ext_on hdense (hb'B.1.comp continuous_subtype_val)
      ((((MvPolynomial.continuous_eval _).comp (continuous_subtype_val.comp
        (hp.continuous.comp continuous_subtype_val))).pow _).mul hfc) ?_
    intro yL hyL
    show b' yL.1 = MvPolynomial.eval (p yL.1 : Fin (n + 1) → ℂ) (u0 * δh) ^ N0 * f yL
    rw [hb'eq yL.1 hyL, hb0v yL.1 hyL, hbYv]
    congr 1
    have hz0 : ((CoveringOverLine h x0 s p yL : Base (LineZeroSet h x0 s)) : ℂ) ≠ 0 := by
      rw [coveringOverLine_val]; exact sub_ne_zero.2 (hq_mem _ hyL).1
    have hslice : (tY ⟨yL.1, hyL⟩).1.1.1.1 = s := by
      show A5σ x0 (p yL.1) = s
      rw [coveringOverLine_eq]; exact lineSlope_linePoint x0 s hz0
    rw [U.Phi_eq p hp cf gs hδs' hθ' hLift hg1 hg0 _ hslice, hFv _ (hVmem _ hslice)]
  refine ⟨b', hb'B, fun z hz y y' hy hy' hbb => ?_⟩
  have hz0 : z ≠ 0 := fun h0 => hZ0 (h0 ▸ hz)
  have hyV : ∀ {y : Y}, (p y : Fin (n + 1) → ℂ) = A5ℓ x0 s z → p y ∈ A5V h x0 s := by
    intro y hy
    show (p y : Fin (n + 1) → ℂ) = A5ℓ x0 s ((p y : Fin (n + 1) → ℂ) 0 - x0 0)
    rw [hy, linePoint_zero_coord]
  have hy1 : (p y : Fin (n + 1) → ℂ) = A5ℓ x0 s z := hy
  have hy2 : (p y' : Fin (n + 1) → ℂ) = A5ℓ x0 s z := hy'
  have e1 := congrFun hbL ⟨y, hyV hy1⟩
  have e2 := congrFun hbL ⟨y', hyV hy2⟩
  simp only at e1 e2
  have hwz : A5ℓ x0 s z 0 ≠ x0 0 := by
    intro h0; apply hz0; have := linePoint_zero_coord x0 s z; rw [h0, sub_self] at this; exact this.symm
  have hKw : MvPolynomial.eval (A5ℓ x0 s z) (u0 * δh) ≠ 0 := by
    rw [map_mul, hu0e, linePoint_zero_coord]
    refine mul_ne_zero hz0 (fun h0 => hδs' ?_)
    have := hδh _ hwz
    rw [lineSlope_linePoint x0 s hz0, h0, zero_div] at this; exact this
  rw [e1, e2, hy1, hy2] at hbb
  have hff := mul_left_cancel₀ (pow_ne_zero N0 hKw) hbb
  have hpz : ∀ {y : Y} (hy : (p y : Fin (n + 1) → ℂ) = A5ℓ x0 s z),
      ((CoveringOverLine h x0 s p ⟨y, hyV hy⟩ : Base (LineZeroSet h x0 s)) : ℂ) ∈ insert 0 Z := by
    intro y hy
    rw [coveringOverLine_val, hy, linePoint_zero_coord]; exact Finset.mem_insert_of_mem hz
  rw [hfZ _ (hpz hy1), hfZ _ (hpz hy2)] at hff
  exact fibreLabelling_inj p hfin (Subtype.ext (hy1.trans hy2.symm)) (Nat.cast_injective hff)

end NonPolarizableAndCovers

end
