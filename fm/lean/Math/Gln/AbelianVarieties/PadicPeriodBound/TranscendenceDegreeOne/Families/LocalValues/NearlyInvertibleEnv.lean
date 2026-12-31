import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.LocalValues.FrameLeftInverseEnv

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems JetModuleSystems.Vl JetModuleSystems.UltrafilterModuleSystem PP Classical
open MumfordTateTateForms.N (mx Tri)
open MumfordTateTateForms.LU (PadicSubfieldElementCondition)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc Cx Cx.Pt
open MumfordTateTateForms.LU (ExtendsOnConstants RelatedPadicPoints ExtendsTaylorMap exists_extendsTaylorMap_X_eq vlift exists_algebraic_approximation_coeff exists_separated_branches exists_left_inverse_up_to_prime_pow exists_lagrange_interpolation_mod_ideal exists_mul_factorial_eq_p_pow)
open MvPowerSeries (coeff constantCoeff)
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {p : ℕ} [Fact p.Prime] {c : Cx A Φ K l k δ Ax} {π : c.Pt p}
variable {j N m s : ℕ} {w w' : Ax → PS n ℂ_[p]} {o : Fin n → ℕ} {a : Ax → ℕ} {T : Matrix (ExponentBox₅ a) (ExponentBox₅ a) (PS n ℂ_[p])}
namespace Cx.Pt
variable (π j m s w w' T) in
def NearInverseCondition : Prop := ∀ G ∈ π.o.IntegralSeries₄ j n, ∀ (x : ExponentBox₅ a) (y : Ax → ℕ), (∀ u, y u < a u) →
  ∑ z, π.o.rs j (T x z) * π.o.rs j (G * ((p : PS n ℂ_[p]) ^ m * ∏ u, sf w z u ^ y u)) = π.o.rs j (G * ((p : PS n ℂ_[p]) ^ (m + s) * ∏ u, sf w' x u ^ y u))
theorem nearInverseCondition_of_interpolation (i : π.FrameCondition₂ j N w) (l : N * ∑ u, a u ≤ m) (h : ∀ x y, T x y ∈ π.o.IntegralSeries₄ j n)
    (h' : ∀ x y : ExponentBox₅ a, ∑ z, T x z * ∏ u, sf w z u ^ (y u : ℕ) = (p : PS n ℂ_[p]) ^ s * ∏ u, sf w' x u ^ (y u : ℕ)) : π.NearInverseCondition j m s w w' T := fun G g x y v => by
  have k := fun z : ExponentBox₅ a => mul_mem g ((i.sf z).prod (fun u => (v u).le) l)
  rw [pow_add, mul_assoc (_ ^ m), ← h' x fun u => ⟨_, v u⟩, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_congr rfl fun z _ => Pw.seriesReduction_mul (h x z) (k z), ← Pw.seriesReduction_sum fun z => mul_mem (h x z) (k z)]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ => by ring)
theorem NearInverseCondition.rk (P : π.NearInverseCondition j m s w w' T) (i : π.FrameCondition₂ j N w') (l : N * ∑ u, a u ≤ m) :
    card (ExponentBox₅ a × ExponentBox₅ o) * (1 - (m + s + (N + 1) * ∑ u, a u : ℕ) / π.r j : ℝ) ≤ π.w.S.rk (via (jH o) (T.map (π.o.rs j))) := by
  obtain ⟨I, _, d, f, -⟩ := lag i i a
  refine (π.w.rk_left (s := via (jH o) (I.map (π.o.rs j))) ?_).trans (π.w.S.rk_mul (via (jH o)
    (Matrix.of fun z y : ExponentBox₅ a => π.o.rs j (1 * ((p : PS n ℂ_[p]) ^ m * ∏ u, sf w z u ^ (y u : ℕ))))) _).1
  rw [← via_mul, ← via_mul, ← one_kronecker_one, ← kronecker_smul, ← jetHom_C, ← via_smul]; congr 1; ext1 x y
  have k := fun z : ExponentBox₅ a => (i.sf z).prod (fun u => (y u).2.le) (l.trans (Nat.le_add_right _ s))
  simp only [Matrix.mul_apply, map_apply, of_apply, P 1 (one_mem _) _ _ fun u => (y u).2]
  simp only [one_mul, ← Pw.seriesReduction_mul (d _ _).1 (k _)]
  rw [← Pw.seriesReduction_sum fun z => mul_mem (d x z).1 (k z), Finset.sum_congr rfl fun z _ => mul_left_comm _ _ _, ← Finset.mul_sum, f, Matrix.smul_apply, one_apply]
  split_ifs
  · rw [← pow_add, ← mul_one (_ ^ _ : PS n ℂ_[p]), Pw.seriesReduction_prime_pow_mul _ (one_mem _), show π.o.rs j 1 = 1 from (π.o.rsH j n).map_one, smul_eq_mul, MvPowerSeries.smul_eq_C_mul]
  · rw [mul_zero, _root_.smul_zero]; exact (π.o.rsH j n).map_zero
theorem reduced_entry_support (h : ∀ (J : Ideal (PS n ℂ_[p])) x y, (∀ u, w' u - w u ∈ J → x u ≠ y u → T x y ∈ J) ∧ ((∀ u, w' u - w u ∈ J) → T x x - (p : PS n ℂ_[p]) ^ s ∈ J))
    (E : Prop) [Decidable E] (y x : ExponentBox₅ o) (z' z : ExponentBox₅ a) {t} (ht : t = jm o (if E then π.o.rs j (T z' z) else 0) y x) : (t ≠ 0 → E ∧ ∀ u, w' u = w u → (z' u : ℕ) = z u) ∧
      ((∀ u, jm o (w' u) = jm o (w u)) → t = if y = x ∧ E ∧ ∀ u, (z' u : ℕ) = z u then (p : π.o.O j) ^ s else 0) := by
  subst ht
  by_cases v' : E
  · rw [if_pos v', ← Pw.residue_jetMatrix]
    refine ⟨fun v => ⟨v', fun u l => by_contra fun l' => v (by rw [show T _ _ = 0 from (h ⊥ _ _).1 u (sub_eq_zero.2 l) fun e => l' (congrArg _ e)]; simp [jm])⟩, fun v => ?_⟩
    have v := fun u => (RingHom.sub_mem_ker_iff (jH (S := ℂ_[p]) o)).2 (v u)
    by_cases l : z' = z
    · rw [l, show jm o (T z z) = _ from (RingHom.sub_mem_ker_iff _).1 ((h _ _ z).2 v), ← Pw.placeReduction_prime_pow, ← map_natCast (MvPowerSeries.C (σ := Fin n) (R := ℂ_[p])), ← map_pow, jetHom_C]
      by_cases l' : y = x <;> simp [l', v', one_apply]
    · obtain ⟨u, l⟩ := Function.ne_iff.1 l
      rw [show jm o (T z' z) = 0 from (h _ _ _).1 u (v u) l, if_neg fun k => l (Fin.ext (k.2.2 u))]; exact Pw.placeReduction_zero
  · simp [v', jm]
theorem NearInverseCondition.mul (P : π.NearInverseCondition j m s w w' T) {e : c.V → ℕ} (l : ∀ u, e (Sum.inr u) ≤ a u) {ι Y Y' : Type} [Fintype ι] [DecidableEq ι] [Fintype Y] [DecidableEq Y] {Ψ : Y → (c.X j).S →+* ℂ_[p]}
    (G : ∀ x, π.PointHomLaws (Ψ x)) (ε : Y' → Y) {t : Matrix ((ι × ExponentBox₅ o) × Y' × ExponentBox₅ a) ((ι × ExponentBox₅ o) × Y × ExponentBox₅ a) (π.o.O j)}
    (ht : ∀ y x, t y x = if y.1.1 = x.1.1 then jm o (if x.2.1 = ε y.2.1 then π.o.rs j (T y.2.2 x.2.2) else 0) y.1.2 x.1.2 else 0) (y v) :
    coeff (mon y.1.2) (π.o.rs j (π.TT (Ψ (ε y.2.1)) (sf w' y.2.2) (gn p c j (m + s) e ι y.1.1 v))) =
      ∑ x, t y x * coeff (mon x.1.2) (π.o.rs j (π.TT (Ψ x.2.1) (sf w x.2.2) (gn p c j m e ι x.1.1 v))) := by
  obtain ⟨⟨i, y⟩, σ, x⟩ := y
  have A : ∀ (E : Prop) [Decidable E] (F : PS n (π.o.O j)) x, jm o (if E then F else 0) y x = if E then jm o F y x else 0 := fun _ _ _ _ => by split_ifs <;> simp [jm]
  simp only [sum_prod_type, ht, (G _).eval_generator_eq_ite, A, ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  split_ifs
  · simp only [FrameSeries, mul_right_comm _ _ (∏ i : Fin n, _)]
    rw [← P _ (mul_mem ((G _).tay _) (Pw.seriesReduction_prod_translate (G (ε σ)).x_mem _).1) x _ fun u => (v.2 _).2.trans_le (l u), map_sum, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => cut_ser (S := π.o.O j) o _ _ y
  · simp [Pw.coeff_residueSeries]
variable {ι ν μ Y Y' : ExponentialSizeIndexSets c.b}
theorem nearlyInvertible_reindex_block {θ : Mat π.o.O (μ.mul ν) (μ.mul ν)} (q : π.w.S.AsymptoticMatrixCondition θ) (ε : ∀ j, Y'.ι j ≃ Y.ι j) {t : Mat π.o.O (ν.mul (Y'.mul μ)) (ν.mul (Y.mul μ))}
    (ht : ∀ j y x, t j y x = if x.2.1 = ε j y.2.1 then θ j (y.2.2, y.1) (x.2.2, x.1) else 0) : π.w.S.AsymptoticMatrixCondition t := by
  refine (((UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv (ι := Y'.mul (μ.mul ν)) (κ := ν.mul (Y'.mul μ)) fun _ => ⟨fun x => (x.2.2, x.1, x.2.1), fun x => (x.2.1, x.2.2, x.1), fun _ => rfl, fun _ => rfl⟩).mul
    ((UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv fun j => (ε j).symm).kron q)).mul (UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv (ι := ν.mul (Y.mul μ)) (κ := Y.mul (μ.mul ν)) fun _ =>
      ⟨fun x => (x.2.1, x.2.2, x.1), fun x => (x.2.2, x.1, x.2.1), fun _ => rfl, fun _ => rfl⟩)).nr (.of_eq (.of_forall fun j => Matrix.ext fun y x => ?_))
  rw [mul_functionMatrix, ht, Matrix.mul_apply, Finset.sum_eq_single (y.2.1, y.2.2, y.1) (fun z _ v => by rw [mx, if_neg fun e => v (by rw [e]; rfl), zero_mul]) (by simp)]
  simp [mx, Equiv.eq_symm_apply, eq_comm (a := x.2.1)]
theorem nearlyInvertible_kroneckerOne {t : Mat π.o.O (ν.mul Y') (ν.mul Y)} (q : π.w.S.AsymptoticMatrixCondition t) :
    π.w.S.AsymptoticMatrixCondition (ι := (ι.mul ν).mul Y) (κ := (ι.mul ν).mul Y') fun j y x => if y.1.1 = x.1.1 then t j (y.1.2, y.2) (x.1.2, x.2) else 0 :=
  (((UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv (ι := ι.mul (ν.mul _)) (κ := (ι.mul ν).mul _) fun _ => (Equiv.prodAssoc ..).symm).mul ((UltrafilterModuleSystem.AsymptoticMatrixCondition.one (ι := ι)).kron q)).mul
    (UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv (ι := (ι.mul ν).mul _) (κ := ι.mul (ν.mul _)) fun _ => Equiv.prodAssoc ..)).nr (.of_eq (.of_forall fun j => Matrix.ext fun y x => by
      rw [mul_functionMatrix, Matrix.mul_apply, Finset.sum_eq_single (y.1.1, y.1.2, y.2) (fun z _ v => by rw [mx, if_neg fun e => v (by rw [e]; rfl), zero_mul]) (by simp)]
      simp [mx, one_apply]))
end Cx.Pt

end TranscendenceDegreeOne.E
