import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.SumsInFreeVariables
import Gln.AnabelianGeometry.Foundations.TraceFormula.LocalWeights.IndicatorFunctions
import Gln.AnabelianGeometry.Foundations.TraceFormula.LocalWeights.CharacterValue
import Gln.AnabelianGeometry.Foundations.TraceFormula.ModuleCounting.EqualIndex
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics _root_.PadicSections.G.HE
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {X : Ce ka K} {x : P ka K} {t : K} {N : ℤ}

theorem extendedConstantCombination_scalar {e : ℕ} (b : Fin e → K) (a : Fin e → X.kb) :
    ExtendedConstantCombination X (fun u => Matrix.scalar (Fin k) (b u)) a = Matrix.scalar (Fin k) (∑ u, a u • algebraMap K X.L (b u)) := by
  ext i j
  simp only [ExtendedConstantCombination, Matrix.sum_apply, Matrix.smul_apply, RingHom.mapMatrix_apply, Matrix.map_apply, scalar_apply, diagonal_apply]
  split_ifs <;> simp

theorem constant_combination_mul_single_eq {e : ℕ} (b : Fin e → K) (s : Matrix (Fin k) (Fin k) K) (a : (Fin k × Fin k) × Fin e → X.kb) :
    ExtendedConstantCombination X (fun w : (Fin k × Fin k) × Fin e => s * single w.1.1 w.1.2 (b w.2)) a =
      MatrixBaseChangeHom X s * Matrix.of fun i j => ∑ u, a ((i, j), u) • algebraMap K X.L (b u) := by
  simp only [ExtendedConstantCombination, map_mul, ← mul_smul_comm, ← Finset.mul_sum]
  congr 1
  ext i j
  simp [Matrix.sum_apply, Fintype.sum_prod_type, single_apply, ite_and]

theorem mem_span_boundedValuationMatrices_mul_iff (H : LocalExtensionProperties X x t) {f : X.L} {s₀ s : K} (h0 : s₀ ≠ 0) (hs : s ≠ 0)
    (hf : ∀ V, liesOverPlace₄ X x V → V.1.valuation f = V.1.valuation (algebraMap K X.L s₀)) (y : Matrix (Fin k) (Fin k) X.L) :
    Matrix.scalar (Fin k) f * y ∈ ConstantExtensionSpan X (BoundedValuationMatrices k x (x.1.valuation (s₀ * s))) ↔ y ∈ ConstantExtensionSpan X (BoundedValuationMatrices k x (x.1.valuation s)) := by
  rw [extendedConstantCombination_M H hs, extendedConstantCombination_M H (mul_ne_zero h0 hs)]
  refine forall₂_congr fun V hV => forall₂_congr fun i j => ?_
  rw [scalar_apply, diagonal_mul, map_mul, map_mul, map_mul, hf V hV, mul_le_mul_iff_right₀ (by simpa [pos_iff_ne_zero] using h0)]

theorem localWeightRationality_of_premises : FreeVariableSumClosure → E0 → ClosureApproximationDescent → PointsAreDegreeOnePlaces → WeightLiftsMatch → NormCharacterCoordinates → BaseWeightInCoordinates := by
  intro kit e0 _ pt _ wn ka K _ _ _ C _ S T ok hT k D r x hx e b s₀ hD h0
  have H : SumRepresentationHypotheses ka C S T := ⟨pt, kit, ok, hT⟩
  obtain ⟨hI, hJ, sup, com, idl, L, hL, hW⟩ := hD.2.2.2.2 x hx
  obtain ⟨t, ht⟩ := exists_isUnif_of_isFunField₂ ok.2.2.2.1 x
  obtain ⟨X₀, hX₀, -⟩ := (pt ka K C S T ok hT).2.1 1 le_rfl
  have := finite_residueField_place₂ hX₀ x
  have hc : D.c x ≤ D.J x := fun _ h => (le_sup_left.trans sup.ge) h
  have hi : D.i x ≤ D.J x := fun _ h => (le_sup_right.trans sup.ge) h
  have hN : 0 ≤ D.N x := zero_le_one.trans hI.1
  obtain ⟨ρ, β, hβ⟩ := exists_isBasisModulo_of_integral ht hN (U := (D.c x).toSubmodule) (S := (D.i x).toSubmodule) (fun y hy => (hJ y (hc hy)).1)
    (boundedValuationMatrices_subset_of_cong (k := k) (S := D.i x) ht hI.1 hI.2.2)
  obtain ⟨ρ', β', hβ'⟩ := exists_isBasisModulo_of_integral ht hN (U := (D.i x).toSubmodule) (fun y hy => (hJ y (hi hy)).1) le_rfl
  have DD : CoordinatedLocalData x t (D.N x) (D.c x) (D.i x) (D.J x) β β' := ⟨hI, ⟨hI.1, hJ, fun h hh => hi (hI.2.2 h hh)⟩, sup, com, idl, hβ, hβ'⟩
  have hL' := fun j : Fin L.length => hL L[j.1] (List.getElem_mem _)
  choose g1 g2 g3 using fun j => wn ka K C S T ok hT k x _ _ _ _ _ _ β hI hJ hc hi com (hL' j).2 hβ.1
  choose u1 u2 u3 using fun j (u : Fin ρ') => wn ka K C S T ok hT k x _ (NonUnitalAlgebra.adjoin ka {β' u}) _ _ _ 1 (fun _ => β' u) hI hJ
    (NonUnitalAlgebra.adjoin_le (Set.singleton_subset_iff.2 (hi (hβ'.1 u)))) hi (commute_of_mem_nonUnital_adjoin_singleton _) (hL' j).2 fun _ => NonUnitalAlgebra.subset_adjoin ka rfl
  obtain ⟨s, hs⟩ : ∃ s : GL (Fin k) K, ∀ (X : Ce ka K) W' δ, bx X D r W' x δ = wt X x (D.N x) (D.J x) (W' x) (io X s * δ) :=
    ⟨if x = D.z then sc k (D.t ^ (D.M * r)) else 1, fun X W' δ => by rw [bx]; split_ifs <;> simp⟩
  have := ok.2.2.1
  have hq : ((Nat.card ka ^ (ρ + ρ') : ℕ) : HR.Qb) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ Nat.card_pos.ne')
  have hcy : ∀ j : Fin L.length, Cyc L[j.1].1 := fun j => Subring.closure_mono (fun a ha => isOfFinOrder_iff_pow_eq_one.1 ha) (hL' j).1
  obtain ⟨h, h1, h2⟩ := isRepresentedBySum_finsum_sumElim H (σ := Option (Fin k × Fin k) × Fin e) (τ := Fin ρ ⊕ Fin ρ') (isRepresentedBySum_add_and_mul H
    (isRepresentedBySum_indicator_mem_constantExtensionSpan H (isPolynomialMatrixFamily_add_sub_mul (isPolynomialMatrixFamily_combination (fun w : (Fin k × Fin k) × Fin e => s.val * single w.1.1 w.1.2 (b w.2)) fun w => .inl (some w.1, w.2))
      (isPolynomialMatrixFamily_add_sub_mul (isPolynomialMatrixFamily_combination (fun u => Matrix.scalar (Fin k) (b u)) fun u => .inl (none, u)) (isPolynomialMatrixFamily_add_sub_mul
        (isPolynomialMatrixFamily_add_sub_mul isPolynomialMatrixFamily_one (isPolynomialMatrixFamily_combination β fun u => .inr (.inl u))).1 (isPolynomialMatrixFamily_add_sub_mul isPolynomialMatrixFamily_one (isPolynomialMatrixFamily_combination β' fun u => .inr (.inr u))).1).2.2).2.2).2.1
      (BoundedValuationMatrices k x (x.1.valuation (s₀ * t ^ D.N x))))
    (isRepresentedBySum_finset_sum_and_prod H Finset.univ _ fun j => (isRepresentedBySum_add_and_mul H (isRepresentedBySum_const_mul_pow H (hcy j) (Units.mk0 _ hq)⁻¹) (isRepresentedBySum_add_and_mul H
      (isRepresentedBySum_rename H (fun u => .inr (.inl u)) (g2 j))
      (isRepresentedBySum_finset_sum_and_prod H Finset.univ _ fun u => isRepresentedBySum_rename H (fun _ => .inr (.inr u)) (u2 j u)).2).2).2).1).2
  refine ⟨h, h1, fun X ι W' a hX hLf => ?_⟩
  intro f hf
  have A := localExtensionProperties_of_isUnif e0 hX ht
  have f0 : f none ≠ 0 := by
    obtain ⟨V, hV⟩ := A.ex
    intro q
    simpa [q, h0] using (hf V hV).symm
  obtain ⟨m, hm⟩ : ∃ m : Matrix (Fin k) (Fin k) X.L, ∀ i j, f none * m i j = f (some (i, j)) :=
    ⟨fun i j => f (some (i, j)) / f none, fun i j => mul_div_cancel₀ _ f0⟩
  have c1 : ∀ δ : G X k, (∀ i j, f none * δ.val i j = f (some (i, j))) ↔ δ.val = m := fun δ => by
    simp only [← hm, mul_right_inj' f0, Matrix.ext_iff]
  have c2 : (Matrix.of fun i j => ∑ u, a (some (i, j), u) • algebraMap K X.L (b u)) = Matrix.scalar _ (f none) * m := by
    ext i j
    rw [scalar_apply, diagonal_mul, hm]; rfl
  have c3 : ∀ y, MatrixBaseChangeHom X s.val * (Matrix.scalar _ (f none) * m) - Matrix.scalar _ (∑ u, a (none, u) • algebraMap K X.L (b u)) * y =
      Matrix.scalar _ (f none) * ((io X s).val * m - y) := fun y => by
    rw [mul_sub, (scalar_commute _ (fun _ => Commute.all _ _) _).left_comm (a := Matrix.scalar _ _) (b := (io X s).val)]; rfl
  rw [h2 X ι a hX]
  simp only [Sum.elim_inl, Sum.elim_inr, extendedConstantCombination_scalar, constant_combination_mul_single_eq, c1, c2, c3, hs, mem_span_boundedValuationMatrices_mul_iff A h0 (zpow_ne_zero _ (ne_zero_of_isUnif₁₂ ht)) hf]
  change ∑ᶠ z, (if _ - ElementOfCoordinates X β β' z ∈ _ then 1 else 0) * _ = _
  by_cases q : (io X s).val * m - 1 ∈ ConstantExtensionSpan X (D.J x)
  · obtain ⟨δ, hδ⟩ := exists_unit_sub_one_eq_of_mem_constantExtensionSpan A hJ q
    obtain ⟨z, hz⟩ := extendedConstantCombination_ex A DD q
    have hδ' : δ ∈ OnePlusExtendedSubalgebra X (D.J x) := mem_onePlusExtendedSubalgebra_of_sub_one_mem_span (hδ ▸ q)
    rw [sub_left_inj] at hδ
    have c4 : ((io X s)⁻¹ * δ).val = m := by rw [Units.val_mul, hδ, Units.inv_mul_cancel_left]
    rw [finsum_eq_single _ z fun z' hz' => by
      rw [if_neg fun w => hz' (coordinates_eq_of_sub_mem_span A DD (by simpa using sub_mem hz w)), zero_mul], if_pos hz, one_mul,
      finsum_eq_single _ ((io X s)⁻¹ * δ) fun d hd => by rw [finsum_eq_if, if_neg fun w => hd (Units.ext (w.trans c4.symm))],
      finsum_eq_if, if_pos c4, mul_inv_cancel_left, wt, if_pos hδ', extendedConstantCombination_idx A DD]
    obtain ⟨g, hg, κ, hκ, γ, hγ, γ', hγ', rfl, e1, e2, e3, w, η, e4, e5⟩ := exists_character_value_eq_prod HR.Qb A DD (hδ ▸ hz)
    rw [hLf g hg κ hκ γ γ' e2 e3, hW _ (mul_mem hγ hγ'), ← Fin.sum_univ_fun_getElem, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(hL' j).2.2.1 _ hγ _ hγ', e5 _ (hL' j).2, g3 j X ι _ g γ hX e1 e2,
      Finset.prod_congr rfl fun u _ => u3 j u X ι _ (w u) (η u) hX (by rw [(e4 u).1, Fin.sum_univ_one]; rfl) (e4 u).2,
      Units.val_inv_eq_inv_val, Units.val_mk0, Nat.cast_pow _ X.n, inv_pow, div_eq_mul_inv, mul_right_comm]
  · rw [finsum_eq_zero_of_forall_eq_zero fun z => ?_, finsum_eq_zero_of_forall_eq_zero fun δ => ?_]
    · rw [finsum_eq_if]
      split_ifs with w
      · exact if_neg fun v => q (w ▸ sub_one_mem_constantExtensionSpan_of_mem_JJ A DD.hJ v)
      · rfl
    · rw [if_neg fun w => q (by simpa using add_mem (constantExtensionSpan_mono (boundedValuationMatrices_subset_of_cong (k := k) (S := D.J x) ht hI.1 DD.hJ.2.2) w) (extendedConstantCombination_g DD z)), zero_mul]
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
