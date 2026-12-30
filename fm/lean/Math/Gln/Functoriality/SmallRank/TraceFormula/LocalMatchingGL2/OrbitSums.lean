import Gln.Functoriality.SmallRank.TraceFormula.LocalMatchingGL2.Statements
open scoped Classical
open MulAction Matrix Polynomial MeasureTheory
noncomputable section
namespace HilbertGaloisRepresentation
theorem auxiliary_finiteness (H : OwF) (T X : Type) [Group T] [MulAction T X] [Finite T] (Ψ : X → ℂ)
    (hΨ : ∀ (t : T) x, Ψ (t • x) = Ψ x) (hf : {ω : orbitRel.Quotient T X | Ψ ω.out ≠ 0}.Finite)
    (h0 : (Function.support Ψ).Finite → ∑ᶠ x, Ψ x = 0) : weightedOrbitSum₃ T X Ψ = 0 := by
  obtain ⟨h1, h2⟩ := H.2.1 T X ⊥ Ψ inferInstance hΨ hf fun _ => inferInstance
  have hb : Function.Bijective (Quotient.out : orbitRel.Quotient (⊥ : Subgroup T) X → X) := by
    refine ⟨Quotient.out_injective, fun x => ⟨Quotient.mk _ x, ?_⟩⟩
    obtain ⟨a, ha⟩ := Quotient.mk_out (s := orbitRel (⊥ : Subgroup T) X) x
    rw [← ha, Subsingleton.elim a 1]; exact one_smul _ x
  have hs : (Function.support Ψ).Finite := (h1.image Quotient.out).subset fun x hx => by
    obtain ⟨ω, rfl⟩ := hb.2 x; exact ⟨ω, hx, rfl⟩
  have : weightedOrbitSum₃ (⊥ : Subgroup T) X Ψ = 0 := by
    rw [← h0 hs, ← finsum_comp _ hb]
    refine finsum_congr fun ω => ?_
    rw [Nat.card_unique, Nat.cast_one, div_one]
  rw [this] at h2
  exact (mul_eq_zero.1 h2.symm).resolve_left (Nat.cast_ne_zero.2 Subgroup.index_ne_zero_of_finite)
theorem orbit_sum_eq_zero_of_fibre_sums (H : OwF) (T X Y : Type) [Group T] [MulAction T X] [MulAction T Y] (π : X → Y) (Φ : X → ℂ)
    (hπ : ∀ (t : T) x, π (t • x) = t • π x) (hΦ : ∀ (t : T) x, Φ (t • x) = Φ x)
    (hf : {ω : orbitRel.Quotient T X | Φ ω.out ≠ 0}.Finite) (hst : ∀ x, Finite (stabilizer T (π x)))
    (h0 : ∀ x, (Function.support fun x' => if π x' = π x then Φ x' else 0).Finite →
      ∑ᶠ x', (if π x' = π x then Φ x' else 0) = 0) : weightedOrbitSum₃ T X Φ = 0 := by
  rw [H.1 T X Y π Φ hπ hΦ hf]
  refine finsum_eq_zero_of_forall_eq_zero fun ω => ?_
  generalize ω.out = y
  by_cases h : ∃ x, π x = y
  swap
  · simp only [not_exists] at h; simp [weightedOrbitSum₃, h]
  obtain ⟨x, rfl⟩ := h
  have := hst x
  refine auxiliary_finiteness H _ _ _ (fun t x' => ?_) ?_ (h0 x)
  · have e : π (t • x') = π x ↔ π x' = π x := by
      rw [Subgroup.smul_def, hπ]
      exact (Eq.congr_right (mem_stabilizer_iff.1 t.2).symm).trans (smul_left_cancel_iff _)
    simp only [e]; rw [Subgroup.smul_def, hΦ]
  · refine Set.Finite.of_injOn (f := fun ω => Quotient.mk (orbitRel T X) ω.out) (fun ω hω => ?_)
      (fun ω hω ω' hω' e => ?_) hf
    · obtain ⟨a, ha⟩ := Quotient.mk_out (s := orbitRel T X) ω.out
      simp only [Set.mem_ofPred_eq] at hω ha ⊢
      rw [← ha, hΦ]; exact fun h => hω (by simp [h])
    · obtain ⟨a, ha⟩ := Quotient.exact e
      have e1 : π ω.out = π x := by by_contra h; exact hω (if_neg h)
      have e2 : π ω'.out = π x := by by_contra h; exact hω' (if_neg h)
      rw [← Quotient.out_eq ω, ← Quotient.out_eq ω']
      refine Quotient.sound ⟨⟨a, ?_⟩, ha⟩
      exact (congrArg (a • ·) e2).symm.trans ((hπ _ _).symm.trans ((congrArg π ha).trans e1))
theorem sum_int {Z I X : Type} [MeasurableSpace Z] (ν : Measure Z) [Fintype I] (m : Z → I → X) (Ψ : X → ℂ)
    (A : Finset X) (hA : ∀ z i, Ψ (m z i) ≠ 0 → m z i ∈ A) (hm : ∀ y i, MeasurableSet {z | m z i = y})
    (inj : ∀ z, Function.Injective (m z)) (c : ENNReal) (hc : c ≠ ⊤)
    (hC : ∀ y ∈ A, ν (⋃ i, {z | m z i = y}) = c) :
    ∑ i, ∫ z, Ψ (m z i) ∂ν = c.toReal * ∑ y ∈ A, Ψ y := by
  have hfin : ∀ y ∈ A, ∀ i, ν {z | m z i = y} ≠ ⊤ := fun y hy i =>
    ne_top_of_le_ne_top hc ((measure_mono (Set.subset_iUnion (fun i => {z | m z i = y}) i)).trans (hC y hy).le)
  have h1 : ∀ i, ∫ z, Ψ (m z i) ∂ν = ∑ y ∈ A, ν.real {z | m z i = y} • Ψ y := fun i => by
    have : (fun z => Ψ (m z i)) = fun z => ∑ y ∈ A, {z | m z i = y}.indicator (fun _ => Ψ y) z := by
      funext z
      simp only [Set.indicator, Set.mem_ofPred_eq, Finset.sum_ite_eq]
      split_ifs with h
      · rfl
      · by_contra h'; exact h (hA z i h')
    rw [this, integral_finsetSum]
    · exact Finset.sum_congr rfl fun y _ => integral_indicator_const _ (hm y i)
    · exact fun y hy => (integrable_indicator_iff (hm y i)).2 (integrableOn_const (hfin y hy i))
  simp only [h1]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [← Finset.sum_smul, ← measureReal_iUnion_fintype _ (hm y) (hfin y hy), Measure.real, hC y hy,
    Complex.real_smul]
  exact fun i j hij => Set.disjoint_left.2 fun z h h' => hij (inj z (h.trans h'.symm))
section
variable {K : Type} [Field K]
def IsDiagonalGL2₂ (t : GL (Fin 2) K) : Prop := t.val 0 1 = 0 ∧ t.val 1 0 = 0
theorem diag2 (g : GL (Fin 2) K) (hs : g.val.charpoly.Separable) (hi : ¬ Irreducible g.val.charpoly) :
    ∃ p : GL (Fin 2) K, IsDiagonalGL2₂ (p⁻¹ * g * p) ∧ (p⁻¹ * g * p).val 0 0 ≠ (p⁻¹ * g * p).val 1 1 := by
  obtain ⟨a, b, h0, h1⟩ := (g.val.charpoly_monic.not_irreducible_iff_exists_add_mul_eq_coeff (by simp)).1 hi
  rw [charpoly_fin_two] at h0 h1 hs
  simp at h0 h1
  have hab : a ≠ b := by
    rintro rfl
    have : X ^ 2 - C g.val.trace * X + C g.val.det = (X + C a) * (X + C a) := by
      rw [show g.val.trace = -(a + a) by rw [← h1, neg_neg], h0]; simp only [map_neg, map_add, map_mul]; ring
    rw [this] at hs
    simpa using natDegree_eq_zero_of_isUnit (hs.squarefree _ dvd_rfl)
  rw [det_fin_two] at h0; rw [trace_fin_two] at h1
  have key : ∀ (P : Matrix (Fin 2) (Fin 2) K) (c d : K), P.det ≠ 0 → c ≠ d → g.val * P = P * !![c, 0; 0, d] →
      ∃ p : GL (Fin 2) K, IsDiagonalGL2₂ (p⁻¹ * g * p) ∧ (p⁻¹ * g * p).val 0 0 ≠ (p⁻¹ * g * p).val 1 1 := by
    intro P c d hP hcd e
    let p := GeneralLinearGroup.mkOfDetNeZero P hP
    have : (p⁻¹ * g * p).val = !![c, 0; 0, d] := by
      rw [mul_assoc, Units.val_mul, Units.val_mul, show g.val * p.val = p.val * _ from e, ← mul_assoc,
        Units.inv_mul, one_mul]
    exact ⟨p, by simp only [IsDiagonalGL2₂, this]; simp [hcd]⟩
  by_cases hγ : g.val 1 0 = 0
  · have hd : g.val 0 0 ≠ g.val 1 1 := fun h => hab (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by
      rw [hγ, h] at h0; rw [h] at h1
      linear_combination (-(a + b) + 2 * g.val 1 1) * h1 + 4 * h0)))
    refine key !![1, g.val 0 1; 0, g.val 1 1 - g.val 0 0] _ _ (by simp [sub_eq_zero, hd.symm]) hd ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two, hγ] <;> ring
  · refine key !![-a - g.val 1 1, -b - g.val 1 1; g.val 1 0, g.val 1 0] (-a) (-b) ?_ (neg_injective.ne hab) ?_
    · rw [det_fin_two_of, ← sub_mul]; refine mul_ne_zero (fun h => hab ?_) hγ; linear_combination -h
    · ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two]
      · linear_combination a * h1 - h0
      · linear_combination b * h1 - h0
      · ring
      · ring
theorem IsDiagonalGL2₂.of_comm {t s : GL (Fin 2) K} (ht : IsDiagonalGL2₂ t) (hn : t.val 0 0 ≠ t.val 1 1) (h : s * t = t * s) : IsDiagonalGL2₂ s := by
  have h1 := congrArg (fun x => x.val 0 1) h
  have h2 := congrArg (fun x => x.val 1 0) h
  simp [mul_apply, Fin.sum_univ_two, ht.1, ht.2] at h1 h2
  exact ⟨(mul_eq_zero.1 (by linear_combination -h1 : s.val 0 1 * (t.val 0 0 - t.val 1 1) = 0)).resolve_right
    (sub_ne_zero.2 hn), (mul_eq_zero.1 (by linear_combination h2 :
      s.val 1 0 * (t.val 0 0 - t.val 1 1) = 0)).resolve_right (sub_ne_zero.2 hn)⟩
theorem IsDiagonalGL2₂.comm {t s : GL (Fin 2) K} (ht : IsDiagonalGL2₂ t) (hs : IsDiagonalGL2₂ s) : s * t = t * s := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two, ht.1, ht.2, hs.1, hs.2, mul_comm]
theorem IsDiagonalGL2₂.det {t : GL (Fin 2) K} (ht : IsDiagonalGL2₂ t) : t.val.det = t.val 0 0 * t.val 1 1 := by
  simp [det_fin_two, ht.1]
theorem IsDiagonalGL2₂.ne {t : GL (Fin 2) K} (ht : IsDiagonalGL2₂ t) : t.val 0 0 ≠ 0 ∧ t.val 1 1 ≠ 0 :=
  mul_ne_zero_iff.1 (ht.det ▸ t.det_ne_zero)
theorem IsDiagonalGL2₂.inv {t : GL (Fin 2) K} (ht : IsDiagonalGL2₂ t) : IsDiagonalGL2₂ t⁻¹ := by
  have h1 := congrFun (congrFun t.mul_inv 0) 1
  have h2 := congrFun (congrFun t.mul_inv 1) 0
  simp only [mul_apply, Fin.sum_univ_two, ht.1, ht.2, zero_mul, add_zero, zero_add] at h1 h2
  exact ⟨(mul_eq_zero.1 h1).resolve_left ht.ne.1, (mul_eq_zero.1 h2).resolve_left ht.ne.2⟩
def nn (x : K) : GL (Fin 2) K := ⟨!![1, x; 0, 1], !![1, -x; 0, 1], by simp [← one_fin_two], by simp [← one_fin_two]⟩
theorem nn_val (x : K) : (nn x).val = !![1, x; 0, 1] := rfl
theorem nn_inv (x : K) : (nn x)⁻¹ = nn (-x) := Units.ext rfl
theorem nn_mul (x y : K) : nn x * nn y = nn (x + y) := Units.ext (by simp [nn_val, add_comm])
theorem nn_conj {t : GL (Fin 2) K} (ht : IsDiagonalGL2₂ t) (x : K) :
    (nn x)⁻¹ * t * nn x = t * nn ((1 - t.val 1 1 / t.val 0 0) * x) := by
  have := ht.ne.1
  rw [nn_inv]
  ext i j; fin_cases i <;> fin_cases j <;> simp [nn_val, mul_apply, vecMul, dotProduct, Fin.sum_univ_two, ht.1, ht.2]
  field_simp; ring
end
end HilbertGaloisRepresentation
