import Gln.ForMathlib.LinearAlgebra.Determinant.MaximalDeterminantBasis

open Module Set Submodule

section Coordinates

variable {K V ι κ : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [Fintype ι]

theorem Module.exists_basis_coord_eq_of_linearIndepOn {ℓ : κ → Dual K V}
    (separates : ∀ x, (∀ i, ℓ i x = 0) → x = 0) {s : Set κ} (hs : LinearIndepOn K ℓ s)
    (card : Fintype.card ι = finrank K V) :
    ∃ (b : Basis ι K V) (p : ι → κ), s ⊆ range p ∧ ∀ t, b.coord t = ℓ (p t) := by
  classical
  have spans : span K (range ℓ) = ⊤ :=
    span_eq_top_of_ne_zero fun x ne ↦ by simpa using mt (separates x) ne
  obtain ⟨p, subset, independent, top⟩ := hs.exists_extension_of_span_eq (α := ι) spans (by simpa)
  exact ⟨(Basis.mk independent top.ge).dualBasis.map (evalEquiv K V).symm, p, subset,
    fun t ↦ LinearMap.ext (by simp)⟩

theorem LinearMap.exists_bijective_funLeft_comp_of_injective {f : V →ₗ[K] κ → K}
    (injective : Function.Injective f) (card : Fintype.card ι = finrank K V) :
    ∃ I : ι → κ, Function.Bijective (funLeft K K I ∘ₗ f) := by
  obtain ⟨b, I, -, coord⟩ := exists_basis_coord_eq_of_linearIndepOn (ℓ := (proj · ∘ₗ f))
    (fun _ zero ↦ (map_eq_zero_iff f injective).1 (funext zero)) (linearIndepOn_empty ..) card
  have eq : funLeft K K I ∘ₗ f = ⇑b.equivFun := funext₂ fun x t ↦ congr($(coord t) x).symm
  exact ⟨I, by simpa only [eq] using b.equivFun.bijective⟩

end Coordinates

section Echelon

variable {L ι κ : Type*} [Field L] {m : ℕ}

structure Submodule.IsEchelonBasis (V : Submodule L (ι → L)) (e : Fin m → ι → L) (π : Fin m → ι) :
    Prop where
  mem : ∀ s, e s ∈ V
  pivot : ∀ s s', e s (π s') = if s = s' then 1 else 0
  eq_sum : ∀ v ∈ V, v = ∑ s, v (π s) • e s

theorem Submodule.exists_isEchelonBasis_entry_le_weight_div [Finite ι] {F Γ : Type*}
    [CommGroupWithZero Γ] [LinearOrder Γ] [PosMulStrictMono Γ] [ZeroLEOneClass Γ] [FunLike F L Γ]
    [MonoidWithZeroHomClass F L Γ] (V : Submodule L (ι → L)) (v : F) {r : ι → Γ}
    (pos : ∀ i, 0 < r i) :
    ∃ (e : Fin (finrank L V) → ι → L) (π : Fin (finrank L V) → ι), V.IsEchelonBasis e π ∧
      ∀ s i, v (e s i) ≤ r i / r (π s) := by
  obtain ⟨e, π, small, pivot⟩ : ∃ (e : Basis (Fin (finrank L V)) L V) (π : Fin (finrank L V) → ι),
      (∀ s i, v ((e s).1 i) * (r i)⁻¹ ≤ (r (π s))⁻¹) ∧
        ∀ s s', (e s).1 (π s') = if s = s' then 1 else 0 :=
    exists_basis_dual_entries_weighted_le v V.injective_subtype (Fintype.card_fin _) fun i ↦
      inv_pos.2 (pos i)
  have eq_sum (y) (hy : y ∈ V) : y = ∑ s, y (π s) • (e s).1 := by
    obtain ⟨c, rfl⟩ : ∃ c : _ → L, y = ∑ s, c s • (e s).1 := e.mem_submodule_iff'.1 hy
    simp [pivot]
  refine ⟨fun s ↦ e s, π, { mem s := (e s).2, pivot, eq_sum }, fun s i ↦ ?_⟩
  rw [div_eq_mul_inv, ← inv_mul_le_iff₀ (pos i), mul_comm]
  exact small s i

theorem ValuationSubring.exists_isEchelonBasis_integral (O : ValuationSubring L) [Finite ι]
    (V : Submodule L (ι → L)) :
    ∃ (m : ℕ) (e : Fin m → ι → L) (π : Fin m → ι), V.IsEchelonBasis e π ∧ ∀ s i, e s i ∈ O :=
  ⟨_, by simpa [O.valuation_le_one_iff] using
    V.exists_isEchelonBasis_entry_le_weight_div O.valuation (r := 1) fun _ ↦ zero_lt_one⟩

open Matrix in
theorem ValuationSubring.exists_integral_projection_along (O : ValuationSubring L) [Fintype ι]
    (V : Submodule L (ι → L)) : ∃ Q : Matrix ι ι L,
      (∀ i j, Q i j ∈ O) ∧ (∀ x, x - Q *ᵥ x ∈ V) ∧ ∀ x ∈ V, Q *ᵥ x = 0 := by
  classical
  obtain ⟨m, e, π, echelon, integral⟩ := O.exists_isEchelonBasis_integral V
  let Q := 1 - ∑ s, vecMulVec (e s) (Pi.single (π s) 1)
  have value (x) : Q *ᵥ x = x - ∑ s, x (π s) • e s := by
    simp [Q, sub_mulVec, sum_mulVec, vecMulVec_mulVec]
  have entries : Q ∈ O.toSubring.matrix := sub_mem (Subring.one_mem _) <| sum_mem fun s _ i j ↦
    O.mul_mem _ _ (integral s i) (by simp [Pi.single_apply, ite_mem])
  refine ⟨Q, entries, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · rw [value, sub_sub_cancel]
    exact sum_smul_mem _ _ fun s _ ↦ echelon.mem s
  · rw [value, ← echelon.eq_sum x hx, sub_self]

theorem Submodule.exists_isEchelonBasis [Finite ι] (V : Submodule L (ι → L)) :
    ∃ (m : ℕ) (e : Fin m → ι → L) (π : Fin m → ι), V.IsEchelonBasis e π := by
  obtain ⟨m, e, π, echelon, -⟩ := (⊤ : ValuationSubring L).exists_isEchelonBasis_integral V
  exact ⟨m, e, π, echelon⟩

namespace Submodule.IsEchelonBasis

variable {V : Submodule L (ι → L)} {e : Fin m → ι → L} {π : Fin m → ι} (h : V.IsEchelonBasis e π)
include h

theorem eq_of_comp_pivot_eq {v w : ι → L} (hv : v ∈ V) (hw : w ∈ V) (eq : v ∘ π = w ∘ π) : v = w :=
  (h.eq_sum v hv).trans ((congrArg (∑ s, · s • e s) eq).trans (h.eq_sum w hw).symm)

theorem linearIndependent : LinearIndependent L e :=
  Fintype.linearIndependent_iff.2 fun c hc s ↦ by simpa [h.pivot] using congrFun hc (π s)

theorem span_eq : span L (range e) = V :=
  span_eq_of_le V (range_subset_iff.2 h.mem) fun v hv ↦
    (mem_span_range_iff_exists_fun L).2 ⟨_, (h.eq_sum v hv).symm⟩

theorem finrank_eq : finrank L V = m := by
  rw [← h.span_eq, finrank_span_eq_card h.linearIndependent, Fintype.card_fin]

theorem mulVec_pivot_injective_of_span_eq {w : κ → ι → L} (span : span L (range w) = V) :
    Function.Injective (Matrix.of fun t s ↦ w t (π s)).mulVec := by
  refine (injective_iff_map_eq_zero (Matrix.mulVecLin _)).2 fun x hx ↦ funext fun s ↦ ?_
  let form : (ι → L) →ₗ[L] L := ∑ s, x s • LinearMap.proj (π s)
  have le_ker : V ≤ LinearMap.ker form :=
    span.ge.trans <| span_le.2 <| range_subset_iff.2 fun t ↦ by
      simpa [form, Matrix.mulVec, dotProduct, mul_comm] using congrFun hx t
  simpa [form, h.pivot] using le_ker (h.mem s)

theorem le_card [Fintype ι] : m ≤ Fintype.card ι := by
  simpa [h.finrank_eq] using V.finrank_le

end Submodule.IsEchelonBasis

end Echelon
