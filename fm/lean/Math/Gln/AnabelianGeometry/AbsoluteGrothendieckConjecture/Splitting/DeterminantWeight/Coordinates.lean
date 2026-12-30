import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.DeterminantWeight.TriangularDeterminant
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.TorsionPointOrthogonality.EigenvectorsModSubspace
namespace AbsoluteGrothendieck.WeightTowerSplitting.Det3
open Matrix

theorem exists_coordinates_det_ne_zero {K : Type} [Field K] {R m r : ℕ} (k : Fin (r + 1) → Fin R → K) (hk : LinearIndependent K k)
    (ρ d : Fin R → K) (c : Fin (r + 1) → K) (hρ : c ᵥ* Matrix.of k = ρ) (r0 : Fin R) (h0 : ρ r0 ≠ 0)
    (a : Fin m → Fin R → K) (ha : ∀ i, a i ⬝ᵥ ρ = 0) (hd : ∀ l, d ⬝ᵥ k l = 0)
    (hind : ∀ (c : Fin m → K) (e : K), ∑ i, c i • a i = e • d → c = 0)
    (hsp : ∀ x, x ⬝ᵥ ρ = 0 → ∃ (c : Fin m → K) (e : K), x = ∑ i, c i • a i + e • d) (I : Finset (Fin m))
    (hI : ∀ x, (∀ l, x ⬝ᵥ k l = 0) →
      ∃ (c : Fin m → K) (e : K), (∀ i ∉ I, c i = 0) ∧ x = ∑ i, c i • a i + e • d) :
    ∃ ι : Fin r → Fin m, Function.Injective ι ∧ (∀ i, (∀ j, ι j ≠ i) → i ∈ I) ∧
      (Matrix.of fun l j => (Fin.cons (k l r0) (fun j => a (ι j) ⬝ᵥ k l) : Fin (r + 1) → K) j).det ≠ 0 := by
  classical
  let Φ : (Fin R → K) →ₗ[K] (Fin (r + 1) → K) := (Matrix.of k).mulVecLin
  have hΦ : ∀ x l, Φ x l = x ⬝ᵥ k l := fun x l => dotProduct_comm (k l) x
  have hc : ∀ x, c ⬝ᵥ Φ x = x ⬝ᵥ ρ := fun x => by
    show c ⬝ᵥ (Matrix.of k *ᵥ x) = _
    rw [dotProduct_mulVec, hρ, dotProduct_comm]
  have hΦd : Φ d = 0 := funext fun l => by rw [hΦ, hd]; rfl
  obtain ⟨w, hw⟩ := Pt.pt_dual_vecs k fun c hc => funext (Fintype.linearIndependent_iff.1 hk c hc)
  have hsur : ∀ y, ∃ x, Φ x = y := fun y => ⟨∑ i, y i • w i, funext fun l => by
    rw [hΦ, dotProduct_comm, dotProduct_sum]
    simp [dotProduct_smul, hw]⟩
  obtain ⟨ι, hι, hs, hli⟩ := exists_subfamily_span_eq_linearIndependent_cons (fun i => Φ (a i)) (Φ (Pi.single r0 1))
    (fun hu => by
      obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hu
      have e := congrArg (fun y => c ⬝ᵥ y) hb
      simp only [dotProduct_sum, dotProduct_smul, hc, ha, smul_zero, Finset.sum_const_zero, single_dotProduct,
        one_mul] at e
      exact h0 e.symm)
    (fun y => by
      obtain ⟨x, rfl⟩ := hsur y
      obtain ⟨b, e, hb⟩ := hsp (x - (x ⬝ᵥ ρ / ρ r0) • Pi.single r0 1) (by
        rw [sub_dotProduct, smul_dotProduct, single_dotProduct, one_mul, smul_eq_mul, div_mul_cancel₀ _ h0,
          sub_self])
      refine ⟨x ⬝ᵥ ρ / ρ r0, ?_⟩
      rw [← map_smul, ← map_sub, hb, map_add, map_smul, hΦd, smul_zero, add_zero, map_sum]
      exact (Submodule.mem_span_range_iff_exists_fun K).2 ⟨b, by simp only [map_smul]⟩)
  refine ⟨ι, hι, fun i hi => ?_, ?_⟩
  · by_contra hiI
    have hm : Φ (a i) ∈ Submodule.span K (Set.range ((fun i => Φ (a i)) ∘ ι)) := by
      rw [hs]; exact Submodule.subset_span ⟨i, rfl⟩
    obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hm
    obtain ⟨c', e, hc', hx⟩ := hI (a i - ∑ j, b j • a (ι j)) fun l => by
      rw [← hΦ, map_sub, map_sum, ← hb]
      simp only [map_smul, Function.comp, sub_self, Pi.zero_apply]
    have e1 := hind (Pi.single i 1 - ∑ j, b j • Pi.single (ι j) 1 - c') e (by
      rw [← Fintype.linearCombination_apply K a, map_sub, map_sub, map_sum]
      simp only [map_smul, Fintype.linearCombination_apply_single, one_smul]
      rw [hx, Fintype.linearCombination_apply, add_sub_cancel_left])
    have e2 := congrFun e1 i
    simp [hc' i hiI, Finset.sum_apply, fun j => (hi j).symm] at e2
  · rw [← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det, ← linearIndependent_cols_iff_isUnit]
    convert hli using 1
    funext j l
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [hΦ]
    · simp [hΦ]

end AbsoluteGrothendieck.WeightTowerSplitting.Det3
