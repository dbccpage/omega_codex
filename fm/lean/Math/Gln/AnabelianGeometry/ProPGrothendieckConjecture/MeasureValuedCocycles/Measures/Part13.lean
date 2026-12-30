import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.TestFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative
theorem padic_measure_lemma_thirteen : ExtensionPairFirstProperty := by
  intro p _ G P E P' E' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ n χ s M M' l J₀ α hl hα
  have hq : ∀ i, ∃ q : P', α (M.c i (ofAdd 1)) = q * M'.c i (ofAdd (l i)) * q⁻¹ := fun i => by
    obtain ⟨q, hq⟩ := isConj_iff.1 (hα.1 i)
    exact ⟨q, hq.symm⟩
  choose q hq using hq
  let j : P →ₜ* E' := ⟨M'.j.toMonoidHom.comp α.toMulEquiv.toMonoidHom, M'.j.continuous_toFun.comp α.continuous⟩
  have hj : ∀ a, j a = M'.j (α a) := fun _ => rfl
  refine ⟨⟨j, M'.π, M.c, M'.inj.comp α.injective, M'.surj, fun e => ?_, M.free, fun e i => ?_⟩, rfl, fun J β => ?_⟩
  · rw [M'.ex]
    exact ⟨fun ⟨a, ha⟩ => ⟨α.symm a, by simpa [hj] using ha⟩, fun ⟨a, ha⟩ => ⟨α a, ha⟩⟩
  · obtain ⟨r, hr⟩ := M'.mark (e * M'.j (q i)) i
    have hπ : M'.π (e * M'.j (q i)) = M'.π e := by rw [map_mul, (M'.ex _).2 ⟨_, rfl⟩, mul_one]
    rw [hπ] at hr
    have h1 := map_apply_ofAdd_eq_conj_of_one (M'.c i) (M'.j.comp (M'.c (s (M'.π e) i)))
      ((MulAut.conj (e * M'.j (q i))).toMonoidHom.comp M'.j.toMonoidHom)
      (show Continuous fun a => (e * M'.j (q i)) * M'.j a * (e * M'.j (q i))⁻¹ by fun_prop) (χ (M'.π e)) (M'.j r)
      (by rw [map_mul, map_mul, map_inv] at hr; exact hr) (l i)
    have h2 := map_apply_ofAdd_eq_conj_of_one (M.c (s (M'.π e) i)) (M'.c (s (M'.π e) i)) α.toMulEquiv.toMonoidHom α.continuous _ _ (hq _) (χ (M'.π e))
    refine ⟨α.symm (r * (q (s (M'.π e) i))⁻¹), ?_⟩
    change (e * M'.j (q i)) * M'.j _ * (e * M'.j (q i))⁻¹ = M'.j r * M'.j _ * (M'.j r)⁻¹ at h1
    change α _ = _ at h2
    rw [hl, mul_comm (l i)] at h2
    simp only [hj, map_mul, map_inv, hq, h2, ContinuousMulEquiv.apply_symm_apply]
    refine Eq.trans (by group) (h1.trans (by group; rfl))
  · refine and_congr (forall_congr' fun i => ?_) ?_
    · constructor
      · intro h
        have := α.symm.toMulEquiv.toMonoidHom.map_isConj ((hα.1 i).symm.trans h)
        change IsConj (α.symm (α _)) _ at this
        rw [ContinuousMulEquiv.symm_apply_apply] at this
        exact this
      · intro h
        have := α.toMulEquiv.toMonoidHom.map_isConj h
        change IsConj _ (α (α.symm _)) at this
        rw [ContinuousMulEquiv.apply_symm_apply] at this
        exact (hα.1 i).trans this
    · simp [hj]
end ProPGrothendieck.MeasureValuedCocycles
