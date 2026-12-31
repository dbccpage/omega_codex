import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DoubleDifferences.IrreducibilityStatement
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DoubleDifferences.CyclicSubspaceRank
noncomputable section
open Classical Polynomial
namespace PadicSections.G.LocalCurveModels

theorem twiceDegreeIrreducibility_holds : TwiceDegreeIrreducibility := by
  intro K V _ _ _ _ a G p hp hpa hG hV hA W hWa hWG
  by_contra hne
  push Not at hne
  obtain ⟨hbot, htop⟩ := hne
  obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  obtain ⟨v, hv⟩ : ∃ v, v ∉ W := by
    by_contra h; push Not at h; exact htop (eq_top_iff.mpr fun x _ => h x)
  have hv0 : v ≠ 0 := fun e => hv (e ▸ W.zero_mem)
  have hp0 := hp.ne_zero
  have hd : 0 < p.natDegree := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hp)
  have hinf : LinearMap.range (CyclicEvalMap a v) ⊓ W = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    obtain ⟨hyU, hyW⟩ := Submodule.mem_inf.mp hy
    rw [Submodule.mem_bot]
    by_contra hy0
    have h1 := range_cyclicEvalMap_le_of_stable (range_cyclicEvalMap_stable a v) hyU
    have h2 := range_cyclicEvalMap_le_of_stable hWa hyW
    have h3 := Submodule.eq_of_le_of_finrank_le h1 ((finrank_range_cyclicEvalMap_le_natDegree hp0 hpa v).trans (natDegree_le_finrank_range_cyclicEvalMap hp hpa hy0))
    exact hv (h2 (h3 ▸ self_mem_range_cyclicEvalMap a v))
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (CyclicEvalMap a v)) W
  rw [hinf, finrank_bot, add_zero] at hsum
  have hsup_le := Submodule.finrank_le (LinearMap.range (CyclicEvalMap a v) ⊔ W)
  have hUv := natDegree_le_finrank_range_cyclicEvalMap hp hpa hv0
  have hUw := natDegree_le_finrank_range_cyclicEvalMap hp hpa hw0
  have hUwW := range_cyclicEvalMap_le_of_stable hWa hwW
  have hWge := Submodule.finrank_mono hUwW
  have hWd : Module.finrank K W ≤ p.natDegree := by omega
  have hWeq := Submodule.eq_of_le_of_finrank_le hUwW (hWd.trans hUw)
  have hsup : LinearMap.range (CyclicEvalMap a v) ⊔ W = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
  have hAc : ∀ f ∈ Algebra.adjoin K (insert a G), Commute f a := by
    intro f hf
    have hle : Algebra.adjoin K (insert a G) ≤ Subalgebra.centralizer K {a} := by
      rw [Algebra.adjoin_le_iff]
      intro g hg
      rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]
      intro b hb
      rw [Set.mem_singleton_iff] at hb
      subst hb
      rcases hg with rfl | hg
      · rfl
      · exact (hG g hg).eq.symm
    exact ((Subalgebra.mem_centralizer_iff K).mp (hle hf) a (Set.mem_singleton a)).symm
  let S : Subalgebra K (Module.End K V) :=
    { carrier := {f | ∀ w ∈ W, f w ∈ W}
      mul_mem' := fun hf hg w hw => hf _ (hg w hw)
      one_mem' := fun w hw => hw
      add_mem' := fun hf hg w hw => W.add_mem (hf w hw) (hg w hw)
      zero_mem' := fun w _ => W.zero_mem
      algebraMap_mem' := fun c w hw => by simpa using W.smul_mem c hw }
  have hAS : Algebra.adjoin K (insert a G) ≤ S := by
    rw [Algebra.adjoin_le_iff]
    intro g hg
    rcases hg with rfl | hg
    · exact hWa
    · exact hWG g hg
  let Φ : Algebra.adjoin K (insert a G) →ₗ[K] W × V :=
    { toFun := fun f => (⟨f.1 w, hAS f.2 w hwW⟩, f.1 v)
      map_add' := fun f g => by ext <;> simp
      map_smul' := fun c f => by ext <;> simp }
  have hΦ : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    have h1 : f.1 w = 0 := by
      have := congrArg (fun z : W × V => (z.1 : V)) hf; simpa [Φ] using this
    have h2 : f.1 v = 0 := by
      have := congrArg (fun z : W × V => z.2) hf; simpa [Φ] using this
    have hc := hAc f.1 f.2
    have key : ∀ (q : K[X]) (y : V), f.1 y = 0 → f.1 (aeval a q y) = 0 := fun q y hy => by
      show (f.1 * aeval a q) y = 0
      rw [(commute_aeval_end_of_commute₂ hc q).eq, Module.End.mul_apply, hy, map_zero]
    have hz : ∀ x, f.1 x = 0 := by
      intro x
      have hx : x ∈ LinearMap.range (CyclicEvalMap a v) ⊔ W := hsup ▸ Submodule.mem_top
      rw [← hWeq] at hx
      obtain ⟨y, ⟨q, rfl⟩, z, ⟨r, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hx
      rw [map_add, cyclicEvalMap_apply, cyclicEvalMap_apply, key q v h2, key r w h1, add_zero]
    exact Subtype.ext (LinearMap.ext hz)
  have hfin := LinearMap.finrank_le_finrank_of_injective hΦ
  rw [Module.finrank_prod, hA, hV] at hfin
  omega

end PadicSections.G.LocalCurveModels
