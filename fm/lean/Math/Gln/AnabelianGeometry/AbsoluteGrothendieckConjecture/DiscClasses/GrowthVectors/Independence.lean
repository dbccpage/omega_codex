import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.Algebra.Field.Subfield.Basic

namespace AbsoluteGrothendieck.DiscClassDeformation.GrowthVectors

theorem th_frac {K : Type} [Field K] (A : Subring K) (x : Subfield.closure (A : Set K)) :
    ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ b * (x : K) = a := by
  obtain ⟨y, hy, z, hz, e⟩ := Subfield.mem_closure_iff.mp x.2
  rw [Subring.closure_eq] at hy hz
  by_cases h0 : z = 0
  · exact ⟨0, A.zero_mem, 1, A.one_mem, one_ne_zero, by rw [← e, h0, div_zero, mul_zero]⟩
  · exact ⟨y, hy, z, hz, h0, by rw [← e]; field_simp⟩

theorem th_lam {K ι : Type} [Field K] (A : Subring K) (N : AddSubgroup (ι → K))
    (hA : ∀ n ∈ N, ∀ j, n j ∈ A) (hs : ∀ c ∈ A, ∀ n ∈ N, c • n ∈ N) {φ : ι → K}
    (hφ : φ ∈ Submodule.span K (N : Set (ι → K))) :
    ∀ l : Module.Dual (Subfield.closure (A : Set K)) K, ∃ d ∈ A, d ≠ 0 ∧ (d • fun j => (l (φ j) : K)) ∈ N := by
  induction hφ using Submodule.span_induction with
  | mem n hn =>
    intro l
    obtain ⟨a, ha, b, hb, hb0, e⟩ := th_frac A (l 1)
    refine ⟨b, hb, hb0, ?_⟩
    convert hs a ha n hn using 1
    funext j
    have h1 : n j = (⟨n j, Subfield.subset_closure (hA n hn j)⟩ : Subfield.closure (A : Set K)) • (1 : K) := by
      simp [Subfield.smul_def]
    have h2 : (l (n j) : K) = n j * (l 1 : K) := by
      conv_lhs => rw [h1, map_smul]
      simp
    simp only [Pi.smul_apply, smul_eq_mul, h2, ← e]
    ring
  | zero => exact fun l => ⟨1, A.one_mem, one_ne_zero, by convert N.zero_mem using 1; funext j; simp⟩
  | add u v _ _ hu hv =>
    intro l
    obtain ⟨d, hd, hd0, h1⟩ := hu l
    obtain ⟨d', hd', hd0', h2⟩ := hv l
    refine ⟨d * d', A.mul_mem hd hd', mul_ne_zero hd0 hd0', ?_⟩
    convert N.add_mem (hs d' hd' _ h1) (hs d hd _ h2) using 1
    funext j
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, map_add, Subfield.coe_add]
    ring
  | smul c v _ hv => exact fun l => hv (l.comp (LinearMap.mulLeft _ c))

theorem th_indep {K ι X : Type} [Field K] (A : Subring K) (XX : Finset X) (N : X → AddSubgroup (ι → K))
    (hA : ∀ x, ∀ n ∈ N x, ∀ j, n j ∈ A) (hs : ∀ x, ∀ c ∈ A, ∀ n ∈ N x, c • n ∈ N x)
    (hi : ∀ n : X → ι → K, (∀ x ∈ XX, n x ∈ N x) → ∑ x ∈ XX, n x = 0 → ∀ x ∈ XX, n x = 0)
    (φ : X → ι → K) (hφ : ∀ x ∈ XX, φ x ∈ Submodule.span K (N x : Set (ι → K))) (h0 : ∑ x ∈ XX, φ x = 0) :
    ∀ x ∈ XX, φ x = 0 := by
  classical
  intro x hx
  funext j
  refine (Module.forall_dual_apply_eq_zero_iff (Subfield.closure (A : Set K)) (φ x j)).mp fun l => ?_
  choose! d hd hd0 hN using fun y hy => th_lam A (N y) (hA y) (hs y) (hφ y hy) l
  have hD : ∏ y ∈ XX, d y ≠ 0 := Finset.prod_ne_zero_iff.mpr hd0
  have := hi (fun y => (∏ y ∈ XX, d y) • fun j => (l (φ y j) : K)) (fun y hy => by
    rw [← Finset.prod_erase_mul XX d hy, mul_smul]
    exact hs y _ (A.prod_mem fun z hz => hd z (Finset.mem_of_mem_erase hz)) _ (hN y hy)) (by
    rw [← Finset.smul_sum]
    refine smul_eq_zero_of_right _ (funext fun i => ?_)
    have h1 := congrFun h0 i
    rw [Finset.sum_apply] at h1 ⊢
    rw [← AddSubmonoidClass.coe_finsetSum, ← map_sum, h1]
    simp) x hx
  have h2 := congrFun this j
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero, hD, false_or] at h2
  exact Subtype.ext h2

theorem th_finrank {K V X : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (W0 : Submodule K V) (W : X → Submodule K V) (hW : ∀ x, W0 ≤ W x) (XX : Finset X)
    (hi : ∀ φ : X → V, (∀ x ∈ XX, φ x ∈ W x) → ∑ x ∈ XX, φ x ∈ W0 → ∀ x ∈ XX, φ x ∈ W0) :
    Module.finrank K (W0 ⊔ ⨆ x ∈ XX, W x : Submodule K V) =
      Module.finrank K W0 + ∑ x ∈ XX, (Module.finrank K (W x) - Module.finrank K W0) := by
  classical
  induction XX using Finset.induction_on with
  | empty =>
    have e : (W0 ⊔ ⨆ x ∈ (∅ : Finset X), W x : Submodule K V) = W0 := by simp
    rw [e, Finset.sum_empty, add_zero]
  | insert a T ha ih =>
    have key : ∀ (w : V) (φ : X → V), w ∈ W a → (∀ x ∈ T, φ x ∈ W x) → w + ∑ x ∈ T, φ x ∈ W0 →
        w ∈ W0 ∧ ∀ x ∈ T, φ x ∈ W0 := fun w φ hw hφ hs => by
      have hne : ∀ x ∈ T, Function.update φ a w x = φ x := fun x hx =>
        Function.update_of_ne (ne_of_mem_of_not_mem hx ha) _ _
      have := hi (Function.update φ a w) (fun x hx => by
        rcases Finset.mem_insert.mp hx with rfl | hx
        · simpa using hw
        · rw [hne x hx]; exact hφ x hx) (by
        rwa [Finset.sum_insert ha, Function.update_self, Finset.sum_congr rfl hne])
      exact ⟨by simpa using this a (Finset.mem_insert_self _ _),
        fun x hx => hne x hx ▸ this x (Finset.mem_insert_of_mem hx)⟩
    have ih' := ih fun φ hφ hs => (key 0 φ (zero_mem _) hφ (by rwa [zero_add])).2
    have hinf : W a ⊓ (W0 ⊔ ⨆ x ∈ T, W x) = W0 := by
      refine le_antisymm (fun w ⟨hw, hw'⟩ => ?_) (le_inf (hW a) le_sup_left)
      obtain ⟨w0, h0, u, hu, e⟩ := Submodule.mem_sup.mp hw'
      obtain ⟨ν, rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum W u).mp hu
      refine (key w (fun x => -(ν x : V)) hw (fun x _ => neg_mem (ν x).2) ?_).1
      rwa [Finset.sum_neg_distrib, ← e, add_neg_cancel_right]
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (W a) (W0 ⊔ ⨆ x ∈ T, W x)
    have h2 : Module.finrank K W0 ≤ Module.finrank K (W a) := Submodule.finrank_mono (hW a)
    rw [hinf, ih'] at h1
    rw [Finset.iSup_insert, Finset.sum_insert ha, sup_left_comm]
    omega

end AbsoluteGrothendieck.DiscClassDeformation.GrowthVectors
