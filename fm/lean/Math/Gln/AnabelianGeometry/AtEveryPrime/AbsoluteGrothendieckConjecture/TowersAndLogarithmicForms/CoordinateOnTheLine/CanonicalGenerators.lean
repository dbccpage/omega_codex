import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CoordinateOnTheLine.CanonicalGenerators
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.GaloisTheoryOfTower.FunctionFields
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.LogarithmicFormStatements

namespace AbsoluteGrothendieck.CrossedProductTowers.CoordinateOnTheLine
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CrossedProductTowers.LN AbsoluteGrothendieck.CrossedProductTowers.GA

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem additive_apply_conj_eq_atEveryPrime {G : Type} [AddCommGroup G] {f : X.F → G} (hf : ∀ a b, f (a * b) = f a + f b) (t x : X.F) :
    f (t * x * t⁻¹) = f x := by
  have h1 : f 1 = 0 := by
    have h := hf 1 1
    rw [mul_one] at h
    exact add_left_cancel (a := f 1) (by rw [← h, add_zero])
  have h2 : f t + f t⁻¹ = 0 := by rw [← hf, mul_inv_cancel, h1]
  rw [hf, hf, add_comm (f t), add_assoc, h2, add_zero]

theorem additive_map_one_eq_zero_atEveryPrime {G : Type} [AddCommGroup G] {f : X.F → G} (hf : ∀ a b, f (a * b) = f a + f b) : f 1 = 0 := by
  have h := hf 1 1
  rw [mul_one] at h
  exact add_left_cancel (a := f 1) (by rw [← h, add_zero])

theorem exists_hom_and_form_with_cusp_values_atEveryPrime (hC : Cus_Cut_atEveryPrime p) (r : Fin X.n → ℤ_[p]) (hr : ∑ c, r c = 0) :
    (∃ l, IsHom p ⊤ l ∧ ∀ c, l (X.x c) = r c) ∧ ∃ w ∈ WeightOneHomomorphismsAtEveryPrime A ⊤, ∀ c, w (X.x c) = GaussFieldAbelConverse.zc p (r c) := by
  obtain ⟨-, N, ci, ti, hu, hy⟩ := hC X A ⊤ isOpen_coe_top_subgroup_atEveryPrime
  have hinj : Function.Injective ci := by
    intro i j hij
    have hi : ci i = ci i ∧ ∃ v ∈ (⊤ : Subgroup X.F), ∃ s ∈ Cyc (X.x (ci i)), (1 : X.F) = v * ti i * s :=
      ⟨rfl, (ti i)⁻¹, Subgroup.mem_top _, 1, Subgroup.one_mem _, by group⟩
    have hj : ci j = ci i ∧ ∃ v ∈ (⊤ : Subgroup X.F), ∃ s ∈ Cyc (X.x (ci i)), (1 : X.F) = v * ti j * s :=
      ⟨hij.symm, (ti j)⁻¹, Subgroup.mem_top _, 1, Subgroup.one_mem _, by group⟩
    exact (hu (ci i) 1).unique hi hj
  have hsurj : Function.Surjective ci := fun c0 => ⟨_, ((hu c0 1).exists.choose_spec).1⟩
  let eqv := Equiv.ofBijective ci ⟨hinj, hsurj⟩
  obtain ⟨-, -, h3⟩ := hy (fun i => (ti i * X.x (ci i) * (ti i)⁻¹) ^
    (⊤ : Subgroup X.F).relIndex (Cyc (ti i * X.x (ci i) * (ti i)⁻¹))) (fun i => rfl)
  have hs : ∑ i, r (ci i) = 0 := by rw [← hr]; exact Fintype.sum_equiv eqv _ _ (fun i => rfl)
  obtain ⟨⟨l, hl, hl2⟩, w, hw, hw2⟩ := h3 (fun i => r (ci i)) hs
  simp only [Subgroup.relIndex_top_left, pow_one] at hl2 hw2
  have hla : ∀ a b, l (a * b) = l a + l b := fun a b => hl.2 a (Subgroup.mem_top a) b (Subgroup.mem_top b)
  have hwa : ∀ a b, w (a * b) = w a + w b := fun a b => hw.2.1 a (Subgroup.mem_top a) b (Subgroup.mem_top b)
  refine ⟨⟨l, hl, fun c => ?_⟩, w, hw, fun c => ?_⟩
  · have h := hl2 (eqv.symm c)
    rw [additive_apply_conj_eq_atEveryPrime hla] at h
    have he : ci (eqv.symm c) = c := eqv.apply_symm_apply c
    rw [he] at h; exact h
  · have h := hw2 (eqv.symm c)
    rw [additive_apply_conj_eq_atEveryPrime hwa] at h
    have he : ci (eqv.symm c) = c := eqv.apply_symm_apply c
    rw [he] at h; exact h

theorem sum_single_sub_single_eq_zero_atEveryPrime (c c' : Fin X.n) : ∑ i, (Pi.single c (1 : ℤ_[p]) - Pi.single c' 1 : Fin X.n → ℤ_[p]) i = 0 := by
  simp [Finset.sum_sub_distrib]

theorem cusp_generator_ne_one_of_two_le_atEveryPrime (A : ArithAtEveryPrime X) (hC : Cus_Cut_atEveryPrime p) (h2 : 2 ≤ X.n) (c : Fin X.n) : X.x c ≠ 1 := by
  have : Nontrivial (Fin X.n) := Fin.nontrivial_iff_two_le.2 h2
  obtain ⟨c', hc'⟩ := exists_ne c
  obtain ⟨⟨l, hl, hl2⟩, -⟩ := exists_hom_and_form_with_cusp_values_atEveryPrime (A := A) hC _ (sum_single_sub_single_eq_zero_atEveryPrime c c')
  have hla : ∀ a b, l (a * b) = l a + l b := fun a b => hl.2 a (Subgroup.mem_top a) b (Subgroup.mem_top b)
  intro h
  have := hl2 c
  rw [h, additive_map_one_eq_zero_atEveryPrime hla] at this
  simp [hc'.symm] at this

theorem exists_apply_ofAdd_eq_of_mem_cyc_atEveryPrime {e : Multiplicative ℤ_[p] →* X.F} (he : Continuous e) {x : X.F} (h1 : e (Multiplicative.ofAdd 1) = x)
    {g : X.F} (hg : g ∈ Cyc x) : ∃ u : ℤ_[p], e (Multiplicative.ofAdd u) = g := by
  have hcl : IsClosed (Set.range fun u : ℤ_[p] => e (Multiplicative.ofAdd u)) :=
    (isCompact_range (he.comp continuous_ofAdd)).isClosed
  have hsub : ((Subgroup.zpowers x : Subgroup X.F) : Set X.F) ⊆ Set.range fun u : ℤ_[p] => e (Multiplicative.ofAdd u) := by
    rintro _ ⟨k, rfl⟩
    refine ⟨(k : ℤ_[p]), ?_⟩
    simp only
    rw [← h1, ← map_zpow, ← ofAdd_zsmul, zsmul_one]
  have hg' : g ∈ closure ((Subgroup.zpowers x : Subgroup X.F) : Set X.F) := by
    rw [← Subgroup.topologicalClosure_coe]; exact hg
  exact closure_minimal hsub hcl hg'

theorem eq_one_of_mem_cyc_one₃_atEveryPrime {g : X.F} (hg : g ∈ Cyc (1 : X.F)) : g = 1 := by
  have hg' : g ∈ closure ((Subgroup.zpowers (1 : X.F) : Subgroup X.F) : Set X.F) := by
    rw [← Subgroup.topologicalClosure_coe]; exact hg
  rw [Subgroup.zpowers_one_eq_bot, Subgroup.coe_bot, closure_singleton] at hg'
  exact hg'

end

end AbsoluteGrothendieck.CrossedProductTowers.CoordinateOnTheLine
