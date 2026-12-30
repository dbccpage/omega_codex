import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UnramifiedTowers.FormStabilizer.TowerAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.Hypotheses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.BranchPointFromStatements

namespace AbsoluteGrothendieck.UnramifiedTowerOpen.ZeroDeterminedByForm
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY AbsoluteGrothendieck.UnramifiedTowerOpen.TowerFormStabilizer
noncomputable section

def conjDerivation {k K : Type} [Field k] [Field K] [Algebra k K] (γ : K ≃ₐ[k] K) (D : Derivation k K K) :
    Derivation k K K :=
  Derivation.mk' (γ.symm.toLinearMap ∘ₗ (D : K →ₗ[k] K) ∘ₗ γ.toLinearMap) fun a b => by
    simp [Derivation.leibniz]

theorem conjDerivation_apply {k K : Type} [Field k] [Field K] [Algebra k K] (γ : K ≃ₐ[k] K) (D : Derivation k K K)
    (a : K) : γ (conjDerivation γ D a) = D (γ a) := γ.apply_symm_apply _

theorem eqOn_adjoin_of_eqOn_generators {k K Ω : Type} [Field k] [Field K] [Algebra k K] [Field Ω] (io io' : K →+* Ω) (S : Set K)
    (h0 : ∀ s : k, io' (algebraMap k K s) = io (algebraMap k K s)) (h1 : ∀ s ∈ S, io' s = io s) :
    ∀ a ∈ IntermediateField.adjoin k S, io' a = io a := by
  intro a ha
  induction ha using IntermediateField.adjoin_induction with
  | mem x hx => exact h1 x hx
  | algebraMap s => exact h0 s
  | add x y _ _ a b => rw [map_add, map_add, a, b]
  | inv x _ a => rw [map_inv₀, map_inv₀, a]
  | mul x y _ _ a b => rw [map_mul, map_mul, a, b]

variable (p : ℕ) [Fact p.Prime]

theorem zero_determined_by_form : Sep_Cut p := by
  intro X A T M z g io io' q q' hE hA hO hS hq hq' h0 hEq
  have h := (W82.towerBranchPoint_hypotheses p).h
  have hEF := (W82.pointFormValueAtZero_holds_of_hypotheses p (W82.towerBranchPoint_hypotheses p) X A T M).2 z g
  have hg : g ≠ 0 := by
    intro e
    have hx : T.x ∈ T.M ⊤ := (T.M ⊤).algebraMap_mem RatFunc.X
    have h1 : IntermediateField.adjoin (Qb p) {z : T.KK | ∃ a ∈ Set.range g, ∃ a' ∈ Set.range g, z = a / a'} ≤ ⊥ := by
      refine IntermediateField.adjoin_le_iff.mpr ?_
      rintro _ ⟨_, ⟨j, rfl⟩, _, -, rfl⟩
      rw [e, Pi.zero_apply, zero_div]
      exact zero_mem _
    obtain ⟨s, hs⟩ := IntermediateField.mem_bot.mp (h1 (hS.1 _ hx))
    exact hq.2.1 ((z.G.memIffMemRangeEmbedding _).mpr ⟨_, by rw [← hs, hq.1 s]⟩)
  have h0' : ∑ j, z.G.θ j * io' (g j) = 0 := (hEF io' q' hA hO hq').1.mpr fun k => by
    simpa only [hEq] using (hEF io q hA hO hq).1.mp h0 k
  have := (h.gal X A T.toPre0 ⊤ W83.CuspsOfOpenSubgroups₂.top_open).1
  obtain ⟨Dx, hD, -⟩ := (h.om X A T ⊤ W83.CuspsOfOpenSubgroups₂.top_open).2
  obtain ⟨hs, hE1⟩ := ((hEF io q hA hO hq).2 h0 hg).2 Dx hD
  have hE2 := ((hEF io' q' hA hO hq').2 h0' hg).2
  obtain ⟨k0, hk0⟩ := Function.ne_iff.mp hg
  have hk : g k0 ≠ 0 := hk0
  have n1 : io (g k0) ≠ 0 := (map_ne_zero io).mpr hk
  have n2 : io' (g k0) ≠ 0 := (map_ne_zero io').mpr hk
  have hμ : ∀ j, io' (g j) = io' (g k0) / io (g k0) * io (g j) := by
    intro j
    obtain ⟨hs', hE3⟩ := hE2 Dx hD
    have a1 := hEq j k0
    have a2 := hEq k0 k0
    rw [hE1, hE3, div_eq_div_iff hs hs'] at a1 a2
    rw [div_mul_eq_mul_div, eq_div_iff n1]
    apply mul_left_cancel₀ (mul_ne_zero hs n2)
    linear_combination io (g k0) * a1 - io (g j) * a2
  have hag : ∀ a ∈ T.M ⊤, io' a = io a := fun a ha =>
    eqOn_adjoin_of_eqOn_generators io io' _ (fun s => (hq'.1 s).trans (hq.1 s).symm) (by
      rintro _ ⟨_, ⟨j, rfl⟩, _, ⟨k, rfl⟩, rfl⟩
      rw [map_div₀, map_div₀, hμ j, hμ k, mul_div_mul_left _ _ (div_ne_zero n2 n1)]) a (hS.1 a ha)
  obtain ⟨m, hm⟩ := W83.CuspsOfOpenSubgroups₂.galois_exists_action_of_agree_on_base h T io io' hag
  set γ := towerAlgEquiv T.toPre0 hE m with hγ
  have hm' : ∀ a, io' a = io (γ a) := fun a => by rw [hm, hγ, towerAlgEquiv_a]
  set la := γ (g k0) / g k0 with hla
  have hl : io la = io' (g k0) / io (g k0) := by rw [hla, map_div₀, ← hm']
  have hγg : ∀ j, γ (g j) = la * g j := fun j => io.injective (by rw [← hm', map_mul, hl, ← hμ j])
  have hx : γ T.x = T.x := by rw [hγ, towerAlgEquiv_a, towerAct_coordinate T.toPre0 hE]
  obtain ⟨hs', hE3⟩ := hE2 (conjDerivation γ Dx) (γ.injective (by rw [conjDerivation_apply, hx, hD, map_one]))
  have hsum : ∑ l, z.G.θ l * io' (conjDerivation γ Dx (g l)) = io la * ∑ l, z.G.θ l * io (Dx (g l)) := by
    have : ∀ l, z.G.θ l * io' (conjDerivation γ Dx (g l)) =
        io la * (z.G.θ l * io (Dx (g l))) + io (Dx la) * (z.G.θ l * io (g l)) := fun l => by
      rw [hm', conjDerivation_apply, hγg, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
      ring
    simp only [this]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h0, mul_zero, add_zero]
  have hone : la = 1 := by
    have a2 := hEq k0 k0
    rw [hE1, hE3, div_eq_div_iff hs hs', hsum, hm' (g k0), hγg, map_mul] at a2
    have n3 : io la ≠ 0 := hl ▸ div_ne_zero n2 n1
    apply io.injective
    rw [map_one]
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero n1 n1) hs) n3)
    linear_combination a2
  have hmV : m ∈ M.V := hS.2 m (by
    rintro _ ⟨j, rfl⟩
    rw [← towerAlgEquiv_a T.toPre0 hE, ← hγ, hγg, hone, one_mul])
  intro a ha
  rw [hm, ha m ⟨mem_geometricGroup_of_eq_top T.toPre0 hE m, hmV⟩]

end
end AbsoluteGrothendieck.UnramifiedTowerOpen.ZeroDeterminedByForm
