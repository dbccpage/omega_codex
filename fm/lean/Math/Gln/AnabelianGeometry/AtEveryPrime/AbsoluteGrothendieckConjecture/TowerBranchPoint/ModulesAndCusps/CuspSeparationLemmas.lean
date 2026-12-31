import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.ModulesAndCusps.CuspSeparationLemmas
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.NonzeroMultiplier
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.Defs

namespace AbsoluteGrothendieck.W82.Md
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_third_cusp_group_atEveryPrime (h : InAtEveryPrime p) {X : CtxAtEveryPrime p} (A : ArithAtEveryPrime X) (hn : 2 ≤ X.n) (c : Fin X.n) (t : X.F)
    (C' : Subgroup X.F) : ∃ t'' : X.F, Cyc (t'' * X.x c * t''⁻¹) ≠ Cyc (t * X.x c * t⁻¹) ∧
      Cyc (t'' * X.x c * t''⁻¹) ≠ C' := by
  obtain ⟨c1, hc1⟩ : ∃ c1 : Fin X.n, c1 ≠ c := by
    haveI : Nontrivial (Fin X.n) := Fin.nontrivial_iff_two_le.mpr hn
    exact exists_ne c
  have hd : ∀ s : X.F, s * X.x c * s⁻¹ ≠ 1 := fun s => AbsoluteGrothendieck.TowerFormsPoints.KY.conj_ne_one_of_ne_one_atEveryPrime (AbsoluteGrothendieck.TowerFormsPoints.KY.cuspElement_ne_one_atEveryPrime X c)
  have descentField1 := h.cen X c t _ (AbsoluteGrothendieck.TowerFormsPoints.KY.self_cyc _) (hd t)
  have hu : ∀ k : ℕ, 0 < k → (t * X.x c1 * t⁻¹) ^ k ∉ Cyc (t * X.x c * t⁻¹) := fun k hk hm => by
    refine AbsoluteGrothendieck.TowerFormsPoints.KY.cuspElement_pow_notMem_cyc_of_ne_atEveryPrime h.h A hc1 hk ?_
    have h1 := (AbsoluteGrothendieck.TowerFormsPoints.KY.cyc_conj_iff t).1 hm
    rwa [conj_pow, show t⁻¹ * (t * X.x c1 ^ k * t⁻¹) * t = X.x c1 ^ k by group] at h1
  have hkf : ∀ f : X.F, f ∉ Cyc (t * X.x c * t⁻¹) → Cyc ((f * t) * X.x c * (f * t)⁻¹) ≠ Cyc (t * X.x c * t⁻¹) := by
    intro f hf he
    apply hf
    apply descentField1.2.2 f
    rw [← he, show f * (t * X.x c * t⁻¹) * f⁻¹ = (f * t) * X.x c * (f * t)⁻¹ by group]
    exact AbsoluteGrothendieck.TowerFormsPoints.KY.self_cyc _
  set u := t * X.x c1 * t⁻¹ with hu_def
  have hu1 : u ∉ Cyc (t * X.x c * t⁻¹) := by simpa using hu 1 one_pos
  have hu2 : u * u ∉ Cyc (t * X.x c * t⁻¹) := by simpa [pow_two] using hu 2 two_pos
  by_cases h1 : Cyc ((u * t) * X.x c * (u * t)⁻¹) = C'
  · refine ⟨u * u * t, hkf _ hu2, fun h2 => hu1 ?_⟩
    have h12 : Cyc ((u * u * t) * X.x c * (u * u * t)⁻¹) = Cyc ((u * t) * X.x c * (u * t)⁻¹) := h2.trans h1.symm
    have hcen1 := h.cen X c (u * t) _ (AbsoluteGrothendieck.TowerFormsPoints.KY.self_cyc _) (hd (u * t))
    have hm : u ∈ Cyc ((u * t) * X.x c * (u * t)⁻¹) := by
      apply hcen1.2.2 u
      rw [← h12, show u * ((u * t) * X.x c * (u * t)⁻¹) * u⁻¹ = (u * u * t) * X.x c * (u * u * t)⁻¹ by group]
      exact AbsoluteGrothendieck.TowerFormsPoints.KY.self_cyc _
    rw [show (u * t) * X.x c * (u * t)⁻¹ = u * (t * X.x c * t⁻¹) * u⁻¹ by group,
      AbsoluteGrothendieck.TowerFormsPoints.KY.cyc_conj_iff, show u⁻¹ * u * u = u by group] at hm
    exact hm
  · exact ⟨u * t, hkf _ hu1, h1⟩

theorem sep_idx_atEveryPrime {X : CtxAtEveryPrime p} {W : Subgroup X.F} {N : ℕ} {ci : Fin N → Fin X.n} {ti : Fin N → X.F} {i : Fin N}
    {ca cb : Fin X.n} {ta tb : X.F}
    (ha : ci i = ca ∧ ∃ v ∈ W, ∃ s ∈ Cyc (X.x ca), ta = v * ti i * s)
    (hb : ci i = cb ∧ ∃ v ∈ W, ∃ s ∈ Cyc (X.x cb), tb = v * ti i * s) :
    ∃ g ∈ W, g * (ta * X.x ca * ta⁻¹) * g⁻¹ = tb * X.x cb * tb⁻¹ := by
  obtain ⟨rfl, va, hva, sa, hsa, rfl⟩ := ha
  obtain ⟨rfl, vb, hvb, sb, hsb, rfl⟩ := hb
  have ea : sa * X.x (ci i) * sa⁻¹ = X.x (ci i) := by rw [AbsoluteGrothendieck.TowerFormsPoints.S8.commute_of_mem_cyc₃ hsa, mul_inv_cancel_right]
  have eb : sb * X.x (ci i) * sb⁻¹ = X.x (ci i) := by rw [AbsoluteGrothendieck.TowerFormsPoints.S8.commute_of_mem_cyc₃ hsb, mul_inv_cancel_right]
  refine ⟨vb * va⁻¹, W.mul_mem hvb (W.inv_mem hva), ?_⟩
  rw [show vb * va⁻¹ * (va * ti i * sa * X.x (ci i) * (va * ti i * sa)⁻¹) * (vb * va⁻¹)⁻¹ =
      vb * ti i * (sa * X.x (ci i) * sa⁻¹) * (ti i)⁻¹ * vb⁻¹ by group,
    show vb * ti i * sb * X.x (ci i) * (vb * ti i * sb)⁻¹ =
      vb * ti i * (sb * X.x (ci i) * sb⁻¹) * (ti i)⁻¹ * vb⁻¹ by group, ea, eb]

theorem exists_mem_cusp_group_form_apply_eq_atEveryPrime {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {W : Subgroup X.F} {N : ℕ} {ci : Fin N → Fin X.n}
    {ti : Fin N → X.F} {i : Fin N} {c0 : Fin X.n} {t0 yi : X.F}
    (ha : ci i = c0 ∧ ∃ v ∈ W, ∃ s ∈ Cyc (X.x c0), t0 = v * ti i * s)
    (hyi : Cyc yi = Cyc (ti i * X.x (ci i) * (ti i)⁻¹) ⊓ W) :
    ∃ y ∈ Cyc (t0 * X.x c0 * t0⁻¹) ⊓ W, ∀ w ∈ WeightOneHomomorphismsAtEveryPrime A W, w y = w yi := by
  obtain ⟨rfl, v, hv, s, hs, rfl⟩ := ha
  have hyiW : yi ∈ Cyc (ti i * X.x (ci i) * (ti i)⁻¹) ⊓ W := hyi ▸ AbsoluteGrothendieck.TowerFormsPoints.KY.self_cyc yi
  have es : s * X.x (ci i) * s⁻¹ = X.x (ci i) := by rw [AbsoluteGrothendieck.TowerFormsPoints.S8.commute_of_mem_cyc₃ hs, mul_inv_cancel_right]
  refine ⟨v * yi * v⁻¹, ⟨?_, W.mul_mem (W.mul_mem hv hyiW.2) (W.inv_mem hv)⟩,
    fun w hw => additive_on_subgroup_map_conj hw.2.1 hv hyiW.2⟩
  rw [show v * ti i * s * X.x (ci i) * (v * ti i * s)⁻¹ =
      v * (ti i * (s * X.x (ci i) * s⁻¹) * (ti i)⁻¹) * v⁻¹ by group, es]
  exact AbsoluteGrothendieck.TowerFormsPoints.KY.conj_mem_cyc_conj_of_mem₄ v hyiW.1

end

end AbsoluteGrothendieck.W82.Md
