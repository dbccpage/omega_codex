import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.FirstPointClasses.CosetMembership
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.FirstPointClasses.ParentClass
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.FirstPointClasses.PointClassForm


namespace AbsoluteGrothendieck.W83.FirstPointClasses
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY Filter
  Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} {M M' : ModAtEveryPrime X}

theorem inv_mul_mem_of_class_at_point_atEveryPrime (h : InAtEveryPrime p) (T : PreAtEveryPrime A) (hE : T.E = ⊤) {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z')
    {g' : ℕ → Fin (M'.d + 1) → T.KK} {B : Finset T.KK} {U : Subgroup (padicInertiaSubgroup p)}
    (hd : ∀ N, DatAtEveryPrime T.toPre0AtEveryPrime (s.pt N) (g' N) B U) (norms_le_uniformBound : BigAtEveryPrime T.toPre0AtEveryPrime M'.V)
    (hext : ∀ (Ω : Type) [Field Ω] (io io' : T.KK →+* Ω), BigAtEveryPrime T.toPre0AtEveryPrime M'.V → (∀ a ∈ T.CoverFunctionField M'.V, io' a = io a) →
      ∃ m ∈ FixAtEveryPrime T.toPre0AtEveryPrime M'.V, ∀ a, io' a = io (T.a m a))
    (W : Subgroup X.F) (hWe : (W : Set X.F) = FixAtEveryPrime T.toPre0AtEveryPrime M'.V) (hWV : ∀ m ∈ W, m ∈ M.V) (hV'W : M'.V ≤ W)
    [Finite (W ⧸ M'.V.subgroupOf W)] {io : T.KK →+* z.G.CC} {v0 v : X.F} {i0 i1 : ℕ → (T.KK →+* z'.G.CC)}
    {x1 : ℕ → z'.G.CC} {q1 : ℕ → (z'.G.De → X.F)}
    (h0 : ∀ a ∈ T.M M'.V, Tendsto (fun N => i0 N a) (hyperfilter ℕ) (𝓝 (s.φ (io (LN.lnAAtEveryPrime T.toPre0AtEveryPrime hE v0 a)))))
    (h1 : ∀ a ∈ T.M M'.V, Tendsto (fun N => i1 N a) (hyperfilter ℕ) (𝓝 (s.φ (io (LN.lnAAtEveryPrime T.toPre0AtEveryPrime hE v a)))))
    (hc : ∀ᶠ N in (hyperfilter ℕ : Filter ℕ), IsPointOnHyperplaneAtEveryPrime T.toPre0AtEveryPrime (s.pt N) (g' N) (i0 N) ∧
      IsPointOnHyperplaneAtEveryPrime T.toPre0AtEveryPrime (s.pt N) (g' N) (i1 N) ∧ IsClassOfPointAtEveryPrime T.toPre0AtEveryPrime (s.pt N) B U (i1 N) (x1 N) (q1 N)) :
    ∀ᶠ N in (hyperfilter ℕ : Filter ℕ), (s.pt N).HasBlockPointAt (x1 N) (fun l => i0 N (g' N l)) → v0⁻¹ * v ∈ W := by
  classical
  by_cases hA : ∀ᶠ N in (hyperfilter ℕ : Filter ℕ), (s.pt N).HasBlockPointAt (x1 N) (fun l => i0 N (g' N l))
  · have hm : ∀ᶠ N in (hyperfilter ℕ : Filter ℕ), ∃ m : X.F, m ∈ W ∧ ∀ a, i1 N a = i0 N (T.a m a) :=
      (hA.and hc).mono fun N hN => by
        obtain ⟨m, hm, he⟩ := exists_mem_fix_of_class_at_point_atEveryPrime h T (hd N) norms_le_uniformBound hext hN.2.2.2 hN.2.1 hN.2.2.1 hN.1
        exact ⟨m, by rw [← SetLike.mem_coe, hWe]; exact hm, he⟩
    obtain ⟨mf, hmf⟩ := Filter.Eventually.choice hm
    obtain ⟨c, hcst⟩ := exists_eventually_eq_of_finite (hyperfilter ℕ) (fun N => if hN : mf N ∈ W then
      (QuotientGroup.mk (⟨mf N, hN⟩ : W) : W ⧸ M'.V.subgroupOf W) else QuotientGroup.mk (1 : W))
    obtain ⟨m0, hm0W, hm0c⟩ : ∃ (m0 : X.F) (hm : m0 ∈ W),
        (QuotientGroup.mk (⟨m0, hm⟩ : W) : W ⧸ M'.V.subgroupOf W) = c := ⟨_, (c.out).2, QuotientGroup.out_eq' c⟩
    have he : ∀ᶠ N in (hyperfilter ℕ : Filter ℕ), ∀ a ∈ T.M M'.V, i1 N a = i0 N (LN.lnAAtEveryPrime T.toPre0AtEveryPrime hE m0 a) := by
      filter_upwards [hmf, hcst] with N hN hN2
      intro a ha
      simp only [dif_pos hN.1] at hN2
      have e1 := QuotientGroup.eq.mp (hm0c.trans hN2.symm)
      rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv] at e1
      rw [hN.2 a, LN.action_eq_lineAction_atEveryPrime T.toPre0AtEveryPrime hE]
      congr 1
      have e2 : mf N = m0 * (m0⁻¹ * mf N) := by group
      rw [e2, LN.lineAction_mul_atEveryPrime, (LN.mem_fixedField_iff_lineAction_atEveryPrime T.toPre0AtEveryPrime hE M'.V a).mp ha _ e1]
    have hlim := fs_lim_atEveryPrime h.w.gal T.toPre0AtEveryPrime hE s (hWV m0 hm0W) h1 h0 he
    have hmem : v0⁻¹ * v = m0 * ((v0 * m0)⁻¹ * v) := by group
    exact Eventually.of_forall fun _ _ => hmem ▸ W.mul_mem hm0W (hV'W hlim)
  · exact (Ultrafilter.eventually_not.mpr hA).mono fun N hN hA' => absurd hA' hN

end

end AbsoluteGrothendieck.W83.FirstPointClasses
