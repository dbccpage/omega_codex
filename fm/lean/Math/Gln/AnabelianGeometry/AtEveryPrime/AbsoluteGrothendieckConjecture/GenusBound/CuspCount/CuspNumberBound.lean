import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.CuspCount.CuspNumberBound
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusBound.CuspCount.ResidueRelations


namespace AbsoluteGrothendieck.W83.C2
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter
  Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem c2_rel_atEveryPrime (h : InAtEveryPrime p) {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : PreAtEveryPrime A) {M : ModAtEveryPrime X} (z : PtAtEveryPrime M)
    (g : Fin (M.d + 1) → T.KK) (hF : T.Full) (hz : z.Alg A) (hg : OmZAtEveryPrime T.toPre0AtEveryPrime z g)
    (a : Fin (M.d + 1) → Qb p) (ha : ∑ j, a j • g j = 0) :
    ∀ v ∈ cuSAtEveryPrime z, ∑ j, z.G.io (algebraMap (Qb p) ℂ_[p] (a j)) * v j = 0 := by
  intro v hv
  unfold cuSAtEveryPrime at hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨y, hyV, hyC, rfl⟩ := hv
    have h1 := c2_res_atEveryPrime h T z g hF hz hg a ha hyV hyC
    simp only [← map_mul, ← map_sum, h1, map_zero]
  | zero => simp
  | add v w _ _ hv hw => simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hv, hw, add_zero]
  | smul c v _ hv =>
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum, hv, mul_zero]

theorem c2_le_atEveryPrime {X : CtxAtEveryPrime p} {V : Subgroup X.F} {N N' : ℕ} {c : Fin N → Fin X.n} {t : Fin N → X.F}
    {c' : Fin N' → Fin X.n} {t' : Fin N' → X.F} (hD : RepresentsCuspsAtEveryPrime X V c t)
    (hrep : ∀ (c0 : Fin X.n) (t0 : X.F), ∃! i, c' i = c0 ∧ ∃ v ∈ V, ∃ s ∈ Cyc (X.x c0), t0 = v * t' i * s) :
    N ≤ N' := by
  choose φ hφ using fun i => (hrep (c i) (t i)).exists
  have hinj : Function.Injective φ := by
    intro i1 i2 he
    obtain ⟨hc1, v1, hv1, s1, hs1, ht1⟩ := hφ i1
    obtain ⟨hc2, v2, hv2, s2, hs2, ht2⟩ := hφ i2
    rw [he] at hc1 ht1
    have hcc : c i1 = c i2 := hc1.symm.trans hc2
    refine (hD (c i2) (t i2)).unique ⟨hcc, v2 * v1⁻¹, V.mul_mem hv2 (V.inv_mem hv1), s1⁻¹ * s2,
      (Cyc (X.x (c i2))).mul_mem ((Cyc (X.x (c i2))).inv_mem (hcc ▸ hs1)) hs2, ?_⟩
      ⟨rfl, 1, V.one_mem, 1, (Cyc (X.x (c i2))).one_mem, by group⟩
    rw [ht1, ht2]; group
  simpa using Fintype.card_le_of_injective φ hinj

end

end AbsoluteGrothendieck.W83.C2
