import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.Assembly.OneCuspLocal
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.Reduction.Lemmas
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPIsomorphisms.Assembly.GeometricIsomorphism
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPIsomorphisms.Assembly.Conjugation


namespace AbsoluteGrothendieck.ProPCurveIsomorphisms.ProPIsomorphismAssembly
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.ClassGroupPTorsion

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem local_theorem_one_cusp_good_section_atEveryPrime (h : InAtEveryPrime p) (hL : L1cAtEveryPrime p) (hZ : Zen_Cut_atEveryPrime p) (hS : Sub_Cut_atEveryPrime p) (hD : DescentTheoremAtEveryPrime p) (hQ : Quot_Cut_atEveryPrime p)
    (hT : TowerPropertyAtEveryPrime p) (hE : OneCuspConclusionAtEveryPrime p) : LocalTheoremOneCuspAtEveryPrime p := by
  intro X A c0 hc hn hns
  obtain ⟨V, _, G3, H3, ρ1, ρ, g, n, α, β, y, c1, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ :=
    hS X A c0 hc hns
  obtain ⟨M, _, _, _, _, _, b, S, π, a, ε, hX⟩ := (isCurve1_iff p ρ1 y g).1
    (hL _ (cuspSectionArithActionAtEveryPrime h.w.w.ex a6 a7 a10 a8 a9) c1 a10 a11 a12)
  obtain ⟨ac, d1, d2, d3⟩ := hD a6.1.1 G3 V ρ1 g n y M b S π a ε (ArithSemidirectProduct₂AtEveryPrime A)
    (A.G1.subtype.comp SemidirectProduct.rightHom) (semidirectConjActionAtEveryPrime V a2 a3) hX a8.1 a11 a6.2.1.2.1 fun e =>
      ⟨((semidirectConj_cont_atEveryPrime e).comp continuous_subtype_val).subtype_mk _, semidirectConjAction_keep_atEveryPrime V a2 a3 h.w.w.cuspCondition₂ hZ a13 e,
        semidirectConjAction_mor_atEveryPrime V a2 a3 a1 a4 a5 e⟩
  obtain ⟨c1', c2, c3⟩ := grp_eps_cus_of_isCurveW hX
  obtain ⟨T, _, t1, t2⟩ := hQ X A V M n y b S π ε ac a1 a2 c1' c2 c3 a13 (fun c c' t ht =>
      ((h.w.w.cuspCondition₂ _ (cuspSectionArithActionAtEveryPrime h.w.w.ex a6 a7 a10 a8 a9) ⊤ isOpen_univ).1 c c' 1 t (y c)
        ((hZ (cuspSectionMarkedGroupAtEveryPrime h.w.w.ex a6 a7 a10)).1 c) (by simpa using GM.mem_procyclic_self₃ (y c))
        (by rw [← ht]; exact GM.mem_procyclic_self₃ (y c))).1)
    (by rw [hX.1]; exact a14) (fun e => by
      obtain ⟨ψ, Ψ, k1, k2⟩ := d1 e
      exact (semi_KF k2 (d2 e ψ Ψ k1 k2) _).2 k1)
    (fun γ z => d2 _ (RingEquiv.refl M) γ.toRingEquiv (fun _ => rfl) (by
      have : semidirectConjActionAtEveryPrime V a2 a3 (SemidirectProduct.inl (π γ : X.F) : ArithSemidirectProduct₂AtEveryPrime A) = MulAut.conj (π γ) :=
        MulEquiv.ext fun v => Subtype.ext (by simp [semidirectConjAction_val_atEveryPrime, semidirectConj_def_atEveryPrime])
      rw [this]
      exact ind_refl_conj π γ) z)
    (fun z => by
      obtain ⟨N, U, n1, n2, n3⟩ := d3 a8.2.1 z
      refine ⟨N.map V.subtype, U ⊓ G3, a1.isOpenMap_subtype_val _ n1, n2.inter a8.1, fun e ⟨u, hu, hu2⟩ he => ?_⟩
      refine n3 e ⟨_, he.2⟩ u hu he.1 rfl fun v => Subtype.ext ?_
      rw [semidirectConjAction_val_atEveryPrime, semidirectConj_def_atEveryPrime, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, a5 _ e.right v rfl, ← hu2]
      rfl)
  exact hE X A T hn ⟨t1.1, hT X A T t1 t2, t1.2.1, t1.2.2⟩ t2

theorem localTheoremPositiveCusps_of_oneCusp_atEveryPrime (h : InAtEveryPrime p) (hL : L1cAtEveryPrime p) (h1 : LocalTheoremOneCuspAtEveryPrime p) : LocalTheoremPositiveCuspsAtEveryPrime p := by
  intro G1 H0 F _ _ _ _ _ _ ρ1 ρ g n α β x c0 hyp hW hE hT hat hN
  rcases Nat.lt_or_ge n 2 with hn | hn
  · exact h1 _ (cuspSectionArithActionAtEveryPrime h.w.w.ex hyp hW hat hE hT) c0 hat (by have := hyp.2.1.1; show n = 1; omega)
      (TowerReduction₂.noStableNoncuspidalClass_of_ext_atEveryPrime hyp hE hN)
  · exact hL _ (cuspSectionArithActionAtEveryPrime h.w.w.ex hyp hW hat hE hT) c0 hat hn (TowerReduction₂.noStableNoncuspidalClass_of_ext_atEveryPrime hyp hE hN)

end

end AbsoluteGrothendieck.ProPCurveIsomorphisms.ProPIsomorphismAssembly
