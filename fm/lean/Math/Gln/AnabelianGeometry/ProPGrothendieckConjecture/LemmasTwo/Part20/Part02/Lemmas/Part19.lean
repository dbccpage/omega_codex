import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part02.Lemmas.Part20
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part02.Lemmas.Part21
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.ProperCurves.Eigenvectors

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
open Filter Topology ProPGrothendieck.IR ProPGrothendieck.CurvesOverTowers ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Multiplicative
theorem mainStatement_of_hypotheses (sm : CurvesOverTowers.SmallGroupProperties) (bv : CurvesOverTowers.SmallTowerSecondLemma) : SmallGroupLiftsToVertices := by
  intro p hp Y k G k0 gd rg K Ω E _ _ _ _ _ _ _ _ X ι α a1 a2 a3 a4
  have p2 := Y.odd
  have : T2Space E := inferInstance
  refine ⟨fun a ha b hb y => ?_, fun O I _ F W h A S H => ?_⟩
  · rw [Prod.fst_mul, Prod.snd_mul, map_mul, AlgEquiv.mul_apply, AlgEquiv.mul_apply, ha, hb]
  obtain ⟨M, κ, cM, sub, op, -⟩ := a4 0
  have ej : IsClosedEmbedding X.j := X.j.continuous_toFun.isClosedEmbedding X.inj
  have cα : Continuous fun z : E × Y.Q => α z.1 z.2 := ej.isInducing.continuous_iff.2 (by
    rw [show (X.j ∘ fun z : E × Y.Q => α z.1 z.2) = fun z => z.1 * X.j z.2 * z.1⁻¹ from funext fun z => a3 _ _]
    exact (continuous_fst.mul (X.j.continuous_toFun.comp continuous_snd)).mul continuous_fst.inv)
  obtain ⟨t, tp, te⟩ := ej.isInducing.isOpen_iff.1 O.isOpen
  obtain ⟨UE, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one tp (show (1 : E) ∈ t from map_one X.j ▸ te.ge (one_mem O))
  have jO : ∀ q, X.j q ∈ UE → q ∈ O := fun q m => te.le (hU m)
  obtain ⟨E₁, n, ρ, cρ, hρ⟩ := exists_rep_on_characters_open_subgroup Y O α cα
  have near : ∀ b, ∃ T : Set (F b).Ω, ∃ (kb : ℕ) (Ub : OpenSubgroup (padicAbsGaloisGroup p)) (πb : Ub →* GL (Fin kb) ℤ_[p]) (Vb : OpenSubgroup (padicAbsGaloisGroup p)), Continuous πb ∧ (∀ σ, σ ∈ Vb ↔ ∃ g ∈ (F b).PointwiseFixingSubgroup T, (F b).res g = σ) ∧
      ∀ g ∈ (F b).PointwiseFixingSubgroup T, g ∈ (F b).PointwiseFixingSubgroup (S b) ∧ (∃ e ∈ UE, ActsUpToConjugation α (MotivicMarkedExtensions.PairsOverPlace X.π.toMonoidHom ι) (W b) (h b) g e 1) ∧ ∃ hh : (F b).res g ∈ Ub, πb ⟨_, hh⟩ = 1 ↔ CurvesOverTowers.InertiaElementCondition (W b) g := fun b => by
    obtain ⟨S1, f1, h1⟩ := (H b).1.2.2.2.2.2 (UE : Set E) (UE.isOpen.mem_nhds (one_mem _))
    obtain ⟨-, kb, Ub, πb, cb, S2, f2, h2⟩ := bv p _ p2 (W b)
    obtain ⟨_, _, _, θ, _, tr⟩ := (W b).lv
    obtain ⟨Vb, hV⟩ := HyperbolicCurves.p3_op' p2 tr (((H b).2.union f1).union f2)
    exact ⟨_, kb, Ub, πb, Vb, cb, hV, fun g m => ⟨Fx_le_Fx_of_subset (fun _ o => .inl (.inl o)) m, h1 g (Fx_le_Fx_of_subset (fun _ o => .inl (.inr o)) m), h2 g (Fx_le_Fx_of_subset (fun _ o => .inr o) m)⟩⟩
  choose T kk Ub πb Vb cb hV hT using near
  let V : OpenSubgroup (padicAbsGaloisGroup p) := ⟨⨅ b, (Vb b).toSubgroup, by
    change IsOpen ((⨅ b, (Vb b).toSubgroup : Subgroup (padicAbsGaloisGroup p)) : Set (padicAbsGaloisGroup p))
    rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun b => (Vb b).isOpen⟩
  have g0 := inertiaSubgroup_base sm p2 cM op ((UE.toOpenSubgroup ⊓ E₁).prod V)
  have m0 : ∀ z ∈ M ⊓ ((UE.toOpenSubgroup ⊓ E₁).prod V).toSubgroup, z ∈ M ∧ z.1 ∈ UE ∧ z.1 ∈ E₁ ∧ ∀ b, z.2 ∈ Vb b := fun z m => ⟨m.1, m.2.1.1, m.2.1.2, fun b => Subgroup.mem_iInf.1 m.2.2 b⟩
  obtain ⟨C1, l1, g1, k1⟩ := exists_le_killed_by_continuous_family sm p2 g0 Ub kk πb cb fun b z m => by
    obtain ⟨g, gT, gr⟩ := (hV b z.2).1 ((m0 z m).2.2.2 b)
    exact gr ▸ (hT b g gT).2.2.1
  obtain ⟨C2, l2, g2, k2⟩ := inertiaSubgroup_k1 sm p2 g1 E₁ ρ cρ fun z m => (m0 z (l1 m)).2.2.1
  obtain ⟨C3, l3, g3, k3⟩ := inertiaSubgroup_k2 sm p2 g2
  refine ⟨_, g3.2, (g3.1.isCompact.image continuous_snd).isClosed, fun σ hσ => ?_⟩
  obtain ⟨z, hz, rfl⟩ := hσ
  obtain ⟨zM, zU, zE, zV⟩ := m0 z (l1 (l2 (l3 hz)))
  refine ⟨z.1, hρ ⟨z.1, zE⟩ (k2 z (l3 hz) zE), fun b => ?_⟩
  obtain ⟨g, gT, gr⟩ := (hV b z.2).1 (zV b)
  obtain ⟨gS, ⟨e, eU, pa⟩, hu, hi⟩ := hT b g gT
  have zP : (z.1, (F b).res g) ∈ MotivicMarkedExtensions.PairsOverPlace X.π.toMonoidHom ι := by rw [gr]; exact sub zM
  have pe : X.π e = X.π z.1 := AlgEquiv.ext fun y => ι.injective ((pa.2.1 y).trans (zP y).symm)
  obtain ⟨q, hq⟩ := (X.ex (e * z.1⁻¹)).1 (by rw [map_mul, map_inv, pe, mul_inv_cancel])
  have pi1 : ∀ (τ : padicAbsGaloisGroup p) (hτ : τ ∈ Ub b), τ = z.2 → πb b ⟨τ, hτ⟩ = 1 := by
    rintro _ hτ rfl
    exact k1 b z (l2 (l3 hz)) hτ
  refine ⟨g, gS, q, jO q (hq ▸ mul_mem eU (inv_mem zU)), gr, ⟨pa.1, gr ▸ k3 z hz, hi.1 (pi1 _ hu gr)⟩, pa.1, zP, fun t m => ?_⟩
  rw [pa.2.2 t m, one_mul, inv_one, mul_one]
  apply X.inj
  rw [a3, map_mul, map_mul, map_inv, a3, hq]
  group
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
