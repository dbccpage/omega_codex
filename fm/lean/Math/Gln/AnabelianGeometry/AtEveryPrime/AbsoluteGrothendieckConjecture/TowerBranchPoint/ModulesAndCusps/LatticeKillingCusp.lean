import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.ModulesAndCusps.LatticeKillingCusp
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspGroups.Span
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.FormDescent
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.ModulesAndCusps.LatticeMapFromKernels
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.ModulesAndCusps.FullModulePullback
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.Statement

namespace AbsoluteGrothendieck.W82.Md
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem cuspKillingLatticeExists_of_hypotheses_atEveryPrime (h : InAtEveryPrime p) : CuspKillingLatticeExistsAtEveryPrime p := by
  intro X A c0 c t hat hI
  obtain ⟨N0, hN0, hcap⟩ := h.h.cap X A c0 c t hat hI
  refine ⟨N0, hN0, fun M z hMN hz hdie => ?_⟩
  obtain ⟨⟨y, hy⟩, hcap'⟩ := hcap M.V M.ex.1 hMN
  obtain ⟨Y, A', π, hc, -, -⟩ := hcap' y hy
  obtain ⟨Mf, M', z', hVf, hM'V, hf', hz', hab⟩ := exists_full_module_pullback₂_atEveryPrime h hy hc
  have hyU : y ∈ M.V := hc.2.1
  have hπy : π y = 1 := by
    have h1 := (AbsoluteGrothendieck.TowerFormsPoints.KY.cap_map_eq_one_of_mem_cyc_conj_atEveryPrime hc M.V.one_mem (AbsoluteGrothendieck.TowerFormsPoints.KY.self_cyc (1 * y * 1⁻¹))).2
    simpa using h1
  have hyab : Mf.ab y = 0 := (hab y).2 (by rw [hπy]; exact module_ab_one_atEveryPrime M')
  have hK : ∀ w ∈ WeightOneHomomorphismsAtEveryPrime A Mf.V, w y = 0 → ∀ v ∈ Mf.V, Mf.ab v = 0 → w v = 0 := by
    intro w hw h0 v hv hv0
    rw [hVf] at hw hv
    obtain ⟨w', a1, a2⟩ := AbsoluteGrothendieck.TowerFormsPoints.KY.exists_weightOne_descent_to_cap_atEveryPrime hc w hw h0
    obtain ⟨U2, b1, b2⟩ := hz'
    obtain ⟨c1, c2, U3, c3, c4⟩ := a1
    have hπv : π v ∈ M'.V := by rw [hM'V]; trivial
    rw [a2 v hv]
    exact (hf' ⟨π v, hπv⟩).mp ((hab v).1 hv0) _ (AbsoluteGrothendieck.TowerFormsPoints.CU.restrict_mem_weightOneHom₂_atEveryPrime A' (w := w')
      ⟨c1.mono fun _ _ => trivial, fun a _ b _ => c2 a trivial b trivial, U2 ⊓ U3, b1.inter c3,
        fun u hu a ha => ⟨(b2 u hu.1 a ha).1, (c4 u hu.2 a trivial).2⟩⟩)
  have hker : ∀ v ∈ Mf.V, Mf.ab v = 0 → M.ab v = 0 := by
    intro v hv hv0
    refine AbsoluteGrothendieck.TowerFormsPoints.KY.eq_zero_of_forall_form_eq_zero_atEveryPrime h.h z _ fun j => ?_
    have hw : (fun v => form (z.c j) (M.ab v)) ∈ WeightOneHomomorphismsAtEveryPrime A Mf.V := by
      rw [hVf]; exact AbsoluteGrothendieck.TowerFormsPoints.CU.form_ab_mem_weightOne_atEveryPrime A M z hz j
    refine hK _ hw ?_ v hv hv0
    show form (z.c j) (M.ab y) = 0
    rw [hdie y (hy ▸ AbsoluteGrothendieck.TowerFormsPoints.KY.self_cyc y)]
    simp [form]
  obtain ⟨πs, hπs⟩ := exists_linearMap_of_ker_le_atEveryPrime Mf M hVf hker
  have hU : ∃ U : Subgroup (padicAbsGaloisGroup p), IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
      ∀ u : A.G1, (u : padicAbsGaloisGroup p) ∈ U → ∀ v ∈ Mf.V, Mf.ab v = 0 → Mf.ab (A.ρ1 u v) = 0 := by
    obtain ⟨U0, hU0, halg⟩ := AbsoluteGrothendieck.TowerFormsPoints.KY.form_capPreimage_galois_equivariant_atEveryPrime hc z' hz'
    refine ⟨U0, hU0, fun u hu v hv hv0 => ?_⟩
    have hv' : v ∈ AbsoluteGrothendieck.TowerFormsPoints.CU.capPreimageAtEveryPrime hc M'.V := by
      rw [AbsoluteGrothendieck.TowerFormsPoints.CU.mem_capPreimage_atEveryPrime, hM'V]
      exact ⟨hVf ▸ hv, trivial⟩
    rw [hab]
    rw [hab] at hv0
    refine AbsoluteGrothendieck.TowerFormsPoints.KY.eq_zero_of_forall_form_eq_zero_atEveryPrime h.h z' _ fun j => ?_
    have h0 : form (z'.c j) (0 : Fin M'.h → ℤ_[p]) = 0 := by simp [form]
    have h1 := AbsoluteGrothendieck.TowerFormsPoints.KY.galois_smul_add (u : padicAbsGaloisGroup p) 0 0
    rw [add_zero] at h1
    have h2 : (u : padicAbsGaloisGroup p) • (0 : ℂ_[p]) = 0 := left_eq_add.mp h1
    rw [(halg u hu v hv').2 j, hv0, h0, h2, mul_zero]
  obtain ⟨zf, s, hs0, -, hzf⟩ := (h.step0 X M Mf z πs hVf hπs).2 A hz hU
  have hyf : y ∈ Mf.V := by rw [hVf]; exact hyU
  exact ⟨y, Mf, zf, s, hs0, hzf, ⟨M.ex.1, hVf.le, hy, hyf, hyab⟩, hK⟩

end

end AbsoluteGrothendieck.W82.Md
