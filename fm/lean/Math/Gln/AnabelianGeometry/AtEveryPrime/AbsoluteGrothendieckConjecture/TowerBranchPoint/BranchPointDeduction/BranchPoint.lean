import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerBranchPoint.BranchPointDeduction.BranchPoint
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.NonzeroMultiplier
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.BranchPointDeduction.LargerGroup


namespace AbsoluteGrothendieck.W82.BranchPointDeduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter Topology AbsoluteGrothendieck.TowerFormsPoints.KY

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem towerHasBranchPoint_of_statements_atEveryPrime (h : InAtEveryPrime p) (hch : ChainOpenNormalCofinalAtEveryPrime p) (h2 : PlaceOverCuspClassAtEveryPrime p) (h3 : ExhaustionAtOneLevelAtEveryPrime p) (h4 : CuspidalPlaceFixedByCuspGroupAtEveryPrime p) :
    L1.TowerHasBranchPointAtEveryPrime p := by
  intro X A c0 hat hn hns
  obtain ⟨c, hc⟩ : ∃ c : Fin X.n, c ≠ c0 := by
    by_contra hno
    push Not at hno
    have h01 := (hno ⟨0, by omega⟩).trans (hno ⟨1, by omega⟩).symm
    simp [Fin.ext_iff] at h01
  have hne : Cyc (1 * X.x c * 1⁻¹) ≠ Cyc (X.x c0) := fun e => by
    have h1 : X.x c ∈ Cyc (1 * X.x c * 1⁻¹) := by simpa using self_cyc (X.x c)
    exact cuspElement_pow_notMem_cyc_of_ne_atEveryPrime h.h A hc one_pos (by rw [pow_one, ← e]; exact h1)
  obtain ⟨N1, hN1, a1⟩ := classesOverCappedCusp_of_hypotheses_atEveryPrime h X A c0 c 1 hat hne
  obtain ⟨N2, hN2, a2⟩ := h2 X A hn hns
  obtain ⟨y, M, z, hB⟩ := a1 (N1 ⊓ N2) (hN1.inter hN2) inf_le_left
  obtain ⟨⟨M', z', e1, e2, e3, e4⟩, T, O, f, hf, α, H, b, hT, hM, hα, hm, hS, hO⟩ :=
    a2 c 1 y _ M z inf_le_right hB
  by_contra hno
  have hD : ∀ d, T.MapsPlaceTo₃ d O O → d = 1 := fun d hd => by
    by_contra h1
    exact hno ⟨T, hT, O, d, h1, hd⟩
  have hY : IsCuspGeneratorAtLevelAtEveryPrime M c f (f * y * f⁻¹) (N1 ⊓ N2) := by
    obtain ⟨⟨b1, b2, b3, -, -⟩, -, b4, -⟩ := hB
    refine ⟨b1, b2, ?_, (b4 f hf).1, (b4 f hf).2⟩
    ext a
    rw [Subgroup.mem_inf, cyc_conj_iff, cyc_conj_iff, b3, Subgroup.mem_inf, one_mul, inv_one, mul_one]
    refine and_congr_right fun _ => ⟨fun h1 => ?_, fun h1 => ?_⟩
    · have := Subgroup.mul_mem _ (Subgroup.mul_mem _ hf h1) (Subgroup.inv_mem _ hf)
      rwa [show f * (f⁻¹ * a * f) * f⁻¹ = a by group] at this
    · exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.inv_mem _ hf) h1) hf
  obtain ⟨N3, hN3, a3⟩ := h3 X A c0 c f _ _ M z α H b T O hn hat hc hY hB.2.1 hα hm hT hM hS hO hD
  have hVo : IsOpen (M.V : Set X.F) := M.ex.1
  obtain ⟨hc1, hc2⟩ := hch X A M.V
  have hcof := hc2 M' z' e1 e2 e3 e4
  set I := Cyc (f * X.x c * f⁻¹) with hI
  let S : {W : Subgroup X.F // IsKernelChainAtEveryPrime M.V W ∧ W ≤ N3} → Set X.F := fun W =>
    {g | g ∈ M.V ∧ ∀ y1 ∈ I ⊓ W.1, LeadAtEveryPrime T.toPre0AtEveryPrime O W.1 (g⁻¹ * y1 * g)}
  have hcj : ∀ W, IsKernelChainAtEveryPrime M.V W → ∀ g ∈ M.V, ∀ y1 ∈ W, g⁻¹ * y1 * g ∈ W := fun W hW g hg y1 h1 => by
    simpa using (hc1 W hVo hW).2.2 g⁻¹ (M.V.inv_mem hg) y1 h1
  have hup : ∀ W', IsKernelChainAtEveryPrime M.V W' → ∀ W : Subgroup X.F, IsOpen (W : Set X.F) → W' ≤ W → ∀ g : X.F,
      (∀ y1 ∈ I ⊓ W', LeadAtEveryPrime T.toPre0AtEveryPrime O W' (g⁻¹ * y1 * g)) → ∀ y1 ∈ I, g⁻¹ * y1 * g ∈ W →
      LeadAtEveryPrime T.toPre0AtEveryPrime O W (g⁻¹ * y1 * g) := fun W' hW' W hW hle g hg y1 h1 h5 => by
    obtain ⟨k, hk, hk2⟩ := exists_pow_mem_of_isOpen₄_atEveryPrime (hc1 W' hVo hW').1 y1
    refine lead_of_lead_pow_of_le₂_atEveryPrime h T O hW (hc1 W' hVo hW').1 hle h5 hk ?_
    have := hg (y1 ^ k) ⟨I.pow_mem h1 k, hk2⟩
    rwa [show g⁻¹ * y1 ^ k * g = (g⁻¹ * y1 * g) ^ k by simpa using (conj_pow (a := g⁻¹) (b := y1) (i := k)).symm]
      at this
  have hcl : ∀ W, IsClosed (S W) := fun W => by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro g hg
    have ho : IsOpen {g' : X.F | g'⁻¹ * g ∈ W.1} := (hc1 W.1 hVo W.2.1).1.preimage (by fun_prop)
    refine mem_of_superset (ho.mem_nhds (by simp)) fun g' h1 h5 => hg ⟨?_, fun y1 h6 => ?_⟩
    · simpa using M.V.mul_mem h5.1 ((hc1 W.1 hVo W.2.1).2.1 h1)
    · intro w hw w' hw' γ γ' b1 b2 b3 b4
      have e : g⁻¹ * y1 * g = (g'⁻¹ * g)⁻¹ * (g'⁻¹ * y1 * g') * (g'⁻¹ * g) := by group
      rw [e, weightOneForm_conj_atEveryPrime hw h1 (hcj _ W.2.1 g' h5.1 y1 h6.2)] at b3
      rw [e, weightOneForm_conj_atEveryPrime hw' h1 (hcj _ W.2.1 g' h5.1 y1 h6.2)] at b4
      exact h5.2 y1 h6 w hw w' hw' γ γ' b1 b2 b3 b4
  haveI : Nonempty {W : Subgroup X.F // IsKernelChainAtEveryPrime M.V W ∧ W ≤ N3} := by
    obtain ⟨W, h1⟩ := hcof N3 hN3
    exact ⟨⟨W, h1⟩⟩
  obtain ⟨g, hg⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S (fun W1 W2 => by
      obtain ⟨W, b1, b2⟩ := hcof (W1.1 ⊓ W2.1) ((hc1 _ hVo W1.2.1).1.inter (hc1 _ hVo W2.2.1).1)
      refine ⟨⟨W, b1, (b2.trans inf_le_left).trans W1.2.2⟩, fun g hg => ⟨hg.1, fun y1 h1 => ?_⟩,
        fun g hg => ⟨hg.1, fun y1 h1 => ?_⟩⟩
      · exact hup W b1 _ (hc1 _ hVo W1.2.1).1 (b2.trans inf_le_left) g hg.2 y1 h1.1 (hcj _ W1.2.1 g hg.1 y1 h1.2)
      · exact hup W b1 _ (hc1 _ hVo W2.2.1).1 (b2.trans inf_le_right) g hg.2 y1 h1.1 (hcj _ W2.2.1 g hg.1 y1 h1.2))
    (fun W => by
      obtain ⟨g, b1, b2⟩ := a3 W.1 W.2.1 W.2.2
      exact ⟨g, b1, b2⟩) (fun W => (hcl W).isCompact) hcl
  rw [Set.mem_iInter] at hg
  have hP : IsCuspidalPlaceAtAllLevelsAtEveryPrime T.toPre0AtEveryPrime O (Cyc (g⁻¹ * f * X.x c * (g⁻¹ * f)⁻¹)) := fun W hW y0 h0 => by
    obtain ⟨W', b1, b2⟩ := hcof (W ⊓ N3) (hW.inter hN3)
    have b3 : g * y0 * g⁻¹ ∈ I := by
      have := conj_mem_cyc_conj_of_mem₄ g h0.1
      rwa [show g * (g⁻¹ * f * X.x c * (g⁻¹ * f)⁻¹) * g⁻¹ = f * X.x c * f⁻¹ by group] at this
    have e : g⁻¹ * (g * y0 * g⁻¹) * g = y0 := by group
    have := hup W' b1 W hW (b2.trans inf_le_left) g (hg ⟨W', b1, b2.trans inf_le_right⟩).2 _ b3 (e.symm ▸ h0.2)
    rwa [e] at this
  exact conj_ne_one_of_ne_one_atEveryPrime (cuspElement_ne_one_atEveryPrime X c) (hD _ (h4 X A c0 c _ T O hn hat hc hT hM hP _ (self_cyc _)))

end

end AbsoluteGrothendieck.W82.BranchPointDeduction
