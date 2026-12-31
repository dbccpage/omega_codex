import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UnramifiedTowers.NonFreeness.UniqueClass
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.UnramifiedTowers.NonFreeness.TwoPointSequences
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.UnramifiedTowers.FreeQuotientStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.BranchPointFromStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerBranchPoint.Hypotheses


namespace AbsoluteGrothendieck.UnramifiedTowerOpen.TowerNonFreeness
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.TowerFormsPoints AbsoluteGrothendieck.TowerFormsPoints.KY AbsoluteGrothendieck.W82.Ff Filter
  Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

open Classical in
theorem uniqueClass_of_steps_atEveryPrime (hMo : Mono_Cut_atEveryPrime p) (hSe : Sep_Cut_atEveryPrime p) (hZ : Zer_Cut_atEveryPrime p) (hAl : All_Cut_atEveryPrime p) (hLi : Lim_Cut_atEveryPrime p)
    (hD : UniqueZeroNearSimpleZero) : One_Cut_atEveryPrime p := by
  intro X A T M z g hn hE hL hz hg hS x hx hEx
  by_contra hm1
  have h := W82.towerBranchPoint_hypotheses_atEveryPrime p
  have hW := h.h
  obtain ⟨M', z', s, hk, hf', hz', -⟩ := W82.depthZeroStepCuspValues_of_hypotheses_atEveryPrime p h X A M z hn hz
  have hVo : IsOpen (M'.V : Set X.F) := M'.ex.1
  have hVV : M'.V = M.V := Subgroup.ext fun v => by rw [s.hV v, hk]; simp
  have hw := (h.span X A M' z' hz').1
  choose g' hg' using fun l => exists_characterDifferential_atEveryPrime hW.gal hW.om T hVo (hw l)
  have hgg : ∀ j, g' (s.ι j) = g j := fun j =>
    characterDifferential_unique_atEveryPrime hW.gal hW.om T M.ex.1 ((h.span X A M z hz).1 j) (omZ_comp_step_embedding_atEveryPrime h T s hz hz' hg' j) (hg j)
  obtain ⟨hg0, -⟩ := hZ X A T M z g hz hg hS.1
  obtain ⟨j0, hj0⟩ : ∃ j, g' (s.ι j) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hg0 (funext fun j => by rw [← hgg j, hc j]; rfl)
  obtain ⟨B, U1, -, hB⟩ := h.gens X A T.toPre0AtEveryPrime M'.V ∅ hVo (by simp)
  obtain ⟨U2, hU2, -⟩ := (hW.cl X M' z').2.2.2.2.2.2.2.1
  have hUo : IsOpen ((U1 ⊓ U2 : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := hB.1.inter hU2.1
  let gN : ℕ → Fin (M'.d + 1) → T.KK := fun N l => algebraMap (Qb p) T.KK (scaledLatticeFactor p (Set.range s.ι) N l) * g' l
  have hold : ∀ N j, gN N (s.ι j) = g j := fun N j => by
    simp only [gN, show scaledLatticeFactor p (Set.range s.ι) N (s.ι j) = 1 from if_pos ⟨j, rfl⟩, map_one, one_mul, hgg]
  have hDat : ∀ N, W83.DatAtEveryPrime T.toPre0AtEveryPrime (s.pt N) (gN N) B (U1 ⊓ U2) := fun N => ⟨hf', alg_scale_atEveryPrime z' _ N hz',
    pointDifferentials_scale_atEveryPrime hW.gal hW.om T z' hw hg' _ N, fun h1 => hj0 (by rw [hgg, ← hold N, h1]; rfl),
    gens_of_le_of_isOpen_atEveryPrime _ hB hUo inf_le_left, scale_grp_atEveryPrime z' _ N (grp_of_le_of_isOpen_atEveryPrime z' hU2 hUo inf_le_right)⟩
  have hSN : ∀ N, RatiosGenerateAndSeparateAtEveryPrime T.toPre0AtEveryPrime M'.V (Set.range (gN N)) := fun N => by
    rw [hVV]
    refine hMo X A T.toPre0AtEveryPrime M.V _ _ hE ?_ hS
    rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span ⟨s.ι j, hold N j⟩
  choose XX hX using fun N => (hW.cl X M' (s.pt N)).2.2.2.1
  choose io q hio using fun N => hAl X A T M' (s.pt N) (gN N) B _ hE hL (hDat N) (hSN N) (XX N) (hX N)
  obtain ⟨x1, x2, h12⟩ := exists_two_clustering_sequences_atEveryPrime h s hx hm1 XX hX fun N y hy => (hio N y hy).1
  have hU : ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have key : ∀ y : ℕ → z'.G.CC, (∀ᶠ N in atTop, y N ∈ XX N ∧ (s.scale N).Clu (y N) x) →
      ∃ (io0 : T.KK →+* z.G.CC) (q0 : z.G.De → X.F), IsPtAtEveryPrime T.toPre0AtEveryPrime M.V z.G io0 q0 ∧
        ∑ j, z.G.θ j * io0 (g j) = 0 ∧
        (∀ a, Tendsto (fun N => io N (y N) a) (hyperfilter ℕ) (𝓝 (s.φ (io0 a)))) ∧
        ∀ j k, W82.EptAtEveryPrime z q0 j k = - z.E x j k := fun y hy => by
    have t1 : ∀ j k, Tendsto (fun N => W82.EptAtEveryPrime (W82.onAtEveryPrime z' (s.pt N)) (q N (y N)) (s.ι j) (s.ι k)) (hyperfilter ℕ)
        (𝓝 (s.φ (- z.E x j k))) := fun j k => by
      rw [map_neg]
      refine ((tendsto_step_E_atEveryPrime h s y (hy.mono fun N hN => ⟨(hX N).1 _ hN.1, hN.2⟩) j k).neg.congr' ?_).mono_left hU
      exact hy.mono fun N hN => ((hio N _ hN.1).2.2.2.1 _ _).symm
    obtain ⟨io0, q0, a1, a2, a3, a4⟩ := hLi X A T M M' z z' s g' (hyperfilter ℕ) (fun N => io N (y N))
      (fun N => q N (y N)) hz hz' hg' ⟨j0, hj0⟩ hU ((hy.filter_mono hU).mono fun N hN =>
        ⟨(hio N _ hN.1).2.1, ((W82.pointFormValueAtZero_holds_of_hypotheses_atEveryPrime p h X A T M').2 (s.pt N) _ _ _ (hDat N).2.1 (hDat N).2.2.1
          (hio N _ hN.1).2.1).1.mp (hio N _ hN.1).2.2.1⟩) fun hc => by
        obtain ⟨j, k, hjk⟩ := hEx
        exact hjk (neg_eq_zero.mp ((map_eq_zero s.φ).mp (tendsto_nhds_unique (t1 j k) (hc j k))))
    exact ⟨io0, q0, a1, by simpa only [hgg] using a2, a3, fun j k =>
      s.φ.injective (tendsto_nhds_unique (a4 j k) (t1 j k))⟩
  obtain ⟨i1, q1, a1, a2, a3, a4⟩ := key x1 (h12.mono fun N hN => hN.2.1)
  obtain ⟨i2, q2, b1, -, b3, b4⟩ := key x2 (h12.mono fun N hN => hN.2.2)
  have heq := hSe X A T M z g i1 i2 q1 q2 hE hz hg hS a1 b1 a2 fun j k => by rw [a4, b4]
  have := (hW.gal X A T.toPre0AtEveryPrime M'.V hVo).1
  obtain ⟨Dx, hDx, hDM⟩ := (hW.om X A T M'.V hVo).2
  letI := gaussFieldAlgebraOverPadicAlgCl z'.G
  let gK : Fin (M'.d + 1) → T.M M'.V := fun l => ⟨g' l, characterDifferential_mem_atEveryPrime hW.gal hW.om T hVo (hw l) (hg' l)⟩
  let ι := algebraMap (T.M M'.V) T.KK
  have hne := ((((W82.pointFormValueAtZero_holds_of_hypotheses_atEveryPrime p h X A T M).2 z g i1 q1 hz hg a1).2 a2 hg0).2 Dx hDx).1
  have hfin := hD (Qb p) (T.M M'.V) z'.G.CC (M'.d + 1) gK (fun N l => z'.G.θ l * scalingFactorImage z'.G (Set.range s.ι) N l)
    (fun l => z'.G.θ l * if l ∈ Set.range s.ι then 1 else 0) (fun N => (io N (x1 N)).comp ι)
    (fun N => (io N (x2 N)).comp ι) ((s.φ.comp i1).comp ι) (hyperfilter ℕ) ?_ (fun a => ⟨a3 a, ?_⟩)
    (fun l => tendsto_const_nhds.mul (by convert (tendsto_scalingFactorImage z'.G (Set.range s.ι) l).mono_left hU)) ?_
  · obtain ⟨N, c1, c2⟩ := (hfin.and (h12.filter_mono hU)).exists
    exact c2.1 ((hio N _ c2.2.2.1).2.2.2.2 _ c2.2.1.1 fun a ha => RingHom.congr_fun c1 ⟨a, ha⟩)
  · refine (h12.filter_mono hU).mono fun N hN => ?_
    have e : ∀ y ∈ XX N, ∀ i : T.KK →+* z'.G.CC, i = io N y →
        ∑ l, z'.G.θ l * scalingFactorImage z'.G (Set.range s.ι) N l * i.comp ι (gK l) = 0 := fun y hy i hi => by
      have e1 : ∑ l, z'.G.θ l * i (gN N l) = 0 := hi ▸ (hio N y hy).2.2.1
      have e2 : IsEmbeddingOverAlgClosure₃AtEveryPrime T.toPre0AtEveryPrime z'.G i := hi ▸ (hio N y hy).2.1.1
      rw [← e1]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [gN, map_mul, e2 _, mul_assoc]
      rfl
    exact ⟨fun c => ⟨(hio N _ hN.2.1.1).2.1.1 c, (hio N _ hN.2.2.1).2.1.1 c⟩, e _ hN.2.1.1 _ rfl, e _ hN.2.2.1 _ rfl⟩
  · have e : (s.φ.comp i1).comp ι a = s.φ (i2 a) := congrArg s.φ (heq a (hVV ▸ a.2)).symm
    rw [e]
    exact b3 a
  · intro h0
    apply hne
    apply s.φ.injective
    rw [map_zero, ← h0, map_sum]
    simp only [map_mul, s.φ_θ, ← hgg]
    rw [← sum_ite_mem_range_eq s.ι (fun l => z'.G.θ l * s.φ (i1 (Dx (g' l))))]
    refine Finset.sum_congr rfl fun l _ => ?_
    have e : (s.φ.comp i1).comp ι (dx (Qb p) (T.M M'.V) (gK l)) = s.φ (i1 (Dx (g' l))) :=
      congrArg (fun a => s.φ (i1 a)) (hDM (gK l)).symm
    rw [e]
    split_ifs <;> ring

end

end AbsoluteGrothendieck.UnramifiedTowerOpen.TowerNonFreeness
