import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.CharacterTree.Construction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.ProcyclicSubgroups.MaximalExistence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Reduction.EdgeCount

namespace AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem smul_baseEdge_fst {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {k : ℕ}
    (c : Fin k → F) (x : F) (i : Fin k) : (x • baseEdge c i).1 = i := rfl

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] {k : ℕ}
  {c : Fin k → F} {d : F → measureModP p (procyclicCosetSpace c)} {μ : Fin k → measureModP p (procyclicCosetSpace c)}
  (hd : isCrossedMeasureMap p d) (hμ : isCoboundaryOnEdgeStabilisers p c d μ)

theorem treeCharacter_sub_treeCharacter (z w : Fin k → ZMod p) (e : procyclicCosetSpace c) (a : affineFunctionSpace p c) :
    edgeCharacter p hd hμ z e a - edgeCharacter p hd hμ w e a = (z e.1 - w e.1) * a.2 e := by
  unfold edgeCharacter; ring

theorem treeCharacter_add (y : Fin k → ZMod p) (e : procyclicCosetSpace c) (a b : affineFunctionSpace p c) :
    edgeCharacter p hd hμ y e (a + b) = edgeCharacter p hd hμ y e a + edgeCharacter p hd hμ y e b := by
  unfold edgeCharacter
  rw [oA_add, LocallyConstant.add_apply, Prod.snd_add, LocallyConstant.add_apply]
  ring

theorem treeCharacter_smul (y : Fin k → ZMod p) (e : procyclicCosetSpace c) (s : ZMod p) (a : affineFunctionSpace p c) :
    edgeCharacter p hd hμ y e (s • a) = s * edgeCharacter p hd hμ y e a := by
  unfold edgeCharacter
  rw [oA_smul, LocallyConstant.smul_apply, Prod.smul_snd, LocallyConstant.smul_apply, smul_eq_mul,
    smul_eq_mul]
  ring

theorem treeCharacter_one (y : Fin k → ZMod p) (e : procyclicCosetSpace c) : edgeCharacter p hd hμ y e (1, 0) = 1 := by
  unfold edgeCharacter
  rw [oA_one]
  simp

theorem smul_originVertex (y y' : Fin k → ZMod p) (x : F) (e : procyclicCosetSpace c) :
    x • characterOriginVertex p hd hμ y y' e = characterOriginVertex p hd hμ y y' (x • e) := by
  apply Subtype.ext
  funext a
  show edgeCharacter p hd hμ y e (affineFunctionAction p c d x⁻¹ a) = edgeCharacter p hd hμ y (x • e) a
  rw [treeCharacter_actA, inv_inv]

theorem smul_terminalVertex (y y' : Fin k → ZMod p) (x : F) (e : procyclicCosetSpace c) :
    x • characterTerminalVertex p hd hμ y y' e = characterTerminalVertex p hd hμ y y' (x • e) := by
  apply Subtype.ext
  funext a
  show edgeCharacter p hd hμ y' e (affineFunctionAction p c d x⁻¹ a) = edgeCharacter p hd hμ y' (x • e) a
  rw [treeCharacter_actA, inv_inv]

theorem continuous_originVertex (y y' : Fin k → ZMod p) : Continuous (characterOriginVertex p hd hμ y y') :=
  (continuous_treeCharacter p hd hμ y).subtype_mk _

theorem continuous_terminalVertex (y y' : Fin k → ZMod p) : Continuous (characterTerminalVertex p hd hμ y y') :=
  (continuous_treeCharacter p hd hμ y').subtype_mk _

theorem exists_originVertex_or_terminalVertex (y y' : Fin k → ZMod p) (v : characterVertex p hd hμ y y') :
    (∃ e, characterOriginVertex p hd hμ y y' e = v) ∨ ∃ e, characterTerminalVertex p hd hμ y y' e = v := by
  obtain ⟨v, hv⟩ := v
  rcases hv with ⟨e, rfl⟩ | ⟨e, rfl⟩
  · exact Or.inl ⟨e, rfl⟩
  · exact Or.inr ⟨e, rfl⟩

def characterVertexEval (y y' : Fin k → ZMod p) (a : affineFunctionSpace p c) : locallyConstantModP p (characterVertex p hd hμ y y') :=
  ⟨fun v => v.1 a, (IsLocallyConstant.iff_continuous _).2 ((continuous_apply a).comp continuous_subtype_val)⟩

theorem vertexEval_surjective {mul : affineFunctionSpace p c → affineFunctionSpace p c → affineFunctionSpace p c} {ν κ : Fin k → ZMod p}
    (hs : isEquivariantProduct p c d μ mul ν) (hq : hasQuadraticDefect p c μ mul κ) (y y' : Fin k → ZMod p)
    (hy : ∀ i, y i ^ 2 - (1 + ν i) * y i - κ i = 0) (hy' : ∀ i, y' i ^ 2 - (1 + ν i) * y' i - κ i = 0)
    (hsw : locallyConstantStoneWeierstrass p) (f : locallyConstantModP p (characterVertex p hd hμ y y')) : ∃ a, characterVertexEval p hd hμ y y' a = f := by
  refine hsw (characterVertex p hd hμ y y') (Set.range (characterVertexEval p hd hμ y y')) ⟨(1, 0), ?_⟩ ?_ ?_ ?_ ?_ f
  · ext v
    obtain ⟨v, hv⟩ := v
    rcases hv with ⟨e, rfl⟩ | ⟨e, rfl⟩
    · exact treeCharacter_one p hd hμ y e
    · exact treeCharacter_one p hd hμ y' e
  · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    refine ⟨a + b, ?_⟩
    ext v
    obtain ⟨v, hv⟩ := v
    rcases hv with ⟨e, rfl⟩ | ⟨e, rfl⟩
    · exact treeCharacter_add p hd hμ y e a b
    · exact treeCharacter_add p hd hμ y' e a b
  · rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    refine ⟨mul a b, ?_⟩
    ext v
    obtain ⟨v, hv⟩ := v
    rcases hv with ⟨e, rfl⟩ | ⟨e, rfl⟩
    · exact treeCharacter_mul p hd hμ hs hq y hy e a b
    · exact treeCharacter_mul p hd hμ hs hq y' hy' e a b
  · rintro s _ ⟨a, rfl⟩
    refine ⟨s • a, ?_⟩
    ext v
    obtain ⟨v, hv⟩ := v
    rcases hv with ⟨e, rfl⟩ | ⟨e, rfl⟩
    · exact treeCharacter_smul p hd hμ y e s a
    · exact treeCharacter_smul p hd hμ y' e s a
  · intro v v' hne
    have h1 : v.1 ≠ v'.1 := fun h => hne (Subtype.ext h)
    obtain ⟨a, ha⟩ := Function.ne_iff.1 h1
    exact ⟨characterVertexEval p hd hμ y y' a, ⟨a, rfl⟩, ha⟩

theorem edgeTypeIndicator_mul_apply (i : Fin k) (h : locallyConstantModP p (procyclicCosetSpace c)) (e : procyclicCosetSpace c) :
    (edgeOrbitIndicator p c i * h) e = if e.1 = i then h e else 0 := by
  show (if e.1 = i then (1 : ZMod p) else 0) * h e = _
  split_ifs <;> simp

theorem characterTree_reduced_aux [T2Space F] [TotallyDisconnectedSpace F] {g0 : ℕ}
    {a0 b0 : Fin g0 → (⊤ : Subgroup F)} (H : orthogonalProcyclicHypotheses p g0 a0 b0 c)
    (hnc : ∀ i, ¬ ∃ m : measureModP p (procyclicCosetSpace c), ∀ x, measureOrbitPart p c i (d x) = measureCoboundary p m x)
    {mul : affineFunctionSpace p c → affineFunctionSpace p c → affineFunctionSpace p c} {ν κ : Fin k → ZMod p}
    (hs : isEquivariantProduct p c d μ mul ν) (hq : hasQuadraticDefect p c μ mul κ) (y y' : Fin k → ZMod p)
    (hy : ∀ i, y i ^ 2 - (1 + ν i) * y i - κ i = 0) (hy' : ∀ i, y' i ^ 2 - (1 + ν i) * y' i - κ i = 0)
    (hsw : locallyConstantStoneWeierstrass p) (z w : Fin k → ZMod p) (hzw : ∀ j, z j ≠ w j)
    (T T' : procyclicCosetSpace c → characterVertex p hd hμ y y')
    (hT : ∀ e, (T e).1 = edgeCharacter p hd hμ z e) (hT' : ∀ e, (T' e).1 = edgeCharacter p hd hμ w e)
    (hTs : ∀ (x : F) e, x • T e = T (x • e)) (hT's : ∀ (x : F) e, x • T' e = T' (x • e))
    (hcov : ∀ v, (∃ e, T e = v) ∨ ∃ e, T' e = v) (hTc : Continuous T) (hT'c : Continuous T')
    (i : Fin k) (hstab : ∀ x : F, x • T (baseEdge c i) = T (baseEdge c i) → x ∈ Cyc (c i)) : False := by
  have hSelf := (AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.procyclicSubgroupProperties_holds p).2.2.2.2.2.1 F g0 a0 b0 H.1 H.2.1
  have hNC := (AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.procyclicSubgroupProperties_holds p).2.2.2.2.2.2 F g0 a0 b0 H.1 H.2.1
  have hcyc : ∀ u : F, u ∈ Cyc u := fun u => Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers u)
  have key : ∀ (U : procyclicCosetSpace c → characterVertex p hd hμ y y'), (∀ (x : F) e, x • U e = U (x • e)) →
      ∀ (e : procyclicCosetSpace c) (x₀ : F), U e = T (x₀ • baseEdge c i) → e = x₀ • baseEdge c i := by
    intro U hUs e x₀ he
    obtain ⟨g, j, rfl⟩ : ∃ (g : F) (j : Fin k), e = g • baseEdge c j := ⟨_, _, edge_eq_out_smul_baseEdge c e⟩
    have e2 : (g * c j * g⁻¹) • U (g • baseEdge c j) = U (g • baseEdge c j) := by
      rw [hUs, smul_smul, show g * c j * g⁻¹ * g = g * c j by group, ← smul_smul,
        smul_baseEdge_of_mem_cyc c j _ (hcyc (c j))]
    have hfix : ((x₀⁻¹ * g) * c j * (x₀⁻¹ * g)⁻¹) • T (baseEdge c i) = T (baseEdge c i) := by
      rw [show (x₀⁻¹ * g) * c j * (x₀⁻¹ * g)⁻¹ = x₀⁻¹ * (g * c j * g⁻¹) * x₀ by group,
        mul_smul, mul_smul, hTs, ← he, e2, he, ← hTs, smul_smul, inv_mul_cancel, one_smul]
    have hmem := hstab _ hfix
    have hne : (x₀⁻¹ * g) * c j * (x₀⁻¹ * g)⁻¹ ≠ 1 := fun h => (H.2.2.1 j).1 (conj_eq_one_iff.1 h)
    have hin := hcyc ((x₀⁻¹ * g) * c j * (x₀⁻¹ * g)⁻¹)
    by_cases hji : j = i
    · subst hji
      by_cases hτ : x₀⁻¹ * g ∈ Cyc (c j)
      · rw [show g = x₀ * (x₀⁻¹ * g) by group, mul_smul, smul_baseEdge_of_mem_cyc c j _ hτ]
      · have hm : (x₀⁻¹ * g) * c j * (x₀⁻¹ * g)⁻¹ ∈
            Cyc (c j) ⊓ Cyc ((x₀⁻¹ * g) * c j * (x₀⁻¹ * g)⁻¹) := Subgroup.mem_inf.2 ⟨hmem, hin⟩
        rw [hSelf (c j) (x₀⁻¹ * g) (H.2.2.1 j) hτ, Subgroup.mem_bot] at hm
        exact absurd hm hne
    · have hm : (x₀⁻¹ * g) * c j * (x₀⁻¹ * g)⁻¹ ∈
          Cyc (c i) ⊓ Cyc ((x₀⁻¹ * g) * c j * (x₀⁻¹ * g)⁻¹) := Subgroup.mem_inf.2 ⟨hmem, hin⟩
      rw [hNC (c i) (c j) (H.2.2.1 i) (H.2.2.1 j) (H.2.2.2.1 i j (Ne.symm hji)) (x₀⁻¹ * g),
        Subgroup.mem_bot] at hm
      exact absurd hm hne
  have hR4 : ∀ e (x₀ : F), T' e ≠ T (x₀ • baseEdge c i) := by
    intro e x₀ he
    have he' := key T' hT's e x₀ he
    subst he'
    have h1 := congrArg (fun v : characterVertex p hd hμ y y' => v.1 ((0, 1) : affineFunctionSpace p c)) he
    simp only [hT, hT'] at h1
    have h2 := treeCharacter_sub_treeCharacter p hd hμ z w (x₀ • baseEdge c i) ((0, 1) : affineFunctionSpace p c)
    rw [← h1, sub_self] at h2
    have h3 : (z i - w i) * 1 = 0 := h2.symm
    exact hzw i (sub_eq_zero.1 (by simpa using h3))
  have hEi : ∀ e : procyclicCosetSpace c, e.1 = i → ∃ x₀ : F, e = x₀ • baseEdge c i := by
    intro e he
    obtain ⟨x₀, j, rfl⟩ : ∃ (x₀ : F) (j : Fin k), e = x₀ • baseEdge c j := ⟨_, _, edge_eq_out_smul_baseEdge c e⟩
    have hj : j = i := he
    subst hj
    exact ⟨x₀, rfl⟩
  have formula : ∀ (h : locallyConstantModP p (procyclicCosetSpace c)) (x : F), d x (edgeOrbitIndicator p c i * h) =
      μ i (edgeOrbitIndicator p c i * h) + w i * h (baseEdge c i) - measureSmul p x (μ i) (edgeOrbitIndicator p c i * h) -
        w i * h (x • baseEdge c i) := by
    intro h
    let π : procyclicCosetSpace c ⊕ procyclicCosetSpace c → characterVertex p hd hμ y y' := Sum.elim T T'
    let Hh : procyclicCosetSpace c ⊕ procyclicCosetSpace c → ZMod p := Sum.elim (fun e => (edgeOrbitIndicator p c i * h) e) (fun _ => 0)
    have wd : ∀ u u', π u = π u' → Hh u = Hh u' := by
      rintro (e | e) (e' | e') huu
      · show (edgeOrbitIndicator p c i * h) e = (edgeOrbitIndicator p c i * h) e'
        by_cases he : e.1 = i
        · obtain ⟨x₀, rfl⟩ := hEi e he
          rw [key T hTs e' x₀ huu.symm]
        · by_cases he' : e'.1 = i
          · obtain ⟨x₀, rfl⟩ := hEi e' he'
            rw [key T hTs e x₀ huu]
          · rw [edgeTypeIndicator_mul_apply, edgeTypeIndicator_mul_apply, if_neg he, if_neg he']
      · show (edgeOrbitIndicator p c i * h) e = 0
        by_cases he : e.1 = i
        · obtain ⟨x₀, rfl⟩ := hEi e he
          exact absurd huu.symm (hR4 e' x₀)
        · rw [edgeTypeIndicator_mul_apply, if_neg he]
      · show (0 : ZMod p) = (edgeOrbitIndicator p c i * h) e'
        by_cases he' : e'.1 = i
        · obtain ⟨x₀, rfl⟩ := hEi e' he'
          exact absurd huu (hR4 e x₀)
        · rw [edgeTypeIndicator_mul_apply, if_neg he']
      · rfl
    have surj : ∀ v, ∃ u, π u = v := by
      intro v
      rcases hcov v with ⟨e, he⟩ | ⟨e, he⟩
      · exact ⟨Sum.inl e, he⟩
      · exact ⟨Sum.inr e, he⟩
    let fh : characterVertex p hd hμ y y' → ZMod p := fun v => Hh (Classical.choose (surj v))
    have hfh : ∀ u, fh (π u) = Hh u := fun u => wd _ _ (Classical.choose_spec (surj (π u)))
    have hπc : Continuous π := Continuous.sumElim hTc hT'c
    have hHlc : IsLocallyConstant Hh := by
      rw [IsLocallyConstant.iff_continuous]
      exact Continuous.sumElim (LocallyConstant.continuous _) continuous_const
    have hcl : ∀ s : Set (ZMod p), IsClosed (fh ⁻¹' s) := by
      intro s
      have hpre : fh ⁻¹' s = π '' (Hh ⁻¹' s) := by
        ext v
        constructor
        · intro hv
          obtain ⟨u, rfl⟩ := surj v
          refine ⟨u, ?_, rfl⟩
          show Hh u ∈ s
          rw [← hfh u]
          exact hv
        · rintro ⟨u, hu, rfl⟩
          show fh (π u) ∈ s
          rw [hfh]
          exact hu
      rw [hpre]
      have hc : IsClosed (Hh ⁻¹' s) := by
        rw [← isOpen_compl_iff, ← Set.preimage_compl]
        exact hHlc _
      exact (hc.isCompact.image hπc).isClosed
    have hflc : IsLocallyConstant fh := fun s => by
      rw [← compl_compl s, Set.preimage_compl, isOpen_compl_iff]
      exact hcl _
    obtain ⟨a, ha⟩ := vertexEval_surjective p hd hμ hs hq y y' hy hy' hsw ⟨fh, hflc⟩
    have hval : ∀ u, (π u).1 a = Hh u := by
      intro u
      have h1 := congrArg (fun f : locallyConstantModP p (characterVertex p hd hμ y y') => f (π u)) ha
      exact (h1 : (π u).1 a = fh (π u)).trans (hfh u)
    have hA : ∀ e, edgeCharacter p hd hμ w e a = 0 := by
      intro e
      have h1 : (T' e).1 a = 0 := hval (Sum.inr e)
      rw [hT'] at h1
      exact h1
    have hB : ∀ e, edgeCharacter p hd hμ z e a = (edgeOrbitIndicator p c i * h) e := by
      intro e
      have h1 : (T e).1 a = (edgeOrbitIndicator p c i * h) e := hval (Sum.inl e)
      rw [hT] at h1
      exact h1
    have ha2 : a.2 = (z i - w i)⁻¹ • (edgeOrbitIndicator p c i * h) := by
      ext e
      have h1 := treeCharacter_sub_treeCharacter p hd hμ z w e a
      rw [hA e, hB e, sub_zero] at h1
      rw [LocallyConstant.smul_apply, smul_eq_mul]
      by_cases he : e.1 = i
      · rw [h1, ← he, ← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.2 (hzw _)), one_mul]
      · rw [edgeTypeIndicator_mul_apply, if_neg he] at h1
        rw [edgeTypeIndicator_mul_apply, if_neg he, mul_zero]
        rcases mul_eq_zero.1 h1.symm with h2 | h2
        · exact absurd (sub_eq_zero.1 h2) (hzw _)
        · exact h2
    have hβ : (z i - w i)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.2 (hzw i))
    have hE : ∀ x : F, a.1 + (z i - w i)⁻¹ * (d x (edgeOrbitIndicator p c i * h) +
        measureSmul p x (μ i) (edgeOrbitIndicator p c i * h)) + w i * ((z i - w i)⁻¹ * h (x • baseEdge c i)) = 0 := by
      intro x
      have h1 := hA (x • baseEdge c i)
      unfold edgeCharacter at h1
      rw [oA_smul_baseEdge] at h1
      simp only [evalAtTranslatedShiftedBase, affineEval] at h1
      rw [ha2, LinearMap.add_apply, map_smul, map_smul, LocallyConstant.smul_apply, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, edgeTypeIndicator_mul_apply, smul_baseEdge_fst, if_pos rfl] at h1
      linear_combination h1
    intro x
    have h1 := hE x
    have h0 := hE 1
    rw [crossed_map_one_eq_zero p d hd, LinearMap.zero_apply, measureSmul_one, one_smul] at h0
    have key2 : (z i - w i)⁻¹ * (d x (edgeOrbitIndicator p c i * h) - (μ i (edgeOrbitIndicator p c i * h) + w i * h (baseEdge c i) -
        measureSmul p x (μ i) (edgeOrbitIndicator p c i * h) - w i * h (x • baseEdge c i))) = 0 := by
      linear_combination h1 - h0
    rcases mul_eq_zero.1 key2 with h2 | h2
    · exact absurd h2 hβ
    · exact sub_eq_zero.1 h2
  apply hnc i
  refine ⟨{ toFun := fun h => μ i (edgeOrbitIndicator p c i * h) + w i * h (baseEdge c i),
            map_add' := fun h h' => by
              simp only [mul_add, map_add, LocallyConstant.add_apply]
              ring,
            map_smul' := fun s h => by
              simp only [mul_smul_comm, map_smul, LocallyConstant.smul_apply, smul_eq_mul,
                RingHom.id_apply]
              ring }, fun x => ?_⟩
  ext h
  have hcomm : edgeOrbitIndicator p c i * LocallyConstant.comap (smulContinuousMap x) h =
      LocallyConstant.comap (smulContinuousMap x) (edgeOrbitIndicator p c i * h) := by
    ext e
    rfl
  have hev : (LocallyConstant.comap (smulContinuousMap x) h) (baseEdge c i) = h (x • baseEdge c i) := rfl
  show d x (edgeOrbitIndicator p c i * h) = (μ i (edgeOrbitIndicator p c i * h) + w i * h (baseEdge c i)) -
    (μ i (edgeOrbitIndicator p c i * LocallyConstant.comap (smulContinuousMap x) h) +
      w i * (LocallyConstant.comap (smulContinuousMap x) h) (baseEdge c i))
  rw [formula h x, measureSmul_apply, hcomm, hev]
  ring
end

theorem characterTree_reduced_of_sw (hsw : locallyConstantStoneWeierstrass p) : characterTreeReduced p := by
  intro F _ _ _ _ _ _ g0 a0 b0 k c H d μ mul ν κ y y' hd hμ hs hq hr i
  constructor
  · by_contra hno
    push Not at hno
    exact characterTree_reduced_aux p hd.1 hμ H hd.2.1 hs hq y y' (fun j => (hr j).2.1) (fun j => (hr j).2.2) hsw
      y y' (fun j => (hr j).1) (characterOriginVertex p hd.1 hμ y y') (characterTerminalVertex p hd.1 hμ y y') (fun _ => rfl)
      (fun _ => rfl) (smul_originVertex p hd.1 hμ y y') (smul_terminalVertex p hd.1 hμ y y') (exists_originVertex_or_terminalVertex p hd.1 hμ y y')
      (continuous_originVertex p hd.1 hμ y y') (continuous_terminalVertex p hd.1 hμ y y') i
      (fun x hx => by by_contra h'; exact hno x h' hx)
  · by_contra hno
    push Not at hno
    exact characterTree_reduced_aux p hd.1 hμ H hd.2.1 hs hq y y' (fun j => (hr j).2.1) (fun j => (hr j).2.2) hsw
      y' y (fun j => (hr j).1.symm) (characterTerminalVertex p hd.1 hμ y y') (characterOriginVertex p hd.1 hμ y y') (fun _ => rfl)
      (fun _ => rfl) (smul_terminalVertex p hd.1 hμ y y') (smul_originVertex p hd.1 hμ y y')
      (fun v => (exists_originVertex_or_terminalVertex p hd.1 hμ y y' v).symm)
      (continuous_terminalVertex p hd.1 hμ y y') (continuous_originVertex p hd.1 hμ y y') i
      (fun x hx => by by_contra h'; exact hno x h' hx)
end
end AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
