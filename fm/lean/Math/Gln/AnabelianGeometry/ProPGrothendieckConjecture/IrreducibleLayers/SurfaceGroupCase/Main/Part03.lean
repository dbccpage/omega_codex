import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.NormalisedGroupStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.FieldOfDefinition.Main

noncomputable section
namespace ProPGrothendieck.IR
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M ProPGrothendieck.OpenSubgroupCriterionThirdCase

theorem i3_core (cv : InfiniteGroupNormalisedByCurveAction) : OpenSubgroupCriterionThirdCase.ForAllSurfaceExtensionData fun p _ Y E _ _ j κ W => IsSubPadic p W.K → ∀ T B, W.IsFibreAtPoint T B → ∀ H : Subgroup E, H.Normal → j.range ≤ H →
    (j.range ⊔ Subgroup.centralizer (j.range : Set E)).relIndex H = 0 → IrreducibleOnCofinalLayers p ((↑) '' (H.map κ : Set (MulAut Y.Q))) := by
  intro p _ Y E _ _ _ _ _ _ j κ W a b c sp T B fi H n le z
  obtain ⟨W₀, -, T₀, B₀, cn, s₀, f₀, -⟩ := pointLifting_X2 oneFibre_CT_holds oneFibre_SB_holds fieldOfDefinition_holds p Y E j κ W a b c sp T B fi
  obtain ⟨ι, hι⟩ := (emb p W₀.k W₀.K s₀).2 cn
  obtain ⟨Z, V, i₀, y, h⟩ := BC_of_B0 pointLifting_B0 p Y E j κ W₀ a b c ι hι
  obtain ⟨U, J, hJ⟩ := bcx_holds _ _ Y.Q ι T₀
  have o := CF_of_decompositionGroupConj_ON decompositionGroupConj_holds₂ generatedTower_holds p Y E j κ W₀ a b c ι Z V i₀ y T₀ B₀ U J h f₀ hJ
  refine cv p Y Z (V.De y) (decompositionGroupConj_holds₂ p Y Z V y).1 ⟨U, o⟩ _ ?_ ?_ ?_ ?_
  · rintro _ ⟨e, -, rfl⟩
    refine (a.isClosedEmbedding b).isInducing.continuous_iff.2 ?_
    rw [show j ∘ κ e = fun q => e * j q * e⁻¹ from funext (c e)]
    fun_prop
  · rintro _ ⟨q, rfl⟩
    exact ⟨j q, le ⟨q, rfl⟩, MulEquiv.ext fun u => b (by simp [c])⟩
  · rw [← Subgroup.relIndex_comap]
    refine Subgroup.relIndex_eq_zero_of_le_left (fun e ⟨q, t⟩ => ?_) z
    rw [← mul_inv_cancel_left (j q) e]
    refine Subgroup.mul_mem_sup ⟨q, rfl⟩ (Subgroup.mem_centralizer_iff.2 ?_)
    rintro _ ⟨u, rfl⟩
    have := c e u
    rw [← t, MulAut.conj_apply, map_mul, map_mul, map_inv, eq_mul_inv_iff_mul_eq] at this
    rw [mul_assoc _ e, ← this]
    simp [mul_assoc]
  · rintro e - _ ⟨k, t, rfl⟩
    obtain ⟨u, -, v⟩ := h.2.2.2 e
    exact ⟨u * k * u⁻¹, n.conj_mem k t u, by rw [v, map_mul, map_mul, map_inv]⟩

theorem galoisSubgroup_normal {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (F : IntermediateField K Ω) : (ProPGrothendieck.Ge F).Normal := ⟨fun k a g =>
  (_root_.mem_fixingSubgroup_iff _).2 fun x (b : IsAlgebraic K x) => by
    have : k (g.symm x) = g.symm x := (_root_.mem_fixingSubgroup_iff _).1 a _ (b.algHom (g.symm.restrictScalars K).toAlgHom)
    change g (k (g.symm x)) = x
    rw [this, g.apply_symm_apply]⟩

theorem i3_of (cv : InfiniteGroupNormalisedByCurveAction) : I3 := by
  rintro p _ K _ hp hK Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π rfl rfl hj hi hπ ho hk hu g a b hs hpro - gc z
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (integralClosure (Algebra.adjoin K (A : Set Ω)) Ω)
  obtain ⟨k', _, hcu⟩ := OpenSubgroupCriterionFalseCase.fieldOfDefinition_head.1 p K hp hK Ω Q E _ A _ g a b j π rfl rfl hs hpro hj hi hπ ho hk hu gc m hm
  classical
  have : CharZero K := by
    obtain ⟨L, _, _, -, ⟨f⟩⟩ := hK
    have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ_[p] L).injective
    exact f.charZero
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : T2Space Q := T2Space.of_injective_continuous hi hj
  have : TotallyDisconnectedSpace E := totallyDisconnectedSpace_of_extension j π hj hi hπ hk
  have := isGalois_of_isAlgClosed_of_charZero (adjoin K (A : Set Ω))
  obtain ⟨κ, hκ⟩ := exists_mulAut_conj_of_normal_range j hi (hk ▸ inferInstance)
  let Y : ClosedProPSurfaceGroup p := { Q := Q, g := g, a := a, b := b, odd := hp, pro := hpro, sf := hs }
  obtain ⟨η⟩ := (emb p (algebraicClosure K Ω) K hK).1
  obtain ⟨d, t, x, c, n1, n2, n3, n4⟩ := oneFibre_NO_holds K Ω A m hm
  let Φ : E →* (Ω ≃ₐ[K] Ω) := MonoidHom.mk' (fun e => (π e).restrictScalars K) fun u v => by rw [map_mul]; rfl
  have hA : adjoin K (Set.range t ∪ A) = adjoin K (A : Set Ω) :=
    le_antisymm (adjoin_le_iff.2 (Set.union_subset (Set.range_subset_iff.2 n2) (subset_adjoin _ _))) (adjoin.mono _ _ _ Set.subset_union_right)
  let W : Ba Y E j κ :=
    { K := K, k := algebraicClosure K Ω, N := Ω, Φ := Φ, d := d, t := t, S := A, x := x, tb := n1
      fix := fun z => by
        rw [hA]
        refine ⟨fun h => ?_, fun h e => (π e).commutes ⟨z, h⟩⟩
        obtain ⟨w, rfl⟩ := mem_bot.1 ((InfiniteGalois.mem_bot_iff_fixed (k := adjoin K (A : Set Ω)) z).2 fun s => by
          obtain ⟨e, rfl⟩ := ho s
          exact h e)
        exact w.2
      opn := fun z => (isOpen_stabilizer_algEquiv _ z).preimage hπ
      trivialOnSurfaceGroup := fun q => AlgEquiv.ext fun z => by
        show π (j q) z = z
        rw [MonoidHom.mem_ker.1 (hk.ge ⟨q, rfl⟩)]
        rfl
      un := fun n hn e h => by
        obtain ⟨n', h1, h2⟩ := exists_isMaximal_sub_mem_of_ne_top n3 (π e) n hn h
        obtain ⟨e', h3, h4⟩ := hu n' h1 (π e) h2
        obtain ⟨q, hq⟩ := hk.le (show e * e'⁻¹ ∈ π.ker by simp [h3])
        obtain rfl : e = j q * e' := by rw [hq, inv_mul_cancel_right]
        refine ⟨q, MulEquiv.ext fun u => hi ?_⟩
        rw [hκ, mul_assoc (j q), h4]
        simp [mul_assoc] }
  obtain ⟨T, B, t1, t2, c', t3⟩ := exists_full_tower_lifts_fixing_finset Y η k' (fun σ c => ∃ e, (∀ y z : integralClosure (Algebra.adjoin K (A : Set Ω)) Ω, z.1 = π e y → (z ∈ m ↔ y ∈ m)) ∧
    (∀ y, (σ y : Ω) = π e y) ∧ ∀ q, j (c q) = e * j q * e⁻¹) hcu
  have hW : W.IsFibreAtPoint T B := ⟨t1, t2, c ∪ c', fun σ hσ => by
    obtain ⟨s, s1, s2, s3⟩ := n4 σ fun y hy => hσ y (Finset.mem_union_left _ hy)
    obtain ⟨e, rfl⟩ := ho s
    obtain ⟨τ, hτ⟩ := t3 σ (fun y hy => hσ y (Finset.mem_union_right _ hy)) (κ e) ⟨e, s1, s2, hκ e⟩
    exact ⟨e, τ, s3, hτ⟩⟩
  have := i3_core cv p Y E j κ W hj hi hκ hK T B hW _ ((galoisSubgroup_normal _).comap π) (hk ▸ Subgroup.ker_le_comap _ _) z
  convert this using 1
  ext k
  constructor
  · rintro ⟨e, u, v⟩
    exact ⟨κ e, ⟨e, u, rfl⟩, funext fun y => hi ((hκ e y).trans (v y).symm)⟩
  · rintro ⟨_, ⟨e, u, rfl⟩, rfl⟩
    exact ⟨e, u, hκ e⟩
end ProPGrothendieck.IR
