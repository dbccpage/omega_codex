import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.OuterCentraliserDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.Part02.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.Conclusion
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.Steps.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OneFibre.Steps.Part06

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.M ProPGrothendieck.OpenSubgroupCriterionThirdCase
open ProPGrothendieck.SenTheoryCharts (Qb)
theorem markedFamilyClaim_of_double (db : DoubleExists) (cn : DoubleOfMapProperties) (da : DoubleOfExtension) (le : LevelGroupExists) (xo : OuterCentraliserCriterion) (on : LevelActionContinuous) : AllTypesOverSubPadicField := by
  rintro p _ K _ hp hK Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ g n a b x j π u rfl rfl hs hpro hj hi hπ ho hk hu hx mo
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
  have hF : IsSubPadic p (adjoin K (A : Set Ω)) := oneFibre_SF_holds p K _ hK (fg_top_iff.2 (essFiniteType_iff.2 ⟨A, rfl⟩))
  have hΩ := (emb p Ω _ hF).1
  have pp : ProP p Q := fun N h _ => hpro ⟨N, h⟩
  obtain ⟨Y, i, i', ρ, τ, o, hd, h1⟩ := db p Q g n a b x hp pp hs
  let M : MarkedGroupWithDouble p :=
    { Q := Q, g := g, n := n, a := a, b := b, x := x, u := u, Y := Y, i := i, i' := i', r := ρ, t := τ, o := o, pro := pp, mk' := hs
      lop := fun c => ⟨(hx c).1, (hx c).2.1⟩, dbl := hd, one := h1 }
  have by' : ∀ e, ∃ τ, M.RaisesMarksToPower (κ e) (cyclotomicCharacter Ω p (π e).toRingEquiv) τ := fun e => by
    choose q hq using fun c => (hx c).2.2 e
    refine ⟨q, ?_, fun c => hi ((hκ _ _).trans (hq c))⟩
    rw [(hj.isClosedEmbedding hi).isInducing.continuous_iff, show j ∘ κ e = fun q => e * j q * e⁻¹ from funext (hκ e)]
    fun_prop
  obtain ⟨E', _, _, _, _, _, _, j', κ', π', m, ov, c1, c2, c3, c4, c5, c6⟩ := da p M E _ j κ π _ hj hi hπ hk hκ by'
  subst c5
  have hq : ∀ q, π' (j' q) = 1 := fun q => c4.ge ⟨q, rfl⟩
  obtain ⟨I, hI⟩ := Ideal.exists_maximal (integralClosure (Algebra.adjoin K (A : Set Ω)) Ω)
  obtain ⟨d, t, y, c, n1, n2, n3, -⟩ := oneFibre_NO_holds K Ω A I hI
  let Φ : E' →* (Ω ≃ₐ[K] Ω) := MonoidHom.mk' (fun e => (π' e).restrictScalars K) fun u v => by rw [map_mul]; rfl
  have hA : adjoin K (Set.range t ∪ A) = adjoin K (A : Set Ω) :=
    le_antisymm (adjoin_le_iff.2 (Set.union_subset (Set.range_subset_iff.2 n2) (subset_adjoin _ _))) (adjoin.mono _ _ _ Set.subset_union_right)
  let W : Ba Y E' j' κ' :=
    { K := K, k := algebraicClosure K Ω, N := Ω, Φ := Φ, d := d, t := t, S := A, x := y, tb := n1
      fix := fun z => by
        rw [hA]
        refine ⟨fun h => ?_, fun h e => (π' e).commutes ⟨z, h⟩⟩
        obtain ⟨w, rfl⟩ := mem_bot.1 ((InfiniteGalois.mem_bot_iff_fixed (k := adjoin K (A : Set Ω)) z).2 fun s => by
          obtain ⟨e, rfl⟩ := ho s
          exact h (m e))
        exact w.2
      opn := fun z => (isOpen_stabilizer_algEquiv _ z).preimage c3
      trivialOnSurfaceGroup := fun q => AlgEquiv.ext fun z => by
        show π' (j' q) z = z
        rw [hq]
        rfl
      un := fun n hn e h => by
        obtain ⟨n', h1, h2⟩ := exists_isMaximal_sub_mem_of_ne_top n3 (π' e) n hn h
        obtain ⟨e', h3, h4⟩ := hu n' h1 (π' e) h2
        obtain ⟨q, hq⟩ := c4.le (show e * (m e')⁻¹ ∈ π'.ker by simp [← h3])
        obtain rfl : e = j' q * m e' := by rw [hq, inv_mul_cancel_right]
        have h5 : κ e' = MulAut.conj 1 := MulEquiv.ext fun v => hi (by rw [hκ, h4]; simp)
        have h6 := ov.2.2.2.2.2.1 e'
        obtain ⟨τ', h7⟩ := by' e'
        have h8 := (cn p M).1 1
        rw [← h5] at h8
        obtain ⟨-, _, _, h9, -⟩ := id h8
        obtain ⟨k1, k2⟩ := ((cn p M).2 _ _).1 τ' h7
        rw [k2 _ _ h9] at h8
        refine ⟨q, ?_⟩
        rw [map_mul, k1.unique h6 h8, map_one, map_one, mul_one]
        exact MulEquiv.ext fun v => c2 ((c6 _ _).trans (by simp)) }
  obtain ⟨⟨k, _, _, _, T, hk', ty, sb⟩, al⟩ := xo p M E E' j' κ' W j κ m c1 c2 c6 ⟨(inferInstance : IsAlgClosed Ω), ov, by
    refine (iff_of_eq (congrArg _ (Set.ext fun k => exists_congr fun e => and_congr (_root_.mem_fixingSubgroup_iff _) ?_))).1 mo
    exact ⟨fun h => funext fun v => hi ((hκ e v).trans (h v).symm), fun h v => (congrArg j (congrFun h v)).symm.trans (hκ e v)⟩⟩ hK
  have ex : TowerLevels₃.IsGaloisExtensionBy j (π'.comp m) κ := ⟨hj, hi, hπ, by rw [MonoidHom.range_eq_top.2 ho]; exact isOpen_univ, hk, hκ⟩
  have kp : TowerLevels₃.IsStableUnderAction κ (⋃₀ In M.x) := fun e => (by' e).elim fun _ h => map_mem_sUnion_In_of_By M h
  have bi := TowerLevels₃.levelsBind_of_towerHasLevels (TowerLevels₃.curveTower_CM TowerLevels₃.fx_holds₂ TowerLevels₃.gs_holds₂) (TowerLevels₃.gu_of_rk TowerLevels₃.curveTower_RK) (TowerLevels₃.lv_of_f0 TowerLevels₃.curveTower_F0) (TowerLevels₃.xt_of_hm TowerLevels₃.hm_holds) TowerLevels₃.curveTower_LM p Ω Q hp hΩ _ E j _ κ hF ex {p} k T hk' ty
  rw [sb] at bi
  obtain ⟨T', Ψ, t1, t2, t3, t4⟩ := bi kp fun l hl => by
    by_contra hn
    refine le p M E j κ l hj hi hκ kp hl fun l' R E₁ _ _ _ _ _ _ j₁ κ₁ m₁ v1 v2 h => hn ?_
    subst h
    exact on p Ω Q hp hΩ _ E j _ κ hF ex _ l' R E₁ j₁ κ₁ m₁ v1 v2 (al l' R E₁ j₁ κ₁ m₁ v1 v2 Ω (RingHom.id Ω))
  have := TowerLevels₃.curveTower_FN TowerLevels₃.curveTower_F0 p Ω Q hp hΩ _ E j _ κ hF ex ho {p} T' Ψ t1 t3 t4
  rwa [t2] at this
end ProPGrothendieck.MarkedSurfaceGroups
