import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Main

noncomputable section
namespace ProPGrothendieck.ProSigmaSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)
section
variable {p : ℕ} [Fact p.Prime] {k Q F : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
  {T : BranchedGaloisCover k Q} {V : Subgroup Q} {q : V →* F} {T1 : BranchedGaloisCover k F} {i : T1.KK →ₐ[k] T.KK}

theorem small_lift_acts_on_proP_quotient (hV : IsOpen (V : Set Q)) (hq : ProfiniteSurfaceGroupLocal.Up p V q) (hi : Quo T V q T1 i) (B1 : Finset T1.KK) :
    ∃ B : Finset T.KK, ∀ σ τ κ, T.LiesOverWithActionFixing σ τ κ B → Continuous κ ∧ ∃ τ1 μ, T1.LiesOverWithActionFixing σ τ1 μ B1 ∧
      ∀ v : V, ∃ v' : V, (v' : Q) = κ v ∧ q v' = μ (q v) := by
  classical
  obtain ⟨B0, hB0⟩ := exists_finset_mem_openSubgroup_iff_fixes (inF.ga k Q) T hV
  refine ⟨B1.image i ∪ B0, fun σ τ κ o => ?_⟩
  have hc : Continuous κ := (inF.ga k Q T).2.2.1 _ _ _ _ o
  have kV : ∀ d, κ d ∈ V ↔ d ∈ V := fun d => by
    rw [hB0, hB0]
    refine forall₂_congr fun z hz => ?_
    have e := o.2.2 z (Finset.mem_union_right _ hz)
    conv_lhs => rw [← e, ← o.2.1]
    exact τ.injective.eq_iff
  obtain ⟨μ, -, hμ⟩ := ((ProfiniteSurfaceGroupLocal.largest_proL_quotient_holds p Q V hV).2 F q hq).2.2.2.1 κ hc kV
  let κV : V →* V := ((κ : Q →* Q).comp V.subtype).codRestrict V fun w => (kV _).2 w.2
  have hκ : ∀ v, (κV v : Q) = κ v := fun _ => rfl
  have sj : Function.Surjective κV := fun v =>
    ⟨⟨κ.symm v, (kV _).1 (by simp)⟩, Subtype.ext (by rw [hκ]; simp)⟩
  have hm : ∀ v, μ (q v) = q (κV v) := fun v => (hμ v _ (hκ v)).symm
  obtain ⟨τ1, o1⟩ := exists_ov_on_quotient_tower hq.2.1 hi o κV hκ sj (fun v => by
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, ← hm, map_eq_one_iff _ μ.injective]) hm B1
    fun z hz => Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz)
  exact ⟨hc, τ1, μ, o1, fun v => ⟨κV v, hκ v, (hm v).symm⟩⟩

theorem st_proP_quotient_of_st {K : Type} [Field K] [Algebra K k] (hV : IsOpen (V : Set Q)) (hq : ProfiniteSurfaceGroupLocal.Up p V q) (hi : Quo T V q T1 i)
    {R : ℤ_[p]ˣ → MulAut Q → Prop} {R1 : ℤ_[p]ˣ → MulAut F → Prop}
    (hR : ∀ u (κ : MulAut Q) (μ : MulAut F), Continuous κ → (∀ v : V, ∃ v' : V, (v' : Q) = κ v ∧ q v' = μ (q v)) → R u κ → R1 u μ)
    (hs : T.SmallAutomorphismsLiftToTowers p T K R) : T1.SmallAutomorphismsLiftToTowers p T1 K R1 := by
  classical
  intro B B'
  obtain ⟨B0, h0⟩ := small_lift_acts_on_proP_quotient hV hq hi (B ∪ B')
  obtain ⟨c, hc⟩ := hs B0 ∅
  refine ⟨c, fun σ hσ => ?_⟩
  obtain ⟨τ, -, κ, o, -, r⟩ := hc σ hσ
  obtain ⟨ck, τ1, μ, ⟨h1, h2, h4⟩, h5⟩ := h0 _ _ _ o
  exact ⟨τ1, τ1, μ, ⟨h1, h2, fun z hz => h4 z (Finset.mem_union_left _ hz)⟩,
    ⟨h1, h2, fun z hz => h4 z (Finset.mem_union_right _ hz)⟩, hR _ _ _ ck h5 r⟩
end

theorem allProSigmaSurfaceProperty_of_levels (lv : aLV) : allProSigmaSurfaceProperty := by
  classical
  intro p _ P k _ _ _ Q _ _ _ _ _ _ g a b K _ _ _ sq T
  refine ⟨fun sp st F _ _ _ _ _ _ V q T1 i hV hn hq hi => ?_, fun ι hι st => ⟨fun hm F _ _ _ _ _ _ V q T1 i hV hn hq hi => ?_, fun al B => ?_⟩⟩
  · obtain ⟨-, α, β, hs, h⟩ := lv p P Q F a b sq V q hV hn hq
    exact main_leaves.2.2.2.1 p k F α β K hs sp T1 (st_proP_quotient_of_st hV hq hi (fun u κ μ c e r => (h κ μ _ c e).1 r) st)
  · obtain ⟨-, α, β, hs, h⟩ := lv p P Q F a b sq V q hV hn hq
    have hm1 : T1.Mvd p α β ι := fun B1 => by
      obtain ⟨B, h0⟩ := small_lift_acts_on_proP_quotient hV hq hi B1
      obtain ⟨σ, σ0, τ, κ, h1, h2, o, h3⟩ := hm B
      obtain ⟨c, τ1, μ, o1, e⟩ := h0 _ _ _ o
      exact ⟨σ, σ0, τ1, μ, h1, h2, o1, fun r => h3 ((h κ μ _ c e).2 r)⟩
    obtain ⟨U, J, hE⟩ := inF.bcx _ (Qb p) F ι T1
    obtain ⟨g1, g2⟩ := inH.bst p _ F _ _ K hs ι T1 T1 U U J J (Tr p) hι hE hE
    obtain ⟨K1, h1⟩ := inQ.loc p F _ _ hs U (g1 (st_proP_quotient_of_st hV hq hi (fun _ _ _ _ _ _ => trivial) st)) (g2 hm1)
    exact inF.dn _ (Qb p) F ι T1 U J _ hE ⟨K1, h1, fun K3 h3 => inQ.unq p (Qb p) F _ _ hs ⟨RingHom.id _⟩ U K3 K1 h3 h1⟩
  · have hV : IsOpen ((⊤ : Subgroup Q) : Set Q) := by simp
    obtain ⟨F, _, _, _, _, _, _, q, hq⟩ := (ProfiniteSurfaceGroupLocal.largest_proL_quotient_holds p Q ⊤ hV).1
    obtain ⟨T1, i, hi⟩ := allQuotientTowerExists_holds k F Q T ⊤ q hV hq.1 hq.2.1
    obtain ⟨K1, h1⟩ := al F ⊤ q T1 i hV inferInstance hq hi
    obtain ⟨-, α, β, hs, h⟩ := lv p P Q F a b sq ⊤ q hV inferInstance hq
    obtain ⟨U, J, hE⟩ := inF.bcx _ (Qb p) F ι T1
    obtain ⟨BU, hB⟩ := (inQ.auxiliary_statement_holds₄ p F _ _ hs U _ (inF.up _ _ F ι T1 U J _ K1 hE h1)).2
    obtain ⟨B1, c1, hg⟩ := exists_small_lift_constantExtension (inF.gluing₂ _ (Qb p) F) hE BU
    obtain ⟨B0, hd⟩ := small_lift_acts_on_proP_quotient hV hq hi B1
    obtain ⟨c2, h2⟩ := st (B ∪ B0) ∅
    obtain ⟨c3, h3⟩ := exists_finset_fixes_imp_fixes_intermediateField (adjoin ℚ_[p] (Set.range fun c : K => ι (algebraMap K _ c)))
    obtain ⟨σ, hσ, hx, hne⟩ := (inQ.ine p).2 (c1 ∪ (c2.image ι ∪ c3))
    rw [Finset.forall_mem_union, Finset.forall_mem_union] at hx
    obtain ⟨σ0, h0⟩ := exists_algEquiv_restrict_algebraicClosure (K := K) ι σ.toRingEquiv fun x => h3 σ hx.2.2 _ (subset_adjoin _ _ ⟨x, rfl⟩)
    obtain ⟨τ, -, κ, ⟨o1, o2, o3⟩, -, -⟩ := h2 σ0 fun x hx' =>
      ι.injective ((h0 x).trans (hx.2.1 _ (Finset.mem_image_of_mem _ hx')))
    obtain ⟨c, τ1, μ, o, e⟩ := hd σ0 τ κ ⟨o1, o2, fun z hz => o3 z (Finset.mem_union_right _ hz)⟩
    obtain ⟨τ', h6⟩ := hg σ0.toRingEquiv σ.toRingEquiv τ1 μ o h0 hx.1
    exact ⟨σ, σ0, τ, κ, hσ, h0, ⟨o1, o2, fun z hz => o3 z (Finset.mem_union_left _ hz)⟩, fun h7 =>
      hne (Units.ext (CharacterOnH2FromWeights.SecondHomologyWeight.wt_by_uniq p hs.2.2 (hB σ τ' μ h6).2 ((h κ μ _ c e).1 h7)))⟩
end ProPGrothendieck.ProSigmaSurfaceGroups
