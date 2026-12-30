import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProducts.JordanChains
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.UnitaryIsobaricSums
import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.ExactnessDescent
import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.Segments
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.LocalFactorsOnClasses
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.WeakProductRanks
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProducts.ClebschGordanStrings
import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.IwahoriLevel
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.SimpleSupercuspidalClasses
import Gln.Functoriality.SmallRank.Assembly.TensorProducts.RankThreeRamanujan
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProducts.SegmentLemmas
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProducts.TwistingCharacter
section
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
theorem w2i (C : Core) (O : TensorProductIngredients) (tt2 : ParahoricTensorTransfer) (g2 : G2S) (tn : TensorCharacterSupport) : W2I := fun n₀ R => by
  have I := C.gl
  have hf := hilbertNinetyBaseFields_holds C O
  obtain ⟨n, a1, a2, a3⟩ := ex_prime n₀
  obtain ⟨n', b1, -, b3⟩ := ex_prime (R * (2 * n + 1) + n + 1)
  refine ⟨n, a1, a2, a3, fun k _ _ U bad u B hs hc hu hd hb => ?_⟩
  obtain ⟨T0, T0', e0, d0, tt⟩ := tt2 k n n' (U ∪ bad) B a2 (by omega) a3 b3
  obtain ⟨U1, s1, u1, c1, c2⟩ := half U u hs hc hu
  have ty : ∀ N : ℕ, N.Prime → ∃ a : ∀ w : AutomorphicTensorProduct.Pl k, Cl (ptV k w), ∀ w ∈ U1, AIt w N (a w) := fun N p => by
    have : ∀ w : AutomorphicTensorProduct.Pl k, ∃ a, w ∈ U1 → AIt w N a := fun w => by
      by_cases m : w ∈ U1
      · obtain ⟨a, h, -⟩ := O.te k B.1 w N p (hs w (s1 m))
        exact ⟨a, fun _ => h⟩
      · exact ⟨ch 1, fun h => (m h).elim⟩
    exact ⟨fun w => (this w).choose, fun w => (this w).choose_spec⟩
  obtain ⟨a, ha⟩ := ty _ a3
  obtain ⟨a', ha'⟩ := ty _ b3
  have eS : T0.S = T0'.S := Types.S_congr e0
  have h2 : ∀ w ∈ U1, w ∉ T0.S := fun w m m' => Finset.disjoint_left.1 d0 m' (Finset.mem_union_left _ (s1 m))
  let T := T0.add U1 a c1 h2 fun w m => ⟨(ha w m).1, (ha w m).2.1⟩
  let T' := T0'.add U1 a' c1 (eS ▸ h2) fun w m => ⟨(ha' w m).1, (ha' w m).2.1⟩
  have e1 : T.S1 = T'.S1 := by simp only [T, T', Types.add, e0]
  have e2 : T.S = T'.S := Types.S_congr e1
  have mT : ∀ w ∈ U1, w ∈ T.S1 := fun w m => Finset.mem_union_right _ m
  have sub : T0.S ⊆ T.S := fun v h => Types.mem_S.2 ((Types.mem_S.1 h).imp (Finset.mem_union_left _) (Finset.mem_union_left _))
  have τu : ∀ w ∈ U1, T.τ0 w = a w := fun w m => if_pos m
  refine ⟨T, fun v h => Types.mem_S.2 ((c2 v h).imp (mT _) (mT _)), mT u u1, τu u u1 ▸ ha u u1, ?_, fun K => ?_⟩
  · refine Finset.disjoint_left.2 fun v h m => ?_
    have : ∀ w ∈ bad, w ∉ T.S1 := fun w m h => (Finset.mem_union.1 h).elim
      (fun h => Finset.disjoint_left.1 d0 (Types.mem_S.2 (.inl h)) (Finset.mem_union_right _ m))
      fun h => Finset.disjoint_left.1 hd (s1 h) m
    exact (Types.mem_S.1 h).elim (this v m) (this _ (hb v m))
  obtain ⟨κ, tn⟩ := tn k n' T' B.1 b3
  obtain ⟨l, l', hl, tt⟩ := tt (max K κ)
  refine ⟨l, fun φ => ⟨(hl φ).1, (le_max_left _ _).trans (hl φ).2.2.1⟩, fun Y uY nY rY sY τ tτ => ?_⟩
  have ex : ∀ τ', Tw T' l' τ' → ∃ σ : CF k, CuspidalTensorOverTower T0.S (cfT τ) (cfT τ') σ := fun τ' t' => by
    refine tt τ τ' (Types.add_tw tτ) (Types.add_tw t') ?_
    obtain ⟨w, mw⟩ := T0.ne
    have un : Unit ({cfT τ, cfT τ'} : Isob k) := by
      intro π m; simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at m
      rcases m with rfl | rfl
      exacts [tτ.unit, t'.unit]
    have sc : ScS T0.S ({cfT τ, cfT τ'} : Isob k) := by
      intro π m; simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at m
      refine ⟨w, Types.mem_S.2 (.inl mw), ?_⟩
      rcases m with rfl | rfl
      exacts [(Types.add_tw tτ).cu mw, (Types.add_tw t').cu (e0 ▸ mw)]
    exact hf k B _ _ T0.cst un sc
  have hr : 0 < (2 * n + 1) * (2 * n' + 1) := by positivity
  have hk : ∀ φ, κ ≤ l'.st φ := fun φ => by
    have := hl φ
    exact (le_max_right K κ).trans (this.2.2.1.trans (le_trans (Nat.le_mul_of_pos_left _ (by omega)) this.2.2.2))
  have hn : rank Y * rank {cfT τ} ≤ n' := by
    rw [rank_one]
    exact (Nat.mul_le_mul_right _ rY).trans (by show R * (2 * n + 1) ≤ n'; omega)
  rw [e2] at sY ⊢
  by_cases e : ∃ τ'', Tw T' l' τ''
  swap
  · exact tn l' hk Y {cfT τ} (fun _ => 0) uY (unit_one.2 tτ.unit) nY (by simp) hn sY (fun τ' t' => (e ⟨_, t'⟩).elim)
      fun _ _ => ⟨0, fun τ' t' => (e ⟨_, t'⟩).elim⟩
  have ex' : ∀ τ', ∃ σ : Cusp k (Fin ((2 * n + 1) * (2 * n' + 1))), Tw T' l' τ' → CuspidalTensorOverTower T0.S (cfT τ) (cfT τ') (cf σ hr) := by
    intro τ'
    by_cases t' : Tw T' l' τ'
    · obtain ⟨σ, h⟩ := ex τ' t'
      obtain ⟨σ', e⟩ := exists_cusp_cast_cf_eq σ hr (by simpa [rank_one] using O.rk k _ _ _ h.2.1)
      exact ⟨σ', fun _ => e ▸ h⟩
    · obtain ⟨τ'', t''⟩ := e
      obtain ⟨σ, h⟩ := ex τ'' t''
      obtain ⟨σ', -⟩ := exists_cusp_cast_cf_eq σ hr (by simpa [rank_one] using O.rk k _ _ _ h.2.1)
      exact ⟨σ', fun h => (t' h).elim⟩
  choose σ hσ using ex'
  refine tn l' hk Y {cfT τ} (fun τ' => {cf (σ τ') hr}) uY (unit_one.2 tτ.unit) nY (by simp) hn sY
    (fun τ' t' => ⟨unit_one.2 (hσ τ' t').1, by simp [rank_one], (hσ τ' t').2.1, fun v hv =>
      g2 k B.1 T0.S _ _ _ tτ.unit t'.unit (hσ τ' t') v fun m => hv (e2 ▸ sub m)⟩)
    (archimedean_jpss_data_exists_arch_factor_unique I k n' _ hr T' l' Y _ σ uY (unit_one.2 tτ.unit) fun τ' t' => ⟨(hσ τ' t').1, fun τ'' t'' => ?_⟩)
  obtain ⟨z, tz⟩ := t'
  obtain ⟨z', tz'⟩ := t''
  exact sameType_of I k _ _ (Nat.succ_pos _) hr {cfT τ} τ' τ'' _ _ (unit_one.2 tτ.unit) tz.1 tz'.1 (hσ τ' ⟨z, tz⟩).1 (hσ τ'' ⟨z', tz'⟩).1
      (I.twC k _ T' l' τ' z τ'' z' tz tz').1 (hσ τ' ⟨z, tz⟩).2.1 (hσ τ'' ⟨z', tz'⟩).2.1
end CMBaseChange
end
end
section
open NumberField Filter Polynomial
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
open LocalHarmonicAnalysis.GeometricLemma (nx)
section loc
variable {x y : Pt} {ψ : AddChar x.K Circle} {a : Cl x} {M N : Multiset (Cl x × ℕ)}
theorem isUnlinkedSegmentProduct_segments (G : GoodPsi x ψ) (h : 0 < dm a) (w : IsGenericClass ψ a) : IsUnlinkedSegmentProduct a (sg a) :=
  Classical.epsilon_spec (exists_isUnlinkedSegmentProduct G h w)
theorem segments_eq_of_isUnlinkedSegmentProduct (G : GoodPsi x ψ) (h : 0 < dm a) (w : IsGenericClass ψ a) (s : IsUnlinkedSegmentProduct a M) : sg a = M :=
  s.uniq (isUnlinkedSegmentProduct_segments G h w)
theorem sd_uniq (hM : CuspidalMultisegment M) (hN : CuspidalMultisegment N) (uM : IsUnlinked M) (uN : IsUnlinked N) (e : M.bind str = N.bind str) : M = N := by
  obtain ⟨ψ, G⟩ := LocalHarmonicAnalysis.DescendingProductExponents.psi x
  induction M using Quotient.inductionOn with
  | h l =>
    obtain ⟨φ, w, s⟩ := LocalHarmonicAnalysis.LinkedSegments.exists_isGenericClass_subquotient (ψ := ψ) G (List.forall_mem_map.2 fun p m => dm_qs_pos (hM p m)) (gp_of_mem_map_qs G hM)
    have e1 : supp φ = (Multiset.ofList l).bind str := sq_supp hM s
    exact ((isUnlinkedSegmentProduct_iff_supp_eq G).2 ⟨w, hN, uN, e1.trans e⟩).uniq ((isUnlinkedSegmentProduct_iff_supp_eq G).2 ⟨w, hM, uM, e1⟩)
end loc
section lift
variable {x y : Pt} {B : Cl x → Multiset (Cl y)} {cn : Chr x → Chr y} {ξ : Chr x} {d : ℕ}
  {M N : Multiset (Cl x × ℕ)} {M' : Multiset (Cl y × ℕ)}
theorem sd_ne (L : TowerSupportLifts.SupportLiftData B cn ξ d) (d0 : 0 < d) {a : Cl x} (ha : Cu a) : ∃ c, c ∈ B a := by
  by_contra hn
  push Not at hn
  have e := L.innerEqCardTwists a a ha ha
  rw [Multiset.eq_zero_of_forall_notMem hn, classScalarProduct_zero_left] at e
  have m : 0 ∈ (Finset.range d).filter (fun j => a = tw (ξ ^ j) a) := by
    have o : ξ ^ 0 = 1 := by ext u; simp
    simp only [Finset.mem_filter, Finset.mem_range, o, tw_one, and_true, d0]
  exact (Finset.card_pos.2 ⟨0, m⟩).ne e
theorem localBaseChange_char_inv (L : TowerSupportLifts.SupportLiftData B cn ξ d) (χ : Chr x) : cn χ⁻¹ = (cn χ)⁻¹ := by
  have i : χ⁻¹ * χ = 1 := by ext u; simp
  have e : cn χ⁻¹ * cn χ = 1 := by
    rw [← L.cmul, i, ← BaseChangeAndInduction.nu_zero, L.comparison_identity, BaseChangeAndInduction.nu_zero]
  ext u
  have := DFunLike.congr_fun e u
  simp only [MonoidHom.mul_apply, MonoidHom.one_apply] at this
  simp [eq_inv_of_mul_eq_one_left this]
theorem sd_lift_eq (L : TowerSupportLifts.SupportLiftData B cn ξ d) (sM : Sm M) (sM' : Sm M') (e : M'.bind str = (M.bind str).bind B) :
    M' = TowerSupportLifts.liftM B M := by
  refine sd_uniq sM'.cu (L.sm sM).cu sM'.unl (L.sm sM).unl ?_
  rw [e, Multiset.bind_assoc, TowerSupportLifts.liftM, Multiset.bind_assoc]
  refine Multiset.bind_congr fun p mp => ?_
  rw [L.str_bind ((AutomorphicTensorProduct.small_iff_abs_exponent_lt_half.1 sM) p mp).1, Multiset.bind_map]
theorem sd_mem_lift {p : Cl x × ℕ} (m : p ∈ M) {c : Cl y} (hc : c ∈ B p.1) : (c, p.2) ∈ TowerSupportLifts.liftM B M :=
  Multiset.mem_bind.2 ⟨p, m, Multiset.mem_map.2 ⟨c, hc, rfl⟩⟩
theorem localBaseChange_char_mem (L : TowerSupportLifts.SupportLiftData B cn ξ d) {χ : Chr x} (hχ : Continuous χ) : ch (cn χ) ∈ B (ch χ) := by
  have e := L.btw (ch 1) χ TowerSupportLifts.cuspidal_trivial_character hχ
  have o : ∀ {z : Pt} (μ : Chr z), μ * 1 = μ := fun μ => by ext u; simp
  rw [L.lift_trivialChar, twist_charClass, o, Multiset.map_singleton, twist_charClass, o] at e
  rw [e]; exact Multiset.mem_singleton_self _
theorem smallPair_of_lift (L : TowerSupportLifts.SupportLiftData B cn ξ d) (d0 : 0 < d) (hM : CuspidalMultisegment M) (hN : CuspidalMultisegment N)
    (h : SmT (TowerSupportLifts.liftM B M) (TowerSupportLifts.liftM B N)) : SmT M N := by
  intro p mp q mq χ hχ e
  obtain ⟨c, hc⟩ := sd_ne L d0 (hM p mp)
  have e1 : (B p.1).map (tw (cn χ⁻¹)) = (B q.1).map mirrorClass := by
    rw [← L.btw _ _ (hM p mp) (AutomorphicTensorProduct.TensorLocalData.cont_inv' hχ), e, L.lift_thetaConj _ (hN q mq)]
  have m1 : tw (cn χ⁻¹) c ∈ (B q.1).map mirrorClass := e1 ▸ Multiset.mem_map_of_mem _ hc
  obtain ⟨c', hc', e2⟩ := Multiset.mem_map.1 m1
  rw [localBaseChange_char_inv L] at e2
  obtain ⟨t, ht, lt⟩ := h (c, p.2) (sd_mem_lift mp hc) (c', q.2) (sd_mem_lift mq hc') (cn χ) (L.ccont χ hχ) e2.symm
  have c0 : Cu (ch χ) := cuspidal_charClass hχ
  have c1 : nx (ch (cn χ)) = nx (ch χ) := L.exponent_eq_of_supportLiftData c0 _ (localBaseChange_char_mem L hχ)
  have c2 : nx (ch (cn χ)) = t := ht.nx (cuspidal_charClass (L.ccont χ hχ)).pos
  refine ⟨t, ?_, lt⟩
  have := AutomorphicTensorProduct.hasCentralExponent_of_cuspidal c0
  rwa [← c1, c2] at this
theorem sd_ex (L : TowerSupportLifts.SupportLiftData B cn ξ d) (d0 : 0 < d) (hM : CuspidalMultisegment M) (h : ∀ p ∈ TowerSupportLifts.liftM B M, Ex p.1 0) :
    ∀ p ∈ M, Ex p.1 0 := by
  intro p mp
  obtain ⟨c, hc⟩ := sd_ne L d0 (hM p mp)
  have c1 : nx c = nx p.1 := L.exponent_eq_of_supportLiftData (hM p mp) c hc
  have c2 : nx c = 0 := (h (c, p.2) (sd_mem_lift mp hc)).nx (L.cuspCondition₂ _ (hM p mp) c hc).pos
  have := AutomorphicTensorProduct.hasCentralExponent_of_cuspidal (hM p mp)
  rwa [← c1, c2] at this
end lift
section glob
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem sd_gl_seg (I : In) (π : CF k) (v : Pl k) : IsUnlinkedSegmentProduct (localComponentClass π.f v) (sg (localComponentClass π.f v)) :=
  let ⟨G, p, w⟩ := TowerSupportLifts.gl I π v; isUnlinkedSegmentProduct_segments G p w
theorem sd_sup_seg (I : In) (A : Isob k) (v : Pl k) : isobaricSupport A v = (isobaricSegments A v).bind str := by
  simp only [isobaricSupport, isobaricSegments, isobaricLocalClasses, Multiset.bind_assoc, Multiset.bind_map]
  exact Multiset.bind_congr fun π _ => (sd_gl_seg I π v).supp
theorem small_isobaricSegments (I : In) {A : Isob k} (u : Unit A) (v : Pl k) : Sm (isobaricSegments A v) := by
  intro p m
  simp only [isobaricSegments, isobaricLocalClasses, Multiset.bind_map] at m
  obtain ⟨π, mπ, m⟩ := Multiset.mem_bind.1 m
  obtain ⟨M, hM, sM⟩ := AutomorphicTensorProduct.segment_global_statement_of_inputs I k π v (u π mπ)
  have e : sg (localComponentClass π.f v) = M := let ⟨G, pp, w⟩ := TowerSupportLifts.gl I π v; segments_eq_of_isUnlinkedSegmentProduct G pp w hM
  rw [e] at m
  exact sM p m
theorem sd_seg_single (π : CF k) (v : Pl k) : isobaricSegments {π} v = sg (localComponentClass π.f v) := by simp [isobaricSegments, isobaricLocalClasses]
end glob
end CMBaseChange
end
end
section
open NumberField Filter Polynomial
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
section step
variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k}
theorem sd_step (I : In) (F : Fl) [IsCMField k] [IsCMField k'] (C : CycExt k k' d s σ η) (hd : d.Prime) (hk : IsUnramifiedCMField k)
    (hk' : IsUnramifiedCMField k') {v : Pl k} {w : Pl k'} (hw : und C.le w = v) :
    ∃ (B : Cl (ptV k v) → Multiset (Cl (ptV k' w))) (cn : Chr (ptV k v) → Chr (ptV k' w)) (ξ : Chr (ptV k v)) (e : ℕ),
      0 < e ∧ TowerSupportLifts.SupportLiftData B cn ξ e ∧ ∀ (A : Isob k) (A' : Isob k'), Unit A → Unit A' → WBC C.le A A' →
        isobaricSupport A' w = (isobaricSupport A v).bind B := by
  by_cases hv : SplitIn C.le v
  · obtain ⟨e, he⟩ := BaseChangeAndInduction.exists_isSplitCompletionIso_of_splitIn F.places C hd hw hv
    have tp := AutomorphicTensorProduct.TP_of_split_place F.places C hd hw hv he
    refine ⟨_, _, _, _, one_pos, TowerSupportLifts.lb_split tp.symm, fun A A' u u' b => ?_⟩
    have := ((I.locS k k' d s σ η C hd hk hk' A A' u u').2 b).1 v w e he
    rw [this, Multiset.bind_singleton]
  · obtain ⟨w', hw'⟩ := (BaseChangeAndInduction.not_splitIn_iff_placesOver_eq_singleton F.places C hd v).1 hv
    have hov : ov C.le v = {w} := by
      have : w ∈ ov C.le v := AutomorphicTensorProduct.mem_placesOver₅.2 hw
      rw [hw'] at this ⊢; rw [Finset.mem_singleton.1 this]
    obtain ⟨B, L, sB⟩ := TowerSupportLifts.isobaricSupport_eq_bind_of_nonsplit I C hd hk hk' hw hov
    exact ⟨B, _, _, d, hd.pos, L, sB⟩
theorem sd_one (I : In) (F : Fl) [IsCMField k] [IsCMField k'] (C : CycExt k k' d s σ η) (hd : d.Prime) (hk : IsUnramifiedCMField k)
    (hk' : IsUnramifiedCMField k') {X Z : Isob k} {X' Z' : Isob k'} (uX : Unit X) (uZ : Unit Z) (uX' : Unit X') (uZ' : Unit Z')
    (bX : WBC C.le X X') (bZ : WBC C.le Z Z') (w : Pl k') :
    (IsSmallPairAt X' Z' w → IsSmallPairAt X Z (und C.le w)) ∧
      ((∀ p ∈ isobaricSegments X' w, Ex p.1 0) → ∀ p ∈ isobaricSegments X (und C.le w), Ex p.1 0) := by
  obtain ⟨B, cn, ξ, e, e0, L, sB⟩ := sd_step I F C hd hk hk' (v := und C.le w) (w := w) rfl
  have lift : ∀ (A : Isob k) (A' : Isob k'), Unit A → Unit A' → WBC C.le A A' →
      isobaricSegments A' w = TowerSupportLifts.liftM B (isobaricSegments A (und C.le w)) := fun A A' u u' b =>
    sd_lift_eq L (small_isobaricSegments I u _) (small_isobaricSegments I u' _) (by rw [← sd_sup_seg I, ← sd_sup_seg I]; exact sB A A' u u' b)
  have hX := lift X X' uX uX' bX
  have hZ := lift Z Z' uZ uZ' bZ
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [IsSmallPairAt, hX, hZ] at h
    exact smallPair_of_lift L e0 (small_isobaricSegments I uX _).cu (small_isobaricSegments I uZ _).cu h
  · rw [hX] at h
    exact sd_ex L e0 (small_isobaricSegments I uX _).cu h
end step
theorem sd_tower (I : In) (F : Fl) {Bs : Set (Ideal Zb)} {k K : Fld} (t : Tower Bs k K) :
    ∀ [NumberField k] [IsCMField k] [NumberField K] [IsCMField K] (hk : IsUnramifiedCMField k) (h : k ≤ K) (X Z : Isob k)
      (X' Z' : Isob K) (w : Pl K), Unit X → Unit Z → Unit X' → Unit Z' → WBC h X X' → WBC h Z Z' →
      (IsSmallPairAt X' Z' w → IsSmallPairAt X Z (und h w)) ∧ ((∀ p ∈ isobaricSegments X' w, Ex p.1 0) → ∀ p ∈ isobaricSegments X (und h w), Ex p.1 0) := by
  induction t with
  | refl =>
    intro _ _ _ _ hk h X Z X' Z' w uX uZ uX' uZ' bX bZ
    have key : ∀ {A A' : Isob _}, Unit A → Unit A' → WBC h A A' → A' = A := fun {A A'} u u' e =>
      I.smo _ A' A u' u (by
        filter_upwards [e] with w₁ e₁
        rw [e₁, AutomorphicTensorProduct.inertiaDegree_refl h w₁, show und h w₁ = w₁ from AutomorphicTensorProduct.placeUnder_refl₃ w₁]; simp)
    obtain rfl := key uX uX' bX
    obtain rfl := key uZ uZ' bZ
    rw [show und h w = w from AutomorphicTensorProduct.placeUnder_refl₃ w]
    exact ⟨id, id⟩
  | @step k₁ k₂ i1 i2 i3 i4 d s σ η C t hd hu hv ih =>
    intro _ _ _ _ hk h X Z X' Z' w uX uZ uX' uZ' bX bZ
    have h₁ : _ ≤ k₁ := AutomorphicTensorProduct.tower_le t
    have hk₁ := AutomorphicTensorProduct.isUnramifiedCMField_of_tower t hk
    have lift : ∀ (A : Isob _) (A' : Isob k₂), Unit A → Unit A' → WBC h A A' →
        ∃ A₁ : Isob k₁, Unit A₁ ∧ WBC h₁ A A₁ ∧ WBC C.le A₁ A' := by
      intro A A' u u' b
      obtain ⟨A₁, uA₁, bA⟩ := (AutomorphicTensorProduct.bct I F).1 _ hk _ k₁ h₁ A t u
      refine ⟨A₁, uA₁, bA, ?_⟩
      obtain ⟨X₃, u₃, b₃, -⟩ := I.bc k₁ k₂ d s σ η C hd hk₁ hu A₁ uA₁
      have := ((I.wops _ k₁ h₁ A A A₁ A₁).2 bA).2.2.2.2.2 k₂ C.le X₃ b₃
      rw [I.smo k₂ A' X₃ u' u₃ (by filter_upwards [b, this] with w₁ e e'; rw [e, e'])]
      exact b₃
    obtain ⟨X₁, u1, b1, c1⟩ := lift X X' uX uX' bX
    obtain ⟨Z₁, u1', b1', c1'⟩ := lift Z Z' uZ uZ' bZ
    have r := sd_one I F C hd hk₁ hu u1 u1' uX' uZ' c1 c1' w
    have r0 := ih hk h₁ X Z X₁ Z₁ (und C.le w) uX uZ u1 u1' b1 b1'
    rw [show und h w = und h₁ (und C.le w) from AutomorphicTensorProduct.placeUnder_trans h₁ C.le w]
    exact ⟨fun a => r0.1 (r.1 a), fun a => r0.2 (r.2 a)⟩
theorem smallnessDescent_holds (I : In) (F : Fl) : SmallnessDescent := fun k _ _ hk B k' _ h X Z X' Z' w t uX uZ uX' uZ' bX bZ => by
  have : IsCMField k' := AutomorphicTensorProduct.isCMField_of_tower t
  exact sd_tower I F t hk h X Z X' Z' w uX uZ uX' uZ' bX bZ
theorem g2s (I : In) (F : Fl) (S : SmallnessDescent) (T : TensorAtTowerTop) : G2S := by
  intro k _ _ hU R τ τ' σ uτ uτ' hT v hv
  obtain ⟨uσ, hW, k', _, h, τ₁, τ₁', σ₁, t, cτ, cτ', cσ, par⟩ := hT
  obtain ⟨w, rfl⟩ := AutomorphicTensorProduct.exists_placeUnder_eq h v
  have top := T k' (cf τ₁ τ.2) (cf τ₁' τ'.2) (cf σ₁ σ.2) w cτ.1 cτ'.1 cσ.1 (AutomorphicTensorProduct.isWeakTensorProduct_of_isWeakBaseChange hW cτ.2 cτ'.2 cσ.2) (par w hv)
  exact (S k hU _ k' h {τ} {τ'} {cf τ₁ τ.2} {cf τ₁' τ'.2} w t (TowerSupportLifts.unit_single uτ) (TowerSupportLifts.unit_single uτ')
    (TowerSupportLifts.unit_single cτ.1) (TowerSupportLifts.unit_single cτ'.1) cτ.2 cτ'.2).1 top
end CMBaseChange
end
end
section
open NumberField Filter Polynomial
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions BaseChangeAndInduction AutomorphicTensorProduct BaseChangeAndInduction.CuspFormLocalComponents₂
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
section gen
variable {ι β : Type*} [DecidableEq β]
theorem sd_cnt_map (s : Finset ι) (f : ι → β) (b : β) :
    (s.val.map f).count b = ∑ i ∈ s, if b = f i then 1 else 0 := by
  rw [Multiset.count_map, ← Finset.card_filter]; rfl
theorem sd_cnt_bind (s : Finset ι) (f : ι → Multiset β) (b : β) :
    (s.val.bind f).count b = ∑ i ∈ s, (f i).count b := by
  rw [Multiset.count_bind]; rfl
theorem mul_inv_mul_inv_comm {G : Type*} [CommGroup G] (μ e e' : G) : (μ * (e * e')⁻¹)⁻¹ = e' * (μ⁻¹ * e) := by
  rw [mul_inv, inv_inv, mul_left_comm e', mul_comm e' e]
theorem eq_mul_mul_iff_eq_mul_inv {G : Type*} [CommGroup G] (μ χ e e' : G) : μ = (e * χ) * (e' * 1) ↔ χ = μ * (e * e')⁻¹ := by
  have t : (e * χ) * (e' * 1) = χ * (e * e') := by rw [mul_one, mul_comm e χ, mul_assoc]
  rw [t, eq_mul_inv_iff_mul_eq, eq_comm]
end gen
section loc
variable {x : Pt} {M N A : Multiset (Cl x × ℕ)} {T : Finset (Chr x)} {p q : Cl x × ℕ} {χ μ : Chr x}
def stringPairExponent (x : Pt) (a b i i' : ℕ) : Chr x := nu x ((i : ℂ) - (a : ℂ) / 2) * nu x ((i' : ℂ) - (b : ℂ) / 2)
def sdG (p q : Cl x × ℕ) (χ : Chr x) : Prop := tw χ⁻¹ p.1 = mirrorClass q.1
theorem continuous_stringPairExponent (a b i i' : ℕ) : Continuous (stringPairExponent x a b i i') := (nu_cont _).mul (nu_cont _)
theorem sd_pair (μ e e' : Chr x) (a b : Cl x) :
    tw μ⁻¹ (tw e a) = mirrorClass (tw e' b) ↔ tw (μ * (e * e')⁻¹)⁻¹ a = mirrorClass b := by
  rw [mul_inv_mul_inv_comm (G := Chr x) μ e e', classDual_twist, ← tw_tw e', ← tw_tw μ⁻¹]
  constructor
  · intro h; rw [h, tw_inv']
  · intro h; rw [← h, tw_inv]
theorem poleOrder_string_eq_sum (p q : Cl x × ℕ) (μ : Chr x) : FF ((str p).map (tw μ⁻¹)) (str q) 0 =
    ∑ i ∈ Finset.range (p.2 + 1), ∑ i' ∈ Finset.range (q.2 + 1),
      if sdG p q (μ * (stringPairExponent x p.2 q.2 i i')⁻¹) then 1 else 0 := by
  rw [TowerSupportLifts.poleCount_eq_sum_singleton]
  simp only [str, Multiset.map_map, Function.comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [TowerSupportLifts.FF_singleton_eq_sum_right]
  simp only [Multiset.map_map, Function.comp]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [twistDualCount_singleton, BaseChangeAndInduction.nu_zero, tw_one]
  exact if_congr (sd_pair μ _ _ _ _) rfl rfl
def sdS (χ : Chr x) (a b : ℕ) : Multiset (Cl x) :=
  (Finset.range (min a b + 1)).val.bind fun i => str (ch χ, a + b - 2 * i)
theorem characterStrings_eq_bind (hC : Comb) (hχ : Continuous χ) (a b : ℕ) :
    sdS χ a b = (str (ch χ, a)).bind fun c => (str (ch 1, b)).map (tw (cc c)) := by
  have o : χ * 1 = χ := by ext u; simp
  have h := (hC x {(ch χ, a)} {(ch 1, b)} (by simpa [CuspidalMultisegment] using cuspidal_charClass hχ) (by simpa [CuspidalMultisegment] using TowerSupportLifts.cuspidal_trivial_character)).1
    (by simpa using dim_charClass hχ)
  simp only [cgM, Multiset.singleton_bind, cg1, centralChar_charClass hχ, twist_charClass, o, Multiset.bind_map] at h
  exact h
theorem sd_cnt_S (hC : Comb) (hχ : Continuous χ) (a b : ℕ) (μ : Chr x) : (sdS χ a b).count (ch μ) =
    ∑ i ∈ Finset.range (a + 1), ∑ i' ∈ Finset.range (b + 1), if χ = μ * (stringPairExponent x a b i i')⁻¹ then 1 else 0 := by
  rw [characterStrings_eq_bind hC hχ]
  simp only [str, Multiset.bind_map, Multiset.map_map, Function.comp]
  rw [sd_cnt_bind]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sd_cnt_map]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [twist_charClass, twist_charClass, centralChar_charClass ((nu_cont _).mul hχ), twist_charClass]
  exact if_congr (charClass_injective.eq_iff.trans (eq_mul_mul_iff_eq_mul_inv (G := Chr x) μ χ _ _)) rfl rfl
theorem poleOrder_bind_left {ι : Type*} (m : Multiset ι) (f : ι → Multiset (Cl x)) (U : Multiset (Cl x)) (s : ℂ) :
    FF (m.bind f) U s = (m.map fun i => FF (f i) U s).sum := by
  induction m using Multiset.induction with
  | empty => simp
  | cons i m ih => simp [ih]
theorem poleOrder_bind_right {ι : Type*} (m : Multiset ι) (f : ι → Multiset (Cl x)) (U : Multiset (Cl x)) (s : ℂ) :
    FF U (m.bind f) s = (m.map fun i => FF U (f i) s).sum := by
  induction m using Multiset.induction with
  | empty => simp
  | cons i m ih => simp [ih]
theorem poleOrder_bind_string (M N : Multiset (Cl x × ℕ)) (μ : Chr x) : FF ((M.bind str).map (tw μ⁻¹)) (N.bind str) 0 =
    (M.map fun p => (N.map fun q => FF ((str p).map (tw μ⁻¹)) (str q) 0).sum).sum := by
  rw [Multiset.map_bind, poleOrder_bind_left]
  exact congrArg _ (Multiset.map_congr rfl fun p _ => poleOrder_bind_right _ _ _ _)
def formalCharacterPart (T : Finset (Chr x)) (M N : Multiset (Cl x × ℕ)) : Multiset (Cl x × ℕ) :=
  M.bind fun p => N.bind fun q => (T.filter (sdG p q)).val.bind fun χ =>
    (Finset.range (min p.2 q.2 + 1)).val.map fun i => ((ch χ : Cl x), p.2 + q.2 - 2 * i)
theorem sd_D_str (T : Finset (Chr x)) (M N : Multiset (Cl x × ℕ)) : (formalCharacterPart T M N).bind str =
    M.bind fun p => N.bind fun q => (T.filter (sdG p q)).val.bind fun χ => sdS χ p.2 q.2 := by
  simp only [formalCharacterPart, sdS, Multiset.bind_assoc, Multiset.bind_map]
theorem sd_D_cnt_str (hC : Comb) (hT : ∀ χ, χ ∈ T ↔ Continuous χ ∧ ∃ p ∈ M, ∃ q ∈ N, sdG p q χ) (hμ : Continuous μ) :
    ((formalCharacterPart T M N).bind str).count (ch μ) = FF ((M.bind str).map (tw μ⁻¹)) (N.bind str) 0 := by
  rw [sd_D_str, poleOrder_bind_string, Multiset.count_bind]
  refine congrArg _ (Multiset.map_congr rfl fun p mp => ?_)
  rw [Multiset.count_bind]
  refine congrArg _ (Multiset.map_congr rfl fun q mq => ?_)
  rw [poleOrder_string_eq_sum, sd_cnt_bind]
  have hc : ∀ χ ∈ T.filter (sdG p q), (sdS χ p.2 q.2).count (ch μ) =
      ∑ i ∈ Finset.range (p.2 + 1), ∑ i' ∈ Finset.range (q.2 + 1), if χ = μ * (stringPairExponent x p.2 q.2 i i')⁻¹ then 1 else 0 :=
    fun χ m => sd_cnt_S hC ((hT χ).1 (Finset.mem_filter.1 m).1).1 _ _ _
  rw [Finset.sum_congr rfl hc, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [Finset.sum_ite_eq']
  refine if_congr ?_ rfl rfl
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun g => ⟨(hT _).2 ⟨hμ.mul (AutomorphicTensorProduct.TensorLocalData.cont_inv' (continuous_stringPairExponent _ _ _ _)), p, mp, q, mq, g⟩, g⟩⟩
theorem sd_D_cnt (hT : ∀ χ, χ ∈ T ↔ Continuous χ ∧ ∃ p ∈ M, ∃ q ∈ N, sdG p q χ) (hχ : Continuous χ) (j : ℕ) :
    (formalCharacterPart T M N).count (ch χ, j) = clebschGordanMultiplicity M N χ j := by
  rw [formalCharacterPart, clebschGordanMultiplicity, Multiset.count_bind]
  refine congrArg _ (Multiset.map_congr rfl fun p mp => ?_)
  rw [Multiset.count_bind]
  refine congrArg _ (Multiset.map_congr rfl fun q mq => ?_)
  rw [sd_cnt_bind]
  have hz : ∀ χ' ∈ T.filter (sdG p q), ((Finset.range (min p.2 q.2 + 1)).val.map fun i =>
      ((ch χ' : Cl x), p.2 + q.2 - 2 * i)).count (ch χ, j) =
      if χ' = χ then ∑ i ∈ Finset.range (min p.2 q.2 + 1), (if j + 2 * i = p.2 + q.2 then 1 else 0) else 0 := by
    intro χ' _
    rw [sd_cnt_map]
    split_ifs with h
    · subst h
      refine Finset.sum_congr rfl fun i hi => if_congr ?_ rfl rfl
      have := Finset.mem_range.1 hi
      simp only [Prod.mk.injEq, true_and]
      omega
    · refine Finset.sum_eq_zero fun i _ => if_neg fun e => h ?_
      exact (charClass_injective (Prod.mk.inj e).1).symm
  rw [Finset.sum_congr rfl hz, Finset.sum_ite_eq']
  by_cases g : tw χ⁻¹ p.1 = mirrorClass q.1
  · have m : χ ∈ T.filter (sdG p q) := Finset.mem_filter.2 ⟨(hT _).2 ⟨hχ, p, mp, q, mq, g⟩, g⟩
    rw [if_pos m]
    by_cases ex : ∃ i ≤ min p.2 q.2, j + 2 * i = p.2 + q.2
    · obtain ⟨i₀, h₀, e₀⟩ := ex
      rw [if_pos ⟨g, i₀, h₀, e₀⟩, Finset.sum_eq_single i₀ (fun i _ n => if_neg fun e => n (by omega))
        (fun n => absurd (Finset.mem_range.2 (by omega)) n), if_pos e₀]
    · rw [if_neg fun h => ex h.2]
      refine Finset.sum_eq_zero fun i hi => if_neg fun e => ex ⟨i, ?_, e⟩
      have := Finset.mem_range.1 hi
      omega
  · have n : χ ∉ T.filter (sdG p q) := fun m => g (Finset.mem_filter.1 m).2
    rw [if_neg n, if_neg fun h => g h.1]
theorem first_mem_string (p : Cl x × ℕ) : tw (nu x ((0 : ℕ) - (p.2 : ℂ) / 2)) p.1 ∈ str p :=
  Multiset.mem_map.2 ⟨0, Finset.mem_range.2 (Nat.succ_pos _), rfl⟩
theorem sd_fin (key : ∀ μ : Chr x, Continuous μ → (A.bind str).count (ch μ) = FF ((M.bind str).map (tw μ⁻¹)) (N.bind str) 0) :
    {χ : Chr x | Continuous χ ∧ ∃ p ∈ M, ∃ q ∈ N, sdG p q χ}.Finite := by
  let R : Finset (Chr x) := (M.toFinset ×ˢ N.toFinset).image fun z => stringPairExponent x z.1.2 z.2.2 0 0
  have hf : ∀ W : Chr x, {χ : Chr x | ch (χ * W) ∈ (A.bind str).toFinset}.Finite := fun W => by
    have i : Function.Injective fun χ : Chr x => (ch (χ * W) : Cl x) := fun a b e =>
      mul_right_cancel (G := Chr x) (charClass_injective e)
    exact Set.Finite.preimage i.injOn (A.bind str).toFinset.finite_toSet
  refine (R.finite_toSet.biUnion fun W _ => hf W).subset ?_
  rintro χ ⟨hχ, p, mp, q, mq, g⟩
  simp only [Set.mem_iUnion]
  refine ⟨stringPairExponent x p.2 q.2 0 0, Finset.mem_coe.2 (Finset.mem_image.2 ⟨(p, q), by simp [mp, mq], rfl⟩), ?_⟩
  by_contra hn
  have c0 : (A.bind str).count (ch (χ * stringPairExponent x p.2 q.2 0 0)) = 0 :=
    Multiset.count_eq_zero_of_notMem fun m => hn (Multiset.mem_toFinset.2 m)
  rw [key _ (hχ.mul (continuous_stringPairExponent _ _ _ _))] at c0
  refine twistDualCount_eq_zero_iff.1 c0 _ (Multiset.mem_map_of_mem _ (Multiset.mem_bind.2 ⟨p, mp, first_mem_string p⟩)) _
    (Multiset.mem_bind.2 ⟨q, mq, first_mem_string q⟩) ?_
  rw [BaseChangeAndInduction.nu_zero, tw_one, sd_pair]
  have e : χ * stringPairExponent x p.2 q.2 0 0 * (stringPairExponent x p.2 q.2 0 0)⁻¹ = χ := mul_inv_cancel_right (G := Chr x) χ _
  exact e.symm ▸ g
theorem dim_of_mem_string {c : Cl x} (h : c ∈ str p) : dm c = dm p.1 := by
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 h
  exact rank_class_twist (nu_cont _) _
theorem sd_filter_cnt (A : Multiset (Cl x × ℕ)) (hμ : Continuous μ) :
    ((A.filter fun p => dm p.1 = 1).bind str).count (ch μ) = (A.bind str).count (ch μ) := by
  have e : (A.bind str).count (ch μ) = ((A.filter fun p => dm p.1 = 1).bind str).count (ch μ) +
      ((A.filter fun p => ¬ dm p.1 = 1).bind str).count (ch μ) := by
    rw [← Multiset.count_add, ← Multiset.add_bind, Multiset.filter_add_not]
  have z : ((A.filter fun p => ¬ dm p.1 = 1).bind str).count (ch μ) = 0 := Multiset.count_eq_zero_of_notMem fun m => by
    obtain ⟨p, mp, h⟩ := Multiset.mem_bind.1 m
    exact (Multiset.mem_filter.1 mp).2 ((dim_of_mem_string h).symm.trans (dim_charClass hμ))
  omega
theorem sd_local (hC : Comb) (hM : CuspidalMultisegment M) (hN : CuspidalMultisegment N) (sA : Sm A) (sm : SmT M N)
    (key : ∀ χ : Chr x, Continuous χ → (A.bind str).count (ch χ⁻¹) = FF ((M.bind str).map (tw χ)) (N.bind str) 0)
    (hχ : Continuous χ) (j : ℕ) : A.count (ch χ, j) = clebschGordanMultiplicity M N χ j := by
  have key' : ∀ μ : Chr x, Continuous μ →
      (A.bind str).count (ch μ) = FF ((M.bind str).map (tw μ⁻¹)) (N.bind str) 0 := fun μ hμ => by
    have := key μ⁻¹ (AutomorphicTensorProduct.TensorLocalData.cont_inv' hμ)
    rwa [inv_inv μ] at this
  have hfin := sd_fin key'
  obtain ⟨T, hT⟩ : ∃ T : Finset (Chr x), ∀ χ, χ ∈ T ↔ Continuous χ ∧ ∃ p ∈ M, ∃ q ∈ N, sdG p q χ :=
    ⟨hfin.toFinset, fun χ => hfin.mem_toFinset⟩
  have sD : Sm (formalCharacterPart T M N) := by
    intro d m
    simp only [formalCharacterPart, Multiset.mem_bind, Multiset.mem_map] at m
    obtain ⟨p, mp, q, mq, χ', m1, i, -, rfl⟩ := m
    have m1' := Finset.mem_filter.1 m1
    have c := ((hT _).1 m1'.1).1
    obtain ⟨t, ht, lt⟩ := sm p mp q mq χ' c m1'.2
    exact ⟨cuspidal_charClass c, t, ht, lt⟩
  have sF : Sm (A.filter fun p => dm p.1 = 1) := fun p m => sA p (Multiset.mem_of_mem_filter m)
  have dD : ∀ c ∈ (formalCharacterPart T M N).bind str, dm c = 1 := fun c m => by
    obtain ⟨d, md, m⟩ := Multiset.mem_bind.1 m
    simp only [formalCharacterPart, Multiset.mem_bind, Multiset.mem_map] at md
    obtain ⟨p, mp, q, mq, χ', m1, i, -, rfl⟩ := md
    have m1' := Finset.mem_filter.1 m1
    exact (dim_of_mem_string m).trans (dim_charClass ((hT _).1 m1'.1).1)
  have dF : ∀ c ∈ (A.filter fun p => dm p.1 = 1).bind str, dm c = 1 := fun c m => by
    obtain ⟨d, md, m⟩ := Multiset.mem_bind.1 m
    exact (dim_of_mem_string m).trans (Multiset.mem_filter.1 md).2
  have eS : (formalCharacterPart T M N).bind str = (A.filter fun p => dm p.1 = 1).bind str := by
    ext c
    by_cases hc : dm c = 1
    · obtain ⟨μ, hμ, rfl⟩ := exists_charClass_of_dim_eq_one hc
      rw [sd_D_cnt_str hC hT hμ, ← key' μ hμ, sd_filter_cnt A hμ]
    · rw [Multiset.count_eq_zero_of_notMem fun m => hc (dD c m), Multiset.count_eq_zero_of_notMem fun m => hc (dF c m)]
  have e := sd_uniq sD.cu sF.cu sD.unl sF.unl eS
  have r := sd_D_cnt hT hχ j
  rw [e, Multiset.count_filter_of_pos (p := fun p : Cl x × ℕ => dm p.1 = 1) (a := (ch χ, j)) (dim_charClass hχ)] at r
  exact r
end loc
section glob
variable {k : Fld} [NumberField k]
theorem smallTensorExactness_holds (I : In) (hC : Comb) : SmallTensorExactness := by
  intro k _ A X Z v uA uX uZ hW sm χ hχ j
  obtain ⟨c, hc⟩ := I.weakProductFinitePlacesNonunitary₂ k X Z A uX uZ hW
  have G := psi_good v
  have H : ∀ χ : Chr (ptV k v), Continuous χ → MeromorphicEq (multisetGammaFactor ((isobaricSupport A v).map (tw χ)) {ch 1} (ψv v))
      fun s => c v * multisetGammaFactor ((isobaricSupport X v).map (tw χ)) (isobaricSupport Z v) (ψv v) s := fun χ kχ => by
    have := (hc v).2 χ kχ
    unfold isobaricTwistedLocalGamma at this
    rwa [isobaricSupport_one] at this
  have key := I.chSupp (ptV k v) (ψv v) (isobaricSupport A v) (isobaricSupport X v) (isobaricSupport Z v) (c v) G (cus_supI_isobaric _ _) (cus_supI_isobaric _ _)
    (cus_supI_isobaric _ _) (hc v).1 H
  refine sd_local hC (small_isobaricSegments I uX v).cu (small_isobaricSegments I uZ v).cu (small_isobaricSegments I uA v) sm (fun μ hμ => ?_) hχ j
  have := key μ hμ
  rwa [sd_sup_seg I A v, sd_sup_seg I X v, sd_sup_seg I Z v] at this
end glob
end CMBaseChange
end
end
section
noncomputable section
namespace CMBaseChange
theorem ex2 (I : AutomorphicTensorProduct.In) : SmallTensorExactness := smallTensorExactness_holds I comb
end CMBaseChange
end
end
section
open NumberField Filter Finset
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory BaseChangeAndInduction AutomorphicTensorProduct
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
theorem segL_unlinkedSegmentProduct_compat {K : CharactersWithLocalConditions.Fld} [NumberField K] {w : AutomorphicTensorProduct.Pl K} {n r : ℕ} {ρ : Rp (GLv (Fin n) w)} {l : Fin r → ℕ}
    {M : Multiset (Cl (ptV K w) × ℕ)} (g : ρ.Good) (s : HasUnlinkedSegmentLengths ρ l) (h : IsUnlinkedSegmentProduct (cl (x := ptV K w) ρ) M) :
    M.map (fun p => p.2 + 1) = univ.val.map l := by
  obtain ⟨β, π, Δ, e, q, u, i, hl⟩ := s
  have h' : IsUnlinkedSegmentProduct (cl (x := ptV K w) ρ) (univ.val.map fun i => (cl (Δ i).σ, (Δ i).k)) := ⟨n, ρ, β, π, Δ, g, rfl, q, u, i, rfl⟩
  rw [← h.uniq h', Multiset.map_map, ← Multiset.map_univ_val_equiv e, Multiset.map_map]
  exact Multiset.map_congr rfl fun j _ => (hl j).symm
theorem supI_singleton {K : CharactersWithLocalConditions.Fld} [NumberField K] (τ : CF K) (w : AutomorphicTensorProduct.Pl K) : isobaricSupport {τ} w = supp (localComponentClass τ.f w) := by simp [isobaricSupport]
theorem segI_singleton {K : CharactersWithLocalConditions.Fld} [NumberField K] (τ : CF K) (w : AutomorphicTensorProduct.Pl K) : isobaricSegments {τ} w = sg (localComponentClass τ.f w) := by simp [isobaricSegments, isobaricLocalClasses]
theorem tensorAtTowerTop_holds (I : In) : TensorAtTowerTop := fun K _ τ τ' σ w uτ uτ' uσ hW P => by
  have := LocalCoefficients.PrincipalSeriesSegments.fact_weilGroupTheorems
  obtain ⟨fτ, fτ', fσ, H⟩ := P
  have gτ := I.glob K τ.rk τ.f w τ.2
  have gτ' := I.glob K τ'.rk τ'.f w τ'.2
  have gσ := I.glob K σ.rk σ.f w σ.2
  obtain ⟨M, sM, -⟩ := unitaryCuspSmallCentres_of_inputs I K τ w uτ
  obtain ⟨M', sM', -⟩ := unitaryCuspSmallCentres_of_inputs I K τ' w uτ'
  obtain ⟨N, sN, smN⟩ := unitaryCuspSmallCentres_of_inputs I K σ w uσ
  obtain ⟨r, l, sl⟩ := exists_segments_of_generic τ.2 gτ.1 gτ.2.1
  obtain ⟨r', l', sl'⟩ := exists_segments_of_generic τ'.2 gτ'.1 gτ'.2.1
  obtain ⟨r'', l'', sl''⟩ := exists_segments_of_generic σ.2 gσ.1 gσ.2.1
  have eM := segL_unlinkedSegmentProduct_compat gτ.1 sl sM
  have eM' := segL_unlinkedSegmentProduct_compat gτ'.1 sl' sM'
  have eN := segL_unlinkedSegmentProduct_compat gσ.1 sl'' sN
  obtain ⟨β, a, b, c⟩ := exists_parahoric_fixed_of_iwahori_fixed τ.2 gτ.1 sl fτ
  obtain ⟨β', a', b', c'⟩ := exists_parahoric_fixed_of_iwahori_fixed τ'.2 gτ'.1 sl' fτ'
  obtain ⟨β'', f'', le⟩ := H β β' a a' b b'
  obtain ⟨Mx, hc, hs⟩ := (iwahori_segment_product_holds K w σ.rk r'' _ l'' β'' σ.2 gσ.1 sl'' fσ).1 f''
  have dk : ∀ t, truncatedLengthSum (cgM M M') t ≤ truncatedLengthSum N t := fun t => by
    rw [truncatedLengthSum_cgM_eq_sum_cgf eM eM', ← clebschGordanCount_eq_sum_sum (sl.sum fτ) (sl'.sum fτ') sl.pos sl'.pos c c' t, truncatedLengthSum_eq_sum_min eN]
    exact (le t).trans (sum_size_le_sum_min_of_zeroOne_matrix β'' Mx hc hs t)
  have uM := TowerSupportLifts.centre_unr sM (TowerSupportLifts.unr_of_fix I τ w fτ)
  have uM' := TowerSupportLifts.centre_unr sM' (TowerSupportLifts.unr_of_fix I τ' w fτ')
  have dmM : ∀ p ∈ M, dm p.1 = 1 := fun p m => by
    obtain ⟨y, e⟩ := uM p m; rw [e]; exact dim_charClass (nu_cont y)
  have dmM' : ∀ p ∈ M', dm p.1 = 1 := fun p m => by
    obtain ⟨y, e⟩ := uM' p m; rw [e]; exact dim_charClass (nu_cont y)
  have ps : PS (isobaricSupport {τ} w) := fun a m => by
    rw [supI_singleton] at m
    obtain ⟨y, e⟩ := TowerSupportLifts.unr_of_fix I τ w fτ a m; rw [e]; exact dim_charClass (nu_cont y)
  have ps' : PS (isobaricSupport {τ'} w) := fun a m => by
    rw [supI_singleton] at m
    obtain ⟨y, e⟩ := TowerSupportLifts.unr_of_fix I τ' w fτ' a m; rw [e]; exact dim_charClass (nu_cont y)
  have sup : N.bind str = (cgM M M').bind str := by
    rw [clebschGordanMultiset_bind_string dmM, ← sN.supp, ← sM.supp, ← sM'.supp, ← supI_singleton, ← supI_singleton, ← supI_singleton]
    exact ps_sup I (by simpa [AutomorphicTensorProduct.Unit] using uτ) (by simpa [AutomorphicTensorProduct.Unit] using uτ') hW ps ps'
  have cu : CuspidalMultisegment (cgM M M') := fun s m => by
    obtain ⟨p, mp, m⟩ := Multiset.mem_bind.1 m
    obtain ⟨q, mq, m⟩ := Multiset.mem_bind.1 m
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 m
    obtain ⟨y, e⟩ := uM p mp
    simp only [e, centralChar_charClass (nu_cont y)]
    exact (sM'.cu q mq).tw (nu_cont y)
  have eq : cgM M M' = N := (comb _ N (cgM M M') sN.cu cu).2 smN sup dk
  show SmT _ _
  rw [segI_singleton, segI_singleton, sg_eq_of_isUnlinkedSegmentProduct sM, sg_eq_of_isUnlinkedSegmentProduct sM']
  intro p mp q mq χ k e
  obtain ⟨y, ey⟩ := uM p mp
  obtain ⟨y', ey'⟩ := uM' q mq
  rw [ey, ey', twist_charClass, classDual_character] at e
  have e2 := charClass_injective e
  have mem : (tw (cc p.1) q.1, p.2 + q.2) ∈ N := by
    rw [← eq]
    refine Multiset.mem_bind.2 ⟨p, mp, Multiset.mem_bind.2 ⟨q, mq, Multiset.mem_map.2 ⟨0, by simp; omega, by simp⟩⟩⟩
  obtain ⟨-, t, et, lt⟩ := smN _ mem
  refine ⟨t, ?_, lt⟩
  have : tw (cc p.1) q.1 = ch χ := by
    rw [ey, ey', centralChar_charClass (nu_cont y), twist_charClass]
    congr 1
    refine MonoidHom.ext fun u => ?_
    have := DFunLike.congr_fun e2 u
    simp only [MonoidHom.mul_apply, MonoidHom.inv_apply] at this ⊢
    rw [inv_mul_eq_iff_eq_mul] at this
    rw [this, inv_mul_cancel_right]
  simpa [this] using et
end CMBaseChange
end
end
section
namespace CMBaseChange
open AutomorphicTensorProduct
theorem tensorCharacterSupport_holds (I : In) : TensorCharacterSupport := isobaric_tensor_of_local_poles I comb (ex2 I) (local_LFactor_poles I)
theorem g2S (I : In) : G2S := g2s I fl (smallnessDescent_holds I fl) (tensorAtTowerTop_holds I)
theorem w2I (C : Core) (t : ParahoricTensorTransfer) : W2I := w2i C (own C) t (g2S C.gl) (tensorCharacterSupport_holds C.gl)
theorem smP (C : Core) (t : ParahoricTensorTransfer) : SmP := segment_property_of_character_support C (w2I C t) (tensorCharacterSupport_holds C.gl)
theorem t4F (C : Core) (t : ParahoricTensorTransfer) : TensorProductLocalParameters.T4f := t4f C (smP C t) (smallnessDescent_holds C.gl fl) (principalSeriesOverTower_of_core C (own C))
end CMBaseChange
end
section
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass)
open LocalHarmonicAnalysis.GeometricLemma (nx)
def ExT : Prop := TensorProductLocalParameters.ForallBaseFields fun k _ _ => ∀ X Z B : Isob k, AutomorphicTensorProduct.Unit X → AutomorphicTensorProduct.Unit Z → IsTemperedAlmostEverywhere₃ X → IsWeakTensorProduct₂ X Z B → AutomorphicTensorProduct.Unit B ∧ ∀ v,
  IsSmallPairAt X Z v ∧ Exact2 B X Z v ∧ (PS (isobaricSupport X v) → PS (isobaricSupport Z v) → isobaricSegments B v = cgM (isobaricSegments X v) (isobaricSegments Z v)) ∧
  (SphI X v → SphI Z v → SphI B v ∧ satI B v = tens (satI X v) (satI Z v))
def TemperedAtSphericalPlaces : Prop := TensorProductLocalParameters.ForallBaseFields fun k _ _ => ∀ π : CF k, π.f.Unitary → IsTemperedAlmostEverywhere₃ {π} → ∀ v, SphI {π} v → Tp {π} v
def TemperedSymmetricPowers : Prop := TensorProductLocalParameters.ForallBaseFields fun k _ _ => ∀ (π : Cusp k (Fin 2)) (j : ℕ), π.Unitary → ∃ S : Isob k, AutomorphicTensorProduct.Unit S ∧ rank S = j + 1 ∧
  (∀ ρ ∈ S, ∀ v, TensorProductLocalParameters.TpF ρ v) ∧ ∀ v a b, (π.loc v).Sph → sat (π.loc v) = {a, b} → SphI S v ∧ satI S v = TensorProductLocalParameters.hsym a b j
section loc
variable {x : Pt}
theorem count_clebschGordan {p q : Cl x × ℕ} (hp : dm p.1 = 1) (hq : dm q.1 = 1) (χ : Chr x) (j : ℕ) :
    (cg1 p q).count (ch χ, j) = if tw χ⁻¹ p.1 = mirrorClass q.1 ∧ ∃ i ≤ min p.2 q.2, j + 2 * i = p.2 + q.2 then 1 else 0 := by
  obtain ⟨a, ka, ea⟩ := exists_charClass_of_dim_eq_one hp
  obtain ⟨b, kb, eb⟩ := exists_charClass_of_dim_eq_one hq
  have e1 : tw (cc p.1) q.1 = ch (a * b) := by rw [← ea, ← eb, centralChar_charClass ka, twist_charClass]
  have e2 : tw χ⁻¹ p.1 = mirrorClass q.1 ↔ χ = a * b := by rw [← ea, ← eb, twist_charClass]; exact ch_inv_mul_eq_thc_ch_iff a b χ
  split_ifs with h
  · obtain ⟨h1, i, hi, hj⟩ := h
    refine Multiset.count_eq_one_of_mem ?_ ?_
    · refine Multiset.Nodup.map_on (fun i₁ m₁ i₂ m₂ e => ?_) (Finset.nodup _)
      have m₁' := Finset.mem_range.1 m₁
      have m₂' := Finset.mem_range.1 m₂
      have := congrArg Prod.snd e
      simp only at this
      omega
    · refine Multiset.mem_map.2 ⟨i, Finset.mem_range.2 (by omega), ?_⟩
      rw [e1, ← e2.1 h1]
      exact Prod.ext rfl (by simp only; omega)
  · refine Multiset.count_eq_zero.2 fun m => h ?_
    obtain ⟨i, hi, e⟩ := Multiset.mem_map.1 m
    have hi' := Finset.mem_range.1 hi
    have f1 := congrArg Prod.fst e
    have f2 := congrArg Prod.snd e
    simp only at f1 f2
    rw [e1] at f1
    exact ⟨e2.2 (charClass_injective f1).symm, i, by omega, by omega⟩
theorem count_clebschGordanMultiset {M N : Multiset (Cl x × ℕ)} (hM : ∀ p ∈ M, dm p.1 = 1) (hN : ∀ p ∈ N, dm p.1 = 1) (χ : Chr x) (j : ℕ) :
    (cgM M N).count (ch χ, j) = clebschGordanMultiplicity M N χ j := by
  simp only [cgM, clebschGordanMultiplicity, Multiset.count_bind]
  congr 1
  refine Multiset.map_congr rfl fun p mp => ?_
  congr 1
  exact Multiset.map_congr rfl fun q mq => count_clebschGordan (hM p mp) (hN q mq) χ j
theorem eq_clebschGordanMultiset_of_count {A M N : Multiset (Cl x × ℕ)} (hA : ∀ p ∈ A, dm p.1 = 1) (hM : ∀ p ∈ M, dm p.1 = 1) (hN : ∀ p ∈ N, dm p.1 = 1)
    (h : ∀ χ : Chr x, Continuous χ → ∀ j, A.count (ch χ, j) = clebschGordanMultiplicity M N χ j) : A = cgM M N := by
  refine Multiset.ext.2 fun e => ?_
  obtain ⟨c, j⟩ := e
  by_cases d : dm c = 1
  · obtain ⟨χ, k, rfl⟩ := exists_charClass_of_dim_eq_one d
    rw [h χ k, count_clebschGordanMultiset hM hN]
  · rw [Multiset.count_eq_zero.2 fun m => d (hA _ m), Multiset.count_eq_zero.2 fun m => d ?_]
    obtain ⟨p, mp, m⟩ := Multiset.mem_bind.1 m
    obtain ⟨q, mq, m⟩ := Multiset.mem_bind.1 m
    obtain ⟨i, -, e⟩ := Multiset.mem_map.1 m
    have f := congrArg Prod.fst e
    simp only at f
    rw [← f, rank_class_twist (cc_cont (by rw [hM p mp]; exact one_pos))]
    exact hN q mq
end loc
section
variable {k : Fld} [NumberField k]
theorem dm_eq_one_of_mem_segI (I : In) {A : Isob k} {v : AutomorphicTensorProduct.Pl k} (h : PS (isobaricSupport A v)) : ∀ p ∈ isobaricSegments A v, dm p.1 = 1 := fun p m => by
  have e : tw (nu _ (((0 : ℕ) : ℂ) - (p.2 : ℂ) / 2)) p.1 ∈ isobaricSupport A v := by
    rw [support_eq_isobaricSegments_bind I]; exact Multiset.mem_bind.2 ⟨p, m, first_mem_string p⟩
  rw [← dim_of_mem_string (first_mem_string p)]
  exact h _ e
theorem isobaricSegments_eq_clebschGordan (I : In) {X Z B : Isob k} {v : AutomorphicTensorProduct.Pl k} (uX : AutomorphicTensorProduct.Unit X) (uZ : AutomorphicTensorProduct.Unit Z) (wt : IsWeakTensorProduct₂ X Z B) (pX : PS (isobaricSupport X v))
    (pZ : PS (isobaricSupport Z v)) (E : Exact2 B X Z v) : isobaricSegments B v = cgM (isobaricSegments X v) (isobaricSegments Z v) := by
  have pB : PS (isobaricSupport B v) := fun a m => by
    rw [ps_sup I uX uZ wt pX pZ] at m
    obtain ⟨c, mc, m⟩ := Multiset.mem_bind.1 m
    obtain ⟨b, mb, rfl⟩ := Multiset.mem_map.1 m
    rw [rank_class_twist (cc_cont (by rw [pX c mc]; exact one_pos))]
    exact pZ b mb
  exact eq_clebschGordanMultiset_of_count (dm_eq_one_of_mem_segI I pB) (dm_eq_one_of_mem_segI I pX) (dm_eq_one_of_mem_segI I pZ) E
theorem smA_of_segI_exponent_zero (I : In) {X Z : Isob k} {v : AutomorphicTensorProduct.Pl k} (uX : AutomorphicTensorProduct.Unit X) (uZ : AutomorphicTensorProduct.Unit Z) (h : ∀ p ∈ isobaricSegments X v, Ex p.1 0) : IsSmallPairAt X Z v := by
  intro p mp q mq χ hχ e
  have cq := (sm_segI_of_unit I uZ v q mq).1
  have lq := (small_iff_abs_exponent_lt_half.1 (sm_segI_of_unit I uZ v) q mq).2
  have cp := (sm_segI_of_unit I uX v p mp).1
  have E := hasCentralExponent_of_cuspidal (cuspidal_charClass hχ)
  have hn : ∀ u, ‖(χ u : ℂ)‖ = ‖(u : (ptV k v).K)‖ ^ nx (ch χ) := fun u => by
    have := E u
    rwa [centralChar_charClass hχ, dim_charClass hχ, Nat.cast_one, one_mul] at this
  refine ⟨nx (ch χ), E, ?_⟩
  have o : χ * χ⁻¹ = 1 := by ext u; simp
  have p' : p.1 = tw χ (mirrorClass q.1) := by rw [← e, tw_tw, o, tw_one]
  have a := TensorLocalData.ex_tw hχ (rank_classDual q.1 ▸ cq.pos) (hasCentralExponent_of_cuspidal cq.dualClass_supercuspidal) hn
  rw [← p'] at a
  have b := ex_uniq cp.pos (h p mp) a
  rw [nx_thc_eq_neg cq] at b
  have c : nx (ch χ) = nx q.1 := by linarith
  rw [c]; exact lq
theorem isobaricSegments_spherical (I : In) {A : Isob k} {v : AutomorphicTensorProduct.Pl k} (s : SphI A v) : ∀ p ∈ isobaricSegments A v, p.2 = 0 ∧ ∃ z, p.1 = ch (nu _ z) := fun p m => by
  obtain ⟨a, ha, hp⟩ := Multiset.mem_bind.1 m
  obtain ⟨π, hπ, rfl⟩ := Multiset.mem_map.1 ha
  have z := segment_length_zero_of_spherical I (s π hπ) p hp
  refine ⟨z, (TensorLocalData.sph_data I π v (s π hπ)).1 _ ?_⟩
  rw [(isUnlinkedSegmentProduct_localComponentClass I π v).supp]
  refine Multiset.mem_bind.2 ⟨p, hp, ?_⟩
  have : str p = {p.1} := by rw [← string_length_zero]; congr 1; exact Prod.ext rfl z
  rw [this]; exact Multiset.mem_singleton_self _
theorem spherical_satake_of_clebschGordan (I : In) {X Z B : Isob k} {v : AutomorphicTensorProduct.Pl k} (uX : AutomorphicTensorProduct.Unit X) (uZ : AutomorphicTensorProduct.Unit Z) (uB : AutomorphicTensorProduct.Unit B) (wt : IsWeakTensorProduct₂ X Z B)
    (sX : SphI X v) (sZ : SphI Z v) (e : isobaricSegments B v = cgM (isobaricSegments X v) (isobaricSegments Z v)) :
    SphI B v ∧ satI B v = tens (satI X v) (satI Z v) := by
  have hB : SphI B v := fun π m => by
    have key : ∀ p ∈ sg (localComponentClass π.f v), p.2 = 0 ∧ ∃ z : ℂ, p.1 = ch (nu _ z) ∧ |z.re| < 1 / 2 := fun p hp => by
      have mB : p ∈ isobaricSegments B v := Multiset.mem_bind.2 ⟨_, Multiset.mem_map_of_mem _ m, hp⟩
      rw [e] at mB
      obtain ⟨a, ma, mB⟩ := Multiset.mem_bind.1 mB
      obtain ⟨b, mb, mB⟩ := Multiset.mem_bind.1 mB
      obtain ⟨i, -, ep⟩ := Multiset.mem_map.1 mB
      obtain ⟨a0, z, ez⟩ := isobaricSegments_spherical I sX a ma
      obtain ⟨b0, w, ew⟩ := isobaricSegments_spherical I sZ b mb
      have f1 := congrArg Prod.fst ep
      have f2 := congrArg Prod.snd ep
      simp only at f1 f2
      rw [ez, ew, TensorLocalData.tw_cc_ch_nu_eq_ch_nu_add] at f1
      refine ⟨by omega, z + w, f1.symm, ?_⟩
      obtain ⟨-, t, et, lt⟩ := small_segments_localComponentClass I v (uB π m) p hp
      rw [← f1] at et
      rw [TensorLocalData.re_eq_of_hasCentralExponent_character et]; exact lt
    have sup : supp (localComponentClass π.f v) = (sg (localComponentClass π.f v)).map Prod.fst := by
      rw [(isUnlinkedSegmentProduct_localComponentClass I π v).supp, bind_string_eq_map_fst fun p h => (key p h).1]
    let f : Cl (ptV k v) → ℂ := fun c => if h : ∃ z : ℂ, c = ch (nu _ z) ∧ |z.re| < 1 / 2 then h.choose else 0
    have hf : ∀ c ∈ supp (localComponentClass π.f v), c = ch (nu _ (f c)) ∧ |(f c).re| < 1 / 2 := fun c mc => by
      rw [sup] at mc
      obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 mc
      have h := (key p hp).2
      simp only [f, dif_pos h]; exact h.choose_spec
    obtain ⟨-, -, -, -, -, -, -, -, -, -, g, -⟩ := I.glob k _ π.f v π.2
    refine (g ((supp (localComponentClass π.f v)).map f) ?_ ?_).1
    · rw [Multiset.map_map]
      conv_lhs => rw [← Multiset.map_id (supp (localComponentClass π.f v))]
      exact Multiset.map_congr rfl fun c mc => (hf c mc).1
    · intro z hz w hw
      obtain ⟨c, mc, rfl⟩ := Multiset.mem_map.1 hz
      obtain ⟨d, md, rfl⟩ := Multiset.mem_map.1 hw
      have a := abs_lt.1 (hf c mc).2
      have b := abs_lt.1 (hf d md).2
      rw [Complex.sub_re, abs_lt]
      constructor <;> linarith [a.1, a.2, b.1, b.2]
  refine ⟨hB, TensorLocalData.satake_eq_tens_of_support_eq I sX sZ hB ?_⟩
  rw [ps_sup I uX uZ wt (principalSeries_of_spherical I sX) (principalSeries_of_spherical I sZ), localTensorMultiset, Multiset.bind_assoc]
  refine Multiset.bind_congr fun c hc => ?_
  rw [TensorLocalData.bind_tw (cc_cont (TensorLocalData.cuspidal_of_mem_isobaric_support I hc).pos) fun a m => (TensorLocalData.gn_locI_isobaric I Z v a m).1, ← TensorLocalData.isobaric_support_eq_bind]
end
theorem exT (C : AutomorphicTensorProduct.Core) (t : ParahoricTensorTransfer) : ExT := fun k _ _ b X Z B uX uZ tX wt => by
  have I := C.gl
  have uB := uni I k X Z B uX uZ tX wt
  refine ⟨uB, fun v => ?_⟩
  have s : IsSmallPairAt X Z v := smA_of_segI_exponent_zero I uX uZ fun p m => by
    obtain ⟨a, ha, hp⟩ := Multiset.mem_bind.1 m
    obtain ⟨π, hπ, rfl⟩ := Multiset.mem_map.1 ha
    obtain ⟨M, hM, h⟩ := t4F C t k b π (uX π hπ) (tX.mono fun u a => tp_singleton_of_mem hπ a) v
    exact h p (sg_eq_of_isUnlinkedSegmentProduct₂ hM ▸ hp)
  have E := ex2 I k B X Z v uB uX uZ wt s
  have P := fun pX pZ => isobaricSegments_eq_clebschGordan I (v := v) uX uZ wt pX pZ E
  exact ⟨s, E, P, fun sX sZ => spherical_satake_of_clebschGordan I uX uZ uB wt sX sZ (P (principalSeries_of_spherical I sX) (principalSeries_of_spherical I sZ))⟩
theorem tpAll (C : AutomorphicTensorProduct.Core) (t : ParahoricTensorTransfer) : TemperedAtSphericalPlaces := fun k _ _ b π u tp v s => by
  have I := C.gl
  have s' := isobaric_spherical_singleton_iff.1 s
  obtain ⟨M, hM, h⟩ := t4F C t k b π u tp v
  have e := sg_eq_of_isUnlinkedSegmentProduct₂ hM
  refine ⟨s, fun α m => ?_⟩
  rw [isobaric_satake_singleton, (TensorLocalData.sph_data I π v s').2] at m
  obtain ⟨c, mc, rfl⟩ := Multiset.mem_map.1 m
  obtain ⟨z, rfl⟩ := (TensorLocalData.sph_data I π v s').1 c mc
  rw [TensorLocalData.gv_ptV_ch_nu_eq_qv_cpow]
  rw [(isUnlinkedSegmentProduct_localComponentClass I π v).supp, bind_string_eq_map_fst (segment_length_zero_of_spherical I s')] at mc
  obtain ⟨p, hp, ep⟩ := Multiset.mem_map.1 mc
  have E : Ex (ch (nu _ z)) 0 := ep ▸ h p (e ▸ hp)
  have re := TensorLocalData.re_eq_of_hasCentralExponent_character E
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (SymplecticTransfer.residueCard_pos₃ v)]
  simp [re]
end CMBaseChange
end
end
section
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k : Fld} [NumberField k] [IsCMField k]
def ExS (X Z B : Isob k) : Prop := rank B = rank X * rank Z ∧
  ∀ v, SphI X v → SphI Z v → SphI B v ∧ satI B v = tens (satI X v) (satI Z v)
theorem tensorAtGoodPlaces_of_exact {X Z B : Isob k} (h : ExS X Z B) : IsTensorAtGoodPlaces X Z B :=
  ⟨h.1, fun v a c => ⟨⟨(h.2 v a.1 c.1).1, (h.2 (cv v) a.2 c.2).1⟩, (h.2 v a.1 c.1).2⟩⟩
theorem exists_exact_tensor_map_val (C : AutomorphicTensorProduct.Core) (t : ParahoricTensorTransfer) (hb : Base k) {P : CF k} (uP : P.f.Unitary) (hP : IsTemperedAlmostEverywhere₃ {P}) (ρ : RR k) :
    ∃ M : Multiset (RR k), ExS {P} {ρ.1} (M.map Subtype.val) := by
  have I := C.gl
  obtain ⟨B, hB⟩ := finalT1 C k {P} {ρ.1} hb (unit_s uP) (unit_s ρ.2.1)
  have H := tensorAtGoodPlaces_of_satakeTensor hB
  obtain ⟨uB, hv⟩ := exT C t k hb {P} {ρ.1} B (unit_s uP) (unit_s ρ.2.1) hP (weakTensor_of_isTensorAtGoodPlaces₂ I H)
  have S : ExS {P} {ρ.1} B := ⟨H.1, fun v a c => (hv v).2.2.2 a c⟩
  have tB : ∀ b ∈ B, IsTemperedAlmostEverywhere₃ {b} := fun b m => by
    filter_upwards [hP, ρ.2.2] with v a c
    obtain ⟨h1, h2⟩ := S.2 v a.1 c.1
    refine ⟨isobaric_spherical_singleton_iff.2 (h1 b m), fun α hα => ?_⟩
    rw [isobaric_satake_singleton] at hα
    have m' : α ∈ satI B v := Multiset.mem_bind.2 ⟨b, m, hα⟩
    rw [h2] at m'
    obtain ⟨x, hx, m'⟩ := Multiset.mem_bind.1 m'
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 m'
    rw [norm_mul, a.2 x hx, c.2 y hy, one_mul]
  refine ⟨B.attach.map fun b => ⟨b.1, uB _ b.2, tB _ b.2⟩, ?_⟩
  rwa [Multiset.map_map, show Multiset.map (Subtype.val ∘ fun b : {x // x ∈ B} => (⟨b.1, uB _ b.2, tB _ b.2⟩ : RR k)) B.attach = B from
    Multiset.attach_map_val B]
def ExQ (P : CF k) (W : ℕ → Multiset (RR k)) (j : ℕ) : Prop := (∀ v, (P.f.loc v).Sph → ∀ ρ ∈ W j, (ρ.1.f.loc v).Sph) ∧
  ∀ v a b, (P.f.loc v).Sph → sat (P.f.loc v) = {a, b} → satI ((W j).map Subtype.val) v = TensorProductLocalParameters.hsym a b j
theorem exact_symmetricPower_zero (I : In) {P : CF k} {W : ℕ → Multiset (RR k)} (h0 : W 0 = {trivialCharacterMember I}) : ExQ P W 0 := by
  refine ⟨fun v _ ρ m => ?_, fun v a b _ _ => ?_⟩
  · rw [h0, Multiset.mem_singleton] at m
    subst m; exact (one_sat I.glob v).1
  · rw [h0, Multiset.map_singleton, isobaric_satake_singleton]
    exact (one_sat I.glob v).2.trans (by simp [TensorProductLocalParameters.hsym])
theorem exact_symmetricPower_one {P : CF k} {W : ℕ → Multiset (RR k)} (h1 : (W 1).map Subtype.val = {P}) : ExQ P W 1 := by
  refine ⟨fun v g ρ m => ?_, fun v a b _ hab => ?_⟩
  · have m' := Multiset.mem_map_of_mem Subtype.val m
    rw [h1, Multiset.mem_singleton] at m'
    rw [m']; exact g
  · rw [h1, isobaric_satake_singleton, hab, symPowWeights_succ_left]
    simp [TensorProductLocalParameters.hsym, Multiset.insert_eq_cons]
theorem exactSymPow_succ_succ (I : In) {P : CF k} (uP : P.f.Unitary) {M : RR k → Multiset (RR k)}
    (hM : ∀ ρ, ExS {P} {ρ.1} ((M ρ).map Subtype.val)) {W : ℕ → Multiset (RR k)} {j : ℕ}
    (hr : (W (j + 1)).bind M = W (j + 2) + (W j).map (twE I (om P) (UH_om_of_unitary uP))) (qa : ExQ P W j) (qb : ExQ P W (j + 1)) :
    ExQ P W (j + 2) := by
  have gρ : ∀ v, (P.f.loc v).Sph → ∀ ρ ∈ W (j + 1), SphI {ρ.1} v := fun v g ρ hρ => isobaric_spherical_singleton_iff.2 (qb.1 v g ρ hρ)
  refine ⟨fun v g ρ' m => ?_, fun v a b g hab => ?_⟩
  · have m1 : ρ' ∈ (W (j + 1)).bind M := by rw [hr]; exact Multiset.mem_add.2 (.inl m)
    obtain ⟨ρ, hρ, m'⟩ := Multiset.mem_bind.1 m1
    exact ((hM ρ).2 v (isobaric_spherical_singleton_iff.2 g) (gρ v g ρ hρ)).1 ρ'.1 (Multiset.mem_map_of_mem _ m')
  · obtain ⟨t, ht, hq⟩ := centralCharacter_spherical I P g
    have hq' : ((SymplecticTransfer.qv v : ℝ) : ℂ) ^ (-t) = a * b := by rw [hq, hab]; simp [Multiset.insert_eq_cons]
    have E1 : satI (((W (j + 1)).bind M).map Subtype.val) v = tens {a, b} (TensorProductLocalParameters.hsym a b (j + 1)) := by
      rw [← qb.2 v a b g hab, Multiset.map_bind, isobaric_satake_bind, satake_map_val, AutomorphicTensorProduct.Sl.tens_comm, AutomorphicTensorProduct.Sl.tens_bind]
      refine Multiset.bind_congr fun ρ hρ => ?_
      rw [((hM ρ).2 v (isobaric_spherical_singleton_iff.2 g) (gρ v g ρ hρ)).2, isobaric_satake_singleton, isobaric_satake_singleton, hab, AutomorphicTensorProduct.Sl.tens_comm]
    have E2 : satI (((W j).map (twE I (om P) (UH_om_of_unitary uP))).map Subtype.val) v = (TensorProductLocalParameters.hsym a b j).map (· * (a * b)) := by
      rw [← qa.2 v a b g hab, satake_map_val, satake_map_val, Multiset.bind_map, Multiset.map_bind]
      refine Multiset.bind_congr fun ρ hρ => ?_
      rw [← hq']
      exact (sph_tw I ρ.1 ρ.2.1 (om P) ht (qa.1 v g ρ hρ)).2
    rw [hr, Multiset.map_add, satake_add_isobaric, E2, clebschGordan_tens_hsym] at E1
    exact add_right_cancel E1
theorem exactSymPow_forall (I : In) {P : CF k} (uP : P.f.Unitary) {M : RR k → Multiset (RR k)}
    (hM : ∀ ρ, ExS {P} {ρ.1} ((M ρ).map Subtype.val)) {W : ℕ → Multiset (RR k)} (h0 : W 0 = {trivialCharacterMember I})
    (h1 : (W 1).map Subtype.val = {P})
    (hr : ∀ j, (W (j + 1)).bind M = W (j + 2) + (W j).map (twE I (om P) (UH_om_of_unitary uP))) (j : ℕ) : ExQ P W j := by
  have key : ∀ j, ExQ P W j ∧ ExQ P W (j + 1) := fun j => by
    induction j with
    | zero => exact ⟨exact_symmetricPower_zero I h0, exact_symmetricPower_one h1⟩
    | succ j ih => exact ⟨ih.2, exactSymPow_succ_succ I uP hM (hr j) ih.1 ih.2⟩
  exact (key j).1
theorem temperedSymmetricPowers_holds (C : AutomorphicTensorProduct.Core) (t : ParahoricTensorTransfer) : TemperedSymmetricPowers := by
  intro k _ _ hb π j u
  have I := C.gl
  let P : CF k := cf π two_pos
  have uP : P.f.Unitary := u
  have hP : IsTemperedAlmostEverywhere₃ {P} := temperedAlmostEverywhereRankThree_of_uniformExponent C.gl (uniformExponent_holds C) k hb P uP (by show 2 ≤ 3; norm_num)
  choose M hM using exists_exact_tensor_map_val C t hb uP hP
  have hM' := fun ρ => tensorAtGoodPlaces_of_exact (hM ρ)
  have tm : ∀ ρ, Finsupp.toMultiset (Multiset.toFinsupp (M ρ)) = M ρ := fun ρ => Multiset.toFinsupp_toMultiset _
  obtain ⟨V, h0, h1, hr, hk⟩ := DirichletSeriesPositivity.main_symPower.{0} (RR k) (twE I (om P) (UH_om_of_unitary uP)) (fun ρ => Multiset.toFinsupp (M ρ))
    (fun ρ => ρ.1.rk) (trivialCharacterMember I) (fun ρ ρ' => by
      rw [Multiset.toFinsupp_apply, Multiset.toFinsupp_apply]; exact sym_R I rfl uP hM' ρ ρ') (fun ρ => ρ.1.2)
    (fun ρ => rfl) (fun ρ => by
      rw [finsupp_sum_eq_sum_map_toMultiset, tm]
      have e := (hM ρ).1
      rw [rank_one, rank_one] at e
      rw [← show rank ((M ρ).map Subtype.val) = ((M ρ).map fun ρ => ρ.1.rk).sum by simp [rank, Multiset.map_map], e]) rfl
  have h0W : Finsupp.toMultiset (V 0) = {trivialCharacterMember I} := by rw [h0, Finsupp.toMultiset_single, one_smul]
  have h1W : (Finsupp.toMultiset (V 1)).map Subtype.val = {P} := by
    rw [h1, tm]; exact M_one I uP (hM' _)
  have hrW : ∀ j, (Finsupp.toMultiset (V (j + 1))).bind M =
      Finsupp.toMultiset (V (j + 2)) + (Finsupp.toMultiset (V j)).map (twE I (om P) (UH_om_of_unitary uP)) := fun j => by
    have e := congrArg Finsupp.toMultiset (hr j)
    rw [toMultiset_finsupp_sum_smul, map_add, ← Finsupp.toMultiset_map] at e
    simpa only [tm] using e
  have Q := exactSymPow_forall I uP hM (W := fun j => Finsupp.toMultiset (V j)) h0W h1W hrW j
  refine ⟨(Finsupp.toMultiset (V j)).map Subtype.val, unit_val _, ?_, fun ρ m v => ?_, fun v a b s hab => ?_⟩
  · have e := hk j
    rw [finsupp_sum_eq_sum_map_toMultiset] at e
    rw [← e]; simp [rank, Multiset.map_map]
  · obtain ⟨ρ, -, rfl⟩ := Multiset.mem_map.1 m
    exact t4F C t k hb ρ.1 ρ.2.1 ρ.2.2 v
  · refine ⟨fun x m => ?_, Q.2 v a b s hab⟩
    obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.1 m
    exact Q.1 v s ρ hρ
end CMBaseChange
end
end
