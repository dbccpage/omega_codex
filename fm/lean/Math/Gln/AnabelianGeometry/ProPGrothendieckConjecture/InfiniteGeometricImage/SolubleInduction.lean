import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.SolubleBaseCase
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.Lemmas.Part12
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.UnramifiedQuotients
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.IrreducibleLayer.Lemmas.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.FiniteIndex
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Lemmas.PadicPowers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.FoxCalculus
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.PuncturedLine.FillingCusp

noncomputable section
namespace ProPGrothendieck.SO
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.IR ProPGrothendieck.IR.SingleIrreducibleLayer Cardinal Filter Topology
theorem noSolubleActionWithoutNode_zero : NoSolubleActionWithoutNode (· ≤ (0 : ℕ)) := by
  rintro p _ K _ _ hp hK Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π rfl rfl hj hi hπ ho hk hu _ _ _ g a b hs hpro κ G hκ d - - le m
  have : Algebra.IsAlgebraic K Ω := trdeg_eq_zero_iff.1 (by simpa [re_deg] using d)
  refine one_ne_zero ((Subgroup.relIndex_eq_one.2 (le.trans ?_)).symm.trans m.2.1)
  rintro _ ⟨e, o, rfl⟩
  obtain ⟨q, rfl⟩ := hk.le (AlgEquiv.ext fun z => (mem_Ge_iff_fixes_algebraic _ _).1 o z (Algebra.IsAlgebraic.isAlgebraic z) : π e = 1)
  exact ⟨q, MulEquiv.ext fun u => hi (by rw [hκ]; simp)⟩
theorem solubleInduction_step (lc : LC) (n : ℕ) (ih : NoSolubleActionWithoutNode (· ≤ n)) : NoSolubleActionWithoutNode (· ≤ (n + 1 : ℕ)) := by
  intro p _ K _ _ hp hK Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π hF hR hj hi hπ ho hk hu _ _ _ g a b hs hpro κ G hκ d hc so le
  by_cases h0 : Algebra.trdeg K F = 0
  · exact noSolubleActionWithoutNode_zero p K hp hK Ω Q E F A R j π hF hR hj hi hπ ho hk hu g a b hs hpro κ G hκ (by simp [h0]) hc so le
  by_cases h1 : Algebra.trdeg K F = 1
  · exact noSolubleActionWithoutNode_one lc p K hp hK Ω Q E F A R j π hF hR hj hi hπ ho hk hu g a b hs hpro κ G hκ h1 hc so le
  subst hF hR
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : TotallyDisconnectedSpace E := totallyDisconnectedSpace_of_extension j π hj hi hπ hk
  have := isGalois_of_isAlgClosed_of_charZero (adjoin K (A : Set Ω))
  let k := algebraicClosure K Ω
  have : IsAlgClosed k := IsAlgClosure.isAlgClosed K
  obtain ⟨ι⟩ := (emb p k K hK).1
  have : Algebra.IsAlgebraic (adjoin k (A : Set Ω)) Ω := re_alg (k := K) _
  obtain ⟨r, r3⟩ := re_res (k := K) (L := k) (A : Set Ω)
  let N := (MulAut.conj.range.comap κ).map π
  have : (MulAut.conj (G := Q)).range.Normal := ⟨by rintro _ ⟨q, rfl⟩ c; exact ⟨c q, by ext; simp⟩⟩
  have : N.Normal := .map inferInstance _ ho
  have cN : IsClosed (N : Set (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω)) := by
    have : IsClosed {z : E × Q | ∀ y, z.1 * j y * z.1⁻¹ = j (z.2 * y * z.2⁻¹)} := by
      rw [Set.ofPred_forall]; exact isClosed_iInter fun y => isClosed_eq (by fun_prop) (by fun_prop)
    convert (this.isCompact.image (hπ.comp continuous_fst)).isClosed using 1
    exact Set.ext fun s => ⟨fun ⟨e, ⟨q, u⟩, v⟩ => ⟨(e, q), fun y => by rw [← hκ, ← u]; rfl, v⟩, fun ⟨z, u, v⟩ => ⟨z.1, ⟨z.2, MulEquiv.ext fun y => hi ((u y).symm.trans (hκ _ _).symm)⟩, v⟩⟩
  have : MeasureValuedCocycles.Pf (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω) := {}
  obtain ⟨B, _, _, _, ν, -, hν⟩ := CuspidalExtension.exists_profinite_quotient_ker_eq N inferInstance cN
  obtain ⟨v, -, hv, hz⟩ := genericFibreSurjective_of sc_holds k Ω B _ A (ν.comp r) ((mk_le_of_injective ι.injective).trans
    ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] _).trans (max_le (mk_quotient_le.trans ((mk_subtype_le _).trans (by simp))) aleph0_le_continuum))) rfl (fun m hm e he => by
      obtain ⟨m', m1, m2⟩ := exists_maximal_sub_mem_of_ne_top (fun z => re_int (k := K) (L := k) (A : Set Ω)) e m hm.ne_top he
      obtain ⟨x, u, w⟩ := hu m' m1 (r e) fun y z h => m2 y z (h.trans (r3 _ _))
      exact hν.ge ⟨x, ⟨1, MulEquiv.ext fun y => hi (by rw [hκ, w]; simp)⟩, u⟩) (by
      rw [re_deg, ← zero_add (Algebra.trdeg k Ω), ← trdeg_eq_zero (R := K) (A := k), trdeg_add_eq, ← re_deg (adjoin K (A : Set Ω))]
      exact two_le_iff_one_lt.2 (lt_of_le_of_ne (Cardinal.one_le_iff_ne_zero.2 h0) (Ne.symm h1)))
  have : Algebra.Transcendental K K⟮v⟯ := ⟨⟨⟨v, mem_adjoin_simple_self K v⟩, fun h => hv ((h.algHom (val _)).tower_top k)⟩⟩
  have : Algebra.IsAlgebraic (adjoin K⟮v⟯ (A : Set Ω)) Ω := re_alg (k := K) _
  obtain ⟨s, s3⟩ := re_res (k := K) (L := K⟮v⟯) (A : Set Ω)
  have := isGalois_of_isAlgClosed_of_charZero (adjoin K⟮v⟯ (A : Set Ω))
  let E' : Subgroup (E × _) := (π.comp (.fst _ _)).eqLocus (s.toMonoidHom.comp (.snd _ _))
  have : CompactSpace E' := isCompact_iff_compactSpace.1 (isClosed_eq (hπ.comp continuous_fst) (s.continuous.comp continuous_snd)).isCompact
  have pj : ∀ q, π (j q) = 1 := fun q => hk.ge ⟨q, rfl⟩
  refine ih p K⟮v⟯ hp (OpenSubgroupCriterionThirdCase.oneFibre_SF_holds p K _ hK (fg_top_iff.2 (essFiniteType_iff.2 ⟨{v}, by simp⟩))) Ω Q E' _ A _ ((j.prod 1).codRestrict E' fun q => (pj q).trans (map_one s).symm) ((MonoidHom.snd _ _).comp E'.subtype) rfl rfl
    ((hj.prodMk continuous_const).subtype_mk _) (fun x y e => hi (congrArg (·.1.1) e)) (continuous_snd.comp continuous_subtype_val) (fun t => (ho (s t)).elim fun e u => ⟨⟨(e, t), u⟩, rfl⟩)
    (le_antisymm (fun e o => (hk.le (e.2.trans ((congrArg s o).trans (map_one s)))).imp fun q u => Subtype.ext (Prod.ext u o.symm)) (by rintro _ ⟨q, rfl⟩; rfl)) (fun m hm e he => ?_) g a b hs hpro
    (κ.comp ((MonoidHom.fst _ _).comp E'.subtype)) G (fun e q => Subtype.ext (Prod.ext (hκ _ _) (show 1 = e.1.2 * 1 * e.1.2⁻¹ by simp))) (re_dn _ n d) (fun e c u => ?_) (so_le so (by rintro _ ⟨e, rfl⟩; exact ⟨_, rfl⟩)) (le.trans ?_)
  · obtain ⟨m', m1, m2⟩ := exists_maximal_sub_mem_of_ne_top (fun z => re_int (k := K) (L := K⟮v⟯) (A : Set Ω)) e m hm.ne_top he
    obtain ⟨x, u, w⟩ := hu m' m1 (s e) fun y z h => m2 y z (h.trans (s3 _ _))
    exact ⟨⟨(x, e), u⟩, rfl, fun q => Subtype.ext (Prod.ext (w q) ((mul_one e).trans (one_mul e).symm))⟩
  · have := hc e.1.1 c fun y => congrArg (·.1.1) (u y)
    rwa [show (π e.1.1).toRingEquiv = e.1.2.toRingEquiv from RingEquiv.ext fun z => (DFunLike.congr_fun e.2 z).trans (s3 _ z)] at this
  rintro _ ⟨e, o, rfl⟩
  obtain ⟨t, ht⟩ := re_up (L := k) _ (π e) fun x => (mem_Ge_iff_fixes_algebraic _ _).1 o _ (mem_algebraicClosure_iff.1 x.2)
  obtain ⟨t', t1, t2⟩ := hz t
  have al : ∀ z, IsAlgebraic K⟮v⟯ z → t' z = z := fun z h => t2 z (h.ringHom_of_comp_eq ((SubringClass.subtype K⟮v⟯).codRestrict k⟮v⟯ fun z => re_le _ z.2) (RingHom.id Ω) (RingHom.injective _) rfl)
  obtain ⟨u, hu'⟩ := re_up (L := K⟮v⟯) _ (r t') fun x => (r3 _ _).trans (al _ (isAlgebraic_algebraMap x))
  obtain ⟨x, ⟨q, x1⟩, x2⟩ := hν.le (show (r t)⁻¹ * r t' ∈ _ from (map_mul ν _ _).trans (by rw [map_inv]; exact inv_mul_eq_one.2 t1.symm))
  refine ⟨⟨(e * x * (j q)⁻¹, u), ?_⟩, (mem_Ge_iff_fixes_algebraic _ _).2 fun z h => (hu' z).trans ((r3 _ _).trans (al z h)), ?_⟩
  · change π (e * x * (j q)⁻¹) = s u
    rw [map_mul, map_mul, map_inv, pj, inv_one, mul_one, x2, show π e = r t from AlgEquiv.ext fun z => ((r3 _ _).trans (ht z)).symm]
    exact (mul_inv_cancel_left _ _).trans (AlgEquiv.ext fun z => ((s3 _ _).trans (hu' z)).symm)
  · change κ (e * x * (j q)⁻¹) = _
    rw [map_mul, map_mul, map_inv, ← x1, show κ (j q) = MulAut.conj q from MulEquiv.ext fun u => hi (by rw [hκ]; simp), mul_inv_cancel_right]
theorem sc_of (fn : VirtuallySolubleAction.FiniteOrbitOfAllLayers) (fx : NormalSubgroupNodeGivesNode) (lc : LC) : SO.SolubleCase := by
  rintro p _ K _ hp hK Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π rfl rfl hj hi hπ ho hk hu g a b hs hpro hc i nf
  by_contra! vs
  have : CharZero K := by
    obtain ⟨L, _, _, -, ⟨f⟩⟩ := hK
    have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ_[p] L).injective
    exact f.charZero
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have : T2Space Q := T2Space.of_injective_continuous hi hj
  have : TotallyDisconnectedSpace E := totallyDisconnectedSpace_of_extension j π hj hi hπ hk
  have := isGalois_of_isAlgClosed_of_charZero (adjoin K (A : Set Ω))
  have := Ge_normal₃ (adjoin K (A : Set Ω))
  obtain ⟨κ, hκ⟩ := exists_mulAut_conj_of_normal_range j hi (hk ▸ inferInstance)
  let Y : ClosedProPSurfaceGroup p := ⟨Q, g, a, b, hp, hpro, hs⟩
  have kc := OpenSubgroupCriterionFirstCase.continuous_action_of_conj_embedding hj hi hκ
  have k1 : ∀ e, Continuous (κ e) := fun e => kc.comp (Continuous.prodMk_right e)
  have as : ∀ {T}, IR.ForallSurfaceGroupAutomorphisms T → T p Q MulAut.conj.range := fun h => h p Q g a b _ hp (fun N o _ => hpro ⟨N, o⟩) hs le_rfl
    (by rintro _ ⟨q, rfl⟩; exact ⟨show Continuous fun y => q * y * q⁻¹ by fun_prop, fun l m _ _ => by simp [om]⟩)
  have c1 := compactness_condition_map (Y := Y) hj hi hκ (D := (Ge _).comap π) ((isClosed_Ge _).preimage hπ) fun q => Subgroup.ker_le_comap _ _ (hk.ge ⟨q, rfl⟩)
  have c2 := MonoidHom.range_eq_map κ ▸ compactness_condition_map (Y := Y) hj hi hκ (D := ⊤) isClosed_univ fun _ => trivial
  have c3 : (In Y).relIndex (((Ge _).comap π).map κ) = 0 := by
    rw [← Subgroup.relIndex_comap]
    refine Subgroup.relIndex_eq_zero_of_le_left (fun e ⟨q, u⟩ => ?_) i
    rw [← mul_inv_cancel_left (j q) e]
    refine Subgroup.mul_mem_sup ⟨q, rfl⟩ ?_
    rintro _ ⟨y, rfl⟩
    rw [mul_assoc, eq_mul_of_mul_inv_eq (hκ e y).symm, ← u]; simp [mul_assoc]
  have c4 : ∀ k ∈ ((Ge _).comap π).map κ, ∀ u, SO.HasMultiplier₂ (Y := Y) k u → IsOfFinOrder u := by
    rintro _ ⟨e, o, rfl⟩ u t
    rw [show u = 1 from Units.ext ((multiplier_unique_of_form_scaling t (hc e _ (hκ e))).trans (by
      rw [CurvesBelowTowersStatements.chi_eq p (algebraMap (algebraicClosure K Ω) Ω) 1 (π e).toRingEquiv fun c => (o ⟨c.1, mem_algebraicClosure_iff.1 c.2⟩).symm, map_one]))]
    exact .one
  obtain ⟨n, hn⟩ := re_fin (k := K) A
  refine (n.rec noSolubleActionWithoutNode_zero (solubleInduction_step lc) : NoSolubleActionWithoutNode (· ≤ n)) p K hp hK Ω Q E _ A _ j π rfl rfl hj hi hπ ho hk hu g a b hs hpro κ _ hκ hn hc (fun O c => ?_) le_rfl ⟨c1, c3, c4, fun x h => ?_⟩
  · obtain ⟨P, d, u, v⟩ := vs O c
    refine ⟨P.map κ.rangeRestrict, d, fun z => u (Nat.eq_zero_of_zero_dvd (z ▸ Subgroup.index_map_dvd P κ.rangeRestrict_surjective)), fun e m l hl => funext fun y => ?_⟩
    obtain ⟨e, m', rfl⟩ := derivedSeries_le_map_derivedSeries (κ.rangeRestrict.subgroupMap_surjective P) d m
    change l (κ e y) = l y
    by_cases w : y ∈ O
    · obtain ⟨h, x, χ, t⟩ := as universalStatement_holds O c.1
      have w' := c.2 _ (k1 e) y w
      obtain ⟨-, s1, s2⟩ := (as (surfaceFoxMatrixProducts_of foxVectorStatement_holds) O h x χ c t).2.1 (⟨_, w'⟩ * ⟨y, w⟩⁻¹)
      have := s2.1 (s1.2 fun f cf => by rw [map_mul, map_inv, v e m' f cf ⟨y, w⟩ ⟨_, w'⟩ (hκ _ _), mul_inv_cancel]) l hl
      rw [← inv_mul_cancel_right (κ e y) y, hl.2.2 _ (mul_mem w' (inv_mem w)) _ w]
      exact (congrArg (· + l y) this).trans (zero_add _)
    · rw [hl.2.1 _ w, hl.2.1 _ fun r => w (by simpa using c.2 _ (k1 e.1⁻¹) _ r)]
  obtain ⟨y, h⟩ := fx p Y _ _ c1 c2 (Subgroup.map_le_range _ _) (by rintro _ ⟨e, rfl⟩; exact Subgroup.le_normalizer_map κ ⟨e, by rw [Subgroup.normalizer_eq_top]; trivial, rfl⟩) c3 c4 x h
  obtain ⟨N, hN⟩ := as fn _ c2.1 (by rintro _ ⟨e, rfl⟩; exact k1 e) y h
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 (isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : E))
    (P := fun e q => (κ e q)⁻¹ * q ∈ N) fun q _ => ((kc.inv.mul continuous_snd).tendsto' _ 1 (by simp)).eventually_mem N.mem_nhds_one))
  obtain ⟨e, m, t⟩ := nf y h.1 U.toOpenSubgroup
  obtain ⟨q, u⟩ := hN _ ⟨e, rfl⟩ fun q => interior_subset (hU m) q trivial
  exact t q ⟨_, u, hκ e y⟩
end ProPGrothendieck.SO
