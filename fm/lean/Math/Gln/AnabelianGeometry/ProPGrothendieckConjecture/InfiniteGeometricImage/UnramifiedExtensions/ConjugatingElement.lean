import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.UnramifiedExtensions.Statements.UnramifiedExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GraphsOfSurfaceGroups.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.GraphOfGroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.CentralCocycleGluing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PairingFamilies.FormValues

noncomputable section
namespace ProPGrothendieck.SO.W
open Multiplicative AbsoluteGrothendieck AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.NodalSurfaceGroup Filter Topology
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
section
variable {p : ℕ} [hp : Fact p.Prime] {F E : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] [Group E] [TopologicalSpace E] {α : E →* MulAut F} {u : E →* ℤ_[p]ˣ}
  (pr : SecondMomentDistributions.ProP p F) (c : Continuous fun z : E × F => α z.1 z.2) (cu : Continuous u)
include pr c cu
theorem sc_nr (a b : F) {O : Set F} (o : IsOpen O) (h : ∀ g, g⁻¹ * a * g = b → g ∈ O) : ∀ᶠ e in 𝓝 1, ∀ g, MarkedGraphOfGroups.IsPadicPower₄ p b (u e : ℤ_[p]ˣ) (g⁻¹ * α e a * g) → g ∈ O := by
  obtain ⟨-, ε, cε, e1, -⟩ := exists_padicPower pr b 1
  refine mem_of_superset ((isClosedMap_fst_of_compactSpace _ ((o.isClosed_compl.preimage continuous_snd).inter (isClosed_eq (f := fun z : E × F => z.2⁻¹ * α z.1 a * z.2) (g := fun z => ε (ofAdd (u z.1).1))
    ((continuous_snd.inv.mul (c.comp (continuous_fst.prodMk continuous_const))).mul continuous_snd) (cε.comp (continuous_ofAdd.comp (Units.continuous_val.comp (cu.comp continuous_fst))))))).isOpen_compl.mem_nhds ?_)
    fun e n g w => by_contra fun q => n ⟨(e, g), ⟨q, padicPower_unique w ⟨ε, cε, e1, rfl⟩⟩, rfl⟩
  rintro ⟨⟨_, g⟩, ⟨q, w⟩, rfl⟩
  exact q (h g (by simpa [e1] using w))
theorem eventually_preserves_graph (p2 : p ≠ 2) {k n g} {G : CuspidalGraphOfGroups F k n} {x} (gd : G.Good p x g) (h : ∀ᶠ e in 𝓝 1, ∃ I : G.Iso G, Legs I ∧ G.NatBy p G (α e) (u e : ℤ_[p]ˣ) I) : ∀ᶠ e in 𝓝 1, SurfaceGraphMultiplier.KeepsFlagsWithExponent (α e) (u e) G := by
  have : MeasureValuedCocycles.Pf F := {}
  have iv : ∀ y f : F, f⁻¹ * y * f = y⁻¹ → y = 1 := fun y f o => by
    have od : ∀ i, ∃ j, p ^ i = 2 * j + 1 := fun i => (hp.1.odd_of_ne_two p2).pow
    have o2 : Commute y (f ^ 2) := by
      have : y * f = f * y⁻¹ := by rw [← o]; group
      exact show _ = _ by rw [sq, ← mul_assoc, this, mul_assoc, mul_assoc, mul_right_inj, inv_mul_eq_iff_eq_mul, ← mul_assoc, this, inv_mul_cancel_right]
    have t := ((M.tendsto_pow_prime_pow_one_of_proP pr f).inv.mul_const y).mul (M.tendsto_pow_prime_pow_one_of_proP pr f)
    have e : y = y⁻¹ := by
      simpa using tendsto_nhds_unique t (tendsto_const_nhds.congr fun i => (od i).elim fun j q => by rw [q, pow_succ, pow_mul, ← o, mul_inv_rev, mul_assoc f⁻¹ _ y, (o2.pow_right j).symm.inv_left.eq]; group)
    exact tendsto_nhds_unique (tendsto_const_nhds.congr fun i => (od i).elim fun j q => by rw [q, pow_succ, pow_mul, sq, mul_eq_one_iff_eq_inv.2 e, one_pow, one_mul]) (M.tendsto_pow_prime_pow_one_of_proP pr y)
  have yc : ∀ e, G.y (.inl (e, false)) = (G.t e)⁻¹ * (G.c e)⁻¹ * G.t e := fun e => by rw [show G.c e = _ from eq_inv_of_mul_eq_one_right (gd.1.2.1 e)]; group
  have cc : ∀ b : Fin k × Bool, ConjCyc (G.c b.1) (G.y (.inl b)) := by
    rintro ⟨e, _ | _⟩
    · refine ⟨(G.t e)⁻¹, ?_⟩
      rw [yc, show (G.t e)⁻¹ * (G.c e)⁻¹ * G.t e = ((G.t e)⁻¹ * G.c e * (G.t e)⁻¹⁻¹)⁻¹ by group, Cyc, Subgroup.zpowers_inv]; rfl
    exact conjCyc_refl₂ _
  have ne : ∀ b b' : Fin k × Bool, ∀ f, f⁻¹ * G.y (.inl b) * f = G.y (.inl b') → b = b' := by
    rintro ⟨e, s⟩ ⟨e', s'⟩ f o
    obtain rfl : e = e' := by_contra fun q => gd.2.1.2 e e' q (conjCyc_trans (cc (e, s)) (conjCyc_trans ⟨f⁻¹, by rw [← o, inv_inv]⟩ (conjCyc_symm₂ (cc (e', s')))))
    refine by_contra fun q => (gd.2.1.1 e).1.1 ?_
    cases s <;> cases s' <;> first | exact (q rfl).elim | rw [yc] at o
    exacts [inv_eq_one.1 (iv _ (G.t e * f) (by rw [inv_inv]; exact .trans (by group) o)), iv _ (f * (G.t e)⁻¹) (.trans (by simp [CuspidalGraphOfGroups.c, mul_assoc]) ((congrArg (G.t e * · * (G.t e)⁻¹) o).trans (by group)))]
  filter_upwards [h, eventually_all.2 fun b => eventually_all.2 fun b' => sc_nr pr c cu (G.y (.inl b)) (G.y (.inl b')) (O := {_g | b = b'}) isOpen_const (ne b b')] with e ⟨I, l, nb⟩ w
  refine ⟨I, Equiv.ext ?_, nb⟩
  rintro (b | j)
  · obtain ⟨f, -, q⟩ := nb
    obtain ⟨d, -, q⟩ := q (.inl b)
    obtain ⟨b' | j, o⟩ : ∃ z, I.τ (.inl b) = z := ⟨_, rfl⟩
    · exact o.trans (congrArg _ (w b b' _ (o ▸ q)).symm)
    exact nomatch I.τ.injective (o.trans (l j).symm)
  exact l j
end
theorem continuous_multiplier {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {α : E →* MulAut Y.Q} {u : E →* ℤ_[p]ˣ} (c : Continuous fun z : E × Y.Q => α z.1 z.2) (h : ∀ e, HasMultiplier₂ (α e) (u e)) : Continuous u := by
  obtain ⟨f, g, cf, cg, o⟩ := FinitelyGeneratedFields.et_ex_one (p := p) Y.sf
  have k : ∀ (f : Y.Q →* Multiplicative ℤ_[p]) y, Continuous f → Continuous fun e => (f (α e y)).toAdd := fun f y a => continuous_toAdd.comp (a.comp (c.comp (.prodMk_left y)))
  have cv : Continuous fun e => (u e).1 := (continuous_finsetSum Finset.univ fun i _ => ((k f (Y.a i) cf).mul (k g (Y.b i) cg)).sub ((k f (Y.b i) cf).mul (k g (Y.a i) cg))).congr fun e => ((h e).2 f g cf cg).trans (by rw [o, mul_one])
  exact Units.continuous_iff.2 ⟨cv, (cv.comp continuous_inv).congr fun e => congrArg Units.val (map_inv u e)⟩
theorem sc_holds : NodeGivesGraph := by
  intro p _ Y E _ _ _ _ α u S c iG hm ne n1 og st
  have hP := C.proP_surfaceGroup Y
  have hM := isProPSurfaceGroup_surfaceSystem_top Y.sf
  obtain ⟨k, G, k0, gd, rg, hc⟩ := M.exists_graphOfGroups_edges_roots ne n1 og fun t a m => let ⟨e, q⟩ := iG ⟨t, rfl⟩; by simpa [q] using st e a m
  have f : ∀ e i, ∃ i', ConjCyc (G.c i') (α e (G.c i)) := fun e i => let ⟨m, a, as, ac⟩ := (hc _).2 ⟨i, conjCyc_refl₂ _⟩
    (hc _).1 ⟨maxCyc_map_of_continuous_inverse (α e).toMonoidHom (α e)⁻¹.toMonoidHom (hm e).1 (C.continuous_inv_mulAut_of_t2 (hm e).1) (by simp) (by simp) m, _, st e a as, map_mem_cyc_map (α e).toMonoidHom (hm e).1 ac⟩
  refine ⟨k, G, k0, gd, rg, f, eventually_preserves_graph hP c (continuous_multiplier c hm) Y.odd gd (.of_forall fun e => ?_), fun x xs => ?_⟩
  · obtain ⟨w, I, nb⟩ := nodal_tree_functoriality p Y.odd _ _ _ _ _ _ _ _ k k G G (α e) hP hM hM gd gd (hm e).1 (f e) fun i => (f e⁻¹ i).imp fun j o => conjCyc_symm₂ (by simpa using conjCyc_map (α e).toMonoidHom (hm e).1 o)
    obtain ⟨l, l', cf, cg, o⟩ := FinitelyGeneratedFields.et_ex_one (p := p) Y.sf
    have b : ProPGrothendieck.om p (α e ∘ Y.a) (α e ∘ Y.b) l l' = w * ProPGrothendieck.om p Y.a Y.b l l' := nodal_link_theorem p Y.odd _ _ _ _ k G _ w I hP hM gd (hm e).1 nb (fun z => (l z).toAdd) (fun z => (l' z).toAdd) ⟨cf.continuousOn, by simp⟩ ⟨cg.continuousOn, by simp⟩
    rw [(hm e).2 l l' cf cg, o, mul_one, mul_one] at b
    exact ⟨I, (·.elim0), b ▸ nb⟩
  obtain ⟨z, z1, z2⟩ := (malnormal_main p Y.Q Y.g _ _ hP hM).1 x fun e => n1 (e ▸ xs)
  obtain ⟨e, t, ht⟩ := (hc z).1 ⟨z1, x, xs, z2⟩
  exact ⟨e, t⁻¹, by simpa [mul_assoc] using conj_mem_cyc_conj_of_mem₂ t⁻¹ (ht.le z2)⟩
theorem conjugatingElement_ef_holds : FormOfEdge := by
  intro p _ Y E _ _ _ _ α u c hm a a1 h
  obtain ⟨I, pa⟩ := U.exists_isIntersectionPairingFamily C.intersection_numbers_exist Y
  obtain ⟨g, n⟩ := U.exists_not_commute_conj a1
  obtain ⟨V, oV, aV, -, l, l', h1, h2, n⟩ := U.exists_open_subgroup_independent_forms_of_not_commute n
  obtain ⟨l, h1, n⟩ : ∃ l : Y.Q → ℤ_[p], IsZeroExtendedHom V l ∧ l a ≠ 0 := by_contra fun q => n (by simp only [not_exists, not_and, not_not] at q; rw [q l h1, q l' h2, zero_mul, mul_zero])
  obtain ⟨O, cr, le⟩ := C.exists_Cr_subset_of_isOpen Y oV V.one_mem
  have := C.normal_of_Cr cr
  have := O.quotient_finite_of_isOpen cr.1
  have m := O.pow_index_mem a
  have as := (pa O cr.1).2.1
  refine ⟨O, I O (a ^ O.index), cr, U.u_ho pa cr.1 m, fun z => ?_, ?_⟩
  · obtain ⟨y, -, e⟩ := ((pa O cr.1).1 _).1 (C.Ho_indicator_of_isHom cr.1 (C.isHom_of_Ho_of_le h1 le))
    have := congrFun e (a ^ O.index)
    rw [as, z, Set.indicator_of_mem (show _ ∈ (O : Set Y.Q) from m), U.u_n h1 aV] at this
    simp [O.index_ne_zero_of_finite, n] at this
  filter_upwards [h, sc_nr (C.proP_surfaceGroup Y) c (continuous_multiplier c hm) a a (O := ⋃ z ∈ Subgroup.centralizer {a}, (· * z⁻¹) ⁻¹' O) (isOpen_biUnion fun z _ => cr.1.preimage (continuous_mul_const _))
    fun g o => Set.mem_biUnion (x := g) (Subgroup.mem_centralizer_singleton_iff.2 (inv_mul_eq_iff_eq_mul.1 ((mul_assoc ..).symm.trans o)).symm) (by simp)] with e ⟨g, w⟩ o
  obtain ⟨z, z1, z2⟩ := Set.mem_iUnion₂.1 (o g w)
  replace w := padicPower_conj z w
  rw [Subgroup.mem_centralizer_singleton_iff.1 z1, mul_inv_cancel_right] at w
  refine funext fun y => mul_left_cancel₀ (u e).ne_zero ?_
  rw [← (pa O cr.1).2.2.1 _ _ (hm e) (C.Ke_of_Cr cr (hm e).1), Function.comp_apply, as, as (α e _) (α e y), mul_neg, ← SurfaceGraphMultiplier.pairing_padicPow_right pa cr.1 w, ← SurfaceGraphMultiplier.pairing_conj_right_of_mem pa cr.1 z2, map_pow, ← conj_pow]
  congr 3; group
end ProPGrothendieck.SO.W
