import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart05.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart04.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.MatrixLogarithm.SubfieldBasis
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.BasePoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.AffineCocycle
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.PadicLogarithm.Existence
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.PadicLogarithm.TotallyComplexGaloisField

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.M
open Filter Topology ProPGrothendieck.MonodromyTensorLemmas.D ProPGrothendieck.MonodromyTensorLemmas.H Multiplicative
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
variable {p : ℕ} [hp : Fact p.Prime] {Q E : Type} [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E] {α : E →* MulAut Q}
theorem mem_weight_germs_of_additiveOn (O : OpenSubgroup Q) {l : Q → ℂ_[p]} (h : IsZeroExtendedHom O.toSubgroup l) (y) (s : ℤˣ) {f} (e : f =ᶠ[𝓝 1] fun e => l (α (e ^ (s : ℤ)) y)) : f ∈ CoefficientGermsOfWeight p α s :=
  Submodule.subset_span ⟨1, fun _ => O, fun _ => l, fun _ => y, fun _ => s, fun _ => h, by simp, by simpa using e⟩
theorem mul_mem_weight_germs {v w f g} (a : f ∈ CoefficientGermsOfWeight p α v) (b : g ∈ CoefficientGermsOfWeight p α w) : f * g ∈ CoefficientGermsOfWeight p α (v + w) := by
  refine Submodule.span_mono ?_ ((Submodule.span_mul_span ..).le (Submodule.mul_mem_mul a b))
  rintro _ ⟨f, ⟨k, O, l, y, s, a, rfl, c⟩, g, ⟨k', O', l', y', s', a', rfl, c'⟩, rfl⟩
  exact ⟨k + k', Fin.append O O', Fin.append l l', Fin.append y y', Fin.append s s', Fin.addCases (by simpa) (by simpa), by simp [Fin.sum_univ_add], (c.mul c').trans (.of_forall fun e => by simp [Fin.prod_univ_add])⟩
theorem mem_weight_germs_of_eventually_zero (v : ℤ) : ∀ f, f =ᶠ[𝓝 1] 0 → f ∈ CoefficientGermsOfWeight p α v := by
  classical
  have a : ∀ (s : ℤˣ) f, f =ᶠ[𝓝 1] 0 → f ∈ CoefficientGermsOfWeight p α s := fun s f e => mem_weight_germs_of_additiveOn ⊤ (l := 0) ⟨continuous_const, fun _ _ => rfl, by simp⟩ 1 s e
  have b : ∀ v (s : ℤˣ), (∀ f, f =ᶠ[𝓝 1] 0 → f ∈ CoefficientGermsOfWeight p α v) → ∀ f, f =ᶠ[𝓝 1] 0 → f ∈ CoefficientGermsOfWeight p α (v + s) := fun v s h f e => by
    convert mul_mem_weight_germs (h f e) (a s (fun x => if f x = 0 then 0 else 1) (e.mono fun x i => if_pos i)) using 1
    ext x; by_cases i : f x = 0 <;> simp [i]
  induction v using Int.induction_on with
  | zero => simpa using b _ (-1) (a 1)
  | succ i h => simpa using b _ 1 h
  | pred i h => simpa [sub_eq_add_neg] using b _ (-1) h
variable [IsTopologicalGroup E]
theorem exists_weight_grading_eq_germs (ck : Continuous fun z : E × Q => α z.1 z.2) (kw : Kw p α) : ∃ W : GermWeightData p E, W.C = CoefficientGermsOfWeight p α := by
  obtain ⟨⟨lg, L⟩, H⟩ := MeasureValuedCocycles.padic_log_existence p
  obtain ⟨d, t, c, c0, k⟩ := kw ⊤
  let z := ((zC p).toMonoidHom.comp (Units.coeHom _)).toHomUnits
  have n : ‖zC p c‖ = 1 := (SenTheoryCharts.norm_zC₂ _).trans (PadicInt.norm_units c)
  refine ⟨⟨CoefficientGermsOfWeight p α, Submodule.subset_span ⟨0, nofun, nofun, nofun, nofun, nofun, rfl, by simp; rfl⟩, fun v w f m => ⟨fun _ => mul_mem_weight_germs m, fun g e => sub_sub_cancel f g ▸ sub_mem m (mem_weight_germs_of_eventually_zero v _ (e.mono fun _ => sub_eq_zero.2))⟩, lg, (List.ofFn fun i => (t i).1).prod, lg (zC p c) / 2,
    div_ne_zero (fun o => c0 ((Function.Injective.isOfFinOrder_iff (f := (zC p).toMonoidHom.comp (Units.coeHom _)) ((AddMonoidHomClass.isometry_of_norm _ SenTheoryCharts.norm_zC₂).injective.comp Units.val_injective)).1 (((H lg L).2.1 _ n).1 o))) two_ne_zero, L, fun w θ m => ?_⟩, rfl⟩
  have := k w (θ.comp (Subgroup.subtype _)) ((continuous_of_continuousAt_one θ (Submodule.span_induction (p := fun f _ => ContinuousAt f 1) (fun f o => by
    obtain ⟨_, _, l, y, s, a, _, e⟩ := o
    exact (continuous_finsetProd _ fun i _ =>
      (a i).1.comp (ck.comp ((continuous_zpow _).prodMk continuous_const))).continuousAt.congr e.symm) continuousAt_const (fun _ _ _ _ => .add) (fun _ _ _ => (·.const_smul _)) m)).comp continuous_subtype_val) ⟨_, m, fun _ => rfl⟩
  rw [show zC p (c ^ (-w) : ℤ_[p]ˣ) = zC p c ^ (-w) from (congrArg Units.val (map_zpow z c _)).trans (Units.val_zpow_eq_zpow_val ..), show ∏ i, θ.comp (Subgroup.subtype _) (t i) = θ (List.ofFn fun i => (t i).1).prod by rw [map_list_prod, List.map_ofFn, List.prod_ofFn]; rfl] at this
  have u := this.norm_eq_one
  have v := ((H lg L).2.1 _ u).2 this
  have n' : ‖zC p c ^ (-w)‖ = 1 := by simp [n]
  rw [norm_mul, n', mul_one] at u
  rw [L.1 _ _ u n', MeasureValuedCocycles.padicLog_zpow L _ n, MeasureValuedCocycles.padicLog_pow_of_norm_eq_one₂ L ((pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ((norm_pow ..).symm.trans u))] at v
  push_cast at v
  linear_combination v / 2
theorem weight_condition_restrict_open [IsTopologicalGroup Q] {G : OpenSubgroup E} {U : OpenSubgroup Q} {β : G.toSubgroup →* MulAut U.toSubgroup} (h : ∀ e y, (β e y : Q) = α e y) (kw : Kw p α) : Kw p β := fun O => by
  obtain ⟨d, t, c, c0, k⟩ := kw ⟨O.toSubgroup.map G.toSubgroup.subtype, G.isOpen.isOpenMap_subtype_val _ O.isOpen⟩
  let κ : O.toSubgroup.map G.toSubgroup.subtype →* O.toSubgroup := (Subgroup.inclusion (Subgroup.map_subtype_le _)).codRestrict _ (by rintro ⟨_, x, i, rfl⟩; exact i)
  refine ⟨d, κ ∘ t, c, c0, fun w θ ct ⟨f, m, e⟩ => k w (θ.comp κ) (ct.comp ((continuous_subtype_val.subtype_mk _).subtype_mk _)) ⟨eL id f, (Submodule.span_le (p := (CoefficientGermsOfWeight p α w).comap (eL id))).2 ?_ m, fun x => (e _).trans (Eq.symm (dif_pos (κ x).1.2))⟩⟩
  rintro f ⟨n, V, l, y, s, a, b, u⟩
  have v : ∀ i (x : U.toSubgroup), eF (Subgroup.inclusion (Subgroup.map_subtype_le (V i).toSubgroup)) (l i) x = l i x := fun i x => (em _).elim (dif_pos ·) fun o => (dif_neg o).trans ((a i).2.1 x fun j => o ⟨x, j, rfl⟩).symm
  refine Submodule.subset_span ⟨n, fun i => ⟨_, U.isOpen.isOpenMap_subtype_val _ (V i).isOpen⟩, fun i => eF (Subgroup.inclusion (Subgroup.map_subtype_le (V i).toSubgroup)) (l i), fun i => y i, s,
    fun i => additiveOn_extension (U.isOpen.isOpenMap_subtype_val _ (V i).isOpen) ((a i).1.comp (continuous_subtype_val.subtype_mk _)) (by rintro ⟨_, x, j, rfl⟩ ⟨_, z, o, rfl⟩; exact (a i).2.2 x j z o), b,
    (G.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨1, G.one_mem⟩).ge (u.mono fun x o => (dif_pos x.2).trans (o.trans (Finset.prod_congr rfl fun i _ => (v i _).symm.trans (congrArg _ (h _ _)))))⟩
theorem actsThroughProP_of_tendsto [CompactSpace E] [T2Space Q] (ck : ∀ y, Continuous (α · y)) (h : ∀ e y, Tendsto (fun n : ℕ => (α e ^ p ^ n) y) atTop (𝓝 y)) : ActsThroughProP p α := fun O le => by
  have := O.toSubgroup.quotient_finite_of_isOpen O.isOpen
  have := O.toSubgroup.finiteIndex_of_finite_quotient
  obtain ⟨n, i⟩ := IsPGroup.iff_card.1 (show IsPGroup p (E ⧸ O.toSubgroup.normalCore) from fun q => QuotientGroup.induction_on q fun e => by
    obtain ⟨x, c⟩ := exists_clusterPt_of_compactSpace (map (fun n : ℕ => e ^ p ^ n) atTop)
    exact (MapClusterPt.frequently c ((Subgroup.isOpen_of_isClosed_of_finiteIndex _ (O.toSubgroup.normalCore_isClosed O.isClosed)).mem_nhds (Subgroup.normal_le_normalCore.2 le (MulEquiv.ext fun y =>
      eq_of_nhds_neBot (c.map (ck y).continuousAt (tendsto_map'_iff.2 ((h e y).congr fun n => by simp))))))).exists.imp fun n => (QuotientGroup.eq_one_iff (e ^ p ^ n)).2)
  exact ((Nat.dvd_prime_pow hp.out).1 ((Subgroup.index_dvd_of_le O.toSubgroup.normalCore_le).trans i.dvd)).imp fun _ => (·.2)
omit hp
theorem layerFrames_of (fe : FramesExist₂) : LayerFrames := by
  intro p hp Y E _ _ _ α ck _ kw
  have pp : AbsoluteGrothendieck.SecondMomentDistributions.ProP p Y.Q := fun N o _ => Y.pro ⟨N, o⟩
  refine ⟨?_, fun G U h τ ⟨t1, t2, t3, t4⟩ h2 => ?_⟩
  · have o := SurfaceGroupOuterActions.C.isOpen_trivialModPSubgroup pp Y.sf ck
    have : CompactSpace (SurfaceGroupOuterActions.C.trivialModPSubgroup p α) := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ o).isCompact
    obtain ⟨l, l1, l2, -, -, l3⟩ := SurfaceGroupOuterActions.A.padicCharacterCoordinates_holds p _ _ _ _ pp Y.sf
    refine ⟨⟨_, o⟩, actsThroughProP_of_tendsto (fun y => ck.comp (continuous_subtype_val.prodMk continuous_const)) fun e => VirtuallySolubleAction.tendsto_aut_pow_apply pp Y.sf ⟨ck.comp (.prodMk_right _), by simp, fun u _ => ?_⟩, fun e ⟨q, i⟩ l _ y => by simp [← i]⟩
    choose n k using fun i => e.2 (l i) (l1 i).1 u
    refine (l2 n).imp fun v j => ⟨trivial, fun f c => ?_⟩
    let F : Y.Q →* Multiplicative ℂ_[p] := .mk' (fun x => ofAdd (f x)) fun x y => (c.2.2.2 x trivial y trivial).2.trans (congrArg _ (one_mul _))
    have : F _ = 1 := l3 F.ker (isClosed_eq (f := f) (continuousOn_univ.1 c.2.1) continuous_const) (by simp) (α e u / u / v ^ p) (.inl fun i => by rw [map_div, toAdd_div, k, map_pow, toAdd_pow, j, nsmul_eq_mul, sub_self])
    rw [map_div, map_div, map_pow, div_eq_one, div_eq_iff_eq_mul'] at this
    exact this.trans (congrArg (f u + ·) (nsmul_eq_mul p (f v)))
  obtain ⟨g, x, sy⟩ := (SurfaceActionWeightCriterion.systemsCocyclesSecondHomology_holds p Y U).1 U.isOpen
  have hg := ((SurfaceActionWeightCriterion.systemsCocyclesSecondHomology_holds p Y U).2 g x sy).1
  obtain ⟨-, z, -, s⟩ := sy
  have : CompactSpace U.toSubgroup := isCompact_iff_compactSpace.1 U.isClosed.isCompact
  let Z : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p := ⟨U.toSubgroup, g, _, _, Y.odd, fun W => let ⟨_, a⟩ := Y.pro ⟨W.toSubgroup.map U.toSubgroup.subtype, U.isOpen.isOpenMap_subtype_val _ W.isOpen⟩
    ((Nat.dvd_prime_pow hp.out).1 (Dvd.intro _ (Subgroup.index_map_subtype _).symm |>.trans a.dvd)).imp fun _ => (·.2), s⟩
  choose k k1 k2 using fun e : G.toSubgroup => t4 e e.2
  obtain ⟨β, b⟩ : ∃ β : G.toSubgroup →* MulAut U.toSubgroup, ∀ e y, β e y = k e y := ⟨.mk' (fun e => ⟨⟨k e, k e⁻¹, fun y => Subtype.ext (by simp [k1]), fun y => Subtype.ext (by simp [k1])⟩, fun y z => Subtype.ext (by simp [k1])⟩)
    fun e e' => MulEquiv.ext fun y => Subtype.ext (by simp [k1]), fun _ _ => rfl⟩
  simp only [← b] at k1 k2
  have cb : Continuous fun z : G.toSubgroup × U.toSubgroup => β z.1 z.2 := continuous_induced_rng.2 ((ck.comp (continuous_subtype_val.prodMap continuous_subtype_val)).congr fun z => (k1 ..).symm)
  obtain ⟨W, e⟩ := exists_weight_grading_eq_germs cb (weight_condition_restrict_open k1 kw)
  obtain ⟨χ, g', σ, x, ρ, d, J, u, ok, -⟩ := fe p h _ W Z β τ h2 cb t1 t2 k2 fun O l y i => e ▸ ⟨mem_weight_germs_of_additiveOn O i y 1 (by simp), mem_weight_germs_of_additiveOn O i y (-1) (by simp)⟩
  refine ⟨W, ⟨Z, h, β, τ, χ, g', σ, x, ρ, d, J, u, ok⟩, .refl _, rfl, weight_condition_restrict_open k1 kw, fun O i => t3 O fun e j => i (MulEquiv.ext fun y => Subtype.ext ((k1 e y).trans (DFunLike.congr_fun j _))), Nat.sub_eq_of_eq_add hg, fun y => ⟨rfl, (k1 · y)⟩, fun ψ =>
    ⟨fun i O F a c j => i ⟨O.toSubgroup.map G.toSubgroup.subtype, G.isOpen.isOpenMap_subtype_val _ O.isOpen⟩ F a c ?_, fun i O F a c j => i (O.comap G.toSubgroup.subtype continuous_subtype_val) F a c fun e m q => j e m _ fun y => ⟨k1 e y, congrFun q y⟩⟩⟩
  rintro _ ⟨e, m, rfl⟩ κ q
  obtain rfl : κ = β e := funext fun y => Subtype.ext ((q y).1.trans (k1 e y).symm)
  exact j e m (funext fun y => (q y).2)
end ProPGrothendieck.MonodromyTensorLemmas.M
