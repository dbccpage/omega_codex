import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CohomologyStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ShapiroIsomorphism

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.H2
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]

theorem exists_system_form_eq_index_mul (hP : ProP p Q) {g : ℕ} {A B : Fin g → (⊤ : Subgroup Q)} (hS : SurfSys p ⊤ g A B) (V : Subgroup Q) (hV : IsOpen (V : Set Q)) :
    ∃ (g' : ℕ) (a b : Fin g' → V), SurfSys p V g' a b ∧ ∀ l l', IsHom p ⊤ l → IsHom p ⊤ l' → SecondMomentModules.om p a b l l' = V.index * SecondMomentModules.om p A B l l' := by
  refine IndexPInduction.openSubgroupIndexPInduction_holds Q hP (fun V => ∃ (g' : ℕ) (a b : Fin g' → V), SurfSys p V g' a b ∧ ∀ l l', IsHom p ⊤ l → IsHom p ⊤ l' → SecondMomentModules.om p a b l l' = V.index * SecondMomentModules.om p A B l l')
    ⟨g, A, B, hS, fun l l' _ _ => by simp⟩ ?_ V hV
  rintro U U' hU ⟨g1, a, b, S1, h1⟩ hI
  obtain ⟨g2, a2, b2, S2, h2⟩ := Final.surfaceIndexPStep_holds p Q U U' g1 a b hU hI S1
  refine ⟨g2, a2, b2, S2, fun l l' hl hl' => ?_⟩
  obtain ⟨le, c, -, sj, hc⟩ := hI
  have e : U'.subgroupOf U = c.ker := Subgroup.ext fun x => hc x
  have r : U'.relIndex U = p := by
    rw [Subgroup.relIndex, e, Subgroup.index_ker, MonoidHom.range_eq_top.2 sj]; simp
  rw [h2 l l' (h2_hom_restrict p hl) (h2_hom_restrict p hl'), h1 l l' hl hl', ← Subgroup.relIndex_mul_index le, r]
  push_cast; ring

theorem form_eq_unit_mul_index (hP : ProP p Q) {g : ℕ} {A B : Fin g → (⊤ : Subgroup Q)} (hS : SurfSys p ⊤ g A B) {l m : Q → ℤ_[p]} (hl : IsHom p ⊤ l) (hm : IsHom p ⊤ m) (h1 : SecondMomentModules.om p A B l m = 1)
    {V : Subgroup Q} (hV : IsOpen (V : Set Q)) {h : ℕ} {a b : Fin h → V} (S : SurfSys p V h a b) : ∃ v : ℤ_[p], ‖v‖ = 1 ∧ SecondMomentModules.om p a b l m = v * V.index := by
  obtain ⟨g', a', b', S', e⟩ := exists_system_form_eq_index_mul hP hS V hV
  obtain ⟨y, hy⟩ := surfaceForm_proportional p Q V _ _ a' b' a b S' S.2.1
  obtain ⟨y', hy'⟩ := surfaceForm_proportional p Q V _ _ a b a' b' S S'.2.1
  obtain ⟨c, d, hc, hd, o⟩ := h2_dual_pair p S
  have k := hy c d hc hd
  rw [hy' c d hc hd, o, mul_one] at k
  refine ⟨y, PadicInt.isUnit_iff.1 (IsUnit.of_mul_eq_one y' k.symm), ?_⟩
  rw [hy _ _ (h2_hom_restrict p hl) (h2_hom_restrict p hm), e _ _ hl hm, h1, mul_one]

def isContinuousAdditiveOn₂ (V : Subgroup Q) (f : Q → ℂ_[p]) : Prop := ContinuousOn f V ∧ ∀ x ∈ V, ∀ y ∈ V, f (x * y) = f x + f y

omit [T2Space Q] [TotallyDisconnectedSpace Q] in
theorem exists_dual_basis_continuousAdditiveOn {V : Subgroup Q} (hV : IsOpen (V : Set Q)) {h : ℕ} {x : Fin h ⊕ Fin h → V} (S : IsProPSurfaceGroup p (x ∘ .inl) (x ∘ .inr)) :
    ∃ π : Fin h ⊕ Fin h → Q → ℤ_[p], (∀ j, IsHom p V (π j)) ∧ (∀ j k, π j (x k) = if k = j then 1 else 0) ∧ ∀ f, isContinuousAdditiveOn₂ V f → ∀ u ∈ V, f u = ∑ j, zC p (π j u) * f (x j) := by
  obtain ⟨π, hπ, he⟩ := ProcyclicUniformWeights.UniformWeights₂.u0_h2_dual p (SurfaceActionWeightCriterion.surfSys_of_sf S)
  refine ⟨π, hπ, fun j k => by rw [← he j k]; cases k <;> rfl, fun f hf u hu => ?_⟩
  refine (ProcyclicUniformWeights.UniformWeights₂.u0_h2_span p hV (SurfaceActionWeightCriterion.surfSys_of_sf S) hπ he (φ := fun v => f v) ⟨hf.1.domRestrict, fun a b => hf.2 _ a.2 _ b.2⟩ ⟨u, hu⟩).trans (Finset.sum_congr rfl fun j _ => ?_)
  rw [mul_comm]; cases j <;> rfl

theorem symplecticForm_family_eq_mul {V : Subgroup Q} (hV : IsOpen (V : Set Q)) {h k : ℕ} {x : Fin h ⊕ Fin h → V} (S : IsProPSurfaceGroup p (x ∘ .inl) (x ∘ .inr)) (w : Fin k ⊕ Fin k → V) (r : rel (w ∘ .inl) (w ∘ .inr) = 1) :
    ∃ y : ℤ_[p], (∀ l m, IsHom p V l → IsHom p V m → SecondMomentModules.om p (w ∘ .inl) (w ∘ .inr) l m = y * SecondMomentModules.om p (x ∘ .inl) (x ∘ .inr) l m) ∧
      ∀ l m, isContinuousAdditiveOn₂ V l → isContinuousAdditiveOn₂ V m → mu (fun i => l (w i)) (fun i => m (w i)) = zC p y * mu (fun i => l (x i)) (fun i => m (x i)) := by
  obtain ⟨y, hy⟩ := surfaceForm_proportional p Q V _ _ _ _ _ _ (SurfaceActionWeightCriterion.surfSys_of_sf S) r
  obtain ⟨π, hπ, -, d⟩ := exists_dual_basis_continuousAdditiveOn hV S
  refine ⟨y, hy, fun l m hl hm => ?_⟩
  have b : ∀ {k : ℕ} (w : Fin k ⊕ Fin k → V), mu (fun i => l (w i)) (fun i => m (w i)) = ∑ i, ∑ j, l (x i) * m (x j) * zC p (SecondMomentModules.om p (w ∘ .inl) (w ∘ .inr) (π i) (π j)) := fun w => by
    rw [funext fun i => d l hl _ (w i).2, funext fun i => d m hm _ (w i).2]
    refine (SurfaceActionWeightCriterion.sy_sum_mul_sum_mul _ _ (fun j i => zC p (π j (w i))) (fun j i => zC p (π j (w i)))).trans ?_
    simp only [SecondMomentModules.om, map_sum, map_sub, map_mul]
    rfl
  rw [b w, b x]
  simp only [Finset.mul_sum, hy _ _ (hπ _) (hπ _), map_mul, mul_left_comm]

theorem surface_relation_map_eq_one₂ {A B : Type} [Group A] [Group B] (F : A →* B) {h : ℕ} {x : Fin h ⊕ Fin h → A} (r : rel (x ∘ .inl) (x ∘ .inr) = 1) : rel ((F ∘ x) ∘ .inl) ((F ∘ x) ∘ .inr) = 1 := by
  have := congrArg F r
  rw [rel, map_list_prod, List.map_ofFn, map_one] at this
  simpa [rel, Function.comp_def] using this

theorem additive_on_subgroup_conj_eq {A R : Type} [Group A] [AddCommGroup R] {V : Subgroup A} {f : A → R} (hf : ∀ x ∈ V, ∀ y ∈ V, f (x * y) = f x + f y) {g v : A} (hg : g ∈ V) (hv : v ∈ V) : f (g * v * g⁻¹) = f v := by
  have := hf _ (mul_mem (mul_mem hg hv) (inv_mem hg)) g hg
  rw [inv_mul_cancel_right, hf g hg v hv, add_comm] at this
  exact (add_right_cancel this).symm

omit [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] in
theorem additive_indicator_of_continuousAdditiveOn {V : Subgroup Q} (hV : IsOpen (V : Set Q)) {f : Q → ℂ_[p]} (hf : isContinuousAdditiveOn₂ V f) : IsZeroExtendedHom V ((V : Set Q).indicator f) := by
  refine ⟨?_, fun x hx => Set.indicator_of_notMem hx _, fun x hx y hy => by
    rw [Set.indicator_of_mem (mul_mem hx hy), Set.indicator_of_mem hx, Set.indicator_of_mem hy, hf.2 x hx y hy]⟩
  have c : IsClopen (V : Set Q) := ⟨V.isClosed_of_isOpen hV, hV⟩
  exact continuous_indicator (by simp [c.frontier_eq]) (by rw [c.isClosed.closure_eq]; exact hf.1)

omit [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] in
theorem additive_zC_comp_of_IsHom {V : Subgroup Q} {l : Q → ℤ_[p]} (H : IsHom p V l) : isContinuousAdditiveOn₂ V fun v => zC p (l v) :=
  ⟨SurfaceActionWeightCriterion.isometry_zC.continuous.comp_continuousOn H.1, fun a ha b hb => by simp only [H.2 a ha b hb, map_add]⟩

omit [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] in
theorem exists_transfer_continuousAdditiveOn {O U : Subgroup Q} [O.Normal] (hO : IsOpen (O : Set Q)) [Fintype (U ⧸ O.subgroupOf U)] {l : Q → ℂ_[p]} (hl : IsZeroExtendedHom O l) :
    ∃ T, isContinuousAdditiveOn₂ U T ∧ ∀ v ∈ U, v ∈ O → T v = ∑ g : U ⧸ O.subgroupOf U, l (g.out * v * g.out⁻¹) := by
  classical
  let t : U → ℂ_[p] := fun u => ∑ g : U ⧸ O.subgroupOf U, l (g.out * u * (g * (u : U ⧸ O.subgroupOf U)).out⁻¹ : U)
  have m : ∀ (g : U ⧸ O.subgroupOf U) (u : U), ((g.out * u * (g * (u : U ⧸ O.subgroupOf U)).out⁻¹ : U) : Q) ∈ O := fun g u =>
    Subgroup.mem_subgroupOf.1 ((QuotientGroup.eq_one_iff _).1 (by simp))
  have := QuotientGroup.discreteTopology (N := O.subgroupOf U) (hO.preimage continuous_subtype_val)
  have c : Continuous t := continuous_finsetSum _ fun g _ => hl.1.comp (continuous_subtype_val.comp ((continuous_const.mul continuous_id).mul
    ((continuous_of_discreteTopology (f := fun q : U ⧸ O.subgroupOf U => (g * q).out⁻¹)).comp QuotientGroup.continuous_mk)))
  refine ⟨fun u => if hu : u ∈ U then t ⟨u, hu⟩ else 0, ⟨continuousOn_iff_continuous_domRestrict.2 (c.congr fun a => Eq.symm (by exact dif_pos a.2)), fun a ha b hb => ?_⟩, fun v hv o => ?_⟩
  · simp only [dif_pos ha, dif_pos hb, dif_pos (mul_mem ha hb), t]
    rw [← Equiv.sum_comp (Equiv.mulRight ((⟨a, ha⟩ : U) : U ⧸ O.subgroupOf U)) (fun g => l (g.out * (⟨b, hb⟩ : U) * (g * ((⟨b, hb⟩ : U) : U ⧸ O.subgroupOf U)).out⁻¹ : U)), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← hl.2.2 _ (m _ _) _ (m _ _), Equiv.coe_mulRight, mul_assoc g, ← QuotientGroup.mk_mul]
    congr 1
    simp [mul_assoc]
  · simp only [dif_pos hv, t, (QuotientGroup.eq_one_iff (N := O.subgroupOf U) (⟨v, hv⟩ : U)).2 o, mul_one]
    rfl

theorem layerProjectionFormula_holds : LayerProjectionFormula := by
  classical
  intro p _ Q _ _ _ _ _ _ g a b G _ hP sf _ _ O U h h' x x' χ χ' ⟨oO, S, _⟩ ⟨oU, S', _⟩ le nO
  obtain ⟨l0, m0, hl0, hm0, h1⟩ := h2_dual_pair p (isProPSurfaceGroup_surfaceSystem_top sf)
  obtain ⟨v, nv, ev⟩ := form_eq_unit_mul_index hP (isProPSurfaceGroup_surfaceSystem_top sf) hl0 hm0 h1 oO (SurfaceActionWeightCriterion.surfSys_of_sf S)
  obtain ⟨v', nv', ev'⟩ := form_eq_unit_mul_index hP (isProPSurfaceGroup_surfaceSystem_top sf) hl0 hm0 h1 oU (SurfaceActionWeightCriterion.surfSys_of_sf S')
  obtain ⟨y, y1, y2⟩ := symplecticForm_family_eq_mul oU S' (Subgroup.inclusion le ∘ x) (surface_relation_map_eq_one₂ _ S.2.1)
  have iO : O.index ≠ 0 := by
    obtain ⟨n, hn⟩ := hP O oO nO
    exact hn ▸ pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have ix := Subgroup.relIndex_mul_index le
  have v0 : v ≠ 0 := norm_ne_zero_iff.1 (by simp [nv])
  have e : y * v' = v * O.relIndex U := by
    have k := ev.symm.trans (y1 _ _ (h2_hom_restrict p hl0) (h2_hom_restrict p hm0))
    rw [ev', ← ix] at k
    apply mul_right_cancel₀ (b := (U.index : ℤ_[p])) (Nat.cast_ne_zero.2 (right_ne_zero_of_mul (ix ▸ iO)))
    push_cast at k; linear_combination -k
  have n0 : O.relIndex U ≠ 0 := left_ne_zero_of_mul (ix ▸ iO)
  have := Subgroup.fintypeOfIndexNeZero n0
  have cj : ∀ q : Q, ∀ l m, isContinuousAdditiveOn₂ O l → isContinuousAdditiveOn₂ O m → mu (fun i => l (q * x i * q⁻¹)) (fun i => m (q * x i * q⁻¹)) = mu (fun i => l (x i)) (fun i => m (x i)) := fun q l m hl hm => by
    obtain ⟨z, z1, z2⟩ := symplecticForm_family_eq_mul oO S ((MulAut.conjNormal q : MulAut O).toMonoidHom ∘ x) (surface_relation_map_eq_one₂ _ S.2.1)
    have k := z1 _ _ (h2_hom_restrict p hl0) (h2_hom_restrict p hm0)
    have k2 : SecondMomentModules.om p (((MulAut.conjNormal q : MulAut O).toMonoidHom ∘ x) ∘ .inl) (((MulAut.conjNormal q : MulAut O).toMonoidHom ∘ x) ∘ .inr) l0 m0 = SecondMomentModules.om p (x ∘ .inl) (x ∘ .inr) l0 m0 := by
      simp [SecondMomentModules.om, additive_on_subgroup_conj_eq hl0.2, additive_on_subgroup_conj_eq hm0.2]
    rw [k2, ev] at k
    obtain rfl : z = 1 := (mul_eq_right₀ (mul_ne_zero v0 (Nat.cast_ne_zero.2 iO))).1 k.symm
    simpa using z2 l m hl hm
  have nz : ∀ c : ℤ_[p], ‖zC p c‖ = ‖c‖ := fun c => by simpa using SurfaceActionWeightCriterion.isometry_zC.dist_eq c 0
  have z0 : zC p v ≠ 0 := norm_ne_zero_iff.1 (by simp [nz, nv])
  obtain ⟨π, hπ, he, d⟩ := exists_dual_basis_continuousAdditiveOn oO S
  obtain ⟨π', hπ', he', d'⟩ := exists_dual_basis_continuousAdditiveOn oU S'
  refine ⟨zC p v' / zC p v, by simp [nz, nv, nv'], fun s hs => ⟨?_, fun l l' hl hl' w hw => ?_⟩⟩
  · obtain ⟨c, hc, k⟩ := ProcyclicUniformWeights.UniformWeights₂.u0_h2_orthExists p (SurfaceActionWeightCriterion.surfSys_of_sf S) hs
    refine ⟨_, ⟨additive_indicator_of_continuousAdditiveOn oO (additive_zC_comp_of_IsHom hc), fun m hm => ?_⟩, fun w => (norm_indicator_le_norm_self _ _).trans ((nz _).trans_le (c w).2)⟩
    rw [d m ⟨hm.1.continuousOn, hm.2.2⟩ s hs]
    simp [mu, ← k _ (hπ _), SecondMomentModules.om, he, sub_eq_add_neg, Finset.sum_add_distrib, add_comm, apply_ite (zC p)]
  obtain ⟨T, hT, eT⟩ := exists_transfer_continuousAdditiveOn (U := U) oO hl.1
  have key : ∀ m, IsZeroExtendedHom U m → mu (fun i => T (x' i)) (fun i => m (x' i)) = zC p v' / zC p v * mu (fun i => l' (x' i)) (fun i => m (x' i)) := fun m hm => by
    have mO : isContinuousAdditiveOn₂ O m := ⟨hm.1.continuousOn, fun a ha b hb => hm.2.2 a (le ha) b (le hb)⟩
    have k := y2 T m hT ⟨hm.1.continuousOn, hm.2.2⟩
    have k1 : mu (fun i => l (x i)) (fun i => m (x i)) = m s := by simpa [hs] using hl.2 _ (additive_indicator_of_continuousAdditiveOn oO mO)
    have k2 : mu (fun i => T (x i)) (fun i => m (x i)) = ∑ g : U ⧸ O.subgroupOf U, mu (fun i => l (g.out * x i * g.out⁻¹)) (fun i => m (g.out * x i * g.out⁻¹)) := by
      simp only [mu, Subgroup.coe_inv, eT _ (le (x _).2) (x _).2, additive_on_subgroup_conj_eq hm.2.2 (Subtype.property _) (le (x _).2), Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_comm
    simp only [Subgroup.coe_inv, cj _ l m ⟨hl.1.1.continuousOn, hl.1.2.2⟩ mO, k1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card] at k2
    have e' := congrArg (zC p) e
    rw [map_mul, map_mul, map_natCast] at e'
    have k3 : (O.relIndex U : ℂ_[p]) * m s = _ := k2.symm.trans k
    rw [hl'.2 m hm, div_mul_eq_mul_div, eq_div_iff z0]
    apply mul_left_cancel₀ (Nat.cast_ne_zero.2 n0 : (O.relIndex U : ℂ_[p]) ≠ 0)
    linear_combination -zC p v' * k3 - mu (fun i => T (x' i)) (fun i => m (x' i)) * e'
  rw [finsum_eq_sum_of_fintype, ← eT w (le hw) hw, d' T hT w (le hw), d' l' ⟨hl'.1.1.continuousOn, hl'.1.2.2⟩ w (le hw), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have k := key _ (additive_indicator_of_continuousAdditiveOn oU (additive_zC_comp_of_IsHom (hπ' j.swap)))
  rw [mul_left_comm]
  congr 1
  cases j <;> simpa [mu, he', apply_ite] using k
end ProPGrothendieck.IR
