import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.LevelCompletedGroup

noncomputable section
namespace ProPGrothendieck.FreeGroupTowers
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ClassGroupPTorsion IntermediateField ProPGrothendieck.MetabelianQuotients
open AbsoluteGrothendieck.L0 (Qb chi form)
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] {T : BranchedGaloisCover (Qb p) G}
  {V N : Subgroup G} {hV : IsOpen (V : Set G)} {hN : IsOpen (N : Set G)}

theorem exists_algebraicClosure_ringEquiv_of_tower_equiv {k Q Q' : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] [Group Q'] [TopologicalSpace Q']
    {U : BranchedGaloisCover k Q} {U' : BranchedGaloisCover k Q'} (R : TowerInAlgebraicClosure₂ U) (R' : TowerInAlgebraicClosure₂ U') (e : U.KK ≃+* U'.KK) :
    ∃ Ψ : AlgebraicClosure R.M ≃+* AlgebraicClosure R'.M, ∀ z, Ψ (R.ι z) = R'.ι (e z) := by
  let _ : Algebra U.KK (AlgebraicClosure R.M) := R.ι.toAlgebra
  let _ : Algebra U'.KK (AlgebraicClosure R'.M) := R'.ι.toAlgebra
  have : IsAlgClosure U.KK (AlgebraicClosure R.M) := ⟨inferInstance, isAlgebraic_algebraicClosure_over_towerField R⟩
  have : IsAlgClosure U'.KK (AlgebraicClosure R'.M) := ⟨inferInstance, isAlgebraic_algebraicClosure_over_towerField R'⟩
  exact ⟨IsAlgClosure.equivOfEquiv _ _ e, IsAlgClosure.equivOfEquiv_algebraMap _ _ e⟩

theorem weightOne_conj_restrict (hV : IsOpen (V : Set G)) {w : G → ℂ_[p]} (H : HasWeightOneOn p T V w) (d : G) (h : ∀ v ∈ N, d⁻¹ * v * d ∈ V) :
    HasWeightOneOn p T N fun v => w (d⁻¹ * v * d) := by
  classical
  obtain ⟨h1, h2, B, h3⟩ := H
  obtain ⟨B0, h0⟩ := exists_finset_mem_openSubgroup_iff_fixes (ga_holds₂ (Qb p) G) T hV
  refine ⟨h1.comp (f := fun v => d⁻¹ * v * d) (by fun_prop) h, fun v hv v' hv' => ?_, B ∪ (B0 ∪ B0.image (T.af d)),
    fun σ τ κ o v hv => ?_⟩
  · rw [← h2 _ (h v hv) _ (h v' hv')]
    group
  have b0 : ∀ z ∈ B0, τ z = z := fun z hz => o.2.2 z (by simp [hz])
  have hu : d⁻¹ * κ d ∈ V := (h0 _).2 fun z hz => by
    have e := o.2.1 d z
    rw [b0 z hz, o.2.2 _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz)))] at e
    rw [map_mul, RingAut.mul_apply, ← e, ← RingAut.mul_apply, ← map_mul, inv_mul_cancel, map_one]
    rfl
  have hy : κ (d⁻¹ * v * d) ∈ V := (h0 _).2 fun z hz => by
    have e := o.2.1 (d⁻¹ * v * d) z
    rw [(h0 _).1 (h v hv) z hz, b0 z hz] at e
    exact e.symm
  have e : d⁻¹ * κ v * d * (d⁻¹ * κ d) = d⁻¹ * κ d * κ (d⁻¹ * v * d) := by
    simp only [map_mul, map_inv]
    group
  have hx : d⁻¹ * κ v * d ∈ V := (V.mul_mem_cancel_right hu).1 (e ▸ V.mul_mem hu hy)
  have e1 := h2 _ hx _ hu
  rw [e, h2 _ hu _ hy, h3 σ τ κ ⟨o.1, o.2.1, fun z hz => o.2.2 z (Finset.mem_union_left _ hz)⟩ _ (h v hv)] at e1
  show w _ = _ * _ • w _
  linear_combination -e1

def isFormOfHom (R : TowerInAlgebraicClosure₂ (towerRestrict T V hV)) (a : R.M) (w : G → ℂ_[p]) (y : T.KK) : Prop :=
  ∃ (h : ℕ) (c : Fin h → ℂ_[p]) (P : GaM R.M → Fin h → ℤ_[p]) (S : Finset (Place (Qb p) R.M)) (g : R.M),
    IsWeightOneUnramifiedHom p S c P ∧ HasAssociatedForm p c P g ∧ (∀ γ, w (R.π γ) = form c (P γ)) ∧ y = R.j (g / dx (Qb p) R.M a)

theorem isFormOfHom_eq_iff (p2 : p ≠ 2) {R : TowerInAlgebraicClosure₂ (towerRestrict T V hV)} {a : R.M} (ha : dx (Qb p) R.M a ≠ 0) {w w' y y'}
    (H : isFormOfHom R a w y) (H' : isFormOfHom R a w' y') : y = y' ↔ ∀ v ∈ V, w v = w' v := by
  obtain ⟨h, c, P, S, g, h1, h2, h3, rfl⟩ := H
  obtain ⟨h', c', P', S', g', k1, k2, k3, rfl⟩ := H'
  refine (R.j.toRingHom.injective.eq_iff.trans (div_left_inj' ha)).trans
    (((aFE_holds p R.M p2 S h c P h1).2 S' h' c' P' g g' k1 h2 k2).trans ⟨fun e v hv => ?_, fun e γ => ?_⟩)
  · obtain ⟨γ, hγ⟩ := R.surj ⟨v, hv⟩
    have := e γ
    rwa [← h3, ← k3, hγ] at this
  · rw [← h3, ← k3]
    exact e _ (R.π γ).2

theorem exists_form_of_weightOne (p2 : p ≠ 2) (hP : ProP p G) (hS : T.SmallAutomorphismsLiftToTowers p T ℚ_[p] (Tr p)) (R : TowerInAlgebraicClosure₂ (towerRestrict T V hV)) {h : ℕ} {c : Fin h → ℂ_[p]}
    {ab : G → Fin h → ℤ_[p]} (hab : ∀ i, IsHom p V fun v => ab v i) {w} (H : HasWeightOneOn p T V w) (e : ∀ v ∈ V, w v = form c (ab v)) :
    ∃ S g, IsWeightOneUnramifiedHom p S c (fun γ => ab (R.π γ)) ∧ HasAssociatedForm p c (fun γ => ab (R.π γ)) g := by
  have : CompactSpace V := isCompact_iff_compactSpace.1 (V.isClosed_of_isOpen hV).isCompact
  have h1 := (weight_iff_towerRestrict p hV T w).1 H
  rw [show (fun v : V => w v.1) = fun v : V => form c (ab v.1) from funext fun v => e _ v.2] at h1
  obtain ⟨S, hS⟩ := compactGroupFifthProperty_holds p V (proP_of_surjective_from_openSubgroup hP hV (MonoidHom.id V) continuous_id Function.surjective_id) _ _ R h (fun v => ab v.1) c
    (st_towerRestrict hV p hS) (fun i => ⟨(continuousOn_iff_continuous_domRestrict.1 (hab i).1).continuousOn,
      fun x _ y _ => (hab i).2 _ x.2 _ y.2⟩) h1
  obtain ⟨g, hg, -⟩ := (aFE_holds p R.M p2 S h c _ hS).1
  exact ⟨S, g, hS, hg⟩

theorem isFormOfHom_conj (R : TowerInAlgebraicClosure₂ (towerRestrict T V hV)) (R' : TowerInAlgebraicClosure₂ (towerRestrict T N hN)) {a : R.M} {a' : R'.M} (d : G) (h : ∀ v ∈ N, d⁻¹ * v * d ∈ V)
    (ha : (R'.j a' : T.KK) = T.af d (R.j a)) {w y} (H : isFormOfHom R a w y) : isFormOfHom R' a' (fun v => w (d⁻¹ * v * d)) (T.af d y) := by
  obtain ⟨n, c, P, S, g, h1, h2, h3, rfl⟩ := H
  have cj : ∀ v z, T.af v (T.af d z) = T.af d (T.af (d⁻¹ * v * d) z) := fun v z => by
    rw [← RingAut.mul_apply, ← RingAut.mul_apply, ← map_mul, ← map_mul]
    congr 2
    group
  let D : T.KK →ₐ[Qb p] T.KK := ⟨(T.af d).toRingHom, T.lin.1 d⟩
  let j : R.M →ₐ[Qb p] T.KK := R.j
  let j' : R'.M →ₐ[Qb p] T.KK := R'.j
  obtain ⟨f, hf⟩ := exists_algHom_factor_of_mem_fieldRange j' (D.comp j) fun m => (R'.fix _).2 fun v =>
    (cj v _).trans (congrArg (T.af d) ((R.fix _).1 ⟨m, rfl⟩ ⟨_, h _ v.2⟩))
  replace hf : ∀ m, (R'.j (f m) : T.KK) = T.af d (R.j m) := hf
  obtain rfl : a' = f a := R'.j.toRingHom.injective (ha.trans (hf a).symm)
  obtain ⟨Θ, hΘ⟩ := exists_algebraicClosure_ringEquiv_of_tower_equiv R R' (T.af d)
  replace hΘ : ∀ z : T.KK, Θ (R.ι z) = R'.ι (T.af d z) := hΘ
  have hm : ∀ z, Θ (algebraMap R.M _ z) = algebraMap R'.M _ (f z) := fun z => by
    rw [← R.ovr, ← R'.ovr, hf]
    exact hΘ _
  let t : GaM R'.M → GaM R.M := fun γ => AlgEquiv.ofRingEquiv (f := (Θ.trans γ.toRingEquiv).trans Θ.symm) fun m => by
    show Θ.symm (γ (Θ _)) = _
    rw [hm, γ.commutes, ← hm, Θ.symm_apply_apply]
  have ht : ∀ γ z, Θ (t γ z) = γ (Θ z) := fun γ z => Θ.apply_symm_apply _
  obtain ⟨n1, n2⟩ := padicFunctionFieldSecondProperty_holds p R'.M R.M f Θ t hm ht n c P
  obtain ⟨S', hS'⟩ := n1 S h1
  refine ⟨n, c, _, S', _, hS', n2 g h2, fun γ => (congrArg w ?_).trans (h3 (t γ)), ?_⟩
  · refine T.inj (RingEquiv.ext fun z => R.ι.injective (Θ.injective ?_))
    have e1 : R.ι (T.af (R.π (t γ)) z) = t γ (R.ι z) := R.eqv _ _
    have e2 : R'.ι (T.af (R'.π γ) (T.af d z)) = γ (R'.ι (T.af d z)) := R'.eqv _ _
    rw [e1, ht, hΘ, hΘ, ← e2, cj]
  · rw [← hf, dx_algHom_chain_rule f a, map_div₀ f]
    exact congrArg _ (mul_div_mul_right _ _ (differential_map_X_ne_zero f)).symm

theorem allWeightOneForms_of_homologyCoordinates (bas : allHomologyCoordinates) : allWeightOneForms := by
  classical
  intro p _ G _ _ _ _ _ _ r hF T hS
  have p2 := hF.1
  obtain ⟨R0⟩ := rep_ex T
  have lv : ∀ (V : Subgroup G) (hV : IsOpen (V : Set G)), ∃ (R : TowerInAlgebraicClosure₂ (towerRestrict T V hV)) (a : R.M),
      (R.j a : T.KK) = R0.j (xM p R0.M) ∧ dx (Qb p) R.M a ≠ 0 := fun V hV => by
    have : CompactSpace V := isCompact_iff_compactSpace.1 (V.isClosed_of_isOpen hV).isCompact
    obtain ⟨R⟩ := rep_ex (towerRestrict T V hV)
    let j : R.M →ₐ[Qb p] T.KK := R.j
    obtain ⟨f, hf⟩ := exists_algHom_factor_of_mem_fieldRange j R0.j fun m => (R.fix _).2 fun v => (R0.fix _).1 ⟨m, rfl⟩ v.1
    exact ⟨R, f _, hf _, differential_map_X_ne_zero f⟩
  choose R a ha hd using lv
  obtain ⟨δ, hδ⟩ : ∃ δ : Subgroup G → (G → ℂ_[p]) → T.KK, ∀ V hV w y, isFormOfHom (R V hV) (a V hV) w y → δ V w = y :=
    ⟨fun V w => Classical.epsilon fun y => ∃ hV, isFormOfHom (R V hV) (a V hV) w y, fun V hV w y H => by
      obtain ⟨_, H'⟩ := Classical.epsilon_spec (p := fun y => ∃ hV, isFormOfHom (R V hV) (a V hV) w y) ⟨y, hV, H⟩
      exact (isFormOfHom_eq_iff p2 (hd V hV) H' H).2 fun _ _ => rfl⟩
  refine ⟨δ, fun V hV => ⟨fun w hw => ?_, towerRestrict T V hV, AlgHom.id (Qb p) T.KK, R V hV, (R V hV).j (dx (Qb p) _ (a V hV))⁻¹,
    ⟨fun _ _ => rfl, fun y => ⟨fun _ v hv => by rw [show v = 1 from hv]; simp, fun _ => ⟨y, rfl⟩⟩⟩,
    (map_ne_zero _).2 (inv_ne_zero (hd V hV)), fun h c ab hab hw => ?_⟩⟩
  · obtain ⟨e, ab, -, hab, -, -, b, -⟩ := bas p G r hF V hV
    obtain ⟨S, g, h1, h2⟩ := exists_form_of_weightOne p2 hF.2.1 hS (R V hV) hab hw (b w hw.1 hw.2.1)
    have h3 := fun γ => b w hw.1 hw.2.1 _ ((R V hV).π γ).2
    have H : isFormOfHom (R V hV) (a V hV) w _ := ⟨_, _, _, S, g, h1, h2, h3, rfl⟩
    rw [hδ V hV w _ H]
    refine ⟨((ga_holds₂ (Qb p) G T).1 V _).2 fun d hd => ((R V hV).fix _).1 ⟨_, rfl⟩ ⟨d, hd⟩,
      isFormOfHom_eq_iff p2 (hd V hV) H (w' := fun _ => 0) ⟨_, _, _, S, _, Ch_add_mul (-1) h1 h1, Fm_add_smul (-1) h2 h2, fun γ => ?_, ?_⟩,
      fun w' s hw' => ?_, fun N d hN h => ⟨weightOne_conj_restrict hV hw d h, hδ N hN _ _ (isFormOfHom_conj _ _ d h ?_ H)⟩⟩
    · rw [form_add_mul]
      simp
    · rw [neg_one_smul, add_neg_cancel, zero_div]
      exact (map_zero _).symm
    · obtain ⟨S', g', k1, k2⟩ := exists_form_of_weightOne p2 hF.2.1 hS (R V hV) hab hw' (b w' hw'.1 hw'.2.1)
      have k3 := fun γ => b w' hw'.1 hw'.2.1 _ ((R V hV).π γ).2
      rw [hδ V hV w' _ ⟨_, _, _, S', g', k1, k2, k3, rfl⟩]
      refine hδ V hV _ _ ⟨_, _, _, S, _, Ch_add_mul s h1 k1, Fm_add_smul s h2 k2, fun γ => ?_, ?_⟩
      · rw [form_add_mul, ← h3, ← k3]
      · rw [add_div, smul_div_assoc, map_add, map_smul]
        rfl
    · rw [ha, ha]
      exact ((R0.fix _).1 ⟨_, rfl⟩ d).symm
  · obtain ⟨S, g, h1, h2⟩ := exists_form_of_weightOne p2 hF.2.1 hS (R V hV) hab hw fun _ _ => rfl
    refine ⟨g, h2, (hδ V hV _ _ ⟨_, _, _, S, g, h1, h2, fun _ => rfl, rfl⟩).trans ?_⟩
    rw [div_eq_mul_inv, map_mul]
    rfl

example (r : ℕ) : (∀ T : BranchedGaloisCover (Qb p) G, T.SmallAutomorphismsLiftToTowers p T ℚ_[p] (fun _ _ => True) → Fr p G r → ∃ δ : Subgroup G → (G → ℂ_[p]) → T.KK,
    (∀ (U : OpenSubgroup G) w, HasWeightOneOn p T U w → ∀ d ∈ U, T.af d (δ U w) = δ U w) ∧
    (∀ (U : OpenSubgroup G) w, HasWeightOneOn p T U w → (δ U w ≠ 0 ↔ ∃ v ∈ U, w v ≠ 0)) ∧
    (∀ (U : OpenSubgroup G) (s : Qb p) w w', HasWeightOneOn p T U w → HasWeightOneOn p T U w' →
      δ U (w + algebraMap (Qb p) ℂ_[p] s • w') = δ U w + algebraMap (Qb p) T.KK s * δ U w') ∧
    (∀ (U U' : OpenSubgroup G) (d : G) w, (∀ v ∈ U', d⁻¹ * v * d ∈ U) → HasWeightOneOn p T U w → HasWeightOneOn p T U' fun v => w (d⁻¹ * v * d)) ∧
    (∀ (U U' : OpenSubgroup G) (d : G) w, (∀ v ∈ U', d⁻¹ * v * d ∈ U) → HasWeightOneOn p T U w →
      T.af d (δ U w) = δ U' fun v => w (d⁻¹ * v * d)) ∧
    ∀ U : OpenSubgroup G, ∃ (u : T.KKˣ) (T1 : BranchedGaloisCover (Qb p) U.toSubgroup) (R : TowerInAlgebraicClosure₂ T1) (i : T1.KK →ₐ[Qb p] T.KK), Function.Surjective i ∧
      (∀ v z, i (T1.af v z) = T.af v (i z)) ∧ ∀ h (ab : G → Fin h → ℤ_[p]) (c : Fin h → ℂ_[p]), HasWeightOneOn p T U (form c ∘ ab) →
        (∀ i, IsHom p U.toSubgroup fun v => ab v i) → ∃ g, δ U (form c ∘ ab) = i (R.j g) * u ∧ HasAssociatedForm p c (fun γ => ab (R.π γ)) g) ↔
    DL p G r := by
  constructor
  · intro H hF T hS
    obtain ⟨δ, h1, h2, h3, h4, h5, h6⟩ := H T hS hF
    refine ⟨δ, fun V hV => ⟨fun w hw => ⟨((ga_holds₂ (Qb p) G T).1 V _).2 (h1 ⟨V, hV⟩ w hw), ?_, fun w' s hw' => ?_,
      fun N d hN h => ⟨h4 ⟨V, hV⟩ ⟨N, hN⟩ d w h hw, (h5 ⟨V, hV⟩ ⟨N, hN⟩ d w h hw).symm⟩⟩, ?_⟩⟩
    · have := (h2 ⟨V, hV⟩ w hw).not
      push Not at this
      exact this
    · rw [Algebra.smul_def]
      exact h3 ⟨V, hV⟩ s w w' hw hw'
    · obtain ⟨u, T1, R, i, k1, k2, k3⟩ := h6 ⟨V, hV⟩
      exact ⟨T1, i, R, u, ⟨k2, fun y => ⟨fun _ v hv => by rw [show v = 1 from hv]; simp, fun _ => k1 y⟩⟩, u.ne_zero,
        fun h c ab a b => (k3 h ab c b a).imp fun _ => And.symm⟩
  · intro H T hS hF
    obtain ⟨δ, h⟩ := H hF T hS
    refine ⟨δ, fun U w hw => ((ga_holds₂ (Qb p) G T).1 U _).1 ((h U U.isOpen).1 w hw).1, fun U w hw => ?_, fun U s w w' hw hw' => ?_,
      fun U U' d w e hw => (((h U U.isOpen).1 w hw).2.2.2 U' d U'.isOpen e).1,
      fun U U' d w e hw => (((h U U.isOpen).1 w hw).2.2.2 U' d U'.isOpen e).2.symm, fun U => ?_⟩
    · have := ((h U U.isOpen).1 w hw).2.1.not
      push Not at this
      exact this
    · rw [← Algebra.smul_def]
      exact ((h U U.isOpen).1 w hw).2.2.1 w' s hw'
    · obtain ⟨T1, i, R, u, ⟨k1, k2⟩, k3, k4⟩ := (h U U.isOpen).2
      exact ⟨Units.mk0 u k3, T1, R, i, fun y => (k2 y).2 fun v hv => by rw [show v = 1 from hv]; simp, k1,
        fun h ab c a b => (k4 h c ab b a).imp fun _ => And.symm⟩
end ProPGrothendieck.FreeGroupTowers
