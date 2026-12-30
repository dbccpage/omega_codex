import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.Weights.PairingOfForms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.FiniteOrbits.FrattiniQuotient

noncomputable section
namespace ProPGrothendieck.SO.F
open Filter Topology Matrix Module ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.SO.C ProPGrothendieck.SO.U
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup Ac)
open ProPGrothendieck.SurfaceGroupOuterActions (bc Fam IsNaturalTensorDerivation)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {Z : Ac Y}
set_option maxHeartbeats 400000 in
theorem cocycle_weight_zero_vanishes_on_inertia {𝓦 : Set (Subgroup Z.E)} {Θ : Fam p Z.E} (sw : IsInertiaFamily 𝓦 Θ) {U O : Subgroup Y.Q} (oU : IsOpen (U : Set Y.Q)) (o : IsOpenCharacteristicSubgroup O) (le : O ≤ U) (P : OpenSubgroup Z.E) (c : P → U) (M : Submodule ℚ_[p] (Y.Q → ℚ_[p]))
    (hM : ∀ l ∈ M, IsZeroExtendedHom U (algebraMap _ ℂ_[p] ∘ l) ∧ Continuous (l <| c ·) ∧ ∀ g : P, l ∘ Z.κ g ∈ M ∧ (∀ g', l (c (g * g')) = l (c g) + l (Z.κ g (c g'))) ∧ ∀ q ∈ U, Z.κ g = MulAut.conj q → l (c g) = 0)
    {m : ℕ} {σ : Z.E →* Matrix (Fin m) (Fin m) ℚ_[p]} {φ : Fin m → Y.Q → ℚ_[p]} (cσ : Continuous σ) (li : LinearIndependent ℚ_[p] φ) (ac : ∀ e (x : _ → ℂ_[p]), lgF φ (bc (σ e⁻¹) *ᵥ x) = lgF φ x ∘ Z.κ e)
    (rg : ∀ l ∈ M, ∃ x, lgF φ x = Set.indicator O (algebraMap _ ℂ_[p] ∘ l)) (a : IsNilpotent (Θ _ σ)) (b : ∀ n, IsNilpotent (Θ (Fin n) 1)) : HoldsNearIdentityInKernel 𝓦 fun e => ∀ g : P, g.1 = e⁻¹ → ∀ l ∈ M, l (c g) = 0 := by
  classical
  have ai := (algebraMap ℚ_[p] ℂ_[p]).injective
  have ck : ∀ e, Continuous (Z.κ e) := fun e => (k_con Z).comp (.prodMk_right e)
  let V : Submodule ℚ_[p] (Z.E × Option Y.Q → ℚ_[p]) := ⟨⟨⟨{F | ∀ x, (fun y => F (x, some y)) ∈ M ∧ (∀ z ∈ Z.κ.ker, ∀ t, F (x * z, t) = F (x, t)) ∧ ∀ u : P, (∀ y, F (x * u, some y) = F (x, some (Z.κ u y))) ∧ F (x * u, none) = F (x, none) + F (x, some (c u))},
    fun a b x => ⟨add_mem (a x).1 (b x).1, fun z m t => by simp [(a x).2.1 z m, (b x).2.1 z m], fun u => by simp [(a x).2.2 u, (b x).2.2 u, add_add_add_comm]⟩⟩, fun x => ⟨zero_mem _, by simp⟩⟩,
    fun r F a x => ⟨M.smul_mem r (a x).1, fun z m t => by simp [(a x).2.1 z m], fun u => by simp [(a x).2.2 u, mul_add]⟩⟩
  obtain ⟨J, _, _, L, x, bs⟩ := exists_bs_of_isOpen (p := p) oU
  have := P.toSubgroup.quotient_finite_of_isOpen P.isOpen
  have : Module.Finite ℚ_[p] V := .of_injective (LinearMap.funLeft ℚ_[p] ℚ_[p] (fun t : (Z.E ⧸ P.toSubgroup) × Option J => (t.1.out, t.2.map x)) ∘ₗ V.subtype) ((injective_iff_map_eq_zero _).2 fun F z => Subtype.ext (funext fun ⟨e, t⟩ => by
    obtain ⟨u, h⟩ := QuotientGroup.mk_out_eq_mul P.toSubgroup e
    have z1 : ∀ y, F.1 (e * u, some y) = 0 := fun y => ai (((bs.2 _ (hM _ (F.2 _).1).1 y).trans (Finset.sum_eq_zero fun i _ => by
      rw [← h, Function.comp_apply, show F.1 (_, some (x i)) = 0 from congrFun z (e, some i), map_zero, mul_zero])).trans (map_zero _).symm)
    have z2 : F.1 (e * u, none) = 0 := h ▸ congrFun z (e, none)
    have := (F.2 (e * u)).2.2 u⁻¹
    simp only [z1, z2, InvMemClass.coe_inv, mul_inv_cancel_right, add_zero] at this
    cases t
    exacts [this.2, this.1 _]))
  have cF : ∀ (F : V) t, Continuous fun e => F.1 (e, t) := fun F t => continuous_iff_continuousAt.2 fun e => by
    have em : IsOpenEmbedding fun u : P => e * u := (Homeomorph.mulLeft e).isOpenEmbedding.comp P.isOpen.isOpenEmbedding_subtypeVal
    rw [show e = e * (1 : P) by simp]
    refine em.continuousAt_iff.1 (Continuous.continuousAt ?_)
    have h := hM _ (F.2 e).1
    cases t with
    | none => exact (continuous_const.add h.2.1).congr fun u => ((F.2 e).2.2 u).2.symm
    | some y => exact (((algebraMap_isometry ℚ_[p] ℂ_[p]).isEmbedding.continuous_iff.2 h.1.1).comp ((k_con Z).comp (continuous_subtype_val.prodMk continuous_const))).congr fun u => (((F.2 e).2.2 u).1 y).symm
  let β := finBasis ℚ_[p] V
  let r : Z.E →* End ℚ_[p] V := ⟨⟨fun e => (LinearMap.funLeft _ _ fun t => (e⁻¹ * t.1, t.2)).restrict fun F m x => by simpa [LinearMap.funLeft_apply, mul_assoc] using m (e⁻¹ * x), by ext; simp [LinearMap.funLeft_apply]⟩,
    fun _ _ => by ext; simp [LinearMap.funLeft_apply, mul_assoc]⟩
  have ra : ∀ e (F : V) x t, (r e F).1 (x, t) = F.1 (x * (x⁻¹ * e⁻¹ * x), t) := fun e F x t => congrArg (fun z => F.1 (z, t)) (show e⁻¹ * x = _ by group)
  let ρ := (LinearMap.toMatrixAlgEquiv β).toMonoidHom.comp r
  have cρ : Continuous ρ := continuous_matrix fun u v => (MarkedExtensions₂.B.continuous_dual_apply_of_pointwise V (r · (β v)) (fun y => (cF (β v) y.2).comp (continuous_inv.mul continuous_const)) (β.coord u)).congr fun e => (LinearMap.toMatrixAlgEquiv_apply β (r e) u v).symm
  have ρa : ∀ e F, ρ e *ᵥ β.equivFun F = β.equivFun (r e F) := fun e F => LinearMap.toMatrix_mulVec_repr β β (r e) F
  have ρ1 : ∀ e, ρ e = 1 ↔ r e = 1 := fun e => map_eq_one_iff _ (LinearMap.toMatrixAlgEquiv β).injective
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one P.isOpen P.one_mem
  have nP : ∀ e ∈ N, ∀ x, x⁻¹ * e⁻¹ * x ∈ P := fun e m x => hN (N.isNormal'.conj_mem' _ (inv_mem m) x)
  obtain ⟨R, hR⟩ : ∃ R : (Fin m → ℚ_[p]) →ₗ[ℚ_[p]] Y.Q → ℂ_[p], ∀ w, R w = lgF φ (algebraMap ℚ_[p] ℂ_[p] ∘ w) := ⟨(lgF φ).restrictScalars ℚ_[p] ∘ₗ (Algebra.linearMap ℚ_[p] ℂ_[p]).compLeft _, fun _ => rfl⟩
  have Ri : Function.Injective R := (injective_iff_map_eq_zero _).2 fun w z => funext fun i => ai ((congrFun (eq_zero_of_scalarCombination_eq_zero φ li ((hR w).symm.trans z)) i).trans (map_zero _).symm)
  have Rσ : ∀ e w, R (σ e⁻¹ *ᵥ w) = R w ∘ Z.κ e := fun e w => by
    rw [hR, hR, ← ac]
    exact congrArg (lgF φ) (funext fun i => RingHom.map_mulVec (algebraMap ℚ_[p] ℂ_[p]) (σ e⁻¹) w i)
  obtain ⟨τ, hτ⟩ := Projective.exists_dual_eq_one ℚ_[p] (one_ne_zero (α := ℂ_[p]))
  have : ∀ g, ∃ A : Matrix (Fin m) (Fin (finrank ℚ_[p] V)) ℚ_[p], ∀ F : V, R (A *ᵥ β.equivFun F) = Set.indicator O (algebraMap _ ℂ_[p] ∘ fun y => F.1 (g, some y)) := fun g => by
    let Φ : V →ₗ[ℚ_[p]] Y.Q → ℂ_[p] := ⟨⟨fun F => Set.indicator O (algebraMap _ ℂ_[p] ∘ fun y => F.1 (g, some y)), fun _ _ => funext fun y => by by_cases h : y ∈ O <;> simp [h]⟩,
      fun _ _ => funext fun y => by by_cases h : y ∈ O <;> simp [h, Algebra.smul_def]⟩
    have : ∀ F, Φ F ∈ LinearMap.range R := fun F => (rg _ (F.2 g).1).elim fun z e => ⟨τ ∘ z, funext fun y => by
      have : R (τ ∘ z) y = algebraMap _ _ (τ (lgF φ z y)) := by simp [hR, scalarCombination_apply, mul_comm (z _), dual_apply_algebraMap_mul, mul_comm (algebraMap _ ℂ_[p] (τ _))]
      rw [this, e]
      by_cases h : y ∈ O
      · simpa [h, Φ, hτ] using dual_apply_algebraMap_mul τ (F.1 (g, some y)) 1
      · simp [h, Φ]⟩
    obtain ⟨A, e⟩ := toLin'.surjective ((LinearEquiv.ofInjective R Ri).symm.toLinearMap ∘ₗ Φ.codRestrict _ this ∘ₗ β.equivFun.symm.toLinearMap)
    exact ⟨A, fun F => by rw [← toLin'_apply, e]; simp; rfl⟩
  choose A hA using this
  have nl := isNilpotent_family_of_isNilpotent sw.2.1 cρ cσ (fun g => σ g * A g) ((N.isOpen.eventually_mem N.one_mem).mono fun e u => ⟨fun g => toLin'.injective (LinearMap.ext (β.equivFun.surjective.forall.2 fun F => Ri ?_)), β.equivFun.surjective.forall.2 fun F z => ?_⟩) a (b _)
  rotate_left
  · simp only [toLin'_apply, ← mulVec_mulVec]
    rw [ρa, ← inv_inv g, ← inv_inv e, Rσ, Rσ, Rσ, hA, hA, inv_inv, inv_inv]
    funext y
    have := ((F.2 g).2.2 ⟨_, nP e u g⟩).1
    by_cases h : y ∈ O
    · simp [(Ke_of_Cr o (ck _)).2, h, ra, this, -map_inv, ← MulAut.mul_apply, ← map_mul]
    · simp [(Ke_of_Cr o (ck _)).2, h, -map_inv]
  · have z' : ∀ g y, F.1 (g, some y) = 0 := fun g y => ai ((congrFun ((Ho_indicator_and_eq_zero_of_restrict (hM _ (F.2 g).1).1 o.1 le).2 fun y h => by
      have := hA g F
      rw [show A g *ᵥ β.equivFun F = 0 by rw [← one_mulVec (A g *ᵥ _), ← map_one σ, ← inv_mul_cancel g, map_mul, ← mulVec_mulVec, mulVec_mulVec _ (σ g), z g, mulVec_zero], map_zero] at this
      simpa [h] using (congrFun this y).symm) y).trans (map_zero _).symm)
    rw [ρa]
    refine congrArg _ (Subtype.ext (funext fun ⟨x, t⟩ => ?_))
    cases t
    exacts [(ra ..).trans (((F.2 x).2.2 ⟨_, nP e u x⟩).2.trans (by rw [z', add_zero])), (z' _ _).trans (z' _ _).symm]
  refine fun I i => ((sw.2.2.2 _ ρ ⟨cρ, fun e m => (ρ1 e).2 (LinearMap.ext fun F => Subtype.ext (funext fun ⟨x, t⟩ => (ra ..).trans ((F.2 x).2.1 _ (Z.κ.normal_ker.conj_mem' _ (inv_mem m) x) t))),
    (((N.isOpen.preimage Z.con.1).inter o.1).eventually_mem ⟨show Z.j 1 ∈ N by rw [map_one]; exact N.one_mem, O.one_mem⟩).mono fun q m => (ρ1 _).2 (LinearMap.ext fun F => Subtype.ext (funext fun ⟨x, t⟩ => (ra ..).trans ?_))⟩).2.2 nl I i).mono
    fun e h u v g w l s => ?_
  · have k : Z.κ (x⁻¹ * (Z.j q)⁻¹ * x) = MulAut.conj (Z.κ x⁻¹ q⁻¹) := by rw [← k_j Z, (Z.inn _ _).1, inv_inv, map_inv Z.j]
    have mu := le (o.2 _ (ck x⁻¹) _ (inv_mem m.2))
    have h := hM _ (F.2 x).1
    have := (F.2 x).2.2 ⟨_, nP _ m.1 x⟩
    cases t with
    | none => exact this.2.trans (by rw [show F.1 (x, some (c _)) = 0 from (h.2.2 _).2.2 _ mu k, add_zero]; rfl)
    | some y => exact (this.1 y).trans (ai (by rw [k]; exact congrFun (form_comp_conj h.1 mu) y))
  have wd : ∀ l ∈ M, ∀ u v : P, Z.κ u = Z.κ v → l (c u) = l (c v) := fun l s u v e => by
    have h := (hM l s).2.2 u
    rw [← mul_inv_cancel_left u v, h.2.1, show l (Z.κ u (c _)) = 0 from ((hM _ h.1).2.2 _).2.2 1 (one_mem _) (by simp [e]), add_zero]
  let F (t : Z.E × Option Y.Q) : ℚ_[p] := if h : ∃ u : P, Z.κ u = Z.κ t.1 then t.2.elim (l (c h.choose)) fun y => l (Z.κ t.1 y) else 0
  have f1 : ∀ x (u : P) t, Z.κ u = Z.κ x → F (x, t) = t.elim (l (c u)) fun y => l (Z.κ u y) := fun x u t e => by
    have h : ∃ u : P, Z.κ u = Z.κ x := ⟨u, e⟩
    rw [show F (x, t) = _ from dif_pos h, wd l s _ u (h.choose_spec.trans e.symm), e]
  have fV : F ∈ V := fun x => by
    by_cases h : ∃ u : P, Z.κ u = Z.κ x
    · obtain ⟨u, e⟩ := h
      refine ⟨funext (fun y => f1 x u (some y) e) ▸ ((hM l s).2.2 u).1, fun z m t => by rw [f1 x u t e, f1 _ u t (by rw [map_mul, show Z.κ z = 1 from m, mul_one, e])], fun v => ?_⟩
      have e' : Z.κ (u * v : P) = Z.κ (x * v) := by simp [e]
      simp [f1 x u _ e, f1 _ _ _ e', ((hM l s).2.2 u).2.1]
    have z : ∀ (v : P) y t, Z.κ y = Z.κ v → F (x * y, t) = 0 := fun v y t e => dif_neg fun ⟨u, e'⟩ => h ⟨u * v⁻¹, by simp [e', e]⟩
    have z1 : ∀ t, F (x, t) = 0 := fun t => dif_neg h
    exact ⟨funext (fun y => z1 (some y)) ▸ zero_mem M, fun y m t => (z 1 y t (by simpa using m)).trans (z1 t).symm, fun v => by simp [z v _ _ rfl, z1]⟩
  have := congrFun (congrArg Subtype.val (LinearMap.congr_fun ((ρ1 e).1 (h u v)) ⟨F, fV⟩)) (1, none)
  rw [ra] at this
  exact (f1 _ g none (by simp [w])).symm.trans (this.trans ((f1 1 1 none rfl).trans (((hM l s).2.2 1).2.2 1 (one_mem _) (by simp))))
theorem isForm_smul_sub {U : Subgroup Y.Q} {l m : Y.Q → ℂ_[p]} (a : IsZeroExtendedHom U l) (b : IsZeroExtendedHom U m) (c : ℂ_[p]) : IsZeroExtendedHom U (c • l - m) := Ho_of_mem_span (sub_mem (Submodule.smul_mem _ c (Submodule.subset_span a)) (Submodule.subset_span b))
theorem form_comp_sub {U : Subgroup Y.Q} {l : Y.Q → ℂ_[p]} (a : IsZeroExtendedHom U l) {k : MulAut Y.Q} (c : Continuous k) (e : IsOpenInvariant k U) : IsZeroExtendedHom U (l ∘ k - l) := by simpa using isForm_smul_sub (isForm_comp_of_isOpenInvariant a c e) a 1
theorem form_mul_inv₂ {U : Subgroup Y.Q} {l : Y.Q → ℂ_[p]} (a : IsZeroExtendedHom U l) {x y} (m : x ∈ U) (n : y ∈ U) : l (x * y⁻¹) = l x - l y := eq_sub_of_add_eq (by rw [← a.2.2 _ (mul_mem m (inv_mem n)) y n, inv_mul_cancel_right])
theorem indicator_comp_sub_eq {O : Subgroup Y.Q} {k : MulAut Y.Q} (e : IsOpenInvariant k O) (l : Y.Q → ℂ_[p]) : Set.indicator O (l ∘ k - l) = Set.indicator O l ∘ k - Set.indicator O l := funext fun y => by by_cases h : y ∈ O <;> simp [h, e.2]
theorem exists_lg_of_le {U O : Subgroup Y.Q} (le : O ≤ U) {k : MulAut Y.Q} (c : Continuous k) (e : IsOpenInvariant k U) (e' : IsOpenInvariant k O) (h : ∃ N, IsUnipotentLogarithm O k N) : ∃ N, IsUnipotentLogarithm U k N := by
  obtain ⟨_, m, h, -⟩ := h
  have : ∀ (m : ℕ) l, IsZeroExtendedHom U l → ((pb k - 1) ^ m) (Set.indicator O l) = 0 → ((pb k - 1) ^ m) l = 0 := fun m => by
    induction m with
    | zero => exact fun l a z => (Ho_indicator_and_eq_zero_of_restrict a e'.1 le).2 fun y o => by simpa [o] using congrFun z y
    | succ m i => exact fun l a z => i (l ∘ k - l) (form_comp_sub a c e) (by rw [indicator_comp_sub_eq e']; exact z)
  exact ⟨_, m, fun l a => this m l a (h _ (Ho_indicator_and_eq_zero_of_restrict a e'.1 le).1), rfl⟩
theorem form_apply_eq_of_pow_apply_eq {U : Subgroup Y.Q} {k : MulAut Y.Q} (c : Continuous k) (e : IsOpenInvariant k U) (h : ∃ N, IsUnipotentLogarithm U k N) {n : ℕ} (n0 : n ≠ 0) {y} (f : ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → l ((k ^ n) y) = l y) (l : Y.Q → ℂ_[p]) (a : IsZeroExtendedHom U l) : l (k y) = l y := by
  obtain ⟨_, m, h, -⟩ := h
  let A : End ℂ_[p] (Submodule.span ℂ_[p] {l : Y.Q → ℂ_[p] | IsZeroExtendedHom U l}) := (pb k).restrict fun l o => Submodule.subset_span (isForm_comp_of_isOpenInvariant (Ho_of_mem_span o) c e)
  have co : ∀ (B : End ℂ_[p] (Submodule.span ℂ_[p] {l : Y.Q → ℂ_[p] | IsZeroExtendedHom U l})) (T : End ℂ_[p] (Y.Q → ℂ_[p])), (∀ x, (B x).1 = T x) → ∀ (i : ℕ) x, ((B ^ i) x).1 = (T ^ i) x := fun B T o i x => by
    rw [End.pow_apply, End.pow_apply]; exact Function.Semiconj.iterate_right (f := Subtype.val) o i x
  obtain ⟨x, o⟩ := ((End.isUnit_iff _).1 (isUnit_geom_sum_of_unipotent (p := p) (A := A) ⟨m, LinearMap.ext fun x => Subtype.ext ((co _ _ (fun _ => rfl) m x).trans (h _ (Ho_of_mem_span x.2)))⟩ n0)).2 ⟨l, Submodule.subset_span a⟩
  have := congrFun (congrArg Subtype.val (LinearMap.congr_fun (mul_geom_sum A n) x)) y
  rw [End.mul_apply, o, LinearMap.sub_apply (A ^ n), Submodule.coe_sub, co A (pb k) (fun _ => rfl), pb_pow₂] at this
  exact sub_eq_zero.1 (this.trans (sub_eq_zero.2 (f _ (Ho_of_mem_span x.2))))
set_option maxHeartbeats 600000 in
theorem inertiaLogKernelRoots_of_inertiaWeightOne (sg : InertiaGeneralElement) (vu : InertiaLongWordsVanish) (wc : InertiaWeightOne) (rt : UnipotentRoots) (t0 : T0) (tr : RootDifferencesExtendToCocycles) : InertiaLogKernelRoots := by
  intro p _ Y Z 𝓦 Θ h2 sw so mo
  rintro _ ⟨I₀, i₀, e₀, m₀, p₀, rfl⟩ U oU
  have ai := (algebraMap ℚ_[p] ℂ_[p]).injective
  have ck : ∀ e, Continuous (Z.κ e) := fun e => (k_con Z).comp (.prodMk_right e)
  obtain ⟨O, o, le⟩ := exists_Cr_subset_of_isOpen Y oU U.one_mem
  replace le : O ≤ U := le
  have vu' := (vu p Y Z 𝓦 Θ h2 sw so).2
  obtain ⟨P₀, pc, pu⟩ := vu' O o
  obtain ⟨U₀, u₀⟩ := exists_open_trivial_on_frattini_mod_inner Z
  obtain ⟨P, hP⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 (inter_mem (inter_mem P₀.toOpenSubgroup.mem_nhds_one U₀.mem_nhds_one) (isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : Z.E))
    (P := fun e q => Z.κ e q * q⁻¹ ∈ O) fun q _ => (((k_con Z).mul continuous_snd.inv).tendsto' _ 1 (by simp)).eventually_mem (o.1.mem_nhds O.one_mem))))
  replace hP := fun e m => interior_subset (@hP e m)
  have sm : ∀ e ∈ P, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (Z.κ e) := fun e m => by simpa using u₀ 1 e (hP e m).1.2
  have ke : ∀ e ∈ P, IsOpenInvariant (Z.κ e) U := fun e m => ⟨oU, fun y => by rw [← U.mul_mem_cancel_left (y := y) (le ((hP e m).2 y trivial)), inv_mul_cancel_right]⟩
  have ko := fun e => Ke_of_Cr o (ck e)
  have := P.toSubgroup.quotient_finite_of_isOpen P.isOpen
  let S : Set Z.E := {e | e ∈ P.toSubgroup ∧ Z.pr e = 1 ∧ ∃ I ∈ 𝓦, e ∈ I}
  have sC : ∀ g, ∀ e ∈ S, g * e * g⁻¹ ∈ S := fun g e ⟨a, b, I, c, d⟩ => ⟨P.isNormal'.conj_mem e a g, by simp [b], _, (sw.2.2.1 I c).2.2.1 g, e, d, rfl⟩
  have sD : ∀ e ∈ S, Z.κ e ∈ GeometricInertiaUnion 𝓦 := fun e ⟨_, b, I, c, d⟩ => ⟨I, c, e, d, b, rfl⟩
  have sP : ∀ I ∈ 𝓦, ∀ e ∈ I, Z.pr e = 1 → e ^ P.toSubgroup.index ∈ S := fun I a e b c => ⟨P.toSubgroup.pow_index_mem e, by simp [c], I, a, pow_mem b _⟩
  have dl : ∀ T : Subgroup Z.E, IsClosed (T : Set Z.E) → S ⊆ T → GeometricInertiaClosure 𝓦 P ≤ T := fun T c l => Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le T).2 l) c
  have sd : ∀ e ∈ S, e ∈ GeometricInertiaClosure 𝓦 P.toSubgroup := fun e m => Subgroup.le_topologicalClosure _ (Subgroup.subset_closure m)
  have dP := dl _ P.isClosed fun _ m => m.1
  have lO : ∀ e ∈ GeometricInertiaClosure 𝓦 P.toSubgroup, ∃ N, IsUnipotentLogarithm O (Z.κ e) N := fun e m => ((pu 1).2.2.2.1 _ ⟨e, dl (GeometricInertiaClosure 𝓦 P₀) (Subgroup.isClosed_topologicalClosure _) (fun e m => Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨(hP e m.1).1.1, m.2⟩)) m, rfl⟩).2
  have lU : ∀ e ∈ GeometricInertiaClosure 𝓦 P.toSubgroup, ∃ N, IsUnipotentLogarithm U (Z.κ e) N := fun e m => exists_lg_of_le le (ck e) (ke e (dP m)) (ko e) (lO e m)
  have mB : ∀ y, y ∈ LogarithmCommonKernel (GeometricInertiaUnion 𝓦) U ↔ y ∈ U ∧ ∀ e ∈ S, ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → (l ∘ Z.κ e - l) y = 0 := by
    let B : Subgroup Y.Q := ⟨⟨⟨{y | y ∈ U ∧ ∀ e ∈ S, ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → (l ∘ Z.κ e - l) y = 0}, fun a b => ⟨mul_mem a.1 b.1, fun e m l h => by rw [(form_comp_sub h (ck e) (ke e m.1)).2.2 _ a.1 _ b.1, a.2 e m l h, b.2 e m l h, add_zero]⟩⟩,
      one_mem _, by simp⟩, fun {y} a => ⟨inv_mem a.1, fun e m l h => by simpa [a.2 e m l h, -Pi.sub_apply, show (l ∘ Z.κ e - l) 1 = 0 by simp] using form_mul_inv₂ (form_comp_sub h (ck e) (ke e m.1)) (one_mem _) a.1⟩⟩
    refine SetLike.ext_iff.1 ((congrArg Subgroup.closure (Set.ext fun y => and_congr_right fun m => ⟨fun h e a l b => ?_, ?_⟩)).trans B.closure_eq)
    · obtain ⟨n, n0, -, f⟩ := h _ (sD e a)
      exact sub_eq_zero.2 (form_apply_eq_of_pow_apply_eq (ck e) (ke e a.1) (lU e (sd e a)) n0 f l b)
    rintro h _ ⟨I, a, e, b, c, rfl⟩
    have s := sP I a e b c
    refine ⟨_, P.toSubgroup.index_ne_zero_of_finite, ?_, fun l d => map_pow Z.κ e _ ▸ sub_eq_zero.1 (h _ s l d)⟩
    rw [← map_pow]
    exact Subgroup.ext fun y => Subgroup.mem_map_equiv.trans ((ke _ s.1).inv.2 y)
  generalize LogarithmCommonKernel (GeometricInertiaUnion 𝓦) U = B at mB ⊢
  have cB : IsClosed (B : Set Y.Q) := isClosed_of_closure_subset fun y m => (mB y).2 ⟨closure_minimal (fun y a => ((mB y).1 a).1) (U.isClosed_of_isOpen oU) m, fun e a l b =>
    closure_minimal (t := {y | (l ∘ Z.κ e - l) y = 0}) (fun y c => ((mB y).1 c).2 e a l b) (isClosed_eq (form_comp_sub b (ck e) (ke e a.1)).1 continuous_const) m⟩
  have st : SO.U.IsSaturatedLatticePreimage U B := fun y => ⟨fun m => ⟨((mB y).1 m).1, fun l _ h => h y m⟩, fun h => (mB y).2 ⟨h.1, fun e a l b => h.2 _ (form_comp_sub b (ck e) (ke e a.1)) fun y c => ((mB y).1 c).2 e a l b⟩⟩
  have pB : ∀ g ∈ P, ∀ y ∈ B, Z.κ g y ∈ B := fun g a y m => (mB _).2 ⟨((ke g a).2 y).2 ((mB y).1 m).1, fun e b l c => by simpa using ((mB y).1 m).2 _ (sC g⁻¹ e b) _ (isForm_comp_of_isOpenInvariant c (ck g) (ke g a))⟩
  have du : ∀ s ∈ I₀, ¬ IsOfFinOrder (ch s) → _ := fun s a b => iterate_lg_comp_sub_eq_zero h2 o ((sw.2.2.1 _ i₀).2.2.2.1 s a).1 ((sw.2.2.1 _ i₀).2.2.2.1 _ (inv_mem a)).1 (wc p Y Z 𝓦 Θ h2 sw so mo _ i₀ s a b O o) S
    fun e m => ⟨sD e m, m.2.1, sm _ (inv_mem m.1), lO e (sd e m)⟩
  have nf : ∀ s ∈ I₀, ∀ φ : ℂ_[p] →+ ℂ_[p], φ (lm p (zC p (ch s))) = 1 → lm p (zC p (ch s)) ≠ 0 ∧ ¬ IsOfFinOrder (ch s) := fun s a φ b =>
    have n : lm p (zC p (ch s)) ≠ 0 := fun z => by simp [z] at b
    ⟨n, mt (tendsto_lm_zC_ch_and_eq_zero_of_isOfFinOrder h2 ((sw.2.2.1 _ i₀).2.2.2.1 s a).1).2 n⟩
  obtain ⟨s₁, a₁, φ₁, b₁, c₁⟩ := sg p Y Z 𝓦 Θ h2 sw _ i₀ (fun i => i) (fun _ => 1) ⊤ fun i => ⟨⟨continuous_const, fun _ _ => rfl, .of_forall fun _ => rfl⟩, fun _ _ => .of_forall fun _ _ _ => rfl, fun _ _ => by simp⟩
  have n1 : ∀ n, IsNilpotent (Θ (Fin n) 1) := fun n => isNilpotent_of_charpoly_roots_map φ₁ (c₁ n) (by
    rw [show lm p (bc ((1 : Z.E →* Matrix (Fin n) (Fin n) ℚ_[p]) s₁)) = 0 from Tendsto.limUnder_eq (by simp)]; exact .zero)
  obtain ⟨_, f₁⟩ := du s₁ a₁ (nf _ a₁ _ b₁).2
  replace f₁ := fun e a l b => (f₁ e a l b).2 (nf _ a₁ _ b₁).1
  have kb : ∀ e ∈ GeometricInertiaClosure 𝓦 P.toSubgroup, Kb U (Z.κ e) B := fun e m => by
    let T : Subgroup Z.E := ⟨⟨⟨{e | e ∈ P ∧ ∀ y ∈ U, Z.κ e y * y⁻¹ ∈ B}, fun {a b} u v => ⟨mul_mem u.1 v.1, fun y w => by simpa [mul_assoc] using mul_mem (u.2 _ (((ke b v.1).2 y).2 w)) (v.2 y w)⟩⟩, one_mem _, by simp⟩,
      fun {a} u => ⟨inv_mem u.1, fun y w => by simpa using inv_mem (u.2 _ (((ke _ (inv_mem u.1)).2 y).2 w))⟩⟩
    have := dl T (isClosed_of_closure_subset fun e m => ⟨closure_minimal (fun _ a => a.1) P.isClosed m, fun y w => closure_minimal (t := {e | Z.κ e y * y⁻¹ ∈ B}) (fun _ a => a.2 y w)
      (cB.preimage (((k_con Z).comp (.prodMk_left y)).mul continuous_const)) m⟩) (fun e a => ⟨a.1, fun y w => (mB _).2 ⟨le ((hP e a.1).2 y trivial), fun e' a' l b => by
        have h := form_comp_sub b (ck e') (ke e' a'.1)
        rw [form_mul_inv₂ h (((ke e a.1).2 y).2 w) w]
        refine congrFun ((Ho_indicator_and_eq_zero_of_restrict (form_comp_sub h (ck e) (ke e a.1)) o.1 le).2 fun y u => ?_) y
        rw [← Set.indicator_of_mem (s := O) u (_ ∘ _ - _), indicator_comp_sub_eq (ko e), indicator_comp_sub_eq (ko e'), f₁ e' a' _ (Ho_indicator_and_eq_zero_of_restrict b o.1 le).1 e a, sub_self]; rfl⟩⟩) m
    exact ⟨ck e, fun y => ⟨(ke e this.1).2 y, this.2 y⟩⟩
  have dN : (GeometricInertiaClosure 𝓦 P.toSubgroup).Normal := ⟨fun e m g => dl ((GeometricInertiaClosure 𝓦 P.toSubgroup).comap (MulAut.conj g).toMonoidHom) ((Subgroup.isClosed_topologicalClosure _).preimage (show Continuous fun e => g * e * g⁻¹ by fun_prop)) (fun e a => sd _ (sC g e a)) m⟩
  have ij : Z.j.range.map Z.κ = In Y := by rw [← MonoidHom.range_comp]; exact congrArg _ (MonoidHom.ext (k_j Z))
  have un := t0 p Y ((GeometricInertiaClosure 𝓦 P.toSubgroup).map Z.κ) U B oU st (by
      rw [← ij, ← Subgroup.map_sup]
      exact compactness_condition_map Z.con.1 Z.con.2.1 (fun e q => (Z.inn e q).1) (Subgroup.normal_mul (GeometricInertiaClosure 𝓦 P.toSubgroup) _ ▸ ((Subgroup.isClosed_topologicalClosure _).isCompact.mul (isCompact_range Z.con.1)).isClosed) fun q => Subgroup.mem_sup_right ⟨q, rfl⟩)
    (so_le so (by rw [← ij, ← Subgroup.map_sup]; exact Subgroup.map_le_range _ _)) (by rintro _ ⟨e, m, rfl⟩; exact ⟨sm e (dP m), kb e m, lU e m⟩)
  have rr : ∀ e ∈ S, ∃ (r : ℕ) (t : Fin r → U), SO.U.HasRootsOnCharacters U (Z.κ e) B t := fun e m => (lU e (sd e m)).elim fun N h => rt p Y U B _ N oU st (kb e (sd e m)) h (vp_of_exists_lg_pow (sm _ (inv_mem m.1)) fun O' o' => by
    obtain ⟨P', -, h⟩ := vu' O' o'
    obtain ⟨n, n0, u⟩ := (h 1).2.2.1 _ (sD e m)
    exact ⟨n, n0, ((h 1).2.2.2.1 _ u).2⟩)
  let W := Submodule.span ℂ_[p] {f : Y.Q → ℂ_[p] | ∃ e ∈ S, ∃ l, IsZeroExtendedHom O l ∧ f = l ∘ Z.κ e - l}
  have wO : ∀ f ∈ W, IsZeroExtendedHom O f := fun f m => Ho_of_mem_span (Submodule.span_mono (by rintro _ ⟨e, -, l, a, rfl⟩; exact form_comp_sub a (ck e) (ko e)) m)
  have wk : ∀ g, ∀ f ∈ W, f ∘ Z.κ g ∈ W := fun g f m => (Submodule.span_le (p := W.comap (pb (Z.κ g)))).2 (by
    rintro _ ⟨e, a, l, b, rfl⟩
    exact Submodule.subset_span ⟨_, sC g⁻¹ e a, _, isForm_comp_of_isOpenInvariant b (ck g) (ko g), funext fun y => by simp [LinearMap.funLeft_apply]⟩) m
  obtain ⟨m, σ, φ, cσ, kσ, li, eW, ac⟩ := k_sub (Z := Z) W o 2 fun f m => ⟨matrixLog_ho (wO f m), fun g => wk g f m, fun τ h => by
    clear h
    obtain ⟨J, _, _, L, x, bs⟩ := exists_bs_of_isOpen (p := p) o.1
    rw [← one_smul ℂ_[p] f]
    generalize (1 : ℂ_[p]) = a
    induction m using Submodule.span_induction generalizing a with
    | mem f m =>
      obtain ⟨e, u, l, b, rfl⟩ := m
      refine Submodule.subset_span ⟨e, u, algebraMap _ _ ∘ τ ∘ (a • l), Ho_of_mem_span ?_, funext fun y => by simp [mul_sub]⟩
      rw [show algebraMap _ ℂ_[p] ∘ τ ∘ (a • l) = ∑ i, algebraMap _ ℂ_[p] (τ (a * l (x i))) • zC p ∘ L i from funext fun y => by
        simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, bs.2 l b y, Finset.mul_sum, map_sum, mul_left_comm a]
        exact Finset.sum_congr rfl fun i _ => (congrArg _ (dual_apply_algebraMap_mul τ (L i y).1 _)).trans ((map_mul _ _ _).trans (mul_comm _ _))]
      exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (isForm_padicComplex_comp (bs.1 i).1))
    | zero => convert zero_mem W using 1; ext; simp
    | add _ _ _ _ u v => convert add_mem (u a) (v a) using 1; ext; simp
    | smul r _ _ u => rw [smul_smul]; exact u _⟩
  have fW : ∀ x, lgF φ x ∈ W := fun x => eW.ge ⟨x, rfl⟩
  have nl : ∀ e (j : ℕ), (∀ f ∈ W, ((pb (Z.κ e⁻¹) - 1) ^ j) f = 0) → (σ e - 1) ^ j = 0 := fun e j h => map_injective ai (by
    have := (pb_pow_sub_one_pow_eq_zero_iff li (fun x => (ac e⁻¹ x).1) 1 j).1 fun x => (pow_one (Z.κ e⁻¹)).symm ▸ h _ (fW x)
    rw [inv_inv, pow_one] at this
    show (algebraMap ℚ_[p] ℂ_[p]).mapMatrix _ = (algebraMap ℚ_[p] ℂ_[p]).mapMatrix 0
    rw [map_pow, map_sub, map_one, map_zero]; exact this)
  have n0 : ∀ e, (∀ f ∈ W, f ∘ Z.κ e⁻¹ = f) → σ e = 1 := fun e h => sub_eq_zero.1 ((pow_one _).symm.trans (nl e 1 fun f m => by rw [pow_one]; exact sub_eq_zero.2 (h f m)))
  obtain ⟨s, a, φ₂, b, c⟩ := sg p Y Z 𝓦 Θ h2 sw _ i₀ (fun _ => m) (fun _ => σ) P₀.toOpenSubgroup fun _ => ⟨⟨cσ, kσ, (o.1.eventually_mem O.one_mem).mono fun q u => n0 _ fun f v => by
      rw [← map_inv, k_j]; exact form_comp_conj (wO f v) (inv_mem u)⟩, fun I i => (P.isOpen.eventually_mem P.one_mem).mono fun e u v w => n0 _ fun f x => (Submodule.span_le (p := LinearMap.eqLocus (pb (Z.κ e⁻¹)) LinearMap.id)).2 (by
      rintro _ ⟨e', a, l, b, rfl⟩
      exact f₁ e' a l b _ ⟨inv_mem u, by simp [w], I, i, inv_mem v⟩) x, fun e u => let ⟨_, j, h, _⟩ := pc _ (inv_mem u); ⟨j, nl e j fun f v => h f (wO f v)⟩⟩
  have nσ : IsNilpotent (Θ _ σ) := isNilpotent_of_charpoly_roots_map φ₂ (c 0) (by
    obtain ⟨N, h⟩ := du s⁻¹ (inv_mem a) (by simpa [ch] using (nf _ a _ b).2)
    have dl := apply_pow_mulVec_eq_iterate (fun x => (ac s⁻¹ x).2 ((inv_inv s).symm ▸ ((sw.2.2.1 _ i₀).2.2.2.1 s a).1)) N
    rw [inv_inv] at dl
    refine ⟨N, toLin'.injective (LinearMap.ext fun x => ?_)⟩
    obtain ⟨y, u, v⟩ := (Submodule.span_le (p := (LinearMap.ker (toLin' (lm p (bc (σ s)) ^ N))).map (lgF φ))).2 (fun f w => (eW.le (Submodule.subset_span w)).elim fun y v => ⟨y, eq_zero_of_scalarCombination_eq_zero φ li (by
      obtain ⟨e, a, l, b, rfl⟩ := w
      rw [toLin'_apply, dl, v, (h e a l b).1]), v⟩) (fW x)
    rw [← sub_eq_zero.1 (eq_zero_of_scalarCombination_eq_zero φ li ((map_sub ..).trans (sub_eq_zero.2 v))), map_zero]; exact u)
  have s₀ := sP _ i₀ _ m₀ p₀
  obtain ⟨r, t, h⟩ := rr _ s₀
  have key : ∀ i j, (t i * (t j)⁻¹).1 ∈ B := fun i j => by
    obtain ⟨P', l', c, n, n0, hc⟩ := tr p Y Z _ U B P.toOpenSubgroup S oU st dN rfl (fun e a y => ⟨((ke e a).2 y).2, pB e a y⟩) (fun e a => ⟨kb e (sd e a), rr e a⟩) un _ s₀ r t i j h
    let ι : (Y.Q → ℚ_[p]) →ₗ[ℚ_[p]] Y.Q → ℂ_[p] := (Algebra.linearMap ℚ_[p] ℂ_[p]).compLeft _
    let M : Submodule ℂ_[p] (Y.Q → ℂ_[p]) := ⟨⟨⟨{l | IsZeroExtendedHom U l ∧ (∀ b ∈ B, l b = 0) ∧ Set.indicator O l ∈ W}, fun a b => ⟨Ho_of_mem_span (add_mem (Submodule.subset_span a.1) (Submodule.subset_span b.1)), fun y u => by simp [a.2.1 y u, b.2.1 y u],
      by rw [Set.indicator_add']; exact add_mem a.2.2 b.2.2⟩⟩, Ho_of_mem_span (zero_mem _), fun _ _ => rfl, by simp⟩, fun r l a => ⟨Ho_of_mem_span (Submodule.smul_mem _ r (Submodule.subset_span a.1)), fun y u => by simp [a.2.1 y u],
      by convert W.smul_mem r a.2.2 using 1; exact funext (Set.indicator_const_smul_apply _ r l)⟩⟩
    have := cocycle_weight_zero_vanishes_on_inertia sw oU o le P' c ((M.restrictScalars ℚ_[p]).comap ι) (fun l u => have v := hc _ u.1 u.2.1; ⟨u.1, (algebraMap_isometry ℚ_[p] ℂ_[p]).isEmbedding.continuous_iff.2 v.1, fun g => ⟨⟨isForm_comp_of_isOpenInvariant u.1 (ck g) (ke g (l' g.2)), fun y w => u.2.1 _ (pB g (l' g.2) y w), by
      convert wk g _ u.2.2 using 1; exact funext fun y => by by_cases h : y ∈ O <;> simp [h, (ko g).2, ι]⟩, fun g' => ai (((v.2 g).1 g').trans (map_add (algebraMap ℚ_[p] ℂ_[p]) _ _).symm), fun q a b => ai (((v.2 g).2.1 q a b).trans (map_zero _).symm)⟩⟩)
      cσ li (fun e x => (ac e x).1) (fun l u => eW.le u.2.2) nσ n1 _ i₀
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 (inter_mem this P'.mem_nhds_one))
    have := N.toSubgroup.quotient_finite_of_isOpen N.isOpen
    have pm := N.toSubgroup.pow_index_mem (e₀ ^ P.toSubgroup.index)
    have z := (interior_subset (hN (inv_mem pm))).1 (inv_mem (pow_mem (pow_mem m₀ _) _)) (by simp [p₀]) ⟨_, (interior_subset (hN pm)).2⟩ (inv_inv _).symm
    obtain ⟨J, _, _, L, x, bs⟩ := exists_bs_of_isOpen (p := p) oU
    refine (mB _).2 ⟨(t i * (t j)⁻¹).2, fun e a l b => ?_⟩
    have : ∀ k, (zC p ∘ L k) (Z.κ e (t i * (t j)⁻¹).1) = (zC p ∘ L k) (t i * (t j)⁻¹).1 := fun k => by
      have u := isForm_padicComplex_comp (bs.1 k).1
      have v : (zC p ∘ L k) ∘ Z.κ e - zC p ∘ L k ∈ M := ⟨form_comp_sub u (ck e) (ke e a.1), fun y w => ((mB y).1 w).2 e a _ u, Submodule.subset_span ⟨e, a, _, (Ho_indicator_and_eq_zero_of_restrict u o.1 le).1, indicator_comp_sub_eq (ko e) _⟩⟩
      have q : ι (fun y => (L k (Z.κ e y) : ℚ_[p]) - L k y) = (zC p ∘ L k) ∘ Z.κ e - zC p ∘ L k := funext fun y => map_sub (algebraMap ℚ_[p] ℂ_[p]) _ _
      have w := ((hc _ v.1 v.2.1).2 ⟨_, (interior_subset (hN pm)).2⟩).2.2 _ rfl
      rw [← form_mul_inv₂ v.1 (t i).2 (t j).2, ← congrFun q (c _), show ι _ _ = 0 from (congrArg (algebraMap ℚ_[p] ℂ_[p]) (z _ (show ι _ ∈ M from q ▸ v))).trans (map_zero _)] at w
      exact sub_eq_zero.1 ((mul_eq_zero.1 w.symm).resolve_left (mul_ne_zero (Nat.cast_ne_zero.2 n0) (Nat.cast_ne_zero.2 N.toSubgroup.index_ne_zero_of_finite)))
    rw [Pi.sub_apply, Function.comp_apply, bs.2 l b, bs.2 l b (t i * (t j)⁻¹).1, sub_eq_zero]
    exact Finset.sum_congr rfl fun k _ => congrArg (· * _) (this k)
  obtain ⟨t₀, u⟩ : ∃ t₀ : U, ∀ i, (t i * t₀⁻¹).1 ∈ B := by
    rcases r with _ | r
    exacts [⟨1, (·.elim0)⟩, ⟨t 0, (key · 0)⟩]
  refine ⟨_, P.toSubgroup.index_ne_zero_of_finite, r, t₀, map_pow Z.κ e₀ _ ▸ kb _ (sd _ s₀), map_pow Z.κ e₀ _ ▸ fun k ψ A a b c d e f => (h k ψ A a b c d e f).trans (Finset.prod_congr rfl fun i _ => ?_)⟩
  rw [← inv_mul_cancel_right (t i) t₀, map_mul, show ψ (t i * t₀⁻¹) = 1 from e (u i), one_mul]
end ProPGrothendieck.SO.F
