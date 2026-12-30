import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.CommutatorCocycles.ConjugatedCommutators

noncomputable section
namespace ProPGrothendieck.SO.X
open ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR Matrix ProPGrothendieck.SO.U
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open scoped Classical
section
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {U O : Subgroup Y.Q} (L : RelatorLayer U) {ψ χ ψ' χ' : Pt p U} {g c g' c' : U → ℂ_[p]}
theorem ub_x_chi : IsUniversalCharacterBasis L.x L.χ := ub_of_uv (C.proP_surfaceGroup Y) L.uv
theorem exists_cocycle_pi_ne_zero_of_not_boundary (kp : PrimitivesFromValuesAndPairing) (l : Continuous ψ) (e : χ * ψ = 1) (m : g ∈ ContinuousTwistedCocycles ψ) (n : g ∉ TwistedCoboundaries ψ) : ∃ c ∈ ContinuousTwistedCocycles χ, pi L.x L.δ χ g c ≠ 0 := by
  obtain ⟨κ, -, k⟩ := u_as' kp Y U L.h L.x L.χ U L.uv (fv_holds₂ (ub_x_chi L)) (inverseCharacterHom (uc p U)) (uc p U) ⟨Inv.inv, 1, continuous_inv, one_mem_finiteOrderCharacters_point, fun Ψ y => (mul_one _).symm⟩ ⟨id, 1, continuous_id, one_mem_finiteOrderCharacters_point, fun Ψ y => (mul_one _).symm⟩
  by_contra! o
  exact n (((k ⟨ψ, l⟩ χ ψ ((eq_inverseChar_of_mul_eq_one e).trans (MonoidHom.ext fun _ => rfl)) (MonoidHom.ext fun _ => rfl)).2 e).1.le ((mem_pq_iff e).2 ⟨m, fun v i => ((pi_eq_zero_iff_exists_pr (ub_x_chi L) L.fd l e m i).1 (o v i)).elim fun _ b => ⟨_, pr_swap₂ m i b⟩⟩))
variable (h : IsOpenAbelianQuotient O U) (L' : RelatorLayer O)
theorem comp_inclusion_mul_eq_one (e : χ * ψ = 1) : χ.comp (Subgroup.inclusion h.2.1) * ψ.comp (Subgroup.inclusion h.2.1) = 1 := by rw [← MonoidHom.mul_comp, e]; rfl
theorem pi_add_pi_comp_inclusion_eq_zero (l : Continuous ψ) (e : χ * ψ = 1) (l' : Continuous ψ') (e' : χ' * ψ' = 1) (m : g ∈ ContinuousTwistedCocycles ψ) (m' : g' ∈ ContinuousTwistedCocycles ψ') (n : c ∈ ContinuousTwistedCocycles χ) (n' : c' ∈ ContinuousTwistedCocycles χ') (o : pi L.x L.δ χ g c + pi L.x L.δ χ' g' c' = 0) :
    pi L'.x L'.δ (χ.comp (Subgroup.inclusion h.2.1)) (g ∘ Subgroup.inclusion h.2.1) (c ∘ Subgroup.inclusion h.2.1) + pi L'.x L'.δ (χ'.comp (Subgroup.inclusion h.2.1)) (g' ∘ Subgroup.inclusion h.2.1) (c' ∘ Subgroup.inclusion h.2.1) = 0 := by
  have i : Continuous (Subgroup.inclusion h.2.1) := continuous_inclusion h.2.1
  obtain ⟨b, r, s, -⟩ := (exists_primitive_iff_mu_add_pi_add_pi_eq_zero (ub_x_chi L) L.fd (continuous_of_mul_eq_one e l) (continuous_of_mul_eq_one e' l') continuous_const (mul_comm χ ψ ▸ e) (mul_comm χ' ψ' ▸ e') m m' n n' 0).2 (by rw [mu_one_sub_one_eq_zero, zero_add, o])
  have := (exists_primitive_iff_mu_add_pi_add_pi_eq_zero (ub_x_chi L') L'.fd ((continuous_of_mul_eq_one e l).comp i) ((continuous_of_mul_eq_one e' l').comp i) continuous_const (comp_inclusion_mul_eq_one h (mul_comm χ ψ ▸ e)) (comp_inclusion_mul_eq_one h (mul_comm χ' ψ' ▸ e')) (comp_mem_zc_comp i m) (comp_mem_zc_comp i m') (comp_mem_zc_comp i n) (comp_mem_zc_comp i n') _).1
    ⟨b ∘ Subgroup.inclusion h.2.1, r.comp i, fun u v => by simpa using s (Subgroup.inclusion h.2.1 u) (Subgroup.inclusion h.2.1 v), rfl⟩
  rwa [mu_one_sub_one_eq_zero, zero_add] at this
include L in
theorem sum_cosets_conj_eq_card_mul [Fintype (U ⧸ O.subgroupOf U)] (l : Continuous ψ) (e : χ * ψ = 1) (m : g ∈ ContinuousTwistedCocycles ψ) {c} (n : c ∈ ContinuousTwistedCocycles (χ.comp (Subgroup.inclusion h.2.1))) : ∃ d ∈ ContinuousTwistedCocycles χ,
    pi L'.x L'.δ (χ.comp (Subgroup.inclusion h.2.1)) (g ∘ Subgroup.inclusion h.2.1) c = pi L'.x L'.δ (χ.comp (Subgroup.inclusion h.2.1)) (g ∘ Subgroup.inclusion h.2.1) (d ∘ Subgroup.inclusion h.2.1) ∧
    ∀ k ∈ commutator U, ∀ w : U ⧸ O.subgroupOf U → O, (∀ q, Subgroup.inclusion h.2.1 (w q) = q.out * k * q.out⁻¹) → ∑ q, ψ q.out * c (w q) = Fintype.card (U ⧸ O.subgroupOf U) * d k := by
  have i : Continuous (Subgroup.inclusion h.2.1) := continuous_inclusion h.2.1
  have r := continuous_of_mul_eq_one e l
  have e1 y : ψ y * χ y = 1 := (mul_comm _ _).trans (DFunLike.congr_fun e y)
  rw [← coboundaries_sup_up_cocycles_eq h r] at n
  set ι := Subgroup.inclusion h.2.1
  let P : Submodule ℂ_[p] (O → ℂ_[p]) := ⟨⟨⟨{c | ∃ d ∈ ContinuousTwistedCocycles χ, pi L'.x L'.δ (χ.comp ι) (g ∘ ι) c = pi L'.x L'.δ (χ.comp ι) (g ∘ ι) (d ∘ ι) ∧
    ∀ k ∈ commutator U, ∀ w : U ⧸ O.subgroupOf U → O, (∀ q, ι (w q) = q.out * k * q.out⁻¹) → ∑ q, ψ q.out * c (w q) = Fintype.card (U ⧸ O.subgroupOf U) * d k},
    fun ⟨d, a, b, f⟩ ⟨d', a', b', f'⟩ => ⟨d + d', add_mem a a', by rw [pi_add_right, b, b', ← pi_add_right]; rfl, fun k s w t => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, f k s w t, f' k s w t]⟩⟩, ⟨0, zero_mem _, rfl, by simp⟩⟩,
    fun z _ ⟨d, a, b, f⟩ => ⟨z • d, Submodule.smul_mem _ _ a, by rw [pi_smul_right, b, ← pi_smul_right]; rfl, fun k s w t => by simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ z, ← Finset.mul_sum, f k s w t]⟩⟩
  have one : ∀ d ∈ ContinuousTwistedCocycles χ, d ∘ ι ∈ P := fun d a => ⟨d, a, rfl, fun k s w t => by simp only [Function.comp_apply, t, (cocycle_conj_of_mem_commutator a s _).2, ← mul_assoc, e1]; simp⟩
  refine (show _ ≤ P from sup_le (Submodule.span_le.2 ?_) (iSup₂_le fun ζ z => ?_)) n
  · rintro _ rfl
    have := one _ (character_sub_one_mem_Zc r)
    exact this
  rintro _ ⟨d, a, rfl⟩
  obtain rfl | o := eq_or_ne ζ 1
  · exact one d (by simpa using a)
  have re := mul_trivialOn_comp_inclusion h χ ⟨ζ, z⟩
  refine ⟨0, zero_mem _, ?_, fun k s w t => ?_⟩
  · obtain ⟨b, f⟩ := exists_pr_of_mul_ne_one (ub_x_chi L) L.fd (χ := χ * ζ) (r.mul (IsLocallyConstant.continuous (trivialOn_mem_finiteOrderCharacters h ⟨ζ, z⟩))) l (by rwa [← mul_assoc, mul_comm ψ, e, one_mul]) m a
    exact ((pi_eq_zero_iff_exists_pr (ub_x_chi L') L'.fd (l.comp i) (comp_inclusion_mul_eq_one h e) (comp_mem_zc_comp i m) (re ▸ comp_mem_zc_comp i a)).2 ⟨_, re ▸ pr_comp₂ i f⟩).trans (by simp [pi])
  · obtain ⟨y, o⟩ := DFunLike.ne_iff.1 o
    have := sum_quotient_out_comp_surjective (O.subgroupOf U) (G := ζ) (fun s u v => by rw [map_mul, trivialCharacter_apply_eq_one_of_mem h ⟨ζ, z⟩ v, mul_one]) (mul_left_surjective y) (by simp [mul_assoc])
    simp only [map_mul, ← Finset.mul_sum] at this
    have : ∑ q : U ⧸ O.subgroupOf U, ζ q.out = 0 := by_contra fun v => o (mul_right_cancel₀ v (this.trans (one_mul _).symm))
    show ∑ q, _ * d (ι (w q)) = _
    simp only [t, (cocycle_conj_of_mem_commutator a s _).2, MonoidHom.mul_apply, ← mul_assoc, e1, one_mul, ← Finset.sum_mul, this]
    simp
end
theorem pairingAndRestriction_holds_of (H : SectionsFoxVectorsFibres ∧ PrimitivesFromValuesAndPairing ∧ SaturatedFamilies₂ ∧ BoundedFunctionRingProperties ∧ RisingFamiliesPersist) : PairingAndRestriction := by
  intro p _ Y U L
  refine ⟨fun ψ χ l e g m => ⟨fun c n => pi_eq_zero_iff_exists_pr (ub_x_chi L) L.fd l e m n, exists_cocycle_pi_ne_zero_of_not_boundary L H.2.1 l e m⟩, fun O h L' => ?_⟩
  have : Finite (U ⧸ O.subgroupOf U) := Nat.finite_of_card_ne_zero (relIndex_ne_zero_of_isOpen₃ h.1)
  have := Fintype.ofFinite (U ⧸ O.subgroupOf U)
  have nO := Subgroup.Normal.of_commutator_le _ (commutator_le_of_isOpenAbelianQuotient h)
  have i : Continuous (Subgroup.inclusion h.2.1) := continuous_inclusion h.2.1
  have N : (Fintype.card (U ⧸ O.subgroupOf U) : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have c1 : Continuous (1 : Pt p U) := continuous_const
  have b0 : ∀ {W : Type} [Group W] {f : W → ℂ_[p]} {θ : Pt p W}, θ = 1 → f ∈ TwistedCoboundaries θ → ∀ y, f y = 0 := fun e m y => by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 m
    simp [e]
  let i0 : Fin L.h ⊕ Fin L.h := .inl ⟨0, by have := L.uv.2.1.1; omega⟩
  obtain ⟨g₀, m₀, v₀, a₀⟩ := exists_cocycle_comp_eq_single_ag (ub_x_chi L) L.fd i0
  replace v₀ : g₀ (L.x i0) = 1 := by simpa using congrFun v₀ i0
  obtain ⟨c₀, n₀, a₁, z₀⟩ : ∃ c ∈ ContinuousTwistedCocycles (1 : Pt p U), IsAlgebraicValued c ∧ pi L.x L.δ 1 g₀ c ≠ 0 := by
    obtain ⟨c, -, o⟩ := exists_cocycle_pi_ne_zero_of_not_boundary L H.2.1 c1 (mul_one 1) m₀ fun o => one_ne_zero (v₀.symm.trans (b0 rfl o _))
    obtain ⟨j, -, o⟩ := Finset.exists_ne_zero_of_sum_ne_zero o
    obtain ⟨d, n, v, a⟩ := exists_cocycle_comp_eq_single_ag (ub_x_chi L) L.fd j
    refine ⟨d, n, a, ?_⟩
    simp only [pi, show ∀ j, d (L.x j) = _ from congrFun v, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact left_ne_zero_of_mul o
  set ι := Subgroup.inclusion h.2.1
  obtain ⟨r, ar, hr⟩ : ∃ r ∈ (algebraMap (PadicAlgCl p) ℂ_[p]).fieldRange, ∀ ψ χ : Pt p U, Continuous ψ → χ * ψ = 1 → ∀ g ∈ ContinuousTwistedCocycles ψ, ∀ c ∈ ContinuousTwistedCocycles χ, pi L'.x L'.δ (χ.comp ι) (g ∘ ι) (c ∘ ι) = r * pi L.x L.δ χ g c := by
    refine ⟨pi L'.x L'.δ 1 (g₀ ∘ ι) (c₀ ∘ ι) / pi L.x L.δ 1 g₀ c₀, div_mem (pi_mem_padicAlgCl_fieldRange (fun _ => a₀ _) fun _ => a₁ _) (pi_mem_padicAlgCl_fieldRange a₀ a₁), fun ψ χ l e g m c n => ?_⟩
    have := pi_add_pi_comp_inclusion_eq_zero L h L' l e c1 (mul_one 1) m m₀ n (Submodule.smul_mem _ (-pi L.x L.δ χ g c / pi L.x L.δ 1 g₀ c₀) n₀) (by rw [pi_smul_right, div_mul_cancel₀ _ z₀, add_neg_cancel])
    rw [Pi.smul_comp, pi_smul_right, MonoidHom.one_comp] at this
    linear_combination this
  refine ⟨r / Fintype.card (U ⧸ O.subgroupOf U), fun j => ?_, div_ne_zero ?_ N, fun ψ τ y l g m hτ ry χ e c n => ?_⟩
  · fin_cases j
    exact div_mem ar (natCast_mem _ _)
  · rintro rfl
    obtain ⟨c, n, o⟩ := exists_cocycle_pi_ne_zero_of_not_boundary L' H.2.1 (c1.comp i) (comp_inclusion_mul_eq_one h (mul_one 1)) (comp_mem_zc_comp i m₀) fun o => by
      have pw : ∀ n : ℕ, g₀ (L.x i0 ^ n) = n := fun n => by
        induction n with
        | zero => simpa using twistedCocycle_one (mem_Zc_iff_continuous_cocycle.1 m₀).2
        | succ n ih => simp [pow_succ, (mem_Zc_iff_continuous_cocycle.1 m₀).2, ih, v₀]
      exact relIndex_ne_zero_of_isOpen₃ h.1 (Nat.cast_eq_zero.1 ((pw _).symm.trans (b0 (MonoidHom.one_comp _) o ⟨_, (O.subgroupOf U).pow_index_mem (L.x i0)⟩)))
    obtain ⟨d, a, b, -⟩ := sum_cosets_conj_eq_card_mul L h L' c1 (mul_one 1) m₀ n
    exact o (by rw [b, hr 1 1 c1 (mul_one 1) _ m₀ d a, zero_mul])
  obtain rfl : χ = (inverseCharacterHom ψ).comp ι := (eq_inverseChar_of_mul_eq_one e).trans (eq_inverseChar_of_mul_eq_one (comp_inclusion_mul_eq_one h (inverseChar_mul_self ψ))).symm
  obtain ⟨d, a, b, f⟩ := sum_cosets_conj_eq_card_mul L h L' l (inverseChar_mul_self ψ) m n
  rw [b, hr ψ _ l (inverseChar_mul_self ψ) g m d a, ← ry _ (inverseChar_mul_self ψ) d a, finsum_eq_sum_of_fintype, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t s => ?_
  let w : U ⧸ O.subgroupOf U → O := fun q => ⟨_, nO.conj_mem _ (commutator_le_of_isOpenAbelianQuotient h (hτ t s)) q.out⟩
  have := f _ (hτ t s) w fun _ => rfl
  rw [Finset.sum_congr rfl (g := fun q => y t * (ψ q.out * c (w q))) fun q _ => by rw [← (Subgroup.inclusion_injective h.2.1).extend_apply c 0 (w q), mul_left_comm, mul_assoc]; rfl, ← Finset.mul_sum, this]
  field_simp
end ProPGrothendieck.SO.X
