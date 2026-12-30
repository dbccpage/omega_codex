import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AnnihilatingDirectionStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PairingFamilies.Steps.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.FormOfFamily
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.MovingPart.PointDuality
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.ContinuousAdditiveMaps

noncomputable section
namespace ProPGrothendieck.SO.U
open ProPGrothendieck.IR ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.SO.C Multiplicative Submodule
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open MulAut (conj)
open scoped Classical MvPowerSeries.WithPiTopology commutatorElement
variable {p : ℕ} [Fact p.Prime]
section
variable {V J : Type} [Group V] [TopologicalSpace V] [CompactSpace V] {l : V → ℂ_[p]} (hl : isContinuousAdditiveMap₂ l) {s : Pt p V} (cs : Continuous s) (hs : ∀ y, l y = 0 → s y = 1)
include hl cs hs
theorem exists_character_span_uniform_approx {η : ℝ} (η0 : 0 < η) : ∃ g ∈ span ℂ_[p] {f : V → ℂ_[p] | ∃ ζ ∈ FiniteOrderCharacters₂ p V, (∀ y, l y = 0 → ζ y = 1) ∧ f = ζ}, ∀ y, ‖s y - g y‖ ≤ η := by
  obtain ⟨M, M0, hM⟩ := (isCompact_range cs).isBounded.exists_pos_norm_le
  have e0 : 0 < η / M := by positivity
  obtain ⟨ρ, r0, hρ⟩ := (isClosed_le (continuous_const (y := η / M)) (cs.sub (continuous_const (y := 1))).norm).isCompact.exists_forall_le' (a := 0) hl.1.norm.continuousOn
    fun t o => norm_pos_iff.2 fun z => e0.not_ge (by simpa [hs t z] using o)
  obtain ⟨G, _, _, f, c, hf⟩ := exists_finite_quotient_eq_one_iff_norm_lt hl r0
  have := Fintype.ofFinite G
  have : NeZero ((Monoid.exponent G : ℕ) : ℂ_[p]) := ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  have cd := CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G ℂ_[p]
  have := Nat.finite_of_card_ne_zero (cd ▸ Nat.card_pos.ne' : Nat.card (G →* ℂ_[p]ˣ) ≠ 0)
  have := Fintype.ofFinite (G →* ℂ_[p]ˣ)
  have sp := ((linearIndependent_monoidHom G ℂ_[p]).comp (fun φ : G →* ℂ_[p]ˣ => (Units.coeHom _).comp φ) fun a b e => MonoidHom.ext fun y => Units.ext (DFunLike.congr_fun e y)).span_eq_top_of_card_eq_finrank'
    (by simpa using cd)
  refine ⟨_, mem_comap.1 <| (sp.ge.trans (span_le.2 ?_) : ⊤ ≤ comap (LinearMap.funLeft _ _ f) _) (mem_top (x := s ∘ Function.invFun f)), fun y => ?_⟩
  · rintro _ ⟨φ, rfl⟩
    exact subset_span ⟨((Units.coeHom _).comp φ).comp f, c.comp fun z => (φ z : ℂ_[p]), fun y z => by rw [MonoidHom.comp_apply, (hf y).2 (by rwa [z, norm_zero]), map_one], rfl⟩
  have q := (hf (y * (Function.invFun f (f y))⁻¹)).1 (by rw [map_mul, map_inv, Function.invFun_eq (f := f) ⟨y, rfl⟩, mul_inv_cancel])
  rw [LinearMap.funLeft_apply, Function.comp]
  generalize Function.invFun f (f y) = z at q
  rw [← inv_mul_cancel_right y z, map_mul, ← sub_one_mul, norm_mul, ← div_mul_cancel₀ η M0.ne']
  exact mul_le_mul (not_le.1 fun k => (hρ _ k).not_gt q).le (hM _ ⟨z, rfl⟩) (norm_nonneg _) e0.le
theorem apply_translate_eq_zero_of_finite_order_translates [IsTopologicalGroup V] [Fintype J] {x : J → V} {ω : V →* MvPowerSeries J ℤ_[p]} (u : IsUniversalCharacterBasis x ω) {φ} (m : φ ∈ BoundedCharacterFunctions p V) {ψ : Pt p V} (c : Continuous ψ)
    (h : ∀ ζ ∈ FiniteOrderCharacters₂ p V, (∀ y, l y = 0 → ζ y = 1) → φ (ψ * ζ) = 0) : φ (ψ * s) = 0 := by
  obtain ⟨f, hf⟩ := (mem_bf_iff_exists_finsupp u φ).1 m
  obtain ⟨E, hE⟩ := exists_evaluation_universalCharacter u
  replace hf : ∀ χ : Pt p V, Continuous χ → φ χ = ∑ g ∈ f.support, f g • E χ g := fun χ d => by rw [← show (E χ).toMonoidHom.comp ω = χ from MonoidHom.ext (hE χ d).2, hf _ (hE χ d).1, show (E χ).toMonoidHom.comp ω = χ from MonoidHom.ext (hE χ d).2]; rfl
  obtain ⟨M, M0, hM⟩ := (isCompact_range c).isBounded.exists_pos_norm_le
  let A := ∑ g ∈ f.support, ‖f g‖ + 1
  have A0 : 0 < A := by positivity
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun η η0 => ?_)
  obtain ⟨g, m, k⟩ := exists_character_span_uniform_approx hl cs hs (div_pos (div_pos η0 A0) M0)
  obtain ⟨d, d1, d2, d3⟩ : ∃ d : MvPowerSeries J ℤ_[p] →+ ℂ_[p], Continuous d ∧ (∀ y, d (ω y) = ψ y * g y) ∧ ∑ g ∈ f.support, f g • d g = 0 := by
    clear k
    induction m using span_induction with
    | mem _ o => obtain ⟨ζ, z, o, rfl⟩ := o; exact ⟨E (ψ * ζ), (hE _ (c.mul z.continuous)).1, (hE _ (c.mul z.continuous)).2, (hf _ (c.mul z.continuous)).symm.trans (h ζ z o)⟩
    | zero => exact ⟨0, continuous_const, by simp⟩
    | add _ _ _ _ a b => obtain ⟨a, a1, a2, a3⟩ := a; obtain ⟨b, b1, b2, b3⟩ := b; exact ⟨a + b, a1.add b1, by simp [a2, b2, mul_add], by simp [a3, b3, Finset.sum_add_distrib]⟩
    | smul r _ _ a => obtain ⟨a, a1, a2, a3⟩ := a; exact ⟨r • a, a1.const_smul r, fun y => by simp [a2]; ring, by simp only [AddMonoidHom.smul_apply, smul_comm _ r, ← Finset.smul_sum, a3, smul_zero]⟩
  let D := (E (ψ * s)).toAddMonoidHom - d
  have : ∀ t, ‖D t‖ ≤ η / A := fun t => (denseRange_linearCombination_character u).induction_on (p := fun f => ‖D f‖ ≤ η / A) t (isClosed_le ((hE _ (c.mul cs)).1.sub d1).norm continuous_const) fun a => by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (div_pos η0 A0).le fun y _ => ?_
    rw [map_zsmul]
    refine (IsUltrametricDist.norm_zsmul_le _ _).trans ?_
    rw [show D (ω y) = ψ y * (s y - g y) from (congrArg₂ (· - ·) ((hE _ (c.mul cs)).2 y) (d2 y)).trans (mul_sub _ _ _).symm, norm_mul, ← mul_div_cancel₀ (η / A) M0.ne']
    exact mul_le_mul (hM _ ⟨y, rfl⟩) (k y) (norm_nonneg _) M0.le
  rw [hf _ (c.mul cs), zero_add, ← sub_zero (∑ g ∈ _, _), ← d3, ← Finset.sum_sub_distrib, ← mul_div_cancel₀ η A0.ne']
  refine (norm_sum_le_of_le _ fun g _ => ?_).trans ((Finset.sum_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right (lt_add_one _).le (div_pos η0 A0).le))
  rw [← smul_sub, norm_smul]
  exact mul_le_mul_of_nonneg_left (this g) (norm_nonneg _)
end
theorem apply_surface_relator_eq_sum_cup_product {F K : Type} [Group F] [Field K] {v c B : F → K} (hv : ∀ s t, v (s * t) = v s + v t) (hc : ∀ s t, c (s * t) = c s + c t) (h : ∀ s t, B (s * t) = B s + B t + v s * c t) {g : ℕ} (a b : Fin g → F) :
    B (rel a b) = ∑ i, (v (a i) * c (b i) - v (b i) * c (a i)) := by
  induction g with
  | zero => simpa [rel, show v 1 = 0 by simpa using hv 1 1] using h 1 1
  | succ g i => rw [rel_succ₂, cochain_commutator_mul (ψ := 1) (χ := 1) (v := v) (c := c) (B := B) (by simp) (by simpa) (by simpa) (by simpa), i, Fin.sum_univ_succ]; simp [add_comm]
variable {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {F U O : Subgroup Y.Q} {ψ : Pt p U} {I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p]}
theorem mem_restrictionKernel_iff_exists_scalar {c} : c ∈ Kf F U ψ ↔ c ∈ ContinuousTwistedCocycles ψ ∧ ∃ s, ∀ y : U, y.1 ∈ F → c y = s * (ψ y - 1) := by
  refine ⟨fun m => ?_, fun m => subset_span m⟩
  induction m using span_induction with
  | mem _ m => exact m
  | zero => exact ⟨zero_mem _, 0, by simp⟩
  | add _ _ _ _ a b => exact ⟨add_mem a.1 b.1, a.2.choose + b.2.choose, fun y m => by rw [Pi.add_apply, a.2.choose_spec y m, b.2.choose_spec y m, add_mul]⟩
  | smul r _ _ a => exact ⟨smul_mem _ r a.1, r * a.2.choose, fun y m => by rw [Pi.smul_apply, a.2.choose_spec y m, smul_eq_mul, mul_assoc]⟩
theorem restrictionKernel_le_map_conj (u : U) : Kf F U ψ ≤ Kf (F.map (conj u.1).toMonoidHom) U ψ := fun c m => by
  obtain ⟨z, s, h⟩ := mem_restrictionKernel_iff_exists_scalar.1 m
  refine mem_restrictionKernel_iff_exists_scalar.2 ⟨z, ψ u * s - c u, fun y ⟨f, o, e⟩ => ?_⟩
  obtain ⟨y, rfl⟩ : ∃ w, y = u * w * u⁻¹ := ⟨u⁻¹ * y * u, by group⟩
  obtain rfl : f = y := (conj u.1).injective e
  have := (mem_Zc_iff_continuous_cocycle.1 z).2
  have i : ψ u * ψ u⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  rw [this, this, twistedCocycle_inv this, h y o]
  simp only [map_mul]
  linear_combination (-(ψ u * s * ψ y)) * i
theorem additive_map_eq_sum_pairing_generators (h : IsIntersectionPairingFamily I) (o : IsOpen (O : Set Y.Q)) : ∃ (g : ℕ) (a b : Fin g → O) (e : ℂ_[p]), rel a b = 1 ∧ ∀ m : O → ℂ_[p], isContinuousAdditiveMap₂ m → ∀ w : O, m w = e * ∑ i, (zC p (I O w (a i)) * m (b i) - zC p (I O w (b i)) * m (a i)) := by
  obtain ⟨g, x, L, s, b⟩ := exists_surface_generators_dual_basis Y o
  obtain ⟨e, he⟩ := (h O o).2.2.2.2 _ _ _ s
  refine ⟨g, _, _, -zC p e, s.2.1, fun m k w => ?_⟩
  obtain ⟨m', a, q⟩ := exists_extension_of_additive_on_open o m k.1 k.2
  have r : ∀ j, L j w = e * ∑ i, (L j (x (.inl i)) * I O w (x (.inr i)) - L j (x (.inr i)) * I O w (x (.inl i))) := fun j => by
    obtain ⟨z, -, a⟩ := ((h O o).1 _).1 (b.1 j).1
    rw [← a, he]; rfl
  rw [← q, b.2 _ a]
  simp [r, show ∀ j i, L j (x i) = _ from fun j => (b.1 j).2.2, q, Finset.mul_sum, apply_ite (zC p), mul_sub, Finset.sum_sub_distrib]
  ring_nf
theorem exists_padicInt_hom_ne_one_of_additive_ne_zero (o : IsOpen (O : Set Y.Q)) {l : O → ℂ_[p]} (k : isContinuousAdditiveMap₂ l) {y} (n : l y ≠ 0) : ∃ l' : O →* Multiplicative ℤ_[p], Continuous l' ∧ l' y ≠ 1 ∧ ∀ z, l z = 0 → l' z = 1 := by
  obtain ⟨g, x, L, s, b⟩ := exists_surface_generators_dual_basis Y o
  obtain ⟨m, a, q⟩ := exists_extension_of_additive_on_open o l k.1 k.2
  obtain ⟨π, hπ⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff ℚ_[p] _).1 n)
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ_[p]) fun i => π (l (x i))
  choose r hr using hc
  let ι := algebraMap ℤ_[p] ℚ_[p]
  have ii : Function.Injective ι := Subtype.val_injective
  have sm : ∀ (t : ℤ_[p]) (w : ℂ_[p]), π (zC p t * w) = ι t * π w := fun t w => (congrArg π (Algebra.smul_def (ι t) w).symm).trans (π.map_smul _ _)
  have e : ∀ z : O, ι (∑ i, L i z * r i) = ι c * π (l z) := fun z => by
    rw [← q, b.2 _ a, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, hr, sm, Function.comp, q, Algebra.smul_def, mul_left_comm]
  have ad : ∀ u v : O, ∑ i, L i (u * v : O) * r i = ∑ i, L i u * r i + ∑ i, L i v * r i := fun u v => ii (by rw [map_add, e, e, e, k.2, map_add, mul_add])
  have ct : Continuous fun z : O => ∑ i, L i z * r i := continuous_finsetSum _ fun i _ => ((b.1 i).1.1.comp continuous_subtype_val).mul continuous_const
  refine ⟨.mk' (fun z => ofAdd (∑ i, L i z * r i)) fun u v => congrArg ofAdd (ad u v), continuous_ofAdd.comp ct, fun z => ?_, fun z w => congrArg ofAdd (ii ((e z).trans ?_))⟩
  · exact mul_ne_zero ((map_ne_zero_iff _ ii).2 (nonZeroDivisors.coe_ne_zero c)) hπ ((e y).symm.trans ((congrArg ι (ofAdd.injective z)).trans (map_zero ι)))
  · rw [w, map_zero, mul_zero, map_zero]
theorem apply_eq_zero_of_pairing_translates_eq_zero (h : IsIntersectionPairingFamily I) (ab : IsOpenAbelianQuotient O U) (k : ∀ y : U, y.1 ∈ O → ψ y = 1) {t : U} (tF : t.1 ∈ F) (t1 : ψ t ≠ 1) {y : U} (yO : y.1 ∈ O)
    (hy : ∀ u ∈ U, ∀ f ∈ F, f ∈ O → I O y (u⁻¹ * f * u) = 0) {d} (m : d ∈ pq ψ (Kf F U (invCharacter ψ))) : d y = 0 := by
  obtain ⟨o, le, cm⟩ := ab
  have cm := fun (a b : U) => cm (Subgroup.commutator_mem_commutator a.2 b.2)
  have nm : ∀ q ∈ U, ∀ z ∈ O, q * z * q⁻¹ ∈ O := fun q u z v => by simpa [commutatorElement_def] using mul_mem (cm ⟨q, u⟩ ⟨z, le v⟩) v
  have ke : ∀ q ∈ U, IsOpenInvariant (conj q) O := fun q u => ⟨o, fun z => ⟨fun v => by simpa [mul_assoc] using nm _ (inv_mem u) _ v, nm q u z⟩⟩
  have := O.quotient_finite_of_isOpen o
  have := O.finiteIndex_of_finite_quotient
  have := Fintype.ofFinite (U ⧸ O.subgroupOf U)
  have hl := u_ho h o yO
  let H : U → Y.Q → ℂ_[p] := fun u z => ψ u⁻¹ * zC p (I O y (u.1⁻¹ * z * u))
  have H1 : ∀ u : U, H (u : U ⧸ O.subgroupOf U).out = H u := fun u => by
    obtain ⟨w, e⟩ := QuotientGroup.mk_out_eq_mul (O.subgroupOf U) u
    funext z
    have := congrFun (form_comp_conj hl (inv_mem w.2 : w.1.1⁻¹ ∈ O)) (u.1⁻¹ * z * u)
    simp only [H, e, mul_inv_rev, map_mul, k w.1⁻¹ (inv_mem w.2), one_mul, ← this]
    simp [mul_assoc]
  let e : Y.Q → ℂ_[p] := fun z => ∑ q : U ⧸ O.subgroupOf U, H q.out z
  have e1 : Continuous e := continuous_finsetSum _ fun q _ => continuous_const.mul ((isForm_padicComplex_comp hl).1.comp (by fun_prop))
  have e2 : ∀ a ∈ O, ∀ b ∈ O, e (a * b) = e a + e b := fun a u b v => by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    have := (isForm_comp_of_isOpenInvariant hl (hasMultiplier_conj_one _).1 (ke _ (inv_mem q.out.2))).2.2 a u b v
    simp only [Function.comp, MulAut.conj_apply, inv_inv] at this
    simp only [H, this, map_add, mul_add]
  have e3 : ∀ (g : U) z, e (g * z * g.1⁻¹) = invCharacter ψ g * e z := fun g z => by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (MulAction.toPerm g⁻¹) _ _ fun q => ?_
    rw [MulAction.toPerm_apply, ← q.out_eq', MulAction.Quotient.smul_mk, H1, H1, invCharacter_apply]
    simp only [H, smul_eq_mul, mul_inv_rev, inv_inv, map_mul, Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc]
    rw [mul_left_comm, ← mul_assoc (ψ g⁻¹), ← map_mul, inv_mul_cancel, map_one, one_mul]
  have e0 : e 1 = 0 := by simpa using e2 1 (one_mem _) 1 (one_mem _)
  have t2 : invCharacter ψ t - 1 ≠ 0 := fun z => t1 (by simpa [sub_eq_zero.1 z] using DFunLike.congr_fun (invCharacter_mul_self ψ) t)
  obtain ⟨m1, m2⟩ := (mem_pq_iff (invCharacter_mul_self ψ)).1 m
  obtain ⟨B, -, hB⟩ := m2 (fun u => e ⁅t.1, u.1⁆ / (invCharacter ψ t - 1)) (mem_restrictionKernel_iff_exists_scalar.2 ⟨mem_Zc_iff_continuous_cocycle.2 ⟨(e1.comp (by simp only [commutatorElement_def]; fun_prop)).div_const _, fun u v => by
    rw [show ⁅t.1, (u * v).1⁆ = ⁅t.1, u.1⁆ * (u * ⁅t.1, v.1⁆ * u.1⁻¹) by simp only [commutatorElement_def]; push_cast; group, e2 _ (cm t u) _ (nm _ u.2 _ (cm t v)), e3, add_div, mul_div_assoc]⟩, 0, fun u v => by
    simp [e, H, hy _ (Subtype.prop _) _ (mul_mem (mul_mem (mul_mem tF v) (inv_mem tF)) (inv_mem v)) (cm t u), commutatorElement_def]⟩)
  have e4 : ∀ z ∈ O, e ⁅t.1, z⁆ / (invCharacter ψ t - 1) = e z := fun z v => by
    have := e2 z v _ (inv_mem v)
    rw [mul_inv_cancel, e0] at this
    rw [commutatorElement_def, e2 _ (nm _ t.2 z v) _ (inv_mem v), e3, div_eq_iff t2]
    linear_combination -this
  obtain ⟨d1, d2⟩ := mem_Zc_iff_continuous_cocycle.1 m1
  let j := Subgroup.inclusion le
  have d3 : ∀ a b : O, d (j (a * b)) = d (j a) + d (j b) := fun a b => by rw [map_mul, d2, k (j a) a.2, one_mul]
  obtain ⟨g, a, b, ε, r, du⟩ := additive_map_eq_sum_pairing_generators h o
  have cup := apply_surface_relator_eq_sum_cup_product (v := fun z : O => e z) (c := d ∘ j) (B := B ∘ j) (fun s t => e2 _ s.2 _ t.2) d3 (fun s t => by
    have := hB (j s) (j t)
    rw [invCharacter_apply, k _ (inv_mem s.2), k (j s) s.2] at this
    simpa [← e4 _ s.2, j] using this) a b
  have b1 : B 1 = 0 := by simpa [e0] using hB 1 1
  have : ∀ u : U, d y = ε * ∑ i, (H u (a i) * d (j (b i)) - H u (b i) * d (j (a i))) := fun u => by
    have := du (d ∘ j) ⟨d1.comp (continuous_subtype_val.subtype_mk _), d3⟩ ⟨_, nm _ u.2 _ yO⟩
    have q : ∀ z, I O (u * y * u.1⁻¹) z = I O y (u.1⁻¹ * z * u) := fun z => by simpa [mul_assoc] using (h O o).2.2.1 _ 1 (hasMultiplier_conj_one u.1) (ke _ u.2) y (u.1⁻¹ * z * u)
    have w : d (u * y * u⁻¹) = ψ u * d y := by
      have i : ψ u * ψ u⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
      rw [d2, d2, twistedCocycle_inv d2, map_mul, k y yO]; linear_combination (-d u) * i
    replace this := congrArg (ψ u⁻¹ * ·) (w.symm.trans this)
    simp only [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul] at this
    rw [this, mul_comm _ ε, mul_assoc, Finset.mul_sum]
    simp only [H, ← q]
    simp only [mul_sub, mul_assoc, Function.comp]
  have := Finset.sum_congr rfl fun (q : U ⧸ O.subgroupOf U) (_ : q ∈ Finset.univ) => this q.out
  rw [← Finset.mul_sum, Finset.sum_comm] at this
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul] at this
  rw [← Finset.sum_sub_distrib] at this
  simpa [b1, r] using this.trans (congrArg (ε * ·) cup.symm)
theorem e5_of (hh : VirtuallySolubleAction.SectionsFoxVectorsFibres ∧ VirtuallySolubleAction.PrimitivesFromValuesAndPairing ∧ VirtuallySolubleAction.SaturatedFamilies₂ ∧ VirtuallySolubleAction.BoundedFunctionRingProperties ∧ VirtuallySolubleAction.RisingFamiliesPersist ∧ DualsAreNorms) (k0 : K0) (v3 : V3) (v4 : V4) (e4 : E4) (g1 : G1') (g2 : G2) : E5 := by
  intro p _ Y G cG inf fo nr U₀ lo xz U le o
  obtain ⟨I, h⟩ := exists_isIntersectionPairingFamily intersection_numbers_exist Y
  obtain ⟨_, x, ω, u⟩ := u_as' universalStatement_holds Y U o
  replace u := ub_of_uv (proP_surfaceGroup Y) u
  have := u.1
  have := u.2.1
  have fv := fv_holds₂ u
  obtain ⟨_, -⟩ := (boundedRingNoetherianFactorial_holds p U fv).2.1
  have vc : ∀ {F}, IsVertexSubgroup G F → ∀ q, IsVertexSubgroup G (F.map (conj q).toMonoidHom) := fun v q => vertex_map_mulAut (G.le_normalizer (cG.1 ⟨q, rfl⟩)) v
  have dd := (u_as' sat_idem_and_exists_generic_point_env Y U o).1
  have th : ∀ {V : Type} [Group V] [TopologicalSpace V] {y : V} {s : Pt p V}, Continuous s → s y ≠ 1 → HoldsOffThinSet fun χ : Pt p V => χ y ≠ 1 := fun {V} _ _ y s c n =>
    ⟨_, sub_mem (character_apply_mem_boundedFunctions y) (character_apply_mem_boundedFunctions 1), ⟨s, trivial, c, by simpa [sub_eq_zero] using n⟩, fun ψ _ _ n o => n (by simp [o])⟩
  have P : ∀ F, IsVertexSubgroup G F → HoldsOffThinSet fun ψ : Pt p U => (∃ t : U, t.1 ∈ F ∧ ψ t ≠ 1) ∧ ContinuousTwistedCocycles ψ ≤ Kf F U ψ ⊔ pq ψ (Kf F U (invCharacter ψ)) := fun F v => by
    obtain ⟨y, l, a, d⟩ := (lo.2.2 U le o F v).1
    obtain ⟨s, s1, s2⟩ : ∃ s ∈ FiniteOrderCharacters₂ p U, s (y 0) ≠ 1 := by
      by_contra! n
      exact d (Matrix.det_eq_zero_of_column_eq_zero 0 fun i => killedByPadicCharacters_of_finiteOrderCharacters n _ (a i).2)
    have bk : ∀ ψ : Pt p U, Continuous ψ → TwistedCoboundaries ψ ≤ Kf F U ψ := fun ψ c => span_le.2 (by rintro _ rfl; exact mem_restrictionKernel_iff_exists_scalar.2 ⟨character_sub_one_mem_Zc c, 1, by simp⟩)
    have ks := u_as' hh.2.2.1 Y U (uc p U) _ o (fun _ _ => rfl) bk
    have pp2 := ((u_as' hh.2.2.1 Y U (uc p U) (sat (Kf F U)) o (fun _ _ => rfl) fun _ _ => le_sup_left).2.2.2 _ ks.1 ks.1).2.2
    refine holdsOffThinSubset_mono (Th_and_of_isDomain (th s1.continuous s2) (th_inverseChar ((boundedRingNoetherianFactorial_holds p U fv).2.2.2.2.2 U) (Th_and_of_isDomain (k0 p Y F U o).1 ((e4 p Y G cG inf fo nr U₀ lo xz U le o).2 F v)))) fun ψ _ c ⟨n, a1, a2, _⟩ => ⟨⟨_, (a 0).1, n⟩, ?_⟩
    have c' := continuous_invCharacter c
    have i : ψ * invCharacter ψ = 1 := (mul_comm _ _).trans (invCharacter_mul_self ψ)
    have z : ∀ ψ : Pt p U, Kf F U ψ ≤ ContinuousTwistedCocycles ψ := fun _ _ m => (mem_restrictionKernel_iff_exists_scalar.1 m).1
    have z' : ∀ (ψ : Pt p U) W, pq ψ W ≤ ContinuousTwistedCocycles ψ := fun _ _ _ m => (mem_pq_iff₂.1 m).1
    obtain ⟨_, b1, _, b2⟩ := dd ψ c
    obtain ⟨_, b3, _, b4⟩ := dd _ c'
    rw [← pq_pq_eq_self b2 b1 (le_sup_of_le_left (bk ψ c)) (sup_le (z ψ) (z' _ _))]
    refine (le_orthogonal_symm i le_rfl (bc_le_pq i c' le_rfl)).trans (orthogonal_antitone (le_of_le_of_eq (le_inf ((orthogonal_antitone le_sup_left).trans ((k0 p Y F U o).2 _ ψ c' i fun m => n ?_).2) ((orthogonal_antitone le_sup_right).trans_eq ?_)) a2))
    · simpa [show invCharacter ψ (y 0) = 1 from m (a 0).1] using DFunLike.congr_fun i (y 0)
    have := pq_pq_eq_self b4 b3 (bk _ c') (z _)
    rw [invCharacter_invCharacter] at this
    exact this.trans (a1.symm.trans (congrFun pp2 _).symm)
  obtain ⟨T, hT⟩ := (v4 p Y G cG inf fo nr).1
  have := U.quotient_finite_of_isOpen o
  obtain ⟨W, w1, w2⟩ := (hh.2.2.2.1 p U _ x ω u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2).2.1 _
    (holdsOffThinSet_forall_finite ((Set.finite_range fun w : T × (Y.Q ⧸ U) => w.1.1.map (conj w.2.out⁻¹).toMonoidHom).inter_of_left {F | IsVertexSubgroup G F}) fun F m => P F m.2)
  refine ⟨W, w1, fun ψ c a b O ab k S ⟨F, v, m⟩ => ?_⟩
  replace k : ∀ y : U, y.1 ∈ O → ψ y = 1 := fun y m => DFunLike.congr_fun k ⟨y, m⟩
  obtain ⟨⟨t, t1, t2⟩, sp⟩ : (∃ t : U, t.1 ∈ F ∧ ψ t ≠ 1) ∧ ContinuousTwistedCocycles ψ ≤ Kf F U ψ ⊔ pq ψ (Kf F U (invCharacter ψ)) := by
    obtain ⟨q, n⟩ := hT F v
    obtain ⟨r, e⟩ := QuotientGroup.mk_out_eq_mul U q
    have i : ∀ (F : Subgroup Y.Q) a b, (F.map (conj a).toMonoidHom).map (conj b).toMonoidHom = F.map (conj (b * a)).toMonoidHom := fun F a b => by rw [Subgroup.map_map, map_mul]; rfl
    obtain ⟨⟨_, ⟨f, f1, f2⟩, f3⟩, sp⟩ := w2 ψ c a b (F.map (conj (r⁻¹).1).toMonoidHom) ⟨⟨(⟨_, n⟩, q), (i _ _ _).trans (by simp only [e, mul_inv_rev, inv_mul_cancel_right]; rfl)⟩, vc v _⟩
    rename_i t
    refine ⟨⟨r * t * r⁻¹, by simpa [← f2, mul_assoc] using f1, by rwa [map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul]⟩, sp.trans (sup_le_sup ?_ (orthogonal_antitone (restrictionKernel_le_map_conj r⁻¹)))⟩
    refine (restrictionKernel_le_map_conj r).trans_eq ?_
    rw [i, ← Subgroup.coe_mul, mul_inv_cancel, Subgroup.coe_one, map_one]
    exact congrArg (Kf · U ψ) (Subgroup.map_id F)
  have oO := ab.1
  have lO := ab.2.1.trans le
  obtain ⟨_, x', ω', u'⟩ := u_as' universalStatement_holds Y O oO
  replace u' := ub_of_uv (proP_surfaceGroup Y) u'
  have := u'.1
  refine or_iff_not_imp_left.2 fun nl d md s cs hs χ mχ => ?_
  obtain ⟨φ, φ1, rfl⟩ := m.1.1
  have ad : ∀ {d}, d ∈ ContinuousTwistedCocycles ψ → isContinuousAdditiveMap₂ fun y : O => d (Subgroup.inclusion ab.2.1 y) := fun m => ⟨(mem_Zc_iff_continuous_cocycle.1 m).1.comp (continuous_subtype_val.subtype_mk _), fun a b => by simp only [map_mul, (mem_Zc_iff_continuous_cocycle.1 m).2, k (Subgroup.inclusion ab.2.1 a) a.2, one_mul]⟩
  have ai : ∀ z ∈ O, isContinuousAdditiveMap₂ fun y : O => zC p (I O z y) := fun z m => ⟨(isForm_padicComplex_comp (u_ho h oO m)).1.comp continuous_subtype_val, fun a b => (isForm_padicComplex_comp (u_ho h oO m)).2.2 _ a.2 _ b.2⟩
  refine ⟨mχ.1.mul cs, apply_translate_eq_zero_of_finite_order_translates (ad md) cs hs u' φ1 mχ.1 fun ζ z1 z2 => ?_⟩
  let H : Submonoid (Pt p O) := ⟨⟨{r | r ∈ FiniteOrderCharacters₂ p O ∧ ∀ χ ∈ {ψ : Pt p O | Continuous ψ ∧ φ ψ = 0}, χ * r ∈ {ψ : Pt p O | Continuous ψ ∧ φ ψ = 0}}, fun a b => ⟨a.1.mul b.1, fun χ m => mul_assoc χ _ _ ▸ b.2 _ (a.2 χ m)⟩⟩,
    .const 1, fun χ m => by rwa [mul_one]⟩
  refine ((mem_submonoid_of_forall_eq_one H (fun _ m => m.1) z1 fun y hy => z2 y ?_).2 χ mχ).2
  have kl : ∀ l : O → ℂ_[p], isContinuousAdditiveMap₂ l → (∀ s : Pt p O, Continuous s → (∀ y, l y = 0 → s y = 1) → ∀ χ ∈ {ψ : Pt p O | Continuous ψ ∧ φ ψ = 0}, χ * s ∈ {ψ : Pt p O | Continuous ψ ∧ φ ψ = 0}) → l y = 0 := fun l a b => by_contra fun n =>
    let ⟨s, s1, s2, s3⟩ := exists_mem_ch_ne_one_of_additive a.1 a.2 n; s2 (hy s ⟨s1, b s s1.continuous s3⟩)
  have kF : ∀ l : O → ℂ_[p], isContinuousAdditiveMap₂ l → (∀ f : O, f.1 ∈ F → l f = 0) → l y = 0 := fun l a b => by_contra fun n =>
    let ⟨l', c', n', z⟩ := exists_padicInt_hom_ne_one_of_additive_ne_zero oO a n
    n' (toAdd.injective (zC_injective ((kl (fun y => zC p (l' y).toAdd) ⟨SurfaceActionWeightCriterion.continuous_zC.comp c', by simp⟩ fun s c e => g1 p Y G cG inf fo nr U₀ lo xz O lO oO F v _ m l' c' (fun f n => z f (b f n)) s c
      fun f n => e f (by simp [show l' f = 1 from n])).trans (map_zero _).symm)))
  have kI : ∀ f ∈ F, f ∈ O → I O y f = 0 := fun f n n' => by
    obtain ⟨l, e⟩ := exists_monoidHom_eq_form (u_ho h oO n')
    obtain w | w := g2 p Y G cG inf fo nr U₀ lo xz O lO oO F v _ m ⟨f, n'⟩ l n ((isPairingDual_iff h oO n' l).2 ⟨1, by simp [e]⟩)
    · by_contra z
      obtain ⟨s, s1, s2, -⟩ := exists_mem_ch_ne_one_of_additive (ai _ y.2).1 (ai _ y.2).2 (t := ⟨f, n'⟩) fun q => z (zC_injective (q.trans (map_zero _).symm))
      exact nl ⟨_, th s1.continuous s2, w⟩
    rw [(h O oO).2.1, neg_eq_zero]
    exact zC_injective ((kl _ (ai f n') fun s c q => w s c fun z r => q z (by rw [e, show l z = 1 from r]; simp)).trans (map_zero _).symm)
  obtain ⟨d, m1, d', m2, rfl⟩ := mem_sup.1 (sp md)
  obtain ⟨m1, r, m3⟩ := mem_restrictionKernel_iff_exists_scalar.1 m1
  rw [Pi.add_apply, show d _ = 0 from kF _ (ad m1) fun f n => by rw [m3 _ n, k _ f.2, sub_self, mul_zero], zero_add]
  refine apply_eq_zero_of_pairing_translates_eq_zero h ab k t1 t2 y.2 (fun g n f f1 f2 => ?_) m2
  have nO : g⁻¹ * f * g ∈ O := by simpa [commutatorElement_def] using mul_mem (ab.2.2 (Subgroup.commutator_mem_commutator (inv_mem n) (ab.2.1 f2))) f2
  have nF : g⁻¹ * f * g ∈ F.map (conj g⁻¹).toMonoidHom := ⟨f, f1, by simp⟩
  by_cases e : ∀ q ∈ O, F.map (conj g⁻¹).toMonoidHom ≠ F.map (conj q).toMonoidHom
  · rw [(h O oO).2.1, neg_eq_zero]
    refine zC_injective ((kF _ (ai _ nO) fun a n => ?_).trans (map_zero _).symm)
    rw [(h O oO).2.1, (pairing_zero_iff h oO).1 (((v3 p Y G cG inf fo nr F _ O v (vc v _) oO).2 e).1 a n _ nF)]; simp
  push Not at e
  obtain ⟨q, q1, e⟩ := e
  obtain ⟨f', f3, e⟩ := e.le nF
  exact e ▸ (congrFun (form_comp_conj (u_ho h oO y.2) q1) f').trans (kI f' f3 (by simpa [← e, mul_assoc] using mul_mem (mul_mem (inv_mem q1) nO) q1))
end ProPGrothendieck.SO.U
