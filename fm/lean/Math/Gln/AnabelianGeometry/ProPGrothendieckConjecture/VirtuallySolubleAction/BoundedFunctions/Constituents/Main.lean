import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Constituents.BoundedElements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Constituents.TraceForm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Constituents.CohomologyTrace
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.InversePoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.HomologyLemmas

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR MvPowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped MvPowerSeries.WithPiTopology Classical
set_option maxHeartbeats 600000 in
open MonoidAlgebra TrivSqZeroExt in
theorem exists_sections_mem_annihilator_iff_class : ForAllGroupsAndSublayers fun p _ _ _ _ _ G _ U => ∀ U₀, U ≤ U₀ → ∀ K ≤ HomologyTrivialStabilizer p G U, ∀ t : Prop, ∃ (J : Type) (β : J → Pt p U → (U → U) →₀ ℂ_[p]), (∀ j, (∀ k, (β j · k) ∈ BoundedCharacterFunctions p U) ∧ ∃ T : Finset (U → U), ↑T ⊆ rs K U ∧
    ∀ ψ, (β j ψ).support ⊆ T) ∧ HoldsOffThinSet fun ψ => ∀ S' S, IsSimpleStep₃ (rs K U) ψ S' S → ((∀ j, β j ψ ∈ an (rs K U) S' S) ↔ (R2' U₀ (rs K U) ψ S' S ↔ ¬ t)) := by
  intro p _ Q _ _ _ _ _ _ g a b G₀ h1 h2 h3 h4 h5 E _ _ _ _ κ h6 h7 U₁ h8 h9 U l₁ op U₀ le K lK τ
  have o₀ := Subgroup.isOpen_mono le op
  obtain ⟨O₀, l₀, c₀⟩ := exists_characteristic_le_of_proPSurfaceGroup h2 h3 ⟨U, op⟩
  obtain ⟨r, e, hr⟩ := ((deepGroupProperties_holds p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₁ h8 h9 U l₁ op).2 O₀ l₀ c₀).2.2 K lK
  obtain ⟨h, x, χ, u⟩ := universalStatement_holds p Q g a b G₀ h1 h2 h3 h4 h5 U op
  obtain ⟨h₀, x₀, _, u₀⟩ := universalStatement_holds p Q g a b G₀ h1 h2 h3 h4 h5 U₀ o₀
  obtain ⟨π, π1, π2, π3⟩ := exists_dual_basis_continuousAdditiveOn o₀ u₀.2.1
  have ub := ub_of_uv h2 u
  obtain ⟨_, ⟨_, -⟩, -⟩ := boundedRingNoetherianFactorial_holds p U (fv_holds₂ ub)
  obtain ⟨ι, cι, hι⟩ := exists_continuous_ringHom_comp_eq ub (fv_holds₂ ub) (θ := uc p U) continuous_id (ζ := 1) (.const 1) fun _ _ => (mul_one _).symm
  obtain ⟨-, -, -, _, x', -, -, -, f6⟩ := fv_holds₂ ub
  have := i1_fd (p := p) x' f6
  obtain ⟨ε, cε, iε⟩ := exists_continuous_injective_ringHom (p := p) (I := Fin h ⊕ Fin h)
  have cv (Ψ : ContinuousCharacterPoint p U) : Continuous ((vl Ψ).comp ι) := (continuous_boundedFunctionRing_value Ψ).comp cι
  have vχ (Ψ : ContinuousCharacterPoint p U) y : (vl Ψ).comp ι (χ y) = Ψ.1 y := congrArg (vl Ψ) (DFunLike.congr_fun hι y)
  let n (k : K) : U → U := r k⁻¹
  have n1 : n 1 = id := by simp only [n, inv_one, map_one]; rfl
  have nm k k' : n (k * k') = n k' ∘ n k := by simp only [n, mul_inv_rev, map_mul]; rfl
  rw [e, show (Set.range fun k => ⇑(r k)) = Set.range n from (inv_surjective.range_comp fun k => ⇑(r k)).symm]
  have hN : isPointPreservingMonoid p (Set.range n) := ⟨⟨1, n1⟩, by rintro _ ⟨k, rfl⟩ _ ⟨k', rfl⟩; exact ⟨_, nm k' k⟩, by rintro _ ⟨k, rfl⟩; exact ⟨r k⁻¹, rfl, (hr _).1, (hr _).2.2⟩⟩
  choose t ht using fun k : K => exists_series_eq_trace_on_cohomology h1 h2 u (r k⁻¹) (hr _).1 fun y => iε ((hr _).2.2 (ε.toMonoidHom.comp χ) (cε.comp u.2.2.1) y)
  have un (Ψ : ContinuousCharacterPoint p U) (o : Ψ.1 ≠ 1) : ∃ i, (vl Ψ).comp ι (X i) ≠ 0 := not_forall.1 fun z => o (MonoidHom.ext fun y => (vχ Ψ y).symm.trans (kl_one (exists_foxVector h1 h2 u) _ z y))
  have pt (Ψ : ContinuousCharacterPoint p U) (o : Ψ.1 ≠ 1) := c0_pt n1 nm hN Ψ.2 (t := vl Ψ ∘ ι ∘ t) fun k => ht k _ _ _ (cv Ψ) (MonoidHom.ext fun y => (vχ Ψ y).symm) ((un Ψ o).imp fun _ => Ne.isUnit)
  let ω : ContinuousCharacterPoint p U := ⟨ε.toMonoidHom.comp χ, cε.comp u.2.2.1⟩
  have eω : (vl ω).comp ι = ε := ringHom_ext_of_character ub (cv ω) cε (vχ ω)
  obtain ⟨σ, hσ⟩ := (pt ω fun o => by
    have := iε ((DFunLike.congr_fun o (x (.inl ⟨0, zero_lt_two.trans_le u.2.1.1⟩))).trans (map_one ε).symm)
    simpa [u.2.2.2, coeff_X, MvPowerSeries.coeff_one] using congrArg (MvPowerSeries.coeff (.single (Sum.inl ⟨0, zero_lt_two.trans_le u.2.1.1⟩) 1)) this).1
  obtain ⟨Δ, d0, _, v, w, q⟩ := c0_gram iε ((LinearMap.mul _ _).compr₂ (c0L t)) (LinearMap.range (LinearMap.pi fun y => LinearMap.trace _ _ ∘ₗ LinearMap.mulRight _ (σ (mapRingHom K ε y)))) fun z =>
    ⟨σ (mapRingHom K ε z), funext fun y => by simpa [← c0_lm, ← eω] using (hσ (mapRingHom K ε (z * y))).symm⟩
  let δ j (k : K) := ∑ i, C (π j (x i)) * onePlusXMulPderiv i (t k)
  obtain ⟨d, d1, ⟨d', rfl⟩, I, -, H⟩ := c0_alg (C := ℂ_[p]) (isDualFamily_mapRingHom ι (show isDualFamily (c0L t) Δ v w from q)) (fun o => d0 (iε (by rw [← eω, RingHom.comp_apply, o, map_zero, map_zero]))) (fun j => ι ∘ δ j) τ
  refine ⟨I, fun s ψ => if c : Continuous ψ then (s.1.coeff.mapDomain n).mapRange (vl ⟨ψ, c⟩) (map_zero _) else 0, fun s => ⟨fun k => (mem_Bf_iff_comp_val_mem_Br _).2 (Set.mem_of_eq_of_mem (funext fun Ψ => ?_) (s.1.coeff.mapDomain n k).2),
    (s.1.coeff.mapDomain n).support, fun k m => by_contra fun o => Finsupp.mem_support_iff.1 m (Finsupp.mapDomain_of_notMem_range _ _ o), fun ψ => ?_⟩,
    holdsOffThinSubset_mono (Th_and_of_isDomain (th_ne u.2.1) ((Th_iff_exists_ne_zero_function (R := fun ψ => ∀ c, vl ⟨ψ, c⟩ (ι Δ * d') ≠ 0)).2 ⟨_, d1, fun Ψ o _ => o⟩)) fun ψ _ c ⟨o, z⟩ S' S s => ?_⟩
  · simp only [Function.comp_apply, dif_pos Ψ.2]; rfl
  · dsimp only
    split_ifs
    exacts [Finsupp.support_mapRange, Finset.empty_subset _]
  obtain ⟨Ψ, rfl⟩ : ∃ Ψ : ContinuousCharacterPoint p U, Ψ.1 = ψ := ⟨⟨ψ, c⟩, rfl⟩
  replace z : vl Ψ _ ≠ 0 := z c
  obtain ⟨⟨σ, hσ⟩, gd, rd⟩ := pt Ψ o
  have tr y z : c0L (vl Ψ ∘ ι ∘ t) (y * z) = c0L (vl Ψ ∘ ι ∘ t) (z * y) := by rw [hσ, hσ, map_mul σ, map_mul σ, LinearMap.trace_mul_comm]
  have D f (m : isContinuousAdditiveOn₂ U₀ f) : ∃ ev : SurfacePowerSeriesRing p h →+* DualNumber ℂ_[p], IR.klF ev = (vl Ψ).comp ι ∧ snd ∘ ev ∘ t = ∑ j, f (x₀ j) • vl Ψ ∘ ι ∘ δ j ∧ (∀ k k', (snd ∘ ev ∘ t) (k * k') = (snd ∘ ev ∘ t) (k' * k)) ∧
      (Kw (Set.range n) Ψ.1 S' S (f ∘ (↑)) ↔ ∀ a b, memOtherKernels (constituentAnnihilators n Ψ.1) (compatibleAlgebraSubmodule n S' S) a → memOtherKernels (constituentAnnihilators n Ψ.1) (compatibleAlgebraSubmodule n S' S) b → c0L (snd ∘ ev ∘ t) (a * b) = 0) := by
    let θ : U →* DualNumber ℂ_[p] := ⟨⟨fun y => ⟨Ψ.1 y, Ψ.1 y * f y⟩, by ext <;> simp [show f 1 = 0 by simpa using m.2 1 (one_mem _) 1 (one_mem _)]⟩, fun y z => TrivSqZeroExt.ext (Ψ.1.map_mul y z) (show Ψ.1 (y * z) * f (y * z : U) = Ψ.1 y * (Ψ.1 z * f z) + Ψ.1 y * f y * Ψ.1 z by rw [map_mul, Subgroup.coe_mul, m.2 _ (le y.2) _ (le z.2)]; ring)⟩
    have cθ : Continuous θ := c.prodMk (c.mul (m.1.mono le).domRestrict)
    obtain ⟨ev, c1, c2⟩ := (t_conj_range_of_uv foxVectorStatement_holds h1 h2 u).2.2.1 (θ.comp (Subgroup.subtype _)) (cθ.comp continuous_subtype_val)
    replace c2 y : ev (χ y) = θ y := DFunLike.congr_fun c2 ⟨y, trivial⟩
    have c3 := ringHom_ext_of_character ub (continuous_fst_eval c1) (cv Ψ) fun y => (congrArg fst (c2 y)).trans (vχ Ψ y).symm
    refine ⟨ev, c3, funext fun k => (snd_eval_eq_sum_onePlusXMulPderiv_surface u c1 (l := f) (fun y => by rw [c2]; rfl) _).trans ?_, killsDirection_iff_vanishes_on_memOtherKernels nm (θ := θ) (fun _ => rfl) fun k => (ht k _ ev θ c1 (MonoidHom.ext fun y => (c2 y).symm)
      ((un Ψ o).imp fun i z => isUnit_iff_isUnit_fst.2 (Ne.isUnit (by rwa [← kl_F, c3])))).imp fun A z => ⟨z.1, congrArg snd z.2⟩⟩
    have cC a : vl Ψ (ι (C a)) = zC p a := congrFun (PadicInt.denseRange_intCast.equalizer ((cv Ψ).comp WithPiTopology.continuous_C) continuous_padicInt_to_padicComplex₂ (funext fun _ => by simp)) a
    simp only [c3, δ, Finset.sum_apply, Pi.smul_apply, Function.comp_apply, map_sum, map_mul, cC, smul_eq_mul, Finset.mul_sum, RingHom.comp_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by rw [π3 f m _ (le (x i).2), Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
  have L (c : Fin h₀ ⊕ Fin h₀ → ℂ_[p]) y : c0L (∑ j, c j • vl Ψ ∘ ι ∘ δ j) y = ∑ j, c j * c0L (vl Ψ ∘ ι ∘ δ j) y := by
    simpa using LinearMap.congr_fun (LinearMap.ext_on_range c0_s1 (f := c0L (∑ j, c j • vl Ψ ∘ ι ∘ δ j)) (g := ∑ j, c j • c0L (vl Ψ ∘ ι ∘ δ j)) fun k => by simp [linearExtension_single_eq_mul]) y
  have D1 j := D _ (additive_zC_comp_of_IsHom (π1 j))
  simp only [π2, apply_ite (zC p), map_one, map_zero, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at D1
  have D2 l m (hl : IsZeroExtendedHom U₀ l) (hm : IsZeroExtendedHom U₀ m) (α β : ℂ_[p]) : Kw (Set.range n) Ψ.1 S' S ((α • l + β • m) ∘ (↑)) ↔ ∀ a b, memOtherKernels (constituentAnnihilators n Ψ.1) (compatibleAlgebraSubmodule n S' S) a → memOtherKernels (constituentAnnihilators n Ψ.1) (compatibleAlgebraSubmodule n S' S) b →
      ∑ j, (α * l (x₀ j) + β * m (x₀ j)) * c0L (vl Ψ ∘ ι ∘ δ j) (a * b) = 0 := by
    obtain ⟨ev, -, e1, -, e2⟩ := D (α • l + β • m) ⟨((hl.1.const_smul α).add (hm.1.const_smul β)).continuousOn, fun y s z t => by simp [hl.2.2 y s z t, hm.2.2 y s z t]; ring⟩
    simpa only [e1, L, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using e2
  refine .trans ?_ ((H (vl Ψ) z _ ⟨tr, fun j => let ⟨_, _, e, f, _⟩ := D1 j; c0_tr (e ▸ f), gd, rd, fun j a b ha hb => ?_⟩ _ ⟨S', S, s, rfl⟩).trans (iff_congr ⟨?_, ?_⟩ .rfl))
  · simp only [Set.forall_mem_image, Subtype.forall, dif_pos c, c0_mp]
    exact forall₂_congr fun y _ => iff_of_eq (congrArg (· ∈ _) (Finsupp.mapDomain_mapRange _ _ _ _ (map_add _)).symm)
  · obtain ⟨ev, e1, e2, -⟩ := D1 j
    have e3 : fst ∘ ev ∘ t = vl Ψ ∘ ι ∘ t := funext fun k => DFunLike.congr_fun e1 _
    exact e2 ▸ snd_form_mul_eq_zero_of_mem_fst_radical q ev (fun o => z (by rw [map_mul, show vl Ψ (ι Δ) = 0 from (DFunLike.congr_fun e1 Δ).symm.trans o, zero_mul])) (e3 ▸ ha) (e3 ▸ fun y => (tr y b).trans (hb y))
  · rintro ⟨j, k, a, b, a', b', i1, i2, i3, i4, m⟩
    refine ⟨_, _, additive_indicator_of_continuousAdditiveOn o₀ (additive_zC_comp_of_IsHom (π1 j)), additive_indicator_of_continuousAdditiveOn o₀ (additive_zC_comp_of_IsHom (π1 k)), fun α β w => ?_⟩
    rw [D2 _ _ (additive_indicator_of_continuousAdditiveOn o₀ (additive_zC_comp_of_IsHom (π1 j))) (additive_indicator_of_continuousAdditiveOn o₀ (additive_zC_comp_of_IsHom (π1 k)))] at w
    simp only [Set.indicator_of_mem (x₀ _).2, π2, apply_ite (zC p), map_one, map_zero, add_mul, mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at w
    exact ⟨(mul_eq_zero.1 (by linear_combination c0L (vl Ψ ∘ ι ∘ δ k) (a' * b') * w a b i1 i2 - c0L (vl Ψ ∘ ι ∘ δ k) (a * b) * w a' b' i3 i4)).resolve_right (sub_ne_zero.2 m),
      (mul_eq_zero.1 (by linear_combination c0L (vl Ψ ∘ ι ∘ δ j) (a * b) * w a' b' i3 i4 - c0L (vl Ψ ∘ ι ∘ δ j) (a' * b') * w a b i1 i2)).resolve_right (sub_ne_zero.2 m)⟩
  · rintro ⟨l, m, hl, hm, w⟩
    by_contra o
    obtain ⟨α, β, e1, e2⟩ := c0_r2 (D := fun j (y : Subtype (memOtherKernels (constituentAnnihilators n Ψ.1) (compatibleAlgebraSubmodule n S' S)) × Subtype (memOtherKernels (constituentAnnihilators n Ψ.1) (compatibleAlgebraSubmodule n S' S))) => c0L (vl Ψ ∘ ι ∘ δ j) (y.1.1 * y.2.1))
      (fun j k y y' => by_contra fun m => o ⟨j, k, _, _, _, _, y.1.2, y.2.2, y'.1.2, y'.2.2, m⟩) (fun j => l (x₀ j)) fun j => m (x₀ j)
    exact e2 (w α β ((D2 l m hl hm α β).2 fun a b i i' => e1 (⟨a, i⟩, ⟨b, i'⟩)))
theorem c0s_holds : c0S := fun p _ Q _ _ _ _ _ _ g a b G₀ h1 h2 h3 h4 h5 E _ _ _ _ κ h6 h7 U₀ h8 h9 U le op => exists_sections_mem_annihilator_iff_class p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 U₀ h8 h9 U le op U₀ le
theorem c0_of (_ : BoundedFunctionRingProperties) (un : SpansStabiliseUniformly) : C0 := c0_core un (saturatedFamilies_of_boundedRingNoetherianFactorial boundedRingNoetherianFactorial_holds primitivesFromValuesAndPairing_holds) c0s_holds
end ProPGrothendieck.VirtuallySolubleAction
