import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.Cocycles
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Cocycles.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Cocycles.SplittingSwapLemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.StableFamilies.CharacteristicSubgroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.UniversalCharacter.Sections

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.IR Module Submodule
open scoped commutatorElement
section
variable {p : ℕ} [Fact p.Prime] {U K : Type} [Group U] [TopologicalSpace U] [Group K] {r : K →* MulAut U} {ψ χ : Pt p U}
theorem comp_aut_mem_cocycles (ct : ∀ k, Continuous (r k)) (f : ∀ k y, ψ (r k y) = ψ y) (k) {c} (m : c ∈ ContinuousTwistedCocycles ψ) : c ∘ r k ∈ ContinuousTwistedCocycles ψ :=
  mem_continuousTwistedCocycles_iff₂.2 ⟨(mem_continuousTwistedCocycles_iff₂.1 m).1.comp (ct k), fun s t => by simp only [Function.comp_apply, map_mul, (mem_continuousTwistedCocycles_iff₂.1 m).2, f]⟩
theorem comp_commutator_sub_mem_coboundaries (ct : ∀ k, Continuous (r k)) (f : ∀ k y, ψ (r k y) = ψ y) (f' : ∀ k y, χ (r k y) = χ y) (B : (U → ℂ_[p]) →ₗ[ℂ_[p]] (U → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p])
    (hB : ∀ v ∈ ContinuousTwistedCocycles ψ, ∀ c ∈ ContinuousTwistedCocycles χ, (∃ b, IsCupProductPrimitive₂ ψ χ v c b) ↔ B c v = 0) (pe : pq χ (ContinuousTwistedCocycles ψ) = TwistedCoboundaries χ) (e : ∀ y, ψ y * χ y = 1) {W c} (w : ∀ k, ∀ v ∈ ContinuousTwistedCocycles ψ, v ∘ r k - v ∈ W) (m : c ∈ pq χ W) :
    ∀ k ∈ commutator K, c ∘ r k - c ∈ TwistedCoboundaries χ := by
  obtain ⟨z, m⟩ := (mem_pq_iff_of_mul_eq_one e).1 m
  have cp : ∀ (v : U → ℂ_[p]) k l, (v ∘ r k) ∘ r l = v ∘ r (k * l) := fun v k l => by rw [map_mul]; rfl
  have c1 : ∀ v : U → ℂ_[p], v ∘ r 1 = v := fun v => by rw [map_one]; rfl
  have bk : ∀ k, ∀ v ∈ TwistedCoboundaries χ, v ∘ r k ∈ TwistedCoboundaries χ := fun k v o => (comp_eq_self_of_mem_bc (f' k) o).symm ▸ o
  have ev : ∀ k, ∃ a : ℂ_[p], c ∘ r k - a • c ∈ TwistedCoboundaries χ := fun k => by
    have z' := comp_aut_mem_cocycles ct f' k z
    have := mem_span_of_iInf_ker_le_ker (L := fun _ : Unit => (B c).domRestrict (ContinuousTwistedCocycles ψ)) (K := (B (c ∘ r k)).domRestrict (ContinuousTwistedCocycles ψ)) ((iInf_const ..).trans_le fun v (o : B c v = 0) => by
      have v' := comp_aut_mem_cocycles ct f k⁻¹ v.2
      obtain ⟨b, h⟩ := (hB _ v' c z).2 (by simpa [o] using (hB _ (sub_mem v' v.2) c z).1 (m _ (w k⁻¹ v v.2)))
      exact (hB _ v.2 _ z').1 ⟨b ∘ r k, h.1.comp (ct k), fun s t => by simp [h.2, f, f']⟩)
    rw [Set.range_const, mem_span_singleton] at this
    obtain ⟨a, h⟩ := this
    have q := sub_mem z' (smul_mem _ a z)
    refine ⟨a, pe.le ((mem_pq_iff_of_mul_eq_one e).2 ⟨q, fun v o => (hB v o _ q).2 ?_⟩)⟩
    have := LinearMap.congr_fun h ⟨v, o⟩
    simp only [LinearMap.smul_apply, LinearMap.domRestrict_apply] at this
    simp [← this]
  choose a ev using ev
  have e2 : ∀ k l, c ∘ r (k * l) - (a k * a l) • c ∈ TwistedCoboundaries χ := fun k l => by
    convert add_mem (bk l _ (ev k)) (smul_mem _ (a k) (ev l)) using 1
    ext y; simp; ring
  let H : Subgroup K := ⟨⟨⟨{k | c ∘ r k - c ∈ TwistedCoboundaries χ}, fun {k l} s t => by
    convert add_mem (bk l _ s) t using 1
    refine Iff.of_eq (congrArg (· ∈ TwistedCoboundaries χ) ?_)
    ext y; simp⟩, show _ ∈ TwistedCoboundaries χ by rw [c1, sub_self]; exact zero_mem _⟩, fun {k} s => show _ ∈ TwistedCoboundaries χ by
    convert neg_mem (bk k⁻¹ _ s) using 1
    ext y; simp⟩
  refine (Subgroup.commutator_le (H₃ := H)).2 fun k _ l _ => show _ ∈ TwistedCoboundaries χ from ?_
  convert bk (k⁻¹ * l⁻¹) _ (sub_mem (e2 k l) (e2 l k)) using 1
  ext y; simp [commutatorElement_def, mul_comm]
theorem exists_bilinear_isCupProductPrimitive_iff {I : Type} [Fintype I] (x : I → U) (J : I → I → ℂ_[p]) (t : ∀ v ∈ ContinuousTwistedCocycles ψ, ∀ c ∈ ContinuousTwistedCocycles χ, ∀ w, (∃ b, IsCupProductPrimitive₂ ψ χ v c b ∧ b ∘ x = w) ↔ 0 = ∑ i, ∑ j, J i j * v (x i) * c (x j)) :
    ∃ B : (U → ℂ_[p]) →ₗ[ℂ_[p]] (U → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p], ∀ v ∈ ContinuousTwistedCocycles ψ, ∀ c ∈ ContinuousTwistedCocycles χ, (∃ b, IsCupProductPrimitive₂ ψ χ v c b) ↔ B c v = 0 :=
  ⟨∑ i, ∑ j, (LinearMap.proj (x j) : _ →ₗ[ℂ_[p]] _).smulRight (J i j • LinearMap.proj (x i)), fun v s c o => .trans ⟨fun ⟨b, q⟩ => (t v s c o _).1 ⟨b, q, rfl⟩, fun q => ((t v s c o 0).2 q).imp fun _ => And.left⟩ (by
    rw [eq_comm]; simp [mul_comm])⟩
variable [IsDomain (Br p U)] {Y : Fa p U}
theorem section_comp_sub_mem_fibre (sy : sat Y = Y) (ct : ∀ k, Continuous (r k)) (f : ∀ k, ∀ ψ : Pt p U, Continuous ψ → ∀ y, ψ (r k y) = ψ y) (th : HoldsOffThinSet fun ψ => yk (Set.range fun k => ⇑(r k)) ψ (ContinuousTwistedCocycles ψ) = Y ψ) (Ψ : ContinuousCharacterPoint p U) (k) :
    ∀ v ∈ vs (vl Ψ) (CocycleSectionsAlongFamily (uc p U)), v ∘ r k - v ∈ Y Ψ.1 := fun v o => by
  refine (span_le (p := (Y Ψ.1).comap (LinearMap.funLeft _ _ (r k) - LinearMap.id))).2 ?_ o
  rintro _ ⟨s, t, rfl⟩
  have t' := mem_zs_uc_iff.1 t
  have j : ∀ Ψ : ContinuousCharacterPoint p U, vl Ψ ∘ (s ∘ r k - s) = (vl Ψ ∘ s) ∘ r k - vl Ψ ∘ s := fun Ψ => funext fun y => map_sub _ _ _
  change (vl Ψ ∘ s) ∘ r k - vl Ψ ∘ s ∈ Y Ψ.1
  rw [← j, ← sy, sat_eq_coboundaries_sup_vs]
  refine mem_sup_right (comp_mem_valueSpan _ (mem_sc_iff.2 ⟨mem_zs_uc_iff.2 fun Ψ => ?_, holdsOffThinSubset_mono th fun θ _ _ i c' => i.le (mem_sup_right (subset_span ⟨_, ⟨k, rfl⟩, _, t' ⟨θ, c'⟩, j _⟩))⟩))
  rw [j]
  exact sub_mem (comp_aut_mem_cocycles ct (fun k => f k _ Ψ.2) k (t' Ψ)) (t' Ψ)
theorem comp_eq_self_of_mem_saturation {k : U → U} (P : ∀ ω : Pt p U, Continuous ω → ∀ c ∈ Y ω, c ∘ k = c) (Ψ : ContinuousCharacterPoint p U) (f : ∀ y, Ψ.1 (k y) = Ψ.1 y) : ∀ v ∈ sat Y Ψ.1, v ∘ k = v := fun v o => by
  refine (sup_le (fun v o => comp_eq_self_of_mem_bc f o) (span_le.2 ?_) : _ ≤ LinearMap.eqLocus (LinearMap.funLeft ℂ_[p] ℂ_[p] k) LinearMap.id) ((sat_eq_coboundaries_sup_vs Ψ).le o)
  rintro _ ⟨s, t, rfl⟩
  obtain ⟨f, f0, t⟩ := Th_iff_exists_ne_zero_function.1 (mem_sc_iff.1 t).2
  have : ∀ y, s (k y) = s y := fun y => mul_left_cancel₀ f0 (boundedFunctionRing_ext fun Ψ => by
    rw [map_mul, map_mul]
    by_cases q : vl Ψ f = 0
    · simp [q]
    · exact congrArg _ (congrFun (P _ Ψ.2 _ (t Ψ q Ψ.2)) y))
  exact funext fun y => congrArg (vl Ψ) (this y)
end
theorem exists_mem_commutator_eq_restriction {Q : Type} [Group Q] {U : Subgroup Q} {K : Subgroup (MulAut Q)} {r : K →* MulAut U} (h : ∀ k y, (r k y).1 = k.1 y) {k'} (m : k' ∈ rs ⁅K, K⁆ U) : ∃ k ∈ commutator K, k' = r k := by
  obtain ⟨_, m, e⟩ := m
  obtain ⟨k, o, rfl⟩ := K.map_subtype_commutator.ge m
  exact ⟨k, o, funext fun y => Subtype.ext ((e y).trans (h k y).symm)⟩
theorem orthogonalIsFixed_of (H : SectionsFoxVectorsFibres ∧ PrimitivesFromValuesAndPairing ∧ SaturatedFamilies₂ ∧ DeepGroupProperties ∧ BoundedFunctionRingProperties ∧ SpansStabiliseUniformly ∧ CommonConstituentsAreRare ∧ RisingFamiliesPersist) : OrthogonalIsFixed := by
  obtain ⟨kz, kp, -, ke, -⟩ := H
  intro p hp Q _ _ _ _ _ _ g a b G₀ p2 hQ h3 h4 h5 E _ _ _ _ κ h6 h7 U₀ h8 h9 Y m pe ym _ _ _ _ _ U le oU
  obtain ⟨O₁, l, cr⟩ := exists_characteristic_le_of_isProPSurfaceGroup hQ h3 U oU
  obtain ⟨O, d, c₂, yz⟩ := (ym U le oU).2
  replace ke := (ke p Q g a b G₀ p2 hQ h3 h4 h5 E κ h6 h7 U₀ h8 h9 U le oU).2
  obtain ⟨h, x, χ, u⟩ := universalStatement_holds p Q g a b G₀ p2 hQ h3 h4 h5 U oU
  obtain ⟨f1, f2, -⟩ := kf_holds p Q g a b G₀ p2 hQ h3 h4 h5 U U oU oU
  obtain ⟨-, -, z2⟩ := kz p Q g a b G₀ p2 hQ h3 h4 h5 U h x χ U u f1 (uc p U) ⟨id, 1, continuous_id, IsLocallyConstant.const _, fun _ _ => (mul_one _).symm⟩
  obtain ⟨J, -, kp⟩ := kp p Q g a b G₀ p2 hQ h3 h4 h5 U h x χ (U × U) u f2 ((uc p _).comp (.inl _ _)) ((uc p _).comp (.inr _ _))
    ⟨(·, 1), 1, by fun_prop, .const 1, fun _ _ => (mul_one _).symm⟩ ⟨(1, ·), 1, by fun_prop, .const 1, fun _ _ => (mul_one _).symm⟩
  obtain ⟨-, ⟨_, -⟩, -⟩ := boundedRingNoetherianFactorial_holds p _ f1
  have sy := (pe.1.2 U le oU).1.1
  generalize κ.range = G at *
  refine ⟨O ⊓ O₁, d + 2, ⟨c₂.1.inter cr.1, fun k c y o => ⟨c₂.2 k c y o.1, cr.2 k c y o.2⟩⟩, fun O' l' d' dl cr' => ?_⟩
  obtain ⟨k1, -, k2⟩ := ke O' (l'.trans (inf_le_right.trans l)) cr'
  replace k1 := fun n => (dr_le_self n).trans k1
  choose r e hr using fun n => k2 _ (k1 n)
  have A : ∀ n ≥ d, ∀ ψ : Pt p U, Continuous ψ → ∀ k, ∀ v ∈ ContinuousTwistedCocycles ψ, v ∘ r n k - v ∈ Y U ψ := fun n dn ψ c k v o => by
    by_cases q : ψ = 1
    · subst q
      rw [show v ∘ r n k = v from funext fun y => cocycle_one_apply_eq_of_mem_nn oU (k1 n k.2) o y _ ((hr n k).2.1 y), sub_self]
      exact zero_mem _
    have := yz O' (l'.trans inf_le_left) n dn cr'
    rw [e] at this
    exact section_comp_sub_mem_fibre sy (fun k => (hr n k).1) (fun k => (hr n k).2.2) this ⟨ψ, c⟩ k v (((z2 ⟨ψ, c⟩ ψ rfl).2.1 q).1.le o)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ d' by omega)
  have P : ∀ ω : Pt p U, Continuous ω → ∀ c ∈ ⨅ ψ, ⨅ _ : ψ * ω = 1, pq ω (Y U ψ), ∀ k ∈ rs (dr (HomologyTrivialStabilizer p G O') (n + 2)) U, c ∘ k = c := fun ω cω c o k i => by
    obtain ⟨ψ, cψ, i1⟩ : ∃ ψ : Pt p U, Continuous ψ ∧ ∀ y, ψ y * ω y = 1 := ⟨⟨⟨fun y => ω y⁻¹, by simp⟩, fun _ _ => by simp [mul_comm]⟩, cω.comp continuous_inv, fun y => (map_mul ω _ _).symm.trans (by simp)⟩
    have i2 : ψ * ω = 1 := MonoidHom.ext i1
    obtain ⟨t1, t2⟩ := kp ⟨ψ.coprod ω, cψ.fst'.mul cω.snd'⟩ ψ ω (ψ.coprod_comp_inl ω).symm (ψ.coprod_comp_inr ω).symm
    obtain ⟨B, hB⟩ := exists_bilinear_isCupProductPrimitive_iff x _ fun v s c t w => (t1 v s c t w).trans (by rw [i2, show SurfaceGroupOuterActions.mu ((1 : Pt p U) ∘ x - 1) w = 0 by simp [SurfaceGroupOuterActions.mu]])
    have := comp_commutator_sub_mem_coboundaries (fun k => (hr n k).1) (fun k => (hr n k).2.2 _ cψ) (fun k => (hr n k).2.2 _ cω) B hB (t2 i2).1 i1 (A n (by omega) ψ cψ) ((mem_iInf _).1 ((mem_iInf _).1 o ψ) i2)
    rw [dr_succ] at i
    obtain ⟨k, j, rfl⟩ := exists_mem_commutator_eq_restriction (fun k => (hr (n + 1) k).2.1) i
    refine comp_eq_self_of_mem_commutator (r (n + 1)) (fun k => (hr _ k).2.2 _ cω) (fun k => ?_) k j
    have q : ⇑(r (n + 1) k) ∈ rs ⁅dr (HomologyTrivialStabilizer p G O') n, dr (HomologyTrivialStabilizer p G O') n⁆ U := ⟨k, (dr_succ n).le k.2, (hr _ k).2.1⟩
    obtain ⟨k', j, q⟩ := exists_mem_commutator_eq_restriction (fun k => (hr n k).2.1) q
    rw [q]
    exact this k' j
  refine fun ψ c => ⟨sup_le (le_sup_left.trans (congrFun sy ψ).le) (span_le.2 ?_), fun v o k i => comp_eq_self_of_mem_saturation (fun ω cω c o => P ω cω c o k i) ⟨ψ, c⟩ ?_ v o⟩
  · rintro _ ⟨_, i, v, o, rfl⟩
    obtain ⟨k, rfl⟩ := (e _).le i
    exact A _ (by omega) ψ c k v o
  · obtain ⟨k, rfl⟩ := (e _).le i
    exact (hr _ k).2.2 _ c
end ProPGrothendieck.VirtuallySolubleAction
