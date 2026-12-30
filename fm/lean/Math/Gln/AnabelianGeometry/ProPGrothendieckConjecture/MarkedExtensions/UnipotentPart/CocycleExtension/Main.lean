import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPart.CocycleExtension.Splitting

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Module Submodule Multiplicative ProPGrothendieck.MeasureValuedCocycles Filter
theorem weightsSplitExtension_of_hypotheses (r0 : R0) (w1 : W1) (fe : UniversalCharacterExists) (zv : CocyclesFromValues) (bc : UniversalCharacterBaseChange) (hs : HS) : WeightsSplitExtension := by
  intro p _ E _ _ _ W hp ax L N χ ψ U V _ _ ρ π A w no f1 fχ hχ hψ χ1 ψ1 φ1 pψ pφ H hw hA wA m hm mA
  have cχ := (isLocallyConstant_of_layer_character hχ).continuous
  have cψ := (isLocallyConstant_of_layer_character hψ).continuous
  have lφ : IsLocallyConstant (χ * ψ) := (isLocallyConstant_of_layer_character hχ).mul (isLocallyConstant_of_layer_character hψ)
  obtain ⟨⟨U2, V2, _, _, ρ2, π2, H2⟩, -, w2⟩ := hs p E W hp ax L ψ (isLocallyConstant_of_layer_character hψ)
  obtain ⟨⟨U3, V3, _, _, ρ3, π3, H3⟩, -, w3⟩ := hs p E W hp ax L (χ * ψ) lφ
  replace w2 := (w2 _ _ _ _ H2).1.1 pψ
  replace w3 := (w3 _ _ _ _ H3).1.1 pφ
  obtain ⟨d1, _, σ, σ1, σ2⟩ := exists_section_cocycle_eq_add_smul_coboundary H cχ
  obtain ⟨d2, _, τ, τ1, τ2⟩ := exists_section_cocycle_eq_add_smul_coboundary H2 cψ
  obtain ⟨d3, _, υ, υ1, -⟩ := exists_section_cocycle_eq_add_smul_coboundary H3 lφ.continuous
  obtain ⟨k, k1, k2, l, k3⟩ := exists_bilinear_boundsCupProduct cχ cψ χ1 ψ1 (exists_boundsCupProduct r0 fe zv bc hp ax hχ hψ χ1 ψ1 φ1)
  have cκ := (fe p E W hp ax L).1
  have e1 : ∀ e ∈ U ⊓ U2, ∀ y, χ (L.κ e y) = χ y := fun e h => congrFun ((H.1 e).1 h.1)
  have e2 : ∀ e ∈ U ⊓ U2, ∀ y, ψ (L.κ e y) = ψ y := fun e h => congrFun ((H2.1 e).1 h.2)
  have l3 : U ⊓ U2 ≤ U3 := fun e h => (H3.1 e).2 (funext fun y => by simp [e1 e h, e2 e h])
  have o : IsOpen ((U ⊓ U2 : Subgroup E) : Set E) := H.2.1.1.inter H2.2.1.1
  have zr : ∀ (θ : L.O →* PadicAlgCl p) e, (∀ y, θ (L.κ e y) = θ y) → ∀ z, IsContinuousCocycle₃ θ z → IsContinuousCocycle₃ θ (z ∘ L.κ e) := fun θ e h z a =>
    ⟨a.1.comp (cκ.comp (.prodMk_right e)), fun x y => by simp [a.2, h]⟩
  let r : E → End (PadicAlgCl p) (L.O → PadicAlgCl p) := fun e => LinearMap.funLeft _ _ (L.κ e)
  let D := fun e => k.compr₂ (r e) - k.compl₁₂ (r e) (r e)
  have dD : ∀ e m b, D e m b = k m b ∘ L.κ e - k (m ∘ L.κ e) (b ∘ L.κ e) := fun _ _ _ => rfl
  have zD : ∀ e ∈ U ⊓ U2, ∀ m b, IsContinuousCocycle₃ χ m → IsContinuousCocycle₃ ψ b → IsContinuousCocycle₃ (χ * ψ) (D e m b) := fun e h m b a c => isContinuousCocycle_sub_of_boundsCupProduct
    ⟨(k1 m b a c).1.comp (cκ.comp (.prodMk_right e)), fun x y => by simp [r, (k1 m b a c).2, e1 e h, e2 e h]⟩ (k1 _ _ (zr _ e (e1 e h) m a) (zr _ e (e2 e h) b c))
  have kD : ∀ e ∈ U ⊓ U2, ∀ m b, IsContinuousCocycle₃ χ m → IsContinuousCocycle₃ ψ b → π3 (D e m b) = π3 (D e (σ (π m)) (τ (π2 b))) := fun e h m b a c => by
    obtain ⟨s, hs⟩ := σ2 m a
    obtain ⟨t, ht⟩ := τ2 b c
    have a1 : ∀ m, D e m (characterCoboundary ψ) = 0 := fun m => by
      rw [dD, show characterCoboundary ψ ∘ L.κ e = characterCoboundary ψ from funext fun y => by simp [characterCoboundary, e2 e h], k2, k2]; ext y; simp [e2 e h]
    have a2 : ∀ b, D e (characterCoboundary χ) b = (l b - l (b ∘ L.κ e)) • characterCoboundary (χ * ψ) := fun b => by
      rw [dD, show characterCoboundary χ ∘ L.κ e = characterCoboundary χ from funext fun y => by simp [characterCoboundary, e1 e h], k3, k3]; ext y; simp [characterCoboundary, e1 e h, e2 e h]; ring
    conv_lhs => rw [ht, map_add, map_smul, a1, smul_zero, add_zero, hs, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, a2, map_add, map_smul, map_smul, d3]
    simp
  let ρ1 := (Representation.subrepresentation ρ A hA).comp (Subgroup.inclusion (inf_le_left : U ⊓ U2 ≤ U))
  have s2 := sheaf_comp_inclusion o inf_le_right H2.2.1
  obtain ⟨s12, t12⟩ := (w1 p E W hp ax _ _ _ _ ρ1 ρ1 _ w 1 (sheaf_comp_inclusion o inf_le_left (Sh_subrepresentation H.2.1 A hA)) s2 (fun x q α a b => by
    obtain ⟨v, hv⟩ := b.exists_hasEigenvector
    exact ⟨w, rfl, wA ⟨x, x.2.1⟩ q α v v.2 a (fun e => hv.2 (Subtype.ext e)) (congrArg Subtype.val hv.apply_eq_smul)⟩) fun x => w2 ⟨x, x.2.2⟩).1
  have h1 : ∀ (x : ↥(U ⊓ U2)) z, IsContinuousCocycle₃ χ z → ρ ⟨x, x.2.1⟩ (π z) = π (z ∘ L.κ x.1⁻¹) := fun x z a => by simpa using (H.2.2.2 z a).2 ⟨x, x.2.1⟩⁻¹
  have h2 : ∀ (x : ↥(U ⊓ U2)) z, IsContinuousCocycle₃ ψ z → ρ2 ⟨x, x.2.2⟩ (π2 z) = π2 (z ∘ L.κ x.1⁻¹) := fun x z a => by simpa using (H2.2.2.2 z a).2 ⟨x, x.2.2⟩⁻¹
  have h3 : ∀ (x : ↥(U ⊓ U2)) z, IsContinuousCocycle₃ (χ * ψ) z → ρ3 ⟨x, l3 x.2⟩ (π3 z) = π3 (z ∘ L.κ x.1⁻¹) := fun x z a => by simpa using (H3.2.2.2 z a).2 ⟨x, l3 x.2⟩⁻¹
  have ev : ∀ᶠ x : ↥(U ⊓ U2) in nhds 1, x.1 ∈ W.Z → ∃ g, χ g = 1 ∧ ψ g = 1 ∧ ∀ y, L.κ x.1⁻¹ y = g * y * g⁻¹ := by
    have c := ((((isLocallyConstant_of_layer_character hχ).isOpen_fiber 1).inter ((isLocallyConstant_of_layer_character hψ).isOpen_fiber 1)).isClosed_compl.isCompact.image L.j.continuous_toFun).isClosed.isOpen_compl.mem_nhds
      (x := 1) fun ⟨g, a, b⟩ => a (by rw [show g = 1 from L.inj (b.trans (map_one L.j).symm)]; simp)
    refine (((continuous_subtype_val.inv).tendsto' 1 1 inv_one).eventually (L.fib.2.and c)).mono fun x ⟨a, b⟩ z => ?_
    obtain ⟨g, e⟩ := a (inv_mem z)
    have : χ g = 1 ∧ ψ g = 1 := by_contra fun n => b ⟨g, n, e⟩
    exact ⟨g, this.1, this.2, fun y => L.inj (by rw [L.act, map_mul, map_mul, map_inv, e]; rfl)⟩
  obtain ⟨f, hf⟩ := exists_linearMap_splitting_extension w1 hp ax (sheaf_comp_inclusion o l3 H3.2.1) s12 (fun x => w3 ⟨x, l3 x.2⟩) t12 (by linarith)
    (fun x => TensorProduct.lift (((D x.1⁻¹).compl₁₂ (σ ∘ₗ A.subtype) τ).compr₂ π3)) (fun x y => TensorProduct.ext' fun a b => by
      change π3 (D (x.1 * y.1)⁻¹ (σ a) (τ b)) = ρ3 ⟨x, l3 x.2⟩ (π3 (D y.1⁻¹ (σ a) (τ b))) + π3 (D x.1⁻¹ (σ (ρ ⟨y, y.2.1⟩ a)) (τ (ρ2 ⟨y, y.2.2⟩ b)))
      have a1 := h1 y _ (σ1 a).1
      have a2 := h2 y _ (τ1 b).1
      rw [(σ1 a).2] at a1
      rw [(τ1 b).2] at a2
      rw [h3 x _ (zD _ (inv_mem y.2) _ _ (σ1 a).1 (τ1 b).1), a1, a2, ← kD _ (inv_mem x.2) _ _ (zr _ _ (e1 _ (inv_mem y.2)) _ (σ1 a).1) (zr _ _ (e2 _ (inv_mem y.2)) _ (τ1 b).1),
        ← map_add, dD, dD, dD, mul_inv_rev, map_mul]
      exact congrArg π3 (sub_add_sub_cancel _ _ _).symm) fun v => by
    induction v with
    | zero => exact ⟨by simpa using continuous_const, by simp⟩
    | add a b s t => simpa only [map_add] using cocycleExtension_add s t
    | tmul a b =>
      have c : ∀ y, Continuous fun x : ↥(U ⊓ U2) => L.κ x.1⁻¹ y := fun y => cκ.comp (continuous_subtype_val.inv.prodMk continuous_const)
      refine ⟨fun g => continuous_dual_apply_of_pointwise (continuousCocycleSubmodule (χ * ψ)) (fun x : ↥(U ⊓ U2) => ⟨_, zD _ (inv_mem x.2) _ _ (σ1 a).1 (τ1 b).1⟩) (fun y => ((k1 _ _ (σ1 a).1 (τ1 b).1).1.comp (c y)).sub
        (continuous_bilinear_apply (continuousCocycleSubmodule χ) (continuousCocycleSubmodule ψ) (fun x : ↥(U ⊓ U2) => ⟨_, zr _ _ (e1 _ (inv_mem x.2)) _ (σ1 a).1⟩) (fun x => ⟨_, zr _ _ (e2 _ (inv_mem x.2)) _ (τ1 b).1⟩)
          (fun y => (σ1 a).1.1.comp (c y)) (fun y => (τ1 b).1.1.comp (c y)) k y)) (g ∘ₗ π3 ∘ₗ Submodule.subtype _), ev.mono fun x e z => ?_⟩
      obtain ⟨g, g1, g2, g3⟩ := e z
      change π3 (D x.1⁻¹ (σ a) (τ b)) = 0
      rw [dD, show ⇑(L.κ x.1⁻¹) = _ from funext g3]
      exact (congrArg π3 (bilinear_conj_sub_eq_smul_characterCoboundary (σ1 a).1 (τ1 b).1 (k1 _ _ (σ1 a).1 (τ1 b).1) k2 k3 g1 g2)).trans (by rw [map_smul, d3, smul_zero])
  refine ⟨k m + υ ∘ₗ f ∘ₗ TensorProduct.mk _ _ _ ⟨π m, mA⟩ ∘ₗ π2, fun b hb => ?_, ?_⟩
  · replace hb : IsContinuousCocycle₃ ψ b := (Zs_id_eq_cocycle_submodule ψ).le hb
    refine ⟨subset_span ⟨_, b, hb, (k1 m b hm hb).1.add (υ1 _).1.1, fun x y => ?_, rfl⟩, fun u => ?_⟩
    · simp only [Pi.add_apply, (k1 m b hm hb).2 x y, (υ1 _).1.2 x y, MonoidHom.mul_apply]; ring
    have hu : u.1 ∈ U ⊓ U2 := ⟨(H.1 _).2 (comp_kappa_eq_of_Fx_of_Ch f1 hχ u.2), (H2.1 _).2 (comp_kappa_eq_of_Fx_of_Ch f1 hψ u.2)⟩
    have a := hf ⟨u, hu⟩⁻¹ (inv_mem (no.1 u.2)) (⟨π m, mA⟩ ⊗ₜ π2 b)
    change ρ3 ⟨u, l3 hu⟩⁻¹ _ + π3 (D u.1⁻¹⁻¹ (σ (π m)) (τ (π2 b))) = f (⟨ρ ⟨u, hu.1⟩⁻¹ (π m), _⟩ ⊗ₜ ρ2 ⟨u, hu.2⟩⁻¹ (π2 b)) at a
    simp only [(H.2.2.2 m hm).2, (H2.2.2.2 b hb).2, fχ u u.2 m hm, inv_inv, ← kD _ hu m b hm hb] at a
    have z := zr _ u (congrFun ((H3.1 _).1 (l3 hu))) _ (υ1 (f (⟨π m, mA⟩ ⊗ₜ π2 b))).1
    convert (H3.2.2.2 _ ((continuousCocycleSubmodule _).sub_mem (υ1 (f (⟨π m, mA⟩ ⊗ₜ π2 (b ∘ L.κ u)))).1 ((continuousCocycleSubmodule _).add_mem z (zD _ hu m b hm hb)))).1.1
      (by rw [map_sub, map_add, (υ1 _).2, ← a, ← (H3.2.2.2 _ (υ1 _).1).2 ⟨u, l3 hu⟩, (υ1 _).2, sub_self]) using 1
    rw [dD, fχ u u.2 m hm]; ext y; simp [ProfiniteLayer.k]; ring
  · change k m (characterCoboundary ψ) + υ (f (_ ⊗ₜ π2 (characterCoboundary ψ))) - m * ψ ∈ _
    simp [k2, d2]
end ProPGrothendieck.MarkedExtensions₂.B
