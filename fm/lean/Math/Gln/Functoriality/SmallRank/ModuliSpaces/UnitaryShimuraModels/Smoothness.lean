import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.ValuativeReduction
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraHecke.IgusaSpecialFibre
import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.SmoothnessCriterion
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing NumberField
noncomputable section
namespace UnitaryShimuraModels
namespace ShimuraVarietySmoothness
open AbS Cl ReductionValuativeLifting
variable {c : Ctx} (h : ProjectiveModelSetting c)

abbrev ρ : h.R →+* c.κ := (residue c.𝒪).comp h.r
abbrev sκ (c : Ctx) : 𝓞 c.k →+* c.κ := (residue c.𝒪).comp c.s

theorem ρ_s₀ : (ρ h).comp h.s₀ = sκ c := by
  rw [RingHom.comp_assoc, h.hs]

theorem sκ_w {x : 𝓞 c.k} (hx : x ∈ c.w.asIdeal) : sκ c x = 0 :=
  (residue_eq_zero_iff _).2 (c.ov x hx)

theorem sκ_unit {x : 𝓞 c.k} (hx : x ∉ c.w.asIdeal) : IsUnit (sκ c x) :=
  (unit_of_not_w hx).map (residue c.𝒪)

theorem obj_of_pt (H : Hy) {T : Type} [CommRing T] [IsLocalRing T] (s : h.R →+* T) (u : NaiveModuliObject₂ h.i T)
    (x : Sp T ⟶ h.S.X) (hx : x ≫ h.S.c = h.S.pt s u) :
    KottwitzCondition₂ c.D (s.comp h.s₀) u.X u.ι ∧ KEq u.X u.u.pol c.t := by
  obtain ⟨U, hU, hxU⟩ := exists_affine x
  obtain ⟨a, b⟩ := (H.sh c.k c.D h.i h.R h.s₀ h.inj₀ (ok h)).2 h.S |>.2 T s u x U hU hxU hx
  exact ⟨a, kEq_pol_ct_of_kEq_pol h b⟩

theorem ker_fst {κ : Type} [Field κ] :
    ∃ n, (RingHom.ker (TrivSqZeroExt.fstHom κ κ κ).toRingHom) ^ n = ⊥ := by
  refine ⟨2, ?_⟩
  rw [pow_two]
  refine le_bot_iff.1 (Ideal.mul_le.2 fun a ha b hb => ?_)
  have ha' : a.fst = 0 := ha
  have hb' : b.fst = 0 := hb
  refine (Ideal.mem_bot).2 (TrivSqZeroExt.ext ?_ ?_)
  · simp [ha']
  · simp [ha', hb']

end ShimuraVarietySmoothness
end UnitaryShimuraModels
end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing NumberField
noncomputable section
namespace UnitaryShimuraModels
namespace ShimuraVarietySmoothness
open AbS Cl ReductionValuativeLifting
variable {c : Ctx} (h : ProjectiveModelSetting c)

theorem levelSection_eq_dualNumber (H : Hy) {u₁ u₀ : NaiveModuliObject₂ h.i (DualNumber c.κ)} (sD : h.R →+* DualNumber c.κ)
    (hsD : sD = (algebraMap c.κ _).comp (ρ h)) (x₁ x₀ : Sp (DualNumber c.κ) ⟶ h.S.X)
    (h₁ : x₁ ≫ h.S.c = h.S.pt sD u₁) (h₀ : x₀ ≫ h.S.c = h.S.pt sD u₀) (θ : Hom u₁.X u₀.X)
    (lin : IsOrderLinearHom u₁.ι u₀.ι θ) (j : J h)
    (hred : spm (TrivSqZeroExt.fstHom c.κ c.κ c.κ).toRingHom ≫ sJ u₁ j ≫ Hom.m θ =
      spm (TrivSqZeroExt.fstHom c.κ c.κ c.κ).toRingHom ≫ sJ u₀ j) :
    sJ u₁ j ≫ Hom.m θ = sJ u₀ j := by
  obtain ⟨cc, hEt, hm⟩ := et_J (h := h) j
  obtain ⟨U₁, hU₁, hxU₁⟩ := exists_affine x₁
  obtain ⟨U₀, hU₀, hxU₀⟩ := exists_affine x₀
  have E₁ : IsSectionKilledBy u₁ j cc := isSectionKilledBy_of_point H sD u₁ x₁ U₁ hU₁ hxU₁ h₁ j cc hm
  have E₀ : IsSectionKilledBy u₀ j cc := isSectionKilledBy_of_point H sD u₀ x₀ U₀ hU₀ hxU₀ h₀ j cc hm
  have hK := (obj_of_pt h H sD u₀ x₀ h₀).1
  have hs : ∀ x, (sD.comp h.s₀) x = algebraMap c.κ (DualNumber c.κ) (sκ c x) := fun x => by
    subst hsD
    rw [← ρ_s₀ h]; rfl
  have hf : spm (algebraMap (DualNumber c.κ) (DualNumber c.κ)) = 𝟙 _ := Spec.map_id _
  have e0θ : e0 u₁.X ≫ Hom.m θ = e0 u₀.X := congrArg Subtype.val (map_zero (Hom.app θ (𝟙 _)))
  let a : u₀.X.P (DualNumber c.κ) := ⟨sJ u₁ j ≫ Hom.m θ, by
    rw [Category.assoc, Hom.over, sJ_comp_structureMap, hf]⟩
  let b : u₀.X.P (DualNumber c.κ) := ⟨sJ u₀ j, by rw [sJ_comp_structureMap, hf]⟩
  have hz : (0 : u₀.X.P (DualNumber c.κ)).1 = e0 u₀.X := by
    rw [zero_val]; exact (congrArg (· ≫ e0 u₀.X) hf).trans (Category.id_comp _)
  have ha : orderActionOnPoints u₀.ι (cc : c.D.O) a = 0 := Subtype.ext (by
    rw [Hom.app_val, hz]
    show (sJ u₁ j ≫ Hom.m θ) ≫ _ = _
    rw [Category.assoc, ← Lvc.isOrderLinearHom_iff.1 lin, ← Category.assoc, show sJ u₁ j ≫ _ = _ from E₁, e0θ])
  have hb : orderActionOnPoints u₀.ι (cc : c.D.O) b = 0 := Subtype.ext (by
    rw [Hom.app_val, hz]
    exact E₀)
  have := sec_eq c.l (sD.comp h.s₀) (fun x hx => by rw [hs]; exact (sκ_unit hx).map _)
    (fun x hx => by rw [hs, sκ_w hx, map_zero]; exact IsNilpotent.zero) hK cc hEt
    (TrivSqZeroExt.fstHom c.κ c.κ c.κ).toRingHom ker_fst a b ha hb hred
  exact congrArg Subtype.val this

theorem trivSqZeroExt_isLocalRing {κ W : Type} [Field κ] [AddCommGroup W] [Module κ W] [Module κᵐᵒᵖ W] [IsCentralScalar κ W] :
    IsLocalRing (TrivSqZeroExt κ W) := by
  have : Nontrivial (TrivSqZeroExt κ W) := (TrivSqZeroExt.fstHom κ κ W).toRingHom.domain_nontrivial
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, TrivSqZeroExt.isUnit_iff_isUnit_fst]
  by_cases h0 : a.fst = 0
  · right; simp [h0]
  · left; exact isUnit_iff_ne_zero.2 h0

theorem tan (H : Hy) (zt : FirstOrderDeformationBound) {W : Type} [AddCommGroup W] [Module c.κ W] [Module c.κᵐᵒᵖ W] [IsCentralScalar c.κ W]
    [Module.Finite c.κ W] (x : Sp (TrivSqZeroExt c.κ W) ⟶ h.S.X)
    (hx : x ≫ h.S.f = spm ((algebraMap c.κ _).comp (ρ h))) (hW : c.D.N - 1 < Module.finrank c.κ W) :
    ∃ l : W →ₗ[c.κ] c.κ, l ≠ 0 ∧ spm (TrivSqZeroExt.map l).toRingHom ≫ x =
      spm (TrivSqZeroExt.map (0 : W →ₗ[c.κ] c.κ)).toRingHom ≫ x := by
  have : IsLocalRing (TrivSqZeroExt c.κ W) := trivSqZeroExt_isLocalRing
  let sT : h.R →+* TrivSqZeroExt c.κ W := (algebraMap c.κ _).comp (ρ h)
  obtain ⟨u, hu⟩ := h.S.pt_surj sT (x ≫ h.S.c) (by rw [Category.assoc]; exact hx)
  obtain ⟨hK, hk⟩ := obj_of_pt h H sT u x hu.symm
  have hK' : KottwitzCondition₂ c.D ((algebraMap c.κ _).comp (sκ c)) (toP h u hk).X (toP h u hk).i := by
    have e : sT.comp h.s₀ = (algebraMap c.κ _).comp (sκ c) := by
      rw [← ρ_s₀ h]; rfl
    rw [← e]; exact hK
  obtain ⟨lam, hlam, H2⟩ := zt c.k c.D c.w c.l c.t c.κ (sκ c) W (toP h u hk) c.ht
    (fun x hx => by rw [sκ_w hx]; exact zero_mem _) hK' hW
  refine ⟨lam, hlam, ?_⟩
  let φ₁ : TrivSqZeroExt c.κ W →+* DualNumber c.κ := (TrivSqZeroExt.map lam).toRingHom
  let φ₀ : TrivSqZeroExt c.κ W →+* DualNumber c.κ := (TrivSqZeroExt.map (0 : W →ₗ[c.κ] c.κ)).toRingHom
  let sD : h.R →+* DualNumber c.κ := (algebraMap c.κ _).comp (ρ h)
  obtain ⟨v₁, g₁, b₁⟩ := (H.ob c.k c.D _ _ φ₁).1 h.i u
  obtain ⟨v₀, g₀, b₀⟩ := (H.ob c.k c.D _ _ φ₀).1 h.i u
  have hs₁ : φ₁.comp sT = sD := RingHom.ext fun a => (TrivSqZeroExt.map lam).commutes _
  have hs₀ : φ₀.comp sT = sD := RingHom.ext fun a => (TrivSqZeroExt.map (0 : W →ₗ[c.κ] c.κ)).commutes _
  have e₁ := h.S.pt_bc sT φ₁ u v₁ g₁ b₁
  have e₀ := h.S.pt_bc sT φ₀ u v₀ g₀ b₀
  rw [hs₁] at e₁
  rw [hs₀] at e₀
  have p₁ : (spm φ₁ ≫ x) ≫ h.S.c = h.S.pt sD v₁ := by rw [e₁, hu, Category.assoc]
  have p₀ : (spm φ₀ ≫ x) ≫ h.S.c = h.S.pt sD v₀ := by rw [e₀, hu, Category.assoc]
  have hk₁ := kEq_pol_of_baseChange H b₁ hk
  have hk₀ := kEq_pol_of_baseChange H b₀ hk
  obtain ⟨θ, hθ, hmod⟩ := H2 (toP h v₁ hk₁) (toP h v₀ hk₀) g₁ g₀ (toP_baseChange b₁ hk hk₁) (toP_baseChange b₀ hk hk₀)
  have : Mono h.S.c := by have := h.S.cl; infer_instance
  refine (cancel_mono h.S.c).1 ?_
  show (spm φ₁ ≫ x) ≫ h.S.c = (spm φ₀ ≫ x) ≫ h.S.c
  rw [p₁, p₀, h.S.pt_iff, iso_iff hk₁ hk₀]
  refine ⟨θ, hθ, fun j => ?_⟩
  let ψ := (TrivSqZeroExt.fstHom c.κ c.κ c.κ).toRingHom
  have hψ : ψ.comp φ₁ = ψ.comp φ₀ := RingHom.ext fun a => by simp [ψ, φ₁, φ₀]
  refine levelSection_eq_dualNumber h H sD rfl _ _ p₁ p₀ θ hθ.2.1 j ?_
  apply b₀.1.pb.hom_ext
  · have hf : spm (algebraMap (DualNumber c.κ) (DualNumber c.κ)) = 𝟙 _ := Spec.map_id _
    have e := hmod (Sp c.κ) (spm ψ ≫ sJ v₁ j) (𝟙 _) (by
      show (spm ψ ≫ sJ v₁ j) ≫ v₁.X.f = _
      rw [Category.assoc, sJ_comp_structureMap, Category.comp_id, Category.id_comp])
    simp only [Category.assoc] at e ⊢
    rw [e, sJ_comp_of_baseChange b₁, sJ_comp_of_baseChange b₀, ← Category.assoc, ← Category.assoc, ← AbS.specMap_comp₂₈, ← AbS.specMap_comp₂₈, hψ]
  · simp only [Category.assoc]
    rw [Hom.over, sJ_comp_structureMap, sJ_comp_structureMap]

end ShimuraVarietySmoothness

theorem shSmooth_of_zTan (H : ReductionValuativeLifting.Hy) (zt : FirstOrderDeformationBound) : ShSmooth := by
  intro c h K _ _ _ S' f' e hfin hpb hdim
  have := h.S.flat
  have := h.proper
  exact smoothCrit_holds h.R K c.κ (ShimuraVarietySmoothness.ρ h) (c.D.N - 1) h.S.X S' h.S.f f' e hpb hdim
    fun W _ _ _ _ _ x hx hW => ShimuraVarietySmoothness.tan h H zt x hx hW
end UnitaryShimuraModels
end
end
