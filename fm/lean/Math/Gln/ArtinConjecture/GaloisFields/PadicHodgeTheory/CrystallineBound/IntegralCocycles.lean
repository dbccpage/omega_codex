import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CrystallineBound.AdjointCoboundary
set_option autoImplicit false
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.B8 ArtinGalois.BImp ArtinGalois.BNodes
noncomputable section
namespace ArtinGaloisProofs.CrystallineCocycleBound
variable {p : ℕ} [Fact p.Prime]

def IsCutIntegralCocycle (E : Cf p) (δ : Qb) (r₀ : Rep p (OE E)) (H : Subgroup G) (y : G → Matrix (Fin p) (Fin p) (OE E)) : Prop :=
  ArtinGalois.Sel.IsContinuousIntegralCocycle E δ r₀ H y ∧ ArtinGalois.Sel.cut H y = y

section
variable (E : Cf p) (δ : Qb) (r₀ : Rep p (OE E)) (H : Subgroup G)

theorem aO_map_smul (g : G) (c : OE E) (x : Matrix (Fin p) (Fin p) (OE E)) :
    ArtinGalois.Sel.aO E δ r₀ g (c • x) = c • ArtinGalois.Sel.aO E δ r₀ g x := by
  refine Matrix.ext fun i j => ?_
  change adM δ r₀ g (c • x) i j = c * adM δ r₀ g x i j
  simp only [adM, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> ring

theorem QQ_zero_cochain : IsCutIntegralCocycle E δ r₀ H 0 := by
  refine ⟨⟨fun g _ h _ => by simp, fun m => ⟨⊥, inferInstance, fun g _ u _ => rfl⟩⟩, ?_⟩
  funext g; simp [ArtinGalois.Sel.cut]

theorem isCutIntegralCocycle_add {y₁ y₂ : G → Matrix (Fin p) (Fin p) (OE E)} (h₁ : IsCutIntegralCocycle E δ r₀ H y₁) (h₂ : IsCutIntegralCocycle E δ r₀ H y₂) :
    IsCutIntegralCocycle E δ r₀ H (y₁ + y₂) := by
  refine ⟨⟨fun g hg h hh => ?_, fun m => ?_⟩, ?_⟩
  · simp only [Pi.add_apply, h₁.1.1 g hg h hh, h₂.1.1 g hg h hh, map_add]; abel
  · obtain ⟨N₁, f₁, c₁⟩ := h₁.1.2 m
    obtain ⟨N₂, f₂, c₂⟩ := h₂.1.2 m
    refine ⟨N₁ ⊔ N₂, inferInstance, fun g hg u hu => ?_⟩
    have u₁ : u ∈ H ⊓ Gal N₁ := ⟨hu.1, IntermediateField.fixingSubgroup_antitone le_sup_left hu.2⟩
    have u₂ : u ∈ H ⊓ Gal N₂ := ⟨hu.1, IntermediateField.fixingSubgroup_antitone le_sup_right hu.2⟩
    have e₁ := c₁ g hg u u₁
    have e₂ := c₂ g hg u u₂
    simp only [ArtinGalois.Sel.red, Pi.add_apply, Matrix.map_add _ (map_add _)] at e₁ e₂ ⊢
    rw [e₁, e₂]
  · funext g
    have := congrFun h₁.2 g
    have := congrFun h₂.2 g
    simp only [ArtinGalois.Sel.cut, Pi.add_apply] at *
    split_ifs at * <;> simp_all

theorem isCutIntegralCocycle_smul (c : OE E) {y : G → Matrix (Fin p) (Fin p) (OE E)} (h : IsCutIntegralCocycle E δ r₀ H y) :
    IsCutIntegralCocycle E δ r₀ H (c • y) := by
  refine ⟨⟨fun g hg k hk => ?_, fun m => ?_⟩, ?_⟩
  · simp only [Pi.smul_apply, h.1.1 g hg k hk, aO_map_smul, smul_add]
  · obtain ⟨N, f, c₁⟩ := h.1.2 m
    refine ⟨N, f, fun g hg u hu => ?_⟩
    have e₁ := c₁ g hg u hu
    simp only [ArtinGalois.Sel.red, Pi.smul_apply] at e₁ ⊢
    rw [Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_smul' _ _ _ (map_mul _), e₁]
  · funext g
    by_cases hg : g ∈ H
    · simp [ArtinGalois.Sel.cut, hg]
    · have := congrFun h.2 g
      simp only [ArtinGalois.Sel.cut, if_neg hg] at this ⊢
      rw [Pi.smul_apply, ← this, smul_zero]

theorem QQ_cut_of_isContinuousIntegralCocycle {z : G → Matrix (Fin p) (Fin p) (OE E)} (hz : ArtinGalois.Sel.IsContinuousIntegralCocycle E δ r₀ H z) :
    IsCutIntegralCocycle E δ r₀ H (ArtinGalois.Sel.cut H z) := by
  refine ⟨⟨fun g hg k hk => ?_, fun m => ?_⟩, ?_⟩
  · simp only [ArtinGalois.Sel.cut, if_pos (H.mul_mem hg hk), if_pos hg, if_pos hk]
    exact hz.1 g hg k hk
  · obtain ⟨N, f, c₁⟩ := hz.2 m
    refine ⟨N, f, fun g hg u hu => ?_⟩
    have e₁ := c₁ g hg u hu
    simp only [ArtinGalois.Sel.red, ArtinGalois.Sel.cut, if_pos (H.mul_mem hg hu.1), if_pos hg] at e₁ ⊢
    exact e₁
  · funext g
    simp only [ArtinGalois.Sel.cut]
    split_ifs <;> rfl
end

theorem integralAdjointAction_mul (E : Cf p) (δ : Qb) (r₀ : Rep p (OE E)) (H : Subgroup G) (hδ : ∀ g ∈ H, g δ = δ)
    (hom : IsHom H r₀) {g h : G} (hg : g ∈ H) (hh : h ∈ H) (x : Matrix (Fin p) (Fin p) (OE E)) :
    ArtinGalois.Sel.aO E δ r₀ (g * h) x = ArtinGalois.Sel.aO E δ r₀ g (ArtinGalois.Sel.aO E δ r₀ h x) := by
  rw [aO_apply_eq_conj E δ r₀ _ (hδ _ (H.mul_mem hg hh)), aO_apply_eq_conj E δ r₀ _ (hδ g hg), aO_apply_eq_conj E δ r₀ _ (hδ h hh),
    hom g hg h hh, mul_inv_rev, Units.val_mul, Units.val_mul]
  simp only [Matrix.mul_assoc]

theorem reduction_integralAdjointAction (E : Cf p) (δ : Qb) (r₀ : Rep p (OE E)) (m : ℕ) (g : G) (hg : g δ = δ)
    (x : Matrix (Fin p) (Fin p) (OE E)) :
    (ArtinGalois.Sel.aO E δ r₀ g x).map (Ideal.Quotient.mk (Ideal.span {(p : OE E) ^ m})) =
      (push (Ideal.Quotient.mk (Ideal.span {(p : OE E) ^ m})) r₀ g).val *
        x.map (Ideal.Quotient.mk (Ideal.span {(p : OE E) ^ m})) *
        (push (Ideal.Quotient.mk (Ideal.span {(p : OE E) ^ m})) r₀ g)⁻¹.val := by
  rw [aO_apply_eq_conj E δ r₀ g hg, Matrix.map_mul, Matrix.map_mul]
  rfl

theorem QQ_cut_coboundary (E : Cf p) (δ : Qb) (r₀ : Rep p (OE E)) (H : Subgroup G) (hδ : ∀ g ∈ H, g δ = δ)
    (hom : IsHom H r₀) (sm : ∀ m : ℕ, IsLocallyConstantOnSubgroup H (push (Ideal.Quotient.mk (Ideal.span {(p : OE E) ^ m})) r₀))
    (x : Matrix (Fin p) (Fin p) (OE E)) :
    IsCutIntegralCocycle E δ r₀ H (ArtinGalois.Sel.cut H fun g => ArtinGalois.Sel.aO E δ r₀ g x - x) := by
  refine QQ_cut_of_isContinuousIntegralCocycle E δ r₀ H ⟨fun g hg h hh => ?_, fun m => ?_⟩
  · simp only [integralAdjointAction_mul E δ r₀ H hδ hom hg hh, map_sub]
    abel
  · obtain ⟨N, f, c₁⟩ := sm m
    refine ⟨N, f, fun g hg u hu => ?_⟩
    have e₁ := c₁ g hg u hu
    simp only [ArtinGalois.Sel.red, Matrix.map_sub _ (fun a b => map_sub _ a b)]
    rw [reduction_integralAdjointAction E δ r₀ m _ (hδ _ (H.mul_mem hg hu.1)), reduction_integralAdjointAction E δ r₀ m _ (hδ g hg), e₁]

end ArtinGaloisProofs.CrystallineCocycleBound
