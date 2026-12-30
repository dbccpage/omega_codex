import Gln.ArtinConjecture.GaloisFields.Statements.Selmer.CountingLemmas
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftingInduction.LevelField
set_option autoImplicit false
open scoped Matrix Classical
noncomputable section
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.BImp ArtinGalois.Sel
namespace ArtinGaloisProofs.AdjointSelmerVanishing

theorem gal_sup (N₁ N₂ : Fld) : Gal (N₁ ⊔ N₂) = Gal N₁ ⊓ Gal N₂ :=
  IntermediateField.fixingSubgroup_sup

theorem lev_sup {F : Fld} {S : Ideal Zb → Prop} {N₁ N₂ : Fld} (h₁ : Lev F S N₁) (h₂ : Lev F S N₂) :
    Lev F S (N₁ ⊔ N₂) := by
  obtain ⟨f₁, ⟨le₁, c₁⟩, u₁⟩ := h₁
  obtain ⟨f₂, ⟨le₂, c₂⟩, u₂⟩ := h₂
  have := f₁; have := f₂
  refine ⟨IntermediateField.finiteDimensional_sup _ _, ⟨le₁.trans le_sup_left, fun g hg h hh => ?_⟩,
    fun P hP hS => ?_⟩
  · rw [gal_sup] at hh ⊢
    exact ⟨c₁ g hg h hh.1, c₂ g hg h hh.2⟩
  · rw [gal_sup]; exact le_inf (u₁ P hP hS) (u₂ P hP hS)

theorem continuousUnramifiedOutside_map_binary {Y₁ Y₂ Y : Type} {F : Fld} {S : Ideal Zb → Prop} {z₁ : G → Y₁} {z₂ : G → Y₂}
    (f : Y₁ → Y₂ → Y) (h₁ : C1S F S z₁) (h₂ : C1S F S z₂) : C1S F S (fun g => f (z₁ g) (z₂ g)) := by
  obtain ⟨N₁, l₁, f₁⟩ := h₁
  obtain ⟨N₂, l₂, f₂⟩ := h₂
  refine ⟨N₁ ⊔ N₂, lev_sup l₁ l₂, fun g hg u hu => ?_⟩
  rw [gal_sup] at hu
  simp only [Subgroup.mem_inf] at hu
  simp only [f₁ g hg u (Subgroup.mem_inf.2 ⟨hu.1, hu.2.1⟩), f₂ g hg u (Subgroup.mem_inf.2 ⟨hu.1, hu.2.2⟩)]

theorem continuousUnramifiedOutside_map {Y₁ Y : Type} {F : Fld} {S : Ideal Zb → Prop} {z : G → Y₁} (f : Y₁ → Y) (h : C1S F S z) :
    C1S F S (fun g => f (z g)) := by
  obtain ⟨N, l, fa⟩ := h
  exact ⟨N, l, fun g hg u hu => by simp only [fa g hg u hu]⟩

theorem continuousUnramifiedOutside_mono {Y : Type} {F : Fld} {S S' : Ideal Zb → Prop} {z : G → Y} (hS : ∀ P, S P → S' P)
    (h : C1S F S z) : C1S F S' z := by
  obtain ⟨N, ⟨f, g, u⟩, fa⟩ := h
  exact ⟨N, ⟨f, g, fun P hP hS' => u P hP fun h => hS' (hS P h)⟩, fa⟩

theorem smooth_of_continuousUnramifiedOutside {Y : Type} {F : Fld} {S : Ideal Zb → Prop} {z : G → Y} {H : Subgroup G} (hH : H ≤ Gal F)
    (h : C1S F S z) : IsLocallyConstantOnSubgroup H z := by
  obtain ⟨N, ⟨f, -, -⟩, fa⟩ := h
  exact ⟨N, f, fun g hg u hu => fa g (hH hg) u (Subgroup.mem_inf.2 ⟨hH (Subgroup.mem_inf.1 hu).1,
    (Subgroup.mem_inf.1 hu).2⟩)⟩

theorem smoothCochain_mono₂ {Y : Type} {H H' : Subgroup G} {z : G → Y} (hH : H ≤ H') (h : IsLocallyConstantOnSubgroup H' z) : IsLocallyConstantOnSubgroup H z := by
  obtain ⟨N, f, fa⟩ := h
  exact ⟨N, f, fun g hg u hu => fa g (hH hg) u (Subgroup.mem_inf.2 ⟨hH (Subgroup.mem_inf.1 hu).1,
    (Subgroup.mem_inf.1 hu).2⟩)⟩

theorem smoothCochain_map_binary {Y₁ Y₂ Y : Type} {H : Subgroup G} {z₁ : G → Y₁} {z₂ : G → Y₂}
    (f : Y₁ → Y₂ → Y) (h₁ : IsLocallyConstantOnSubgroup H z₁) (h₂ : IsLocallyConstantOnSubgroup H z₂) : IsLocallyConstantOnSubgroup H (fun g => f (z₁ g) (z₂ g)) := by
  obtain ⟨N₁, l₁, f₁⟩ := h₁
  obtain ⟨N₂, l₂, f₂⟩ := h₂
  have := l₁; have := l₂
  refine ⟨N₁ ⊔ N₂, IntermediateField.finiteDimensional_sup _ _, fun g hg u hu => ?_⟩
  rw [gal_sup] at hu
  simp only [Subgroup.mem_inf] at hu
  simp only [f₁ g hg u (Subgroup.mem_inf.2 ⟨hu.1, hu.2.1⟩), f₂ g hg u (Subgroup.mem_inf.2 ⟨hu.1, hu.2.2⟩)]

theorem smoothCochain_map {Y₁ Y : Type} {H : Subgroup G} {z : G → Y₁} (f : Y₁ → Y) (h : IsLocallyConstantOnSubgroup H z) :
    IsLocallyConstantOnSubgroup H (fun g => f (z g)) := by
  obtain ⟨N, l, fa⟩ := h
  exact ⟨N, l, fun g hg u hu => by simp only [fa g hg u hu]⟩

theorem smoothCochain_const₂ {Y : Type} {H : Subgroup G} (y : Y) : IsLocallyConstantOnSubgroup H (fun _ => y) :=
  ⟨⊥, inferInstance, fun _ _ _ _ => rfl⟩

section ad
variable {p : ℕ} [Fact p.Prime] (E : Cf p) (δ : Qb) (r₀ : Rep p (OE E))

theorem adjointAction_map_quotient (m : ℕ) (g : G) (x : Matrix (Fin p) (Fin p) (OE E)) :
    (adA δ r₀ g x).map (Ideal.Quotient.mk (Ideal.span {(p : OE E) ^ m})) =
      am E δ r₀ m g (x.map (Ideal.Quotient.mk _)) := by
  ext i j
  simp only [am, adA, AddMonoidHom.mk'_apply, adM, Matrix.map_apply, push, map_sum, map_mul, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> simp [Matrix.GeneralLinearGroup.map, map_neg] <;> ring

theorem am_smul (m : ℕ) (g : G) (c : IntegersModPrimePow₃ E m) (x : Matrix (Fin p) (Fin p) (IntegersModPrimePow₃ E m)) :
    am E δ r₀ m g (c • x) = c • am E δ r₀ m g x := by
  ext i j
  simp only [am, adA, AddMonoidHom.mk'_apply, adM, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> ring

end ad
end ArtinGaloisProofs.AdjointSelmerVanishing
