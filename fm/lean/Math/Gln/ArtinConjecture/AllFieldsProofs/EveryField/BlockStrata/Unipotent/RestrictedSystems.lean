import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Unipotent.Filtrations
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.StrataBlockAnnihilation
open CategoryTheory ArtinAllFields.Ch ArtinAllFields.Cx ArtinAllFields.EF.Sh

variable {R Γ I A : Type} [CommRing R] [Group Γ] [AddCommGroup A] [Module R A]

theorem valid_restrictToSubgroup {Φ : Sys R Γ I A} (v : Φ.Valid) (Δ : Subgroup Γ) : (restrictToSubgroup Φ Δ).Valid where
  act_one i := by
    show Φ.act ((Δ.subtype : Δ → Γ) 1) i = i
    rw [map_one]; exact v.act_one i
  act_mul γ γ' i := by
    show Φ.act ((Δ.subtype : Δ → Γ) (γ * γ')) i = Φ.act ((Δ.subtype : Δ → Γ) γ) (Φ.act ((Δ.subtype : Δ → Γ) γ') i)
    rw [map_mul]; exact v.act_mul _ _ i
  free γ i h := Subtype.ext (v.free _ i h)
  lin γ := v.lin _
  ρ_one a := by
    show Φ.ρ ((Δ.subtype : Δ → Γ) 1) a = a
    rw [map_one]; exact v.ρ_one a
  ρ_mul γ γ' a := by
    show Φ.ρ ((Δ.subtype : Δ → Γ) (γ * γ')) a = Φ.ρ ((Δ.subtype : Δ → Γ) γ) (Φ.ρ ((Δ.subtype : Δ → Γ) γ') a)
    rw [map_mul]; exact v.ρ_mul _ _ a
  sub_anti := v.sub_anti
  null_anti := v.null_anti
  sub_act γ s a m := v.sub_act _ s a m
  null_act γ s a m := v.null_act _ s a m

theorem conj_isMap {Φ : Sys R Γ I A} (v : Φ.Valid) (Δ : Subgroup Γ) (hΔ : Δ.Normal) (z : Γ) :
    (restrictToSubgroup Φ Δ).IsMap (restrictToSubgroup Φ Δ) (fun γ => ⟨z * γ * z⁻¹, hΔ.conj_mem _ γ.2 z⟩) (Φ.act z) (Φ.ρ z) where
  act γ i := by
    show Φ.act z (Φ.act (γ : Γ) i) = Φ.act (z * γ * z⁻¹) (Φ.act z i)
    rw [← v.act_mul, ← v.act_mul]
    congr 1
    group
  lin s _ := ⟨fun a _ b _ => (v.lin z).map_add a b, fun r a _ => (v.lin z).map_smul r a⟩
  eqv γ s _ a _ := by
    show Φ.ρ z (Φ.ρ (γ : Γ) a) = Φ.ρ (z * γ * z⁻¹) (Φ.ρ z a)
    rw [← v.ρ_mul, ← v.ρ_mul]
    congr 1
    group
  sub s _ a m := v.sub_act z s a m
  null s _ a _ n := v.null_act z s a n

theorem IsFilt.valid_gr {Ψ : Sys R Γ I A} (v : Ψ.Valid) {F : ℕ → List I → Submodule R A} {m : ℕ} (hF : IsFilt Ψ F m)
    (i : ℕ) : (grSys Ψ F i).Valid where
  act_one := v.act_one
  act_mul := v.act_mul
  free := v.free
  lin := v.lin
  ρ_one := v.ρ_one
  ρ_mul := v.ρ_mul
  sub_anti _ _ ht h := hF.anti (i + 1) ht h
  null_anti _ _ ht h := sup_le_sup (hF.anti i ht h) (inf_le_inf (v.null_anti ht h) (hF.anti (i + 1) ht h))
  sub_act γ s a m := hF.act (i + 1) γ s a m
  null_act γ s a m := by
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 m
    show Ψ.ρ γ (x + y) ∈ F i (s.map (Ψ.act γ)) ⊔ (Ψ.null (s.map (Ψ.act γ)) ⊓ F (i + 1) (s.map (Ψ.act γ)))
    rw [(v.lin γ).map_add]
    exact Submodule.add_mem_sup (hF.act i γ s x hx) ⟨v.null_act γ s y hy.1, hF.act (i + 1) γ s y hy.2⟩

end ArtinAllFieldsProofs.StrataBlockAnnihilation
