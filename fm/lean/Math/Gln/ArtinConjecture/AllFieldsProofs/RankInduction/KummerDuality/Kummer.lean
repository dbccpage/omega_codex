import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ObstructionVanishing.TwistedArtinianLift
import Gln.ArtinConjecture.AllFields.BaseChange.Units.GlobalCocycles
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.ProPGroup
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DualSelmerKummer
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinAllFields.Gal.Det ArtinSoluble ArtinSoluble.CA DiscreteCohomology Dual TensorProduct ArtinAllFieldsProofs.BasePointObstruction

variable {p : ℕ} [Fact p.Prime] {D : Setting p}

omit [Fact p.Prime] in
theorem hom_kill (M : Type) [AddCommGroup M] (e : ℕ) : ∀ a : M →+ ZMod (p ^ e), p ^ e • a = 0 :=
  fun a => by ext x; simp [nsmul_eq_mul]

omit [Fact p.Prime] in
theorem ptors_hom (M : Type) [AddCommGroup M] (e : ℕ) : IsTorsionKilledByPow p (M →+ ZMod (p ^ e)) := ⟨e, hom_kill M e⟩

theorem dual_triv_apply (M₁ : Type) [AddCommGroup M₁] (e : ℕ)
    (ρ₁' : Representation ℤ D.K.G (M₁ →+ ZMod (p ^ e)))
    (hB₁ : IsDual (Representation.trivial ℤ D.K.G M₁) ρ₁' AddMonoidHom.eval) (g : D.K.G) (y : M₁ →+ ZMod (p ^ e)) (x : M₁) :
    ρ₁' g y x = ArtinAllFields.BaseChange₃.UnitsAndCharacters.rd (p ^ e) (D.K.ε g : ℤ_[p]) * y x := by
  have h := hB₁.equiv g x y
  rw [Representation.trivial_apply] at h
  change ρ₁' g y x = pmul (eps p (g : 𝔾 p) : ℤ_[p]) (y x) at h
  rw [h, ArtinAllFields.BaseChange₃.UnitsAndCharacters.pmul_eq_rd_mul]
  rfl

theorem dual_triv_eq (M₁ : Type) [AddCommGroup M₁] (e : ℕ)
    (ρ₁' : Representation ℤ D.K.G (M₁ →+ ZMod (p ^ e)))
    (hB₁ : IsDual (Representation.trivial ℤ D.K.G M₁) ρ₁' AddMonoidHom.eval) (g : D.K.G) (y : M₁ →+ ZMod (p ^ e)) :
    ρ₁' g y = pmul (D.K.ε g : ℤ_[p]) y := by
  ext x
  rw [dual_triv_apply M₁ e ρ₁' hB₁, ← ArtinAllFields.BaseChange₃.UnitsAndCharacters.pmul_eq_rd_mul]
  exact (map_pmul (ptors_hom M₁ e) (IsTorsionKilledByPow.zmod e) (AddMonoidHom.eval x) _ y).symm

theorem kummer_mem (M₁ : Type) [AddCommGroup M₁] (e : ℕ)
    (ρ₁' : Representation ℤ D.K.G (M₁ →+ ZMod (p ^ e)))
    (hB₁ : IsDual (Representation.trivial ℤ D.K.G M₁) ρ₁' AddMonoidHom.eval) (S : D.K.Lev) (f : M₁ →+ ZMod (p ^ e)) :
    (fun g => pmul (D.K.dε g) f) ∈ Dual.Z1S ρ₁' S.set := by
  have hk : ∀ g : D.K.G, pmul (D.K.dε g) f = (ArtinAllFields.BaseChange₃.UnitsAndCharacters.rd (p ^ e) (D.K.dε g)).val • f := by
    intro g
    rw [pmul_eq (hom_kill M₁ e)]
    · congr 2
      exact ArtinAllFields.BaseChange₃.UnitsAndCharacters.ringHom_apply_eq_rd _ _
  have hm := (ArtinAllFields.BaseChange₃.UnitsAndCharacters.dε_memS (N := p ^ e) (F := D.K) (S := S))
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have := hm.1.1.comp₂ hm.1.1 (fun a _ => a.val • f)
    simpa only [hk] using this
  · intro a b _ _
    simp only [hk]
    ext x
    rw [AddMonoidHom.add_apply, dual_triv_apply M₁ e ρ₁' hB₁]
    simp only [AddMonoidHom.smul_apply, nsmul_eq_mul, ZMod.natCast_zmod_val, Fld.dε_mul, map_add, map_mul]
    ring
  · intro w hw g hg
    have h1 := hm.2 w hw g hg
    simp only at h1
    show pmul _ f = 0
    rw [hk, h1]
    simp

theorem dual_triv {n : ℕ} {R₀ : Type} [CommRing R₀] (X : D.K.G →* MatrixVectorAlgebra n R₀)
    (S₀ : D.K.Lev) (hk₀ : ∀ x : D.K.G, (x : 𝔾 p) ∈ EisensteinLadder.pKer S₀ → X x = 1)
    (N₀ : Type) [AddCommGroup N₀] [Module R₀ N₀] (e : ℕ)
    (ρ' : Representation ℤ D.K.G ((MatrixVectorAlgebra n R₀ ⊗[R₀] N₀) →+ ZMod (p ^ e))) (hB : IsDual (obstructionRep X N₀) ρ' AddMonoidHom.eval) :
    ∀ w ∉ S₀.set, TrivialOn ρ' w.I := by
  intro w hw g hg m
  have hpk : (g : 𝔾 p) ∈ EisensteinLadder.pKer S₀ := ArtinAllFields.EisensteinLadder.inertia_le_pKer hw ⟨hg, g.2⟩
  have had := adjointAction_eq_one_of_mem_kernel X S₀ hk₀ g hpk
  have hob : ∀ x, obstructionRep X N₀ g x = x := by
    intro x
    simp [obstructionRep, Representation.tprod_apply, had]
    rw [show (1 : Module.End R₀ (MatrixVectorAlgebra n R₀)) = LinearMap.id from rfl, TensorProduct.map_id]
    rfl
  have hε : D.K.ε g = 1 := ArtinAllFields.BaseChange₃.UnitsAndCharacters.ε_of_I hw hg
  ext x
  have h := hB.equiv g x m
  rw [hob] at h
  change ρ' g m x = pmul (eps p (g : 𝔾 p) : ℤ_[p]) (m x) at h
  rw [h, show (eps p (g : 𝔾 p) : ℤ_[p]) = (D.K.ε g : ℤ_[p]) from rfl, hε, Units.val_one, pmul_one (IsTorsionKilledByPow.zmod e)]

theorem obstructionRep_trivialOn_inertia {n : ℕ} {R₀ : Type} [CommRing R₀] (X : D.K.G →* MatrixVectorAlgebra n R₀)
    (S₀ : D.K.Lev) (hk₀ : ∀ x : D.K.G, (x : 𝔾 p) ∈ EisensteinLadder.pKer S₀ → X x = 1)
    (N₀ : Type) [AddCommGroup N₀] [Module R₀ N₀] (w : Place p) (hw : w ∉ S₀.set) : TrivialOn (obstructionRep X N₀) w.I := by
  intro g hg x
  have hpk : (g : 𝔾 p) ∈ EisensteinLadder.pKer S₀ := ArtinAllFields.EisensteinLadder.inertia_le_pKer hw ⟨hg, g.2⟩
  have had := adjointAction_eq_one_of_mem_kernel X S₀ hk₀ g hpk
  simp [obstructionRep, Representation.tprod_apply, had]
  rw [show (1 : Module.End R₀ (MatrixVectorAlgebra n R₀)) = LinearMap.id from rfl, TensorProduct.map_id]
  rfl

theorem adX_eq_self_of_mem_Wc₂ {n : ℕ} {R₀ : Type} [CommRing R₀] (X : D.K.G →* MatrixVectorAlgebra n R₀) (g : D.K.G) :
    ∀ a ∈ AuxiliaryPrimeCondition₃ X g, adX X g a = a := by
  let C : Submodule R₀ (MatrixVectorAlgebra n R₀) :=
    { carrier := {a | Commute (X g) a}
      add_mem' := fun ha hb => Commute.add_right ha hb
      zero_mem' := Commute.zero_right _
      smul_mem' := fun r _ ha => Commute.smul_right ha r }
  have hC : AuxiliaryPrimeCondition₃ X g ≤ C := by
    refine sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨j, rfl⟩
      exact (MatrixVectorAlgebra.central (MatrixVectorAlgebra.z_y j) (X g)).symm
    · rintro _ ⟨k, rfl⟩
      exact ((Commute.refl (X g)).sub_right (Commute.one_right _)).pow_right k
  intro a ha
  have hc : Commute (X g) a := hC ha
  rw [show adX X g = LinearMap.mulLeftRight R₀ (X g, X g⁻¹) from rfl, LinearMap.mulLeftRight_apply, hc.eq, mul_assoc,
    ← map_mul, mul_inv_cancel, map_one, mul_one]

end ArtinAllFieldsProofs.DualSelmerKummer
