import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.KirillovNorm
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FiniteComponents.Uniqueness
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
set_option autoImplicit false
open Filter
noncomputable section
namespace ArtinGaloisProofs.UnramifiedWhittakerComponent

variable {F : Type} [Field F] [NumberField F] {w : RamanujanSelberg.Pl F} {n : ℕ}

theorem norm_entries_and_inv_le_one_of_mem_integralGL {u : GL (Fin n) (w.adicCompletion F)} (hu : u ∈ RamanujanSelberg.KO w n) :
    (∀ i j, ‖u.val i j‖ ≤ 1) ∧ ∀ i j, ‖(u⁻¹ : GL (Fin n) (w.adicCompletion F)).val i j‖ ≤ 1 := by
  obtain ⟨u', rfl⟩ := hu
  refine ⟨fun i j => (SymplecticTransfer.mem_int_iff _).1 ?_, fun i j => (SymplecticTransfer.mem_int_iff _).1 ?_⟩
  · exact (u'.val i j).2
  · rw [← map_inv]
    exact ((u'⁻¹ : GL (Fin n) (w.adicCompletionIntegers F)).val i j).2

theorem fixed_of_whittaker_right_invariant (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) n) (Λ : σ.V →ₗ[ℂ] ℂ) (a : σ.V) (t : GL (Fin n) (w.adicCompletion F))
    (ht : Λ (σ.π t a) ≠ 0)
    (hK : ∀ (g u : GL (Fin n) (w.adicCompletion F)), u ∈ RamanujanSelberg.KO w n → Λ (σ.π (g * u) a) = Λ (σ.π g a)) :
    ∀ u ∈ RamanujanSelberg.KO w n, σ.π u a = a := by
  let N : Submodule ℂ σ.V :=
    { carrier := {b | ∀ g, Λ (σ.π g b) = 0}
      add_mem' := fun {b b'} hb hb' g => by rw [map_add, map_add, hb g, hb' g, add_zero]
      zero_mem' := fun g => by simp
      smul_mem' := fun r b hb g => by rw [map_smul, map_smul, hb g, smul_zero] }
  have hN : N = ⊥ := by
    rcases σ.irr.eq_bot_or_eq_top ⟨N, fun h b hb g => by
      show Λ (σ.π g (σ.π h b)) = 0
      rw [← Module.End.mul_apply, ← map_mul]
      exact hb (g * h)⟩ with e | e
    · exact congrArg Subrepresentation.toSubmodule e
    · exact absurd ((SetLike.ext_iff.1 (congrArg Subrepresentation.toSubmodule e) a).2 trivial t) ht
  intro u hu
  have : σ.π u a - a ∈ N := fun g => by
    rw [map_sub, map_sub, ← Module.End.mul_apply, ← map_mul, hK g u hu, sub_self]
  rw [hN, Submodule.mem_bot, sub_eq_zero] at this
  exact this

end ArtinGaloisProofs.UnramifiedWhittakerComponent

namespace ArtinGaloisProofs.UnramifiedWhittakerComponent
variable {F : Type} [Field F] [NumberField F] {w : RamanujanSelberg.Pl F} {n : ℕ}

theorem loc_hecke (hn : 0 < n) {φ : RamanujanSelberg.G F n → ℂ} (hφ : RamanujanSelberg.IsCuspForm φ) {a : Multiset ℂ} (ha : RamanujanSelberg.Sat w φ a)
    {σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) n} (hσ : ArtinGalois.Aut.Loc w φ σ) :
    ∃ (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin n) w)) (α₀ : Fin n → ℂ), AutomorphicRepresentationsGL.HeckeM ρ α₀ ∧ AutomorphicRepresentationsGL.ms α₀ = a ∧
      AutomorphicRepresentationsGL.IsIsomorphicRep (ArtinGaloisProofs.FormLocalComponentsFinite.rp σ) ρ := by
  obtain ⟨ψ', π, hL, hs, e⟩ := ArtinGaloisProofs.FormLocalComponentsFinite.loc_iso hn hσ
  obtain ⟨π₀, -, hL₀⟩ := RamanujanSelberg.down F ⟨n, hn, φ, hφ⟩
  have hsat : ∀ᶠ u in cofinite, RamanujanSelberg.satR π u = RamanujanSelberg.satR π₀ u := by
    filter_upwards [hσ.1, hs] with u ha' h1
    obtain ⟨b, hb⟩ := ha'
    rw [((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds F n ψ' π u hL).1 b (h1 b hb)).2,
      ((RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds F n φ π₀ u hL₀).1 b hb).2]
  have e2 := (RamanujanSelberg.strongMultiplicityOneSatake_holds F n π π₀ hn hsat w).1
  have hS := (RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds F n φ π₀ w hL₀).1 a ha
  obtain ⟨-, -, hSph, hsr⟩ := RamanujanSelberg.satakeLocalComponentProperties_holds F n π₀ w
  obtain ⟨α₀, hα₀⟩ := hSph.1 hS.1
  exact ⟨π₀.loc w, α₀, hα₀, (hsr α₀ hα₀).symm.trans hS.2, RegularReciprocity.WeilDeligneComparison₂.repIso_trans e e2⟩

end ArtinGaloisProofs.UnramifiedWhittakerComponent

namespace ArtinGaloisProofs.UnramifiedWhittakerComponent
variable {F : Type} [Field F] [NumberField F] {w : RamanujanSelberg.Pl F} {n : ℕ}

theorem hecke_eig (hn : 0 < n) {φ : RamanujanSelberg.G F n → ℂ} (hφ : RamanujanSelberg.IsCuspForm φ) {a : Multiset ℂ} (ha : RamanujanSelberg.Sat w φ a)
    {σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) n} (hσ : ArtinGalois.Aut.Loc w φ σ) {ψ : AddChar (LocalCorrespondence.lf w).K Circle}
    {W : GL (Fin n) (w.adicCompletion F) → ℂ} (hW : W ∈ σ.Wh ψ) (t : GL (Fin n) (w.adicCompletion F)) (ht : W t ≠ 0)
    (hK : ∀ (g u : GL (Fin n) (w.adicCompletion F)), (∀ i j, ‖u.val i j‖ ≤ 1) →
      (∀ i j, ‖(u⁻¹ : GL (Fin n) (w.adicCompletion F)).val i j‖ ≤ 1) → W (g * u) = W g)
    (α : Fin n → ℂ) (hα : Multiset.map α Finset.univ.val = a) : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm.HeckeEig (LocalCorrespondence.lf w) α W := by
  obtain ⟨Λ, y, -, rfl⟩ := hW
  have hfix : ∀ u ∈ RamanujanSelberg.KO w n, σ.π u y = y :=
    fixed_of_whittaker_right_invariant σ Λ y t ht fun g u hu => hK g u (norm_entries_and_inv_le_one_of_mem_integralGL hu).1 (norm_entries_and_inv_le_one_of_mem_integralGL hu).2
  obtain ⟨ρ, α₀, hα₀, hms, E, hE⟩ := loc_hecke hn hφ ha hσ
  intro ϖ hϖ i hi g
  obtain ⟨hfin, hH⟩ := (RamanujanSelberg.hkL F n w).2.2.2 ϖ hϖ i hi
  let E' : σ.V ≃ₗ[ℂ] ρ.Y := E
  have hE' : ∀ (g : GL (Fin n) (w.adicCompletion F)) (z : σ.V), E' (σ.π g z) = ρ.π g (E' z) := fun g z => hE g z
  have hfixE : ∀ k ∈ RamanujanSelberg.KO w n, ρ.π k (E' y) = E' y := fun k hk => by
    rw [← hE', hfix k hk]
  have H := hH ρ α₀ (E' y) hα₀ hfixE
  set c : ℂ := (Real.sqrt (RamanujanSelberg.q w) : ℂ) ^ (i * (n - i)) * (AutomorphicRepresentationsGL.ms α₀).esymm i with hc
  have hsum : ∑ h ∈ hfin.toFinset, σ.π (Quotient.out h) y = c • y := by
    apply E'.injective
    rw [map_smul, map_sum]
    simp_rw [hE']
    rw [← finsum_mem_eq_finite_toFinset_sum _ hfin]
    exact H
  unfold ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedKirillovNorm.localHeckeOperator
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  have e1 : ∑ h ∈ hfin.toFinset, Λ (σ.π (g * Quotient.out h) y) =
      Λ (σ.π g (∑ h ∈ hfin.toFinset, σ.π (Quotient.out h) y)) := by
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [map_mul, Module.End.mul_apply]
  rw [e1, hsum, map_smul, map_smul, smul_eq_mul, hc, hα, ← hms]
  rfl

end ArtinGaloisProofs.UnramifiedWhittakerComponent
