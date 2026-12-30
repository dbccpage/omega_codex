import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerModels.Uniqueness
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.FlathDecomposition.LocalFixedSpaces
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.WhittakerModelCyclic

theorem span_orbit {x : LocalCorrespondence.LF} {n : ℕ} (σ : LocalCorrespondence.Irr x n) {a' : σ.V} (h0 : a' ≠ 0) (a : σ.V) :
    a ∈ Submodule.span ℂ (Set.range fun g : x.G n => σ.π g a') := by
  let S : Submodule ℂ σ.V := Submodule.span ℂ (Set.range fun g : x.G n => σ.π g a')
  have hinv : ∀ h, ∀ ξ ∈ S, σ.π h ξ ∈ S := by
    intro h ξ hξ
    induction hξ using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨g, rfl⟩ := hy
      exact Submodule.subset_span ⟨h * g, by simp [map_mul, Module.End.mul_apply]⟩
    | zero => simp
    | add y z _ _ hy hz => rw [map_add]; exact S.add_mem hy hz
    | smul c y _ hy => rw [map_smul]; exact S.smul_mem c hy
  rcases (RegularReciprocity.WeilDeligneComparison₂.irred_of σ).2 S hinv with e | e
  · exfalso
    have : a' ∈ S := Submodule.subset_span ⟨1, by simp⟩
    rw [e] at this
    exact h0 ((Submodule.mem_bot ℂ).1 this)
  · show a ∈ S
    rw [e]; exact Submodule.mem_top

theorem cyc {x : LocalCorrespondence.LF} {n : ℕ} (σ : LocalCorrespondence.Irr x n) {ψ : AddChar x.K Circle} (hc : Continuous ψ) (h1 : ψ ≠ 1)
    {W W' : x.G n → ℂ} (hW : W ∈ σ.Wh ψ) (hW' : W' ∈ σ.Wh ψ) (h0 : W' ≠ 0) :
    ∃ (s : Finset (x.G n)) (c : x.G n → ℂ), ∀ h, W h = ∑ g ∈ s, c g * W' (h * g) := by
  obtain ⟨Λ, a, hΛ, rfl⟩ := hW
  obtain ⟨Λ', a', hΛ', rfl⟩ := hW'
  have hΛ'0 : Λ' ≠ 0 := fun e => h0 (funext fun g => by simp [e])
  have ha'0 : a' ≠ 0 := fun e => h0 (funext fun g => by simp [e])
  obtain ⟨c, hcΛ⟩ := ArtinGalois.EllipticWhittakerLocal.whittakerFunctionalUnique_holds x ψ hc h1 n σ Λ' Λ hΛ' hΛ hΛ'0
  obtain ⟨d, hd⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 (span_orbit σ ha'0 a)
  refine ⟨d.support, fun g => c * d g, fun h => ?_⟩
  simp only
  rw [← hd, Finsupp.sum, map_sum, map_sum, hcΛ]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul, map_mul, Module.End.mul_apply]; ring

theorem fixed_of {x : LocalCorrespondence.LF} {n : ℕ} (σ : LocalCorrespondence.Irr x n) (Λ : σ.V →ₗ[ℂ] ℂ) (a : σ.V) (hne : Λ a ≠ 0)
    (k : x.G n) (hk : ∀ y, Λ (σ.π (y * k) a) = Λ (σ.π y a)) : σ.π k a = a := by
  by_contra hb
  have hb0 : σ.π k a - a ≠ 0 := sub_ne_zero.2 hb
  have hz : ∀ ξ ∈ Submodule.span ℂ (Set.range fun g : x.G n => σ.π g (σ.π k a - a)), Λ ξ = 0 := by
    intro ξ hξ
    induction hξ using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨g, rfl⟩ := hy
      simp only
      rw [map_sub, map_sub, ← Module.End.mul_apply, ← map_mul, hk g, sub_self]
    | zero => simp
    | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
    | smul c y _ hy => rw [map_smul, hy, smul_zero]
  exact hne (hz a (span_orbit σ hb0 a))

theorem sph {K : Type} [Field K] [NumberField K] {w : RamanujanSelberg.Pl K} {n : ℕ} (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) n)
    {ψ : AddChar (LocalCorrespondence.lf w).K Circle} (hc : Continuous ψ) (h1 : ψ ≠ 1)
    {W W' : (LocalCorrespondence.lf w).G n → ℂ} (hW : W ∈ σ.Wh ψ) (hW' : W' ∈ σ.Wh ψ)
    (hk : ∀ k ∈ RamanujanSelberg.KO w n, ∀ y, W (y * k) = W y) (hk' : ∀ k ∈ RamanujanSelberg.KO w n, ∀ y, W' (y * k) = W' y)
    (e1 : W 1 = 1) (e1' : W' 1 = 1) : W = W' := by
  obtain ⟨Λ, a, hΛ, rfl⟩ := hW
  obtain ⟨Λ', a', hΛ', rfl⟩ := hW'
  simp only [map_one, Module.End.one_apply] at e1 e1'
  have hΛ'0 : Λ' ≠ 0 := fun e => by simp [e] at e1'
  have ha'0 : a' ≠ 0 := fun e => by simp [e] at e1'
  obtain ⟨c, hcΛ⟩ := ArtinGalois.EllipticWhittakerLocal.whittakerFunctionalUnique_holds _ ψ hc h1 n σ Λ' Λ hΛ' hΛ hΛ'0
  have hKO : ∀ u ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n), u ∈ RamanujanSelberg.KO w n := fun u hu => ((RamanujanSelberg.hkL K n w).1).symm ▸ hu
  have fa : ∀ u ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n), σ.π u a = a := fun u hu =>
    fixed_of σ Λ a (by rw [e1]; exact one_ne_zero) u fun y => hk u (hKO u hu) y
  have fa' : ∀ u ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n), σ.π u a' = a' := fun u hu =>
    fixed_of σ Λ' a' (by rw [e1']; exact one_ne_zero) u fun y => hk' u (hKO u hu) y
  obtain ⟨d, hd⟩ := ArtinGaloisProofs.FlathLocalFixedLines.sph_line σ a' a ha'0 fa' fa
  have key : ∀ h, Λ (σ.π h a) = (c * d) * Λ' (σ.π h a') := fun h => by
    rw [hd, hcΛ, map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
  have hcd : c * d = 1 := by
    have := key 1
    simp only [map_one, Module.End.one_apply] at this
    rw [e1, e1'] at this; simpa using this.symm
  funext h
  rw [key h, hcd, one_mul]

end ArtinGaloisProofs.WhittakerModelCyclic
