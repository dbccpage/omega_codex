import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.PeterssonProduct.SlabMeasure
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralMeasure.OperatorsCommute
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpectralIdentity.PeterssonSesquilinear
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.PeterssonFiniteVolume₂
open ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGaloisProofs.MeanTestSpectralIdentity

section adj
variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {N : ℕ}

theorem BC_rightTranslate_of_isCuspForm {f : RamanujanSelberg.G k N → ℂ} (cf : RamanujanSelberg.IsCuspForm f) (h : RamanujanSelberg.G k N) : IsBoundedContinuous₆ fun x => f (x * h) := by
  obtain ⟨C, hC⟩ := cf.bdd
  exact ⟨cf.cont.comp (continuous_mul_const h), C, fun x => hC _⟩

theorem hecke_adjoint_setIntegral_slab (gl : ArtinGalois.SliceCentralCharacter.GlobalChoices k) [(gl.Z N).μ.IsMulRightInvariant] (hN : 0 < N)
    (hv : (gl.Z N).μ ((gl.Z N).D ∩ determinantSlab₂) < ⊤) {v : RamanujanSelberg.Pl k} (g : GL (Fin N) (v.adicCompletion k))
    {f f' : RamanujanSelberg.G k N → ℂ} (cf : RamanujanSelberg.IsCuspForm f) (cf' : RamanujanSelberg.IsCuspForm f')
    (kf : ∀ kk ∈ RamanujanSelberg.KO v N, ∀ x, f (x * RamanujanSelberg.finitePlaceEmbedding v kk) = f x) (kf' : ∀ kk ∈ RamanujanSelberg.KO v N, ∀ x, f' (x * RamanujanSelberg.finitePlaceEmbedding v kk) = f' x)
    (hc : ∀ z : (RamanujanSelberg.Ad k)ˣ, ∃ c : ℂ, ‖c‖ = 1 ∧ (∀ x, f (RamanujanSelberg.blockScalarDiagonal N z * x) = c * f x) ∧ ∀ x, f' (RamanujanSelberg.blockScalarDiagonal N z * x) = c * f' x) :
    ∫ x in (gl.Z N).D ∩ determinantSlab₂, RamanujanSelberg.hecke v g f x * conj (f' x) ∂(gl.Z N).μ =
      ∫ x in (gl.Z N).D ∩ determinantSlab₂, f x * conj (RamanujanSelberg.hecke v g⁻¹ f' x) ∂(gl.Z N).μ := by
  set Z := gl.Z N
  obtain ⟨J, hJ⟩ := ArtinGaloisProofs.a12_satake.ex_reps (F := k) (n := N) (v := v) g
  obtain ⟨J', hJ'⟩ := ArtinGaloisProofs.a12_satake.ex_reps (F := k) (n := N) (v := v) g⁻¹
  rw [← RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL] at hJ hJ'
  have e1 : ∀ x, RamanujanSelberg.hecke v g f x = ∑ c ∈ J, f (x * RamanujanSelberg.finitePlaceEmbedding v c) := fun x =>
    ArtinGaloisProofs.a12_satake.hecke_J kf (one_mem _) (one_mem _) (show g = 1 * g * 1 by group) hJ x
  have e2 : ∀ x, RamanujanSelberg.hecke v g⁻¹ f' x = ∑ b ∈ J', f' (x * RamanujanSelberg.finitePlaceEmbedding v b) := fun x =>
    ArtinGaloisProofs.a12_satake.hecke_J kf' (one_mem _) (one_mem _) (show g⁻¹ = 1 * g⁻¹ * 1 by group) hJ' x
  have gq : ∀ (a b : RamanujanSelberg.G k N) (γ : ArtinGalois.AdelicMeasuresSpectralDensities.RationalGeneralLinear k N) x,
      f (γ.1 * x * a) * conj (f' (γ.1 * x * b)) = f (x * a) * conj (f' (x * b)) := fun a b γ x => by
    obtain ⟨δ, hδ⟩ := γ.2
    rw [← hδ, mul_assoc, mul_assoc, cf.inv, cf'.inv]
  have cz : ∀ (a b : RamanujanSelberg.G k N) (z : (RamanujanSelberg.Ad k)ˣ) x,
      f (RamanujanSelberg.blockScalarDiagonal N z * x * a) * conj (f' (RamanujanSelberg.blockScalarDiagonal N z * x * b)) = f (x * a) * conj (f' (x * b)) := fun a b z x => by
    obtain ⟨c, hc1, hc2, hc3⟩ := hc z
    rw [mul_assoc, mul_assoc, hc2, hc3, map_mul]
    have : c * conj c = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc1]; norm_num
    calc c * f (x * a) * (conj c * conj (f' (x * b))) = (c * conj c) * (f (x * a) * conj (f' (x * b))) := by ring
      _ = _ := by rw [this, one_mul]
  set Φ : GL (Fin N) (v.adicCompletion k) → ℂ := fun y => ∫ x in Z.D ∩ determinantSlab₂, f x * conj (f' (x * RamanujanSelberg.finitePlaceEmbedding v y)) ∂Z.μ
  have Φr : ∀ y, ∀ kk ∈ RamanujanSelberg.KO v N, Φ (y * kk) = Φ y := fun y kk hk => by
    simp only [Φ, map_mul, ← mul_assoc, kf' kk hk]
  have Φl : ∀ y, ∀ kk ∈ RamanujanSelberg.KO v N, Φ (kk * y) = Φ y := fun y kk hk => by
    have := setIntegral_slab_mul_right Z hN (F := fun x => f (x * RamanujanSelberg.finitePlaceEmbedding v kk⁻¹) * conj (f' (x * RamanujanSelberg.finitePlaceEmbedding v y)))
      (fun a x => gq _ _ a x) (fun z x => cz _ _ z x) (RamanujanSelberg.finitePlaceEmbedding v kk)
    simp only [Φ]
    rw [show (fun x => f x * conj (f' (x * RamanujanSelberg.finitePlaceEmbedding v (kk * y)))) =
      fun x => f (x * RamanujanSelberg.finitePlaceEmbedding v kk * RamanujanSelberg.finitePlaceEmbedding v kk⁻¹) * conj (f' (x * RamanujanSelberg.finitePlaceEmbedding v kk * RamanujanSelberg.finitePlaceEmbedding v y)) from funext fun x => by
        rw [mul_assoc x, ← map_mul, mul_inv_cancel, map_one, mul_one, mul_assoc, ← map_mul]]
    rw [this]
    simp only [kf _ (inv_mem hk)]
  have Φc : ∀ y, (∃ u ∈ RamanujanSelberg.KO v N, ∃ w ∈ RamanujanSelberg.KO v N, y = u * g⁻¹ * w) → Φ y = Φ g⁻¹ := by
    rintro y ⟨u, hu, w, hw, rfl⟩
    rw [Φr _ _ hw, Φl _ _ hu]
  have L : ∫ x in Z.D ∩ determinantSlab₂, RamanujanSelberg.hecke v g f x * conj (f' x) ∂Z.μ = ∑ c ∈ J, Φ c⁻¹ := by
    simp_rw [e1, Finset.sum_mul]
    rw [integral_finsetSum _ fun c _ => integrableOn_mul_conj_of_boundedContinuous gl _ f' hv (BC_rightTranslate_of_isCuspForm cf _) ⟨cf'.cont, cf'.bdd⟩]
    refine Finset.sum_congr rfl fun c _ => ?_
    have := setIntegral_slab_mul_right Z hN (F := fun x => f x * conj (f' (x * RamanujanSelberg.finitePlaceEmbedding v c⁻¹)))
      (fun a x => by simpa using gq 1 (RamanujanSelberg.finitePlaceEmbedding v c⁻¹) a x) (fun z x => by simpa using cz 1 (RamanujanSelberg.finitePlaceEmbedding v c⁻¹) z x)
      (RamanujanSelberg.finitePlaceEmbedding v c)
    show _ = ∫ x in Z.D ∩ determinantSlab₂, f x * conj (f' (x * RamanujanSelberg.finitePlaceEmbedding v c⁻¹)) ∂Z.μ
    rw [← this]
    congr 1; funext x
    rw [mul_assoc x, ← map_mul, mul_inv_cancel, map_one, mul_one]
  have R : ∫ x in Z.D ∩ determinantSlab₂, f x * conj (RamanujanSelberg.hecke v g⁻¹ f' x) ∂Z.μ = ∑ b ∈ J', Φ b := by
    simp_rw [e2, map_sum, Finset.mul_sum]
    rw [integral_finsetSum _ fun b _ => integrableOn_mul_conj_of_boundedContinuous gl f _ hv ⟨cf.cont, cf.bdd⟩ (BC_rightTranslate_of_isCuspForm cf' _)]
  rw [L, R, Finset.sum_congr rfl fun c hc => Φc c⁻¹ (by
      obtain ⟨u, hu, w, hw, e⟩ := hJ.1 c hc
      exact ⟨w⁻¹, inv_mem hw, u⁻¹, inv_mem hu, by rw [e]; group⟩),
    Finset.sum_congr rfl fun b hb => Φc b (hJ'.1 b hb), Finset.sum_const, Finset.sum_const,
    ArtinGaloisProofs.HeckeSpectralMeasurePair.card_inv v hJ hJ']
end adj

section alg

theorem exists_univ_map_eq_multiset {N : ℕ} (a : Multiset ℂ) (h : a.card = N) : ∃ t : Fin N → ℂ, Finset.univ.val.map t = a := by
  subst h
  refine ⟨fun i => a.toList.get (Fin.cast (by simp) i), ?_⟩
  rw [Fin.univ_val_map]
  conv_rhs => rw [← Multiset.coe_toList a]
  congr 1
  apply List.ext_get
  · simp
  · intro n h1 h2; simp

def es {N : ℕ} (t : Fin N → ℂ) (i : ℕ) : ℂ := ∑ S ∈ Finset.powersetCard i Finset.univ, ∏ j ∈ S, t j

theorem esymm_compl_eq_prod_mul_conj {N : ℕ} (t : Fin N → ℂ) (ht : ∀ j, ‖t j‖ = 1) {i : ℕ} (hi : i ≤ N) :
    es t (N - i) = (∏ j, t j) * conj (es t i) := by
  unfold es
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_bij' (fun S _ => Sᶜ) (fun S _ => Sᶜ) (fun S hS => ?_) (fun S hS => ?_)
    (fun S _ => compl_compl S) (fun S _ => compl_compl S) (fun S hS => ?_)
  · simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS ⊢
    rw [Finset.card_compl, hS, Fintype.card_fin]; omega
  · simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS ⊢
    rw [Finset.card_compl, hS, Fintype.card_fin]
  · have hp := Finset.prod_compl_mul_prod S t
    have h0 : ∏ j ∈ Sᶜ, t j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => by
      intro h; have := ht j; rw [h, norm_zero] at this; exact zero_ne_one this
    have hc : conj (∏ j ∈ Sᶜ, t j) = (∏ j ∈ Sᶜ, t j)⁻¹ := by
      rw [map_prod, ← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun j _ => (Complex.inv_eq_conj (ht j)).symm
    rw [hc, ← hp, mul_comm (∏ i ∈ Sᶜ, t i), mul_assoc, mul_inv_cancel₀ h0, mul_one]
end alg

end ArtinGaloisProofs.PeterssonFiniteVolume₂
