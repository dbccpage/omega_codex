import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.LevelMaps
set_option autoImplicit false
open ArtinSoluble.P PadicHodge
open scoped TensorProduct
namespace ArtinGaloisProofs.LevelMapsLimit
open ArtinGalois.AinfAnnulus ArtinGalois.AnnulusLayerDeRhamMap ArtinGalois.BdRPlusMapByLevels
noncomputable section
attribute [local instance] ArtinGalois.BdRPlusMapByLevels.padicIntAlgebraBdRPlus
variable {p : ℕ} [Fact p.Prime]

theorem σDp_alg (g : Γ p) (x : AinfP p) :
    σDp g (algebraMap (AinfP p) (BdRPlus p) x) = algebraMap (AinfP p) (BdRPlus p) (extP (σA g) x) :=
  compMap_of _ _ _ (ker_σ g) x

theorem σDp_aDx (g : Γ p) (a : Ainf p) : σDp g (ainfToBdRPlus p a) = ainfToBdRPlus p (σA g a) := by
  rw [ainfToBdRPlus, ainfToBdRPlus, σDp_alg, ainfExtension_algebraMap]

def σp (g : Γ p) : BdRPlus p →ₐ[ℤ_[p]] BdRPlus p where
  toRingHom := σDp g
  commutes' a := by
    change σDp g (ainfToBdRPlus p (algebraMap ℤ_[p] (Ainf p) a)) = ainfToBdRPlus p (algebraMap ℤ_[p] (Ainf p) a)
    rw [σDp_aDx, AlgHom.commutes]

def ιB : BdRPlus p →ₐ[ℤ_[p]] BdR p where
  toRingHom := algebraMap (BdRPlus p) (BdR p)
  commutes' _ := rfl

theorem Ik_le_comap (g : Γ p) (k : ℕ) : ThetaKernelPower p k ≤ (ThetaKernelPower p k).comap (σp g) := by
  have h : ((kerP p).map (algebraMap (AinfP p) (BdRPlus p))).map (σDp g) ≤
      (kerP p).map (algebraMap (AinfP p) (BdRPlus p)) := by
    rw [Ideal.map_map, Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, RingHom.comp_apply, σDp_alg]
    exact Ideal.mem_map_of_mem _ (ker_σ g hx)
  change ThetaKernelPower p k ≤ (ThetaKernelPower p k).comap (σDp g)
  rw [← Ideal.map_le_iff_le_comap, ThetaKernelPower, Ideal.map_pow]
  exact Ideal.pow_right_mono h k

def σk (g : Γ p) (k : ℕ) : BdRPlusTruncation p k →ₐ[ℤ_[p]] BdRPlusTruncation p k :=
  Ideal.quotientMapₐ _ (σp g) (Ik_le_comap g k)

theorem σk_mk (g : Γ p) (k : ℕ) (b : BdRPlus p) :
    σk g k (Ideal.Quotient.mk _ b) = Ideal.Quotient.mk _ (σDp g b) := rfl

theorem coeffTensorSubmodule_map {M N : Type} [CommRing M] [Algebra ℤ_[p] M] [CommRing N] [Algebra ℤ_[p] N]
    (E : IntermediateField ℚ_[p] (Qp p)) (f : M →ₐ[ℤ_[p]] N) {x : Qp p ⊗[ℤ_[p]] M} (hx : x ∈ CoeffTensorSubmodule p E M) :
    Algebra.TensorProduct.map (AlgHom.id (Qp p) (Qp p)) f x ∈ CoeffTensorSubmodule p E N := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨e, he, m, rfl⟩ := hx
    exact Submodule.subset_span ⟨e, he, f m, by simp⟩
  | zero => simp
  | add x y _ _ a b => rw [map_add]; exact add_mem a b
  | smul c x _ a => rw [AlgHom.map_smul_of_tower]; exact Submodule.smul_mem _ c a

theorem plus {E : IntermediateField ℚ_[p] (Qp p)} {x : Qp p ⊗[ℤ_[p]] BdRPlus p} (hx : x ∈ CoeffTensorSubmodule p E (BdRPlus p)) :
    Algebra.TensorProduct.map (AlgHom.id (Qp p) (Qp p)) ιB x ∈ TensorBdRPlus p := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨e, he, m, rfl⟩ := hx
    exact Submodule.subset_span ⟨e, m, rfl⟩
  | zero => simp
  | add x y _ _ a b => rw [map_add]; exact add_mem a b
  | smul c x _ a => rw [AlgHom.map_smul_of_tower]; exact Submodule.smul_of_tower_mem _ c a

theorem σD_ιB (g : Γ p) (b : BdRPlus p) : σD g (ιB b) = ιB (σp g b) := by
  have hy : deRhamSubmonoid p ≤ (deRhamSubmonoid p).comap (σDp g) := Submonoid.closure_le.2 (by
    rintro _ ⟨a, ha, rfl⟩
    exact Submonoid.subset_closure ⟨_, gen_σ g a ha, (σDp_alg g a).symm⟩)
  exact IsLocalization.map_eq (M := deRhamSubmonoid p) (T := deRhamSubmonoid p) (S := BdR p) (Q := BdR p) hy b

theorem sq (g : Γ p) (x : Qp p ⊗[ℤ_[p]] BdRPlus p) :
    Algebra.TensorProduct.map (AlgHom.id (Qp p) (Qp p)) ιB
        (Algebra.TensorProduct.map (AlgHom.id (Qp p) (Qp p)) (σp g) x) =
      algClosureTensorMap (σD g) (Algebra.TensorProduct.map (AlgHom.id (Qp p) (Qp p)) ιB x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul e b =>
    simp only [algClosureTensorMap, Algebra.TensorProduct.map_tmul]
    refine congrArg (e ⊗ₜ[ℤ_[p]] ·) ?_
    exact (σD_ιB g b).symm
  | add x y a b => simp only [map_add, a, b]

theorem levelQuotient_comm_galoisAction (g : Γ p) (k : ℕ) (x : Qp p ⊗[ℤ_[p]] BdRPlus p) :
    Algebra.TensorProduct.map (AlgHom.id (Qp p) (Qp p)) (Ideal.Quotient.mkₐ ℤ_[p] (ThetaKernelPower p k))
        (Algebra.TensorProduct.map (AlgHom.id (Qp p) (Qp p)) (σp g) x) =
      algClosureTensorMap (σk g k) (Algebra.TensorProduct.map (AlgHom.id (Qp p) (Qp p)) (Ideal.Quotient.mkₐ ℤ_[p] (ThetaKernelPower p k)) x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul e b => rfl
  | add x y a b => simp only [map_add, a, b]

theorem annulusLayerToBdRPlus_of_level_of_limit (hL : Lvl178 p) (hM : Lim178 p) : AnnulusLayerToBdRPlus p := by
  intro h7 f n zr O _ _ ιO hO hn hE
  obtain ⟨E, hfin, hmem⟩ := hE
  obtain ⟨J, hJa, hJo, hJE, hJc, hJg⟩ := hL h7 f n zr O ιO hO hn E hfin hmem
  obtain ⟨hsep, hlim⟩ := hM E hfin
  obtain ⟨J', hJ'E, hJ'⟩ := hlim (AnnulusBaseChange p O) J hJE hJc
  have hr : ∀ k y, Algebra.TensorProduct.map (AlgHom.id (Qp p) (Qp p))
      (Ideal.Quotient.mkₐ ℤ_[p] (ThetaKernelPower p k)) (J' y) = J k y :=
    fun k y => hJ' k _ (fun _ => rfl) y
  have eq : ∀ x z : Qp p ⊗[ℤ_[p]] BdRPlus p, x ∈ CoeffTensorSubmodule p E (BdRPlus p) → z ∈ CoeffTensorSubmodule p E (BdRPlus p) →
      (∀ k, Algebra.TensorProduct.map (AlgHom.id (Qp p) (Qp p)) (Ideal.Quotient.mkₐ ℤ_[p] (ThetaKernelPower p k)) x =
        Algebra.TensorProduct.map (AlgHom.id (Qp p) (Qp p)) (Ideal.Quotient.mkₐ ℤ_[p] (ThetaKernelPower p k)) z) → x = z := by
    intro x z hx hz h
    refine sub_eq_zero.1 (hsep _ (sub_mem hx hz) fun k r hr' => ?_)
    have : r = Ideal.Quotient.mkₐ ℤ_[p] (ThetaKernelPower p k) := AlgHom.ext hr'
    subst this
    rw [map_sub, h k, sub_self]
  have ha : ∀ a, J' (sA p O ((⇑(φA (p := p)))^[n] a)) = 1 ⊗ₜ ainfToBdRPlus p a := fun a =>
    eq _ _ (hJ'E _) (Submodule.subset_span ⟨1, one_mem E, _, rfl⟩) fun k => by
      rw [hr, hJa]; rfl
  have ho : ∀ o, J' (ιQ p O o) = ιO o ⊗ₜ 1 := fun o =>
    eq _ _ (hJ'E _) (Submodule.subset_span ⟨_, hmem o, _, rfl⟩) fun k => by
      rw [hr, hJo]; rfl
  have hg : ∀ g y, J' (annulusBaseChangeAction p O g y) = Algebra.TensorProduct.map (AlgHom.id (Qp p) (Qp p)) (σp g) (J' y) :=
    fun g y => eq _ _ (hJ'E _) (coeffTensorSubmodule_map E _ (hJ'E _)) fun k => by
      rw [hr, levelQuotient_comm_galoisAction, hr, hJg k g (σk g k) (σk_mk g k)]
  refine ⟨(Algebra.TensorProduct.map (AlgHom.id (Qp p) (Qp p)) ιB).toRingHom.comp J', fun a => ?_, fun o => ?_,
    fun y => plus (hJ'E y), fun g y => ?_⟩
  · change Algebra.TensorProduct.map _ ιB (J' _) = _
    rw [ha]; rfl
  · change Algebra.TensorProduct.map _ ιB (J' _) = _
    rw [ho, Algebra.TensorProduct.map_tmul, map_one]; rfl
  · change Algebra.TensorProduct.map _ ιB (J' _) = algClosureTensorMap _ (Algebra.TensorProduct.map _ ιB (J' y))
    rw [hg, sq]

end
end ArtinGaloisProofs.LevelMapsLimit

theorem ArtinGalois.PadicHodgeTateDualityStatements.annulusLayerToBdRPlusOfLevelsLimit_holds : ArtinGalois.PadicHodgeTateDualityStatements.AnnulusLayerToBdRPlusOfLevelsLimit := by
  intro hL hM q _
  exact ArtinGaloisProofs.LevelMapsLimit.annulusLayerToBdRPlus_of_level_of_limit (hL q) (hM q)
