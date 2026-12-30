import Gln.AnabelianGeometry.PadicSection.MiddleConvolution.CentralCharacter
import Gln.AnabelianGeometry.PadicSection.Basic.Sections

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Convolution.Square
open SectionsAndComplements.FunctionField₂ Curve
open scoped Pointwise IntermediateField

variable {p : ℕ} [Fact p.Prime] {X : Curve p} (S : Square X)

structure IsTwist (z : ValuationSubring X.Ω) (Z₀ : X.Cover) (θ : S.Galois → ZMod p) : Prop where
  isEtale : X.IsEtale Z₀
  isCharacterOn : IsCharacterOn (Z₀.fixingSubgroup.comap S.snd) θ
  fibreKernel : ∀ g ∈ S.fibreKernel, θ g = 0
  conj : ∀ x ∈ S.diagonalInertia, ∀ g, θ (g * x * g⁻¹) = θ x
  diagonal : ∃ x ∈ S.diagonalInertia, θ x ≠ 0
  unramified : ∀ η V g, S.IsGauss η V → η ∉ X.fibre ⊥ z → Inertial V g → θ g = 0
  ramified : ∃ V g, S.IsGauss z V ∧ Inertial V g ∧ θ g ≠ 0

theorem exists_finite_isCharacterOn {Y : X.Cover} {ψ : S.Galois → ZMod p}
    (hψ : IsCharacterOn (Y.fixingSubgroup.comap S.snd) ψ) :
    ∃ Z ≤ Y, FiniteDimensional X.F Z ∧ ∃ θ, IsCharacterOn (Z.fixingSubgroup.comap S.snd) θ ∧
      ∀ g, S.snd g ∈ Y.fixingSubgroup → θ g = ψ g := by
  obtain ⟨H, θ, hle, hH, hθ, h⟩ :=
    hψ.exists_isOpen ((InfiniteGalois.fixingSubgroup_isClosed Y).preimage S.continuous_snd)
  obtain ⟨T, hTY, hT, hcover⟩ := hH.isClosed_compl.isCompact.elim_finite_subcover_image
    (b := (Y : Set X.Ω)) (c := fun y => {g | S.snd g y ≠ y})
    (fun y _ => (isLocallyConstant_apply y).comp_continuous S.continuous_snd {y}ᶜ)
    fun g hg => by simpa using mt (@hle g) hg
  have := hT.to_subtype
  refine ⟨.adjoin X.F T, IntermediateField.adjoin_le_iff.2 hTY,
    IntermediateField.finiteDimensional_adjoin fun y _ => Algebra.IsIntegral.isIntegral y, θ,
    hθ.mono fun g hg => by_contra fun hgH => ?_, h⟩
  obtain ⟨y, hy, hne⟩ := Set.mem_iUnion₂.1 (hcover hgH)
  exact hne (mem_fixingSubgroup_adjoin.1 hg y hy)

theorem comap_decompositionField_le {z : ValuationSubring X.Ω} {W : ValuationSubring S.Ω}
    (hz : X.IsRational ⊥ z) (hW : S.swap.IsGauss z W) :
    (X.decompositionField z).fixingSubgroup.comap S.snd ≤
      S.universalFibre ⊔ MulAction.stabilizer S.Galois W := by
  intro g hg
  obtain ⟨γ, -, hγ, hγg⟩ := hz.exists_smul_eq (σ := S.fst g⁻¹) (by simp)
  obtain ⟨d, hd, h₂, h₁⟩ : ∃ d : S.Galois, d • W = W ∧ S.snd d = γ ∧ S.fst d = S.fst g⁻¹ :=
    hW.exists_lift hγ fun a ha => (hγg a ha).symm
  have h : S.fst (g * d) = 1 := by simp [h₁]
  refine (mul_mem_cancel_right (Subgroup.mem_sup_right (T := MulAction.stabilizer S.Galois W) hd)).1
    (Subgroup.mem_sup_left (mem_universalFibre h ?_))
  rw [← hz.isSection.sup, mem_fixingSubgroup_sup, mem_fixingSubgroup_geometric]
  refine ⟨?_, fun a ha => by rw [S.snd_apply_eq _ ha, h, AlgEquiv.one_apply]⟩
  rw [map_mul, h₂]
  exact mul_mem hg fun f => f.2.2 ⟨γ, hγ⟩

theorem exists_isTwist [CurveTheory] {z : ValuationSubring X.Ω} (hζ : ∃ ζ : X.k, IsPrimitiveRoot ζ p)
    (hz : X.IsRational ⊥ z) :
    ∃ Z₀ θ, Z₀ ⊓ X.geometric = ⊥ ∧ X.IsRational Z₀ z ∧ S.IsTwist z Z₀ θ := by
  obtain ⟨χ, hχ, hχ₀, hconj, x, hx, hχx⟩ := S.exists_centralCharacter hζ hz
  obtain ⟨W, hW⟩ : ∃ W : ValuationSubring S.Ω, _ := S.swap.exists_isGauss hz.isPlace
  obtain ⟨ψ, hψ, hψχ, hψ₀⟩ := (hχ.mono (K := S.universalFibre) inf_le_right).exists_sup
    (.zero (MulAction.stabilizer S.Galois W)) S.isClosed_universalFibre (isClosed_decomposition W)
    (fun g a ha => hconj g a ha.2) fun d hdU hd =>
      hχ₀ d (S.fibreKernel_le_kernel (hW.mem_swap_fibreKernel (hW.inertial_iff.2 ⟨hd, hdU.1⟩)))
  obtain ⟨Z₀, hle, _, θ, hθ, hθψ⟩ :=
    S.exists_finite_isCharacterOn (hψ.mono (S.comap_decompositionField_le hz hW))
  have hθχ {g} (hg : g ∈ S.universalFibre) : θ g = χ g :=
    (hθψ g (le_iff_fixingSubgroup_le.1 hz.isSection.le hg.2.2)).trans (hψχ g hg)
  have hswap : S.swap.fibreKernel ≤ hχ.ker := fun g hg =>
    have h := S.swap_kernel.le (S.swap.fibreKernel_le_kernel hg)
    ⟨S.kernel_le_productKernel h, hχ₀ g h⟩
  have key {η V} {g d : S.Galois} (hV : S.IsGauss η V) (hg : Inertial V g) (hd : d • W = W)
      (h₁ : S.fst d = S.fst g) (h₂ : S.snd d = 1) : θ g + χ d = 0 := by
    have hg₂ := (hV.inertial_iff.1 hg).2
    have hk := hswap (hV.mem_swap_fibreKernel hg)
    have hU : g * d⁻¹ ∈ S.universalFibre := mem_universalFibre (by simp [h₁]) (by simp [hg₂, h₂])
    rw [hθψ g (hg₂ ▸ one_mem _), ← inv_mul_cancel_right g d,
      hψ.map_mul (Subgroup.mem_sup_left hU) (Subgroup.mem_sup_right hd), hψχ _ hU, hψ₀ d hd,
      Pi.zero_apply, add_zero, ← hχ.map_mul hU.2 (inv_mem_iff.1 ((mul_mem_cancel_left hk.1).1 hU.2)),
      inv_mul_cancel_right, hk.2]
  obtain ⟨-, hinf, hrat⟩ := hz.le_decompositionField_iff.1 hle
  refine ⟨Z₀, θ, hinf, hrat, hz.isSection.isEtale hle, hθ, fun g hg => ?_, fun x hx g => ?_,
    ⟨x, hx, by rwa [hθχ (mem_universalFibre_of_diagonal hx)]⟩, fun η V g hV hη hg => ?_, ?_⟩
  · rw [hθχ (mem_universalFibre (fst_of_mem_fibreKernel hg) (snd_of_mem_fibreKernel hg)),
      hχ₀ g (S.fibreKernel_le_kernel hg)]
  · have h := mem_universalFibre_of_diagonal hx
    rw [hθχ h, hθχ (S.normal_universalFibre.conj_mem x h g), hconj g x h.2]
  · obtain ⟨hgV, hg₂⟩ := hV.inertial_iff.1 hg
    have hδ : Inertial η (S.fst g) := (inertial_iff hV.isPlace).2 ⟨hV.fst_smul hgV,
      mem_fixingSubgroup_geometric.2 fun a ha => by rw [← S.snd_apply_eq g ha, hg₂, AlgEquiv.one_apply]⟩
    obtain ⟨d, ⟨h₂, -⟩, hd, h₁⟩ := hW.exists_lift_inertial hV.isPlace hδ
    have hk := hswap ((hW.mem_fibreKernel_iff hd h₂).2
      (h₁ ▸ mem_puncturedKernel hV.isPlace (fun h => hη (fibre_anti bot_le z h)) hδ))
    simpa only [hk.2, add_zero] using key hV hg hd h₁ h₂
  · obtain ⟨w, hw, d, hd, h₂, hδ, hk⟩ :=
      IsGauss.exists_inertial (S := S.swap) hW (S.swap_diagonalInertia.ge hx)
    have hw' := isPlace_of_mem_fibre hz.isPlace hw
    obtain ⟨V, hV⟩ := S.exists_isGauss hw'
    obtain ⟨hδw, hδ⟩ := (inertial_iff hw').1 hδ
    obtain ⟨g, hgV, hg₁, hg₂⟩ := hV.exists_lift (γ := 1) hδw fun a ha =>
      (mem_fixingSubgroup_geometric.1 hδ a ha).symm
    obtain ⟨σ, hσ, hσw⟩ := mem_fibre_iff_smul.1 (mem_fibre_comm.1 hw)
    obtain ⟨c, rfl, hc⟩ := S.exists_fst_snd σ 1 fun a ha => (mem_fixingSubgroup_geometric.1 hσ a ha).symm
    refine ⟨c • V, c * g * c⁻¹, hσw ▸ hV.smul c,
      (hV.smul c).inertial_iff.2 ⟨by simp [mul_smul, hgV], by simp [hg₂]⟩, fun h => hχx ?_⟩
    rw [hθ.map_conj (Subgroup.ker_le_comap _ _ hc) (Subgroup.ker_le_comap _ _ hg₂)] at h
    have hχd := key hV (hV.inertial_iff.2 ⟨hgV, hg₂⟩) hd hg₁.symm h₂
    rw [h, zero_add] at hχd
    have hdP : d ∈ S.productKernel :=
      inv_mem_iff.1 ((S.productKernel.mul_mem_cancel_right (mem_universalFibre_of_diagonal hx).2).1
        (hswap hk).1)
    exact ((mul_mem_cancel_left (inv_mem (hχ.mem_ker.2 ⟨hdP, hχd⟩))).1 (hswap hk)).2

def GeneratesFibre (Z₀ : X.Cover) (θ : S.Galois → ZMod p) (V : ValuationSubring S.Ω) (y : X.Ω) : Prop :=
  ∀ d : S.Galois, d • V = V → S.fst d = 1 → S.snd d ∈ Z₀.fixingSubgroup → (S.snd d y = y ↔ θ d = 0)

end MainClauses.AnabelianReciprocity.PadicSection.Convolution.Square
