import Gln.Functoriality.SmallRank.PadicGroups.WhittakerFunctionals.OpenCell
import Gln.Functoriality.SmallRank.PadicGroups.Decompositions.SymplecticBruhat
import Gln.Functoriality.SmallRank.Statements.SymplecticTransfer.GeneralLinearStatements
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace WhittakerFunctionals
open SymplecticTransfer SymplecticTransfer.GeometricLemmaDoubleCoset SymplecticTransfer.G2 SymplecticTransfer.G1 SymplecticTransfer.G4 AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
theorem inJac {𝔣 : Fam n v} (hc : Continuous ψ) (hψ : ψ ≠ 1) (h : GenericWithUniqueness 𝔣 ψ) : InJac 𝔣 ψ :=
  lemmaD1 F n v ψ 𝔣 hc hψ (inBru v n) h
theorem inGen (n : ℕ) (hc : Continuous ψ) : InGen n ψ := by
  rintro 𝔤 z _ - hW ⟨A, hA, rA, T, rfl, hT⟩ _ ⟨ξ, hξ, rfl⟩
  obtain ⟨κ, hκ, eκ⟩ := exists_kappa (n := n) hc
  have cV : IsClosed (UpperUnipotentGroup n v : Set (GL (Fin n) (Fv F v))) := isClosed_unitriangularGroup
  have hB : Big (UpperUnipotentGroup n v) := big_of cV (by rw [upperUnipotentGroup_eq_comap_siegelLevi]; exact exh isClosedEmbedding_mSH _)
  obtain ⟨ν, hν⟩ := exists_haarMeasure_of_closed_subgroup cV hB
  have := hν.fin
  let W := TwistedCoinvariantsKernel (UpperUnipotentGroup n v) κ (InducingRepresentation₂ 𝔤 (z + 𝔤.β.rho))
  let lam : 𝔤.Fn →ₗ[ℂ] ℂ := LinearMap.proj 1 ∘ₗ T
  have l1 : ∀ a, ∀ η ∈ A, lam (rt a η) = T η a := fun a η h => by simp [lam, hT a η h, rt]
  obtain ⟨Λ, hΛ⟩ : lam ∘ₗ A.subtype ∈ LinearMap.range (W.mkQ ∘ₗ A.subtype).dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    rintro ⟨η, hη⟩ h
    have h : η ∈ W := (Submodule.Quotient.mk_eq_zero W).1 h
    obtain ⟨J, hJ, H⟩ := (eventually_II_eq_zero_of_mem_WK hB hν hκ h).ex
    obtain ⟨s, r, c, h1, h2, h3⟩ := exists_finite_sum_twisted_average (Fam.smooth_of_mem_inducedFamilySpace (hA hη)) hκ.lc ν J hJ.2.1
    have z0 : ∑ m ∈ s, c m • κ (r m) • rt (r m) η = 0 := funext fun g =>
      (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun ℓ => by rw [← h3, H]
    have := congrArg lam z0
    rw [map_sum, Finset.sum_congr rfl fun m hm => show _ = c m * lam η by
      have u := hJ.1 (h1 m hm)
      have := hW _ (Submodule.mem_map_of_mem hη) _ u 1
      rw [mul_one] at this
      rw [map_smul, map_smul, l1 _ _ hη, this, eκ _ u, smul_eq_mul, smul_eq_mul,
        inv_mul_cancel_left₀ (Circle.coe_ne_zero _)]; rfl, ← Finset.sum_mul, h2, map_zero] at this
    exact (mul_eq_zero.1 this).resolve_left (by exact_mod_cast (hν.real_pos hJ).ne')
  refine Submodule.subset_span ⟨Λ ∘ₗ W.mkQ, fun u hu η hη => ?_, ξ, hA hξ, funext fun a => ?_⟩
  · have : W.mkQ (κ u • rt u η - η) = 0 := (Submodule.Quotient.mk_eq_zero W).2
      (Submodule.subset_span ⟨u, hu, η, mem_compactInduction_iff_mem_Pi.2 hη, rfl⟩)
    have := congrArg Λ this
    rw [map_sub, map_sub, map_smul, map_smul, map_zero, sub_eq_zero, eκ u hu, smul_eq_mul,
      inv_mul_eq_iff_eq_mul₀ (Circle.coe_ne_zero _)] at this
    exact this
  · exact ((LinearMap.congr_fun hΛ ⟨_, rA a ξ hξ⟩).trans (l1 a ξ hξ)).symm
theorem exists_eq_jacquet_of_mem_whittakerModel {𝔣 : Fam n v} {Λ} (h : 𝔣.Jac ψ Λ) {z W} (hW : W ∈ 𝔣.FamilyWhittakerModel ψ z) :
    ∃ ξ ∈ 𝔣.InducedFamilySpace z, W = fun a => Λ z (rt a ξ) := by
  induction hW using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨Λ', h', ξ, hξ, rfl⟩ := hx
    obtain ⟨c, hc⟩ := (h.1 z).2.2 Λ' h'
    exact ⟨c • ξ, Submodule.smul_mem _ _ hξ, funext fun a => by
      rw [hc _ (𝔣.isRightInvariantSpace_inducedFamilySpace z a ξ hξ), rightTranslate_smul, map_smul, smul_eq_mul]⟩
  | zero => exact ⟨0, zero_mem _, funext fun a => (map_zero _).symm⟩
  | add x y _ _ a b =>
    obtain ⟨ξ, a, rfl⟩ := a
    obtain ⟨ξ', b, rfl⟩ := b
    exact ⟨ξ + ξ', add_mem a b, funext fun g => by rw [rightTranslate_add, map_add]; rfl⟩
  | smul c x _ a =>
    obtain ⟨ξ, a, rfl⟩ := a
    exact ⟨c • ξ, Submodule.smul_mem _ _ a, funext fun g => by rw [rightTranslate_smul, map_smul]; rfl⟩
theorem exists_mem_whittakerModel_one_ne_zero {𝔣 : Fam n v} (h : InJac 𝔣 ψ) (z) : ∃ W ∈ 𝔣.FamilyWhittakerModel ψ z, W 1 ≠ 0 :=
  let ⟨Λ, h⟩ := h
  let ⟨a, ⟨ξ, b, c⟩, _⟩ := h.1 z
  ⟨_, Submodule.subset_span ⟨Λ z, a, ξ, b, rfl⟩, by simpa using c⟩
theorem inKir (K : KirillovRestrictionOnto n ψ) (𝔣 : Fam n v) : KirillovModelInduced 𝔣 ψ := by
  intro Λ h du z J ho hK hJ
  obtain ⟨W0, m0, n0⟩ := exists_mem_whittakerModel_one_ne_zero ⟨Λ, h⟩ z
  cases du
  · obtain ⟨W, hW, H⟩ := K (𝔣.FamilyWhittakerModel ψ z) (fun e => n0 (by rw [e] at m0; rw [m0]; rfl)) (𝔣.rInv_whittakerModel z)
      (fun _ => Fam.fSmooth_of_mem_whittakerModel) (fun _ => Fam.isWhittakerFunctionGL_of_mem_WM) J ho hK hJ
    obtain ⟨ξ, a, rfl⟩ := exists_eq_jacquet_of_mem_whittakerModel h hW
    exact ⟨ξ, a, H⟩
  · obtain ⟨W, hW, H⟩ := K (dualP (𝔣.FamilyWhittakerModel ψ z)) (fun e => n0 (by
        have : dualWhittaker₂ W0 ∈ dualP (𝔣.FamilyWhittakerModel ψ z) := mem_dualWhittakerSpace.2 ⟨_, m0, rfl⟩
        rw [e] at this
        simpa [dualWhittaker₂, starGL_inv] using congrFun this (starGL (dSign n _)⁻¹))) (𝔣.rInv_whittakerModel z).dualP
      (fun _ h => let ⟨_, a, b⟩ := mem_dualWhittakerSpace.1 h; b ▸ (Fam.fSmooth_of_mem_whittakerModel a).smooth_dualWhittaker)
      (fun _ h => let ⟨_, a, b⟩ := mem_dualWhittakerSpace.1 h; b ▸ (Fam.isWhittakerFunctionGL_of_mem_WM a).isWhittakerFunctionGL_dualWhittaker) J ho hK hJ
    obtain ⟨W, hW', rfl⟩ := mem_dualWhittakerSpace.1 hW
    obtain ⟨ξ, a, rfl⟩ := exists_eq_jacquet_of_mem_whittakerModel h hW'
    exact ⟨ξ, a, H⟩
end WhittakerFunctionals
