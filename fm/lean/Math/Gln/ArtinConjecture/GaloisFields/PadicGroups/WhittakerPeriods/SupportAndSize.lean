import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerPeriods.ConjugatedTransvections
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerPeriods.ContragredientFunctional
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WhittakerVectorSizeBound
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.a5_e1b

variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem norm_whittakerFunctional_unipotent {σ : LocalCorrespondence.Irr x n} {ψ : AddChar x.K Circle} {Λ : σ.V →ₗ[ℂ] ℂ} (hΛ : IsWhittakerFunctional ψ σ Λ) {u : x.G n}
    (hu : IsUpperUnitriangularLocal u) (b : σ.V) : ‖Λ (σ.π u b)‖ = ‖Λ b‖ := by
  rw [hΛ u hu.1 hu.2 b, norm_mul, Circle.norm_coe, one_mul]

theorem pi_mul {σ : LocalCorrespondence.Irr x n} (g h : x.G n) (b : σ.V) : σ.π (g * h) b = σ.π g (σ.π h b) := by
  rw [map_mul]; rfl

theorem whittakerFunctional_cInd_support_norm_le (L : Lam x n) (hn : 1 ≤ n) (σ : LocalCorrespondence.Irr x n) (T : σ.V →ₗ[ℂ] (x.G n → L.V))
    (hTr : Set.range T = cIndSet L) (hT : ∀ g b y, T (σ.π g b) y = T b (y * g))
    (ψ : AddChar x.K Circle) (t : x.G n) (a : L.V) (P : Module.Dual ℂ L.V) (hPa : P a = 1)
    (hP : ∀ u : ArtinGaloisProofs.WhittakerFunctionalLevelSubgroup.UnitriangularSubgroup₄ x n, u ∈ ArtinGaloisProofs.WhittakerFunctionalLevelSubgroup.U0 t → ∀ v,
      P (L.ρ (ArtinGaloisProofs.WhittakerFunctionalLevelSubgroup.cj t u) v) = ArtinGaloisProofs.WhittakerFunctionalLevelSubgroup.psH ψ u * P v)
    (hbd : ∀ k : x.G n, k ∈ RamanujanSelberg.KO x.v n → ‖P (L.ρ k a)‖ ≤ 1)
    (v : σ.V) (hs : ∀ y, T v y ≠ 0 → ∃ k ∈ CenterMulIntegralPoints x n, y = k * t⁻¹) (hv : T v t⁻¹ = a) :
    ∃ Λ : σ.V →ₗ[ℂ] ℂ, IsWhittakerFunctional ψ σ Λ ∧ Λ v = 1 ∧ ∀ g, Λ (σ.π g v) ≠ 0 →
      ∃ u : x.G n, IsUpperUnitriangularLocal u ∧ t⁻¹ * u * g * t ∈ CenterMulIntegralPoints x n ∧
        (t⁻¹ * u * g * t ∈ RamanujanSelberg.KO x.v n → ‖Λ (σ.π g v)‖ ≤ 1) := by
  have hmem : ∀ b, T b ∈ cIndSet L := fun b => hTr ▸ Set.mem_range_self b
  obtain ⟨Λ, hΛ, hval, hsup⟩ := ArtinGaloisProofs.WhittakerFunctionalSupport.exists_whittakerFunctional_with_support L hn σ T hmem hT ψ t P hP
  refine ⟨Λ, hΛ, by rw [hval v hs, hv, hPa], fun g hg => ?_⟩
  obtain ⟨u, hu, hne⟩ := hsup _ hg
  rw [hT] at hne
  obtain ⟨k, hk, he⟩ := hs _ hne
  have hk' : t⁻¹ * u * g * t = k := by rw [he, inv_mul_cancel_right]
  refine ⟨u, hu, hk'.symm ▸ hk, fun hko => ?_⟩
  rw [hk'] at hko
  have hsw : ∀ y, T (σ.π (u * g) v) y ≠ 0 → ∃ l ∈ CenterMulIntegralPoints x n, y = l * t⁻¹ := by
    intro y hy
    rw [hT] at hy
    obtain ⟨l, hl, hl'⟩ := hs _ hy
    refine ⟨l * k⁻¹, centreCompact_mul_mem hl (centreCompact_inv_mem hk), ?_⟩
    calc y = y * (u * g) * (u * g)⁻¹ := by group
      _ = l * t⁻¹ * (u * g)⁻¹ := by rw [hl']
      _ = l * k⁻¹ * t⁻¹ := by rw [← hk']; group
  rw [← norm_whittakerFunctional_unipotent hΛ hu (σ.π g v), ← pi_mul, hval _ hsw, hT, ← mul_assoc, he, (hmem v).1 _ hk, hv]
  exact hbd k hko

theorem whittakerFunctional_cIndDual_support_norm_le (L : Lam x n) (hn : 1 ≤ n) (σ : LocalCorrespondence.Irr x n) (T : σ.V →ₗ[ℂ] (x.G n → Module.Dual ℂ L.V))
    (hTr : Set.range T = cIndDSet L) (hT : ∀ g b y, T (σ.π g b) y = T b (y * g))
    (ψ : AddChar x.K Circle) (t : x.G n) (a : L.V) (P : Module.Dual ℂ L.V) (hPa : P a = 1)
    (hev : ∀ u : x.G n, IsUpperUnitriangularLocal u → (∀ i j, ‖(t⁻¹ * u * t).val i j‖ ≤ 1) → L.ρ (t⁻¹ * u * t) a = superdiagonalCharacter ψ u • a)
    (hbd : ∀ k : x.G n, k ∈ RamanujanSelberg.KO x.v n → ‖P (L.ρ k a)‖ ≤ 1)
    (v : σ.V) (hs : ∀ y, T v y ≠ 0 → ∃ k ∈ CenterMulIntegralPoints x n, y = k * t⁻¹) (hv : T v t⁻¹ = P) :
    ∃ Λ : σ.V →ₗ[ℂ] ℂ, IsWhittakerFunctional ψ⁻¹ σ Λ ∧ Λ v = 1 ∧ ∀ g, Λ (σ.π g v) ≠ 0 →
      ∃ u : x.G n, IsUpperUnitriangularLocal u ∧ t⁻¹ * u * g * t ∈ CenterMulIntegralPoints x n ∧
        (t⁻¹ * u * g * t ∈ RamanujanSelberg.KO x.v n → ‖Λ (σ.π g v)‖ ≤ 1) := by
  have hmem : ∀ b, T b ∈ cIndDSet L := fun b => hTr ▸ Set.mem_range_self b
  have ha : ArtinGaloisProofs.ContragredientWhittakerVector.Eig ψ L t a := fun u hu =>
    hev _ u.2 (ArtinGaloisProofs.ContragredientWhittakerVector.conj_int hn u.2 (ArtinGaloisProofs.ContragredientWhittakerVector.mem_Ht.1 hu))
  let Λ : σ.V →ₗ[ℂ] ℂ :=
    { toFun := fun b => ArtinGaloisProofs.ContragredientWhittakerVector.ContragredientCosetSum ψ L t a (T b)
      map_add' := fun b c => by rw [map_add, ArtinGaloisProofs.ContragredientWhittakerVector.contragredientCosetSum_add (hmem b) (hmem c)]
      map_smul' := fun r b => by rw [map_smul, ArtinGaloisProofs.ContragredientWhittakerVector.Ls_map_smul r (hmem b), RingHom.id_apply, smul_eq_mul] }
  have hΛ : IsWhittakerFunctional ψ⁻¹ σ Λ := fun u hu1 hu2 b =>
    ArtinGaloisProofs.ContragredientWhittakerVector.Ls_unipotent_translate ha (hmem b) (⟨u, hu1, hu2⟩ : ArtinGaloisProofs.ContragredientWhittakerVector.Uni x n) (fun g => hT u b g)
  have hval : ∀ b, (∀ y, T b y ≠ 0 → ∃ k ∈ CenterMulIntegralPoints x n, y = k * t⁻¹) → Λ b = T b t⁻¹ a := by
    intro b hb
    show ArtinGaloisProofs.ContragredientWhittakerVector.ContragredientCosetSum ψ L t a (T b) = _
    unfold ArtinGaloisProofs.ContragredientWhittakerVector.ContragredientCosetSum
    rw [finsum_eq_single _ (Quotient.mk (QuotientGroup.rightRel (ArtinGaloisProofs.ContragredientWhittakerVector.UnipotentInterConjugate t)) 1)]
    · rw [ArtinGaloisProofs.ContragredientWhittakerVector.Fs_out ha (hmem b)]
      simp [ArtinGaloisProofs.ContragredientWhittakerVector.ContragredientSummand, ArtinGaloisProofs.ContragredientWhittakerVector.unipotentChar_eq_apply_superdiagonal, ArtinGaloisProofs.ContragredientWhittakerVector.sd_one]
    · intro q hq
      by_contra h0
      have h2 : T b (t⁻¹ * (q.out : x.G n)) ≠ 0 := fun h => h0 (by simp [ArtinGaloisProofs.ContragredientWhittakerVector.ContragredientSummand, h])
      obtain ⟨k, hk, hke⟩ := hb _ h2
      have h3 : q.out ∈ ArtinGaloisProofs.ContragredientWhittakerVector.UnipotentInterConjugate t :=
        ArtinGaloisProofs.ContragredientWhittakerVector.mem_Ht.2 (by rw [hke, inv_mul_cancel_right]; exact hk)
      refine hq ?_
      rw [← Quotient.out_eq q]
      exact Quotient.sound (QuotientGroup.rightRel_apply.2 (by simpa using h3))
  refine ⟨Λ, hΛ, by rw [hval v hs, hv, hPa], fun g hg => ?_⟩
  obtain ⟨u, hu, hne⟩ : ∃ u : x.G n, IsUpperUnitriangularLocal u ∧ T v (t⁻¹ * u * g) ≠ 0 := by
    by_contra hno
    refine hg ?_
    show ArtinGaloisProofs.ContragredientWhittakerVector.ContragredientCosetSum ψ L t a (T (σ.π g v)) = 0
    unfold ArtinGaloisProofs.ContragredientWhittakerVector.ContragredientCosetSum
    refine finsum_eq_zero_of_forall_eq_zero fun q => ?_
    unfold ArtinGaloisProofs.ContragredientWhittakerVector.ContragredientSummand
    rw [hT]
    by_cases h0 : T v (t⁻¹ * (q.out : x.G n) * g) = 0
    · rw [h0]; simp
    · exact absurd ⟨(q.out : x.G n), q.out.2, h0⟩ hno
  obtain ⟨k, hk, he⟩ := hs _ hne
  have hk' : t⁻¹ * u * g * t = k := by rw [he, inv_mul_cancel_right]
  refine ⟨u, hu, hk'.symm ▸ hk, fun hko => ?_⟩
  rw [hk'] at hko
  have hsw : ∀ y, T (σ.π (u * g) v) y ≠ 0 → ∃ l ∈ CenterMulIntegralPoints x n, y = l * t⁻¹ := by
    intro y hy
    rw [hT] at hy
    obtain ⟨l, hl, hl'⟩ := hs _ hy
    refine ⟨l * k⁻¹, centreCompact_mul_mem hl (centreCompact_inv_mem hk), ?_⟩
    calc y = y * (u * g) * (u * g)⁻¹ := by group
      _ = l * t⁻¹ * (u * g)⁻¹ := by rw [hl']
      _ = l * k⁻¹ * t⁻¹ := by rw [← hk']; group
  rw [← norm_whittakerFunctional_unipotent hΛ hu (σ.π g v), ← pi_mul, hval _ hsw, hT, ← mul_assoc, he, (hmem v).1 _ hk, hv,
    LinearMap.comp_apply]
  exact hbd _ (inv_mem hko)

end ArtinGaloisProofs.WhittakerVectorSizeBound
