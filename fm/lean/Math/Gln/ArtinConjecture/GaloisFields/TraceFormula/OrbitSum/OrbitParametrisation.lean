import Gln.ArtinConjecture.GaloisFields.TraceFormula.OrbitSum.Unitriangular
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.OrbitalDecomposition
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AutomorphicHeckeAnalysis.OrbitSumPieces ArtinGalois.AutomorphicHeckeAnalysis.OneCut
variable {k : Fld} [NumberField k] [IsCMField k]

lemma unitriangular_cj {N : ℕ} (γ : GL (Fin N) k) (h : IsUpperUnitriangular₇ γ.val) : IsUpperUnitriangular₇ (cj k N γ).val := by
  rw [val_conjGL₂]
  exact ⟨fun i j hij => by simp [conjMatrix₂, h.1 hij], fun i => by simp [conjMatrix₂, h.2 i]⟩

lemma act_one_conjFixed_mul (g : GlobalChoices k) {N : ℕ} (φ x : RamanujanSelberg.G k N) (hb : g.bar φ = φ) : g.act 1 (φ * x) = g.act 1 x := by
  rw [act_mul]; congr 1; simp [GlobalChoices.act, hb]

lemma dia_unitsMap_mul {N : ℕ} (a b : kˣ) :
    (RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom (a * b)) : RamanujanSelberg.G k N) =
      RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom a) *
        RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom b) := by
  rw [map_mul, scalarGL_map_mul]

lemma act_one_eq_of_eq_scalar_mul (g : GlobalChoices k) {N : ℕ} (γ₁ γ₂ : GL (Fin N) k) (h1 : IsUpperUnitriangular₇ γ₁.val) (h2 : IsUpperUnitriangular₇ γ₂.val) (w : kˣ)
    (h : g.act 1 (ι k N γ₁) = RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom w) * g.act 1 (ι k N γ₂)) :
    g.act 1 (ι k N γ₁) = g.act 1 (ι k N γ₂) := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; ext i; exact i.elim0
  have h' : γ₁⁻¹ * cj k N γ₁ = RamanujanSelberg.blockScalarDiagonal N w * (γ₂⁻¹ * cj k N γ₂) := by
    apply ι_inj N
    rw [← act_one_ι, h, act_one_ι, map_mul (ι k N) (RamanujanSelberg.blockScalarDiagonal N w), iota_dia_eq_dia_map]
  have hw := eq_one_of_scalar_mul_unitriangular hN w _ _ (isUpperUnitriangular_mul (isUpperUnitriangular_inv γ₁ h1) (unitriangular_cj γ₁ h1)) (isUpperUnitriangular_mul (isUpperUnitriangular_inv γ₂ h2) (unitriangular_cj γ₂ h2)) h'
  rw [h, hw, map_one, scalarGL_map_one, one_mul]

theorem identityOrbitParametrisation_holds : IdentityOrbitParametrisation := by
  intro k _ _ g N Φ hc hZ
  have hrep : ∀ s : part0 g N, ∃ (γ : GL (Fin N) k) (z : kˣ), IsUpperUnitriangular₇ γ.val ∧
      z.val * IsCMField.complexConj k z.val = 1 ∧
      s.1.out.1.1 = RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z) * g.act 1 (ι k N γ) :=
    fun s => part0_rep g s.1 s.2
  choose γ z hγ hz he using hrep
  let ρ : part0 g N → AdelicUpperUnipotent k N := fun s => ⟨ι k N (γ s), (mem_adelicUnipotent_iff_isUpperUnitriangular _).mpr (isUpperUnitriangular_map_adele _ (hγ s))⟩
  have hsame : ∀ s t : part0 g N, g.act 1 (ρ s).1 = g.act 1 (ρ t).1 → s = t := by
    intro s t hst
    apply Subtype.ext
    rw [← Quot.out_eq s.1, ← Quot.out_eq t.1]
    apply Quot.sound
    refine ⟨z t * (z s)⁻¹, ?_⟩
    rw [he t, ← hst, he s, ← mul_assoc, ← dia_unitsMap_mul, mul_assoc (z t), inv_mul_cancel, mul_one]
  refine ⟨ρ, ⟨fun s => ⟨γ s, rfl⟩, ?_⟩, fun s u => ?_⟩
  · intro γ' hγ'
    obtain ⟨γ₀, h0⟩ := MonoidHom.mem_range.mp hγ'
    have hγ0 : IsUpperUnitriangular₇ γ₀.val := of_ι γ₀ (by rw [h0]; exact (mem_adelicUnipotent_iff_isUpperUnitriangular _).mp γ'.2)
    let a : {s : RationalGeneralLinear k N // g.InAdelicSymmetricSpace s.1} :=
      ⟨⟨g.act 1 γ'.1, MonoidHom.mem_range.mpr ⟨γ₀⁻¹ * cj k N γ₀, by rw [← act_one_ι, h0]⟩⟩, act_one_mem_symmetricSpace g hc _⟩
    have hs : mkS g a ∈ part0 g N := part0_of g hc γ₀ hγ0 a (by show g.act 1 γ'.1 = g.act 1 (ι k N γ₀); rw [← h0])
    let s : part0 g N := ⟨mkS g a, hs⟩
    obtain ⟨z', hz'⟩ := sq_rel g a (mkS g a).out (by exact (Quot.out_eq (mkS g a)).symm)
    have key : g.act 1 (ρ s).1 = g.act 1 γ'.1 := by
      have e1 : RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom (z s)) * g.act 1 (ρ s).1 =
          RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z') * g.act 1 γ'.1 := by
        rw [← he s]; exact hz'
      have e2 : g.act 1 (ρ s).1 = RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom ((z s)⁻¹ * z')) *
          g.act 1 γ'.1 := by
        rw [dia_unitsMap_mul, mul_assoc, ← e1, ← mul_assoc, ← dia_unitsMap_mul, inv_mul_cancel, map_one, scalarGL_map_one, one_mul]
      rw [← h0] at e2 ⊢
      exact act_one_eq_of_eq_scalar_mul g (γ s) γ₀ (hγ s) hγ0 _ e2
    have hbar : g.bar (γ'.1 * (ρ s).1⁻¹) = γ'.1 * (ρ s).1⁻¹ := by
      have k1 : (ρ s).1⁻¹ * g.bar (ρ s).1 = γ'.1⁻¹ * g.bar γ'.1 := by simpa [GlobalChoices.act] using key
      have k2 : g.bar γ'.1 = γ'.1 * ((ρ s).1⁻¹ * g.bar (ρ s).1) := by rw [k1]; group
      rw [show g.bar (γ'.1 * (ρ s).1⁻¹) = g.bar γ'.1 * (g.bar (ρ s).1)⁻¹ by simp [GlobalChoices.bar], k2]
      group
    refine ⟨(s, γ' * (ρ s)⁻¹), ⟨⟨⟨(γ' * (ρ s)⁻¹).2, ?_⟩, hbar⟩, by group⟩, ?_⟩
    · exact MonoidHom.mem_range.mpr ⟨γ₀ * (γ s)⁻¹, by rw [map_mul, map_inv, h0]; rfl⟩
    · rintro ⟨t, φ⟩ ⟨hφ, hγt⟩
      have hb : g.bar φ.1 = φ.1 := hφ.2
      have ht : t = s := hsame t s (by
        rw [key, hγt, Subgroup.coe_mul, act_one_conjFixed_mul g _ _ hb])
      subst ht
      refine Prod.ext rfl ?_
      simp only
      rw [hγt]; group
  · unfold fOne
    obtain ⟨hu⟩ := (mem_adelicUnipotent_iff_isUpperUnitriangular _).mp u.2 |> fun h => (⟨h⟩ : Nonempty (IsUpperUnitriangular₇ u.1.val))
    simp only [Subgroup.coe_mul, ρ]
    rw [he s, act_central_mul g _ _ _ (fun y => scalar_mul_comm_ring _ y),
      hZ (g.act (g.act 1 (ι k N (γ s))) u.1) (z s) (by rw [← act_mul]; exact act_one_mem_symmetricSpace g hc _) (hz s),
      act_mul, chi_left g (γ s) (hγ s) u.1 hu]
end ArtinGaloisProofs.OrbitalDecomposition
