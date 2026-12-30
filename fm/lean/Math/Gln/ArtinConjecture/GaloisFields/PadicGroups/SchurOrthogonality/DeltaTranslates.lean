import Gln.ArtinConjecture.GaloisFields.PadicGroups.SchurOrthogonality.DeltaVectors
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SplitSchurOrthogonality
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.G1 WhittakerFunctionals LocalCorrespondence LocalCorrespondence.LF ArtinGaloisProofs.SupercuspidalFixedPlace
set_option linter.unusedSectionVars false
variable {x : LocalCorrespondence.LF} {m : ℕ}

theorem kirillovFunction_deltaVector_mul_right {σ : LocalCorrespondence.Irr x (m + 1)} {ψ : AddChar x.K Circle} {Λ : σ.V →ₗ[ℂ] ℂ} {l : ℕ} {e : σ.V}
    (he : IsKirillovDeltaVector ψ Λ l e) (h : x.G m) {k : x.G m} (hk : k ∈ CongruenceSubgroupFamily x m l) : kf Λ e (h * k) = kf Λ e h := by
  by_cases hz : kf Λ e h = 0
  · rw [hz]
    by_contra c
    obtain ⟨v, k₁, hv, hk₁, e1⟩ := he.2 _ c
    have e2 : h = v * (k₁ * k⁻¹) := by
      have : h = h * k * k⁻¹ := by group
      rw [this, e1]; group
    exact psi_ne ψ _ (by rw [← he.1 _ _ hv (mul_mem hk₁ (inv_mem hk)), ← e2]; exact hz)
  · obtain ⟨v, k₁, hv, hk₁, rfl⟩ := he.2 _ hz
    rw [mul_assoc, he.1 _ _ hv (mul_mem hk₁ hk), he.1 _ _ hv hk₁]

theorem gd0 (D : LocalCorrespondence.Ms x) {σ : LocalCorrespondence.Irr x (m + 1)} {Λ : σ.V →ₗ[ℂ] ℂ} (hΛ : ArtinGalois.EllipticWhittakerLocal.IsWhittakerFunctional D.ψ σ Λ) (h0 : Λ ≠ 0)
    {l : ℕ} {e : σ.V} (he : IsKirillovDeltaVector D.ψ Λ l e) {c : σ.V}
    (hsupp : ∀ h, kf Λ c h ≠ 0 → ∃ v k, UniT v ∧ k ∈ CongruenceSubgroupFamily x m 0 ∧ h = v * k)
    (hinv : ∀ h, ∀ k ∈ CongruenceSubgroupFamily x m l, kf Λ c (h * k) = kf Λ c h) :
    ∃ (R : Finset (x.G m)) (n : x.G m → ℂ), (∀ t ∈ R, t ∈ CongruenceSubgroupFamily x m 0) ∧
      c = ∑ t ∈ R, (kf Λ c t / n t) • σ.π (dG t⁻¹) e := by
  classical
  obtain ⟨R, hR, hcov⟩ := cover_cosets (principalCongruenceSubgroupGL_open (v := x.v) (ι := Fin m) l)
    (principalCongruenceSubgroupGL_compact (v := x.v) (ι := Fin m) 0)
  let rel := ArtinGaloisProofs.KirillovCellSupport.rel x m l
  have rs : ∀ {a b}, rel a b → rel b a := fun h => (ArtinGaloisProofs.KirillovCellSupport.dcS x m l).iseqv.symm h
  have rt : ∀ {a b c}, rel a b → rel b c → rel a c := fun h h' => (ArtinGaloisProofs.KirillovCellSupport.dcS x m l).iseqv.trans h h'
  let n : x.G m → ℂ := fun t => ((R.filter fun t' => rel t t').card : ℂ)
  have hK : ∀ t ∈ R, t ∈ IntegralGLSubgroup x.v (Fin m) := fun t ht => by
    have := hR t ht; rwa [principalCongruenceSubgroupGL_zero] at this
  have term : ∀ t ∈ R, ∀ h, (kf Λ c t / n t) * kf Λ e (h * t⁻¹) =
      if rel t h then kf Λ c h / n h else 0 := by
    intro t ht h
    by_cases hr : rel t h
    · rw [if_pos hr]
      obtain ⟨v, hv, k, hk, rfl⟩ := hr
      have hc := principalCongruenceSubgroupGL_conj (hK t ht) hk
      have e1 : v * t * k * t⁻¹ = v * (t * k * t⁻¹) := by group
      have hn : n (v * t * k) = n t := by
        simp only [n]
        congr 2
        refine Finset.filter_congr fun t' _ => ⟨fun h => rt ⟨v, hv, k, hk, rfl⟩ h, fun h => rt ?_ h⟩
        exact rs ⟨v, hv, k, hk, rfl⟩
      rw [e1, he.1 _ _ hv hc, hn, mul_assoc, kf_u Λ hΛ _ hv, hinv _ _ hk]
      ring
    · rw [if_neg hr]
      suffices z : kf Λ e (h * t⁻¹) = 0 by rw [z, mul_zero]
      by_contra z
      obtain ⟨v, k, hv, hk, e1⟩ := he.2 _ z
      have hc := principalCongruenceSubgroupGL_conj (inv_mem (hK t ht)) hk
      rw [inv_inv] at hc
      exact hr ⟨v, hv, t⁻¹ * k * t, hc, by
        have : h = h * t⁻¹ * t := by group
        rw [this, e1]; group⟩
  have pt : ∀ h, kf Λ c h = ∑ t ∈ R, (kf Λ c t / n t) * kf Λ e (h * t⁻¹) := by
    intro h
    rw [Finset.sum_congr rfl fun t ht => term t ht h, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((R.filter fun t => rel t h).card : ℂ) = n h := by
      simp only [n]
      congr 2
      exact Finset.filter_congr fun t' _ => ⟨rs, rs⟩
    rw [hcard]
    by_cases hN : n h = 0
    · rw [hN, zero_mul]
      by_contra z
      obtain ⟨v, k₀, hv, hk₀, rfl⟩ := hsupp h z
      obtain ⟨t, ht, htk⟩ := hcov k₀ hk₀
      have hr : rel (v * k₀) t := rs ⟨v, hv, t⁻¹ * k₀, htk, by group⟩
      have : 0 < (R.filter fun t' => rel (v * k₀) t').card :=
        Finset.card_pos.2 ⟨t, Finset.mem_filter.2 ⟨ht, hr⟩⟩
      simp only [n] at hN
      exact this.ne' (by exact_mod_cast hN)
    · field_simp
  refine ⟨R, n, hR, vec_eq D hΛ h0 fun h => ?_⟩
  rw [pt h, kf_sum]
  exact Finset.sum_congr rfl fun t _ => by rw [kf_smul, kf_pi]

section forms
variable {σ₁ σ₂ : LocalCorrespondence.Irr x (m + 1)}

def IsBlockDiagInvariantForm (β : σ₁.V →ₗ[ℂ] σ₂.V →ₗ[ℂ] ℂ) : Prop := ∀ (g : x.G m) a b, β (σ₁.π (dG g) a) (σ₂.π (dG g) b) = β a b

theorem IsBlockDiagInvariantForm.move {β : σ₁.V →ₗ[ℂ] σ₂.V →ₗ[ℂ] ℂ} (hβ : IsBlockDiagInvariantForm β) (g : x.G m) (a : σ₁.V) (b : σ₂.V) :
    β (σ₁.π (dG g⁻¹) a) b = β a (σ₂.π (dG g) b) := by
  rw [← hβ g]
  congr 1
  rw [← Module.End.mul_apply, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one, Module.End.one_apply]

theorem form_exp {β : σ₁.V →ₗ[ℂ] σ₂.V →ₗ[ℂ] ℂ} (hβ : IsBlockDiagInvariantForm β) {Λ : σ₁.V →ₗ[ℂ] ℂ} {c e : σ₁.V}
    {R : Finset (x.G m)} {n : x.G m → ℂ} (hc : c = ∑ t ∈ R, (kf Λ c t / n t) • σ₁.π (dG t⁻¹) e) (b : σ₂.V) :
    β c b = ∑ t ∈ R, (kf Λ c t / n t) * β e (σ₂.π (dG t) b) := by
  conv_lhs => rw [hc]
  rw [map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun t _ => by rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hβ.move]

end forms
end ArtinGaloisProofs.SplitSchurOrthogonality
