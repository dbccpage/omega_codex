import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerSupport.InducedVectors
set_option autoImplicit false
open LocalCorrespondence LocalCorrespondence.LF Matrix
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.TorusConjugationUnipotent
open ArtinGalois.EllipticWhittakerLocal

variable {x : LocalCorrespondence.LF} {n : ℕ} {L : Lam x n} {σ : LocalCorrespondence.Irr x n} {T : σ.V →ₗ[ℂ] (x.G n → L.V)}

theorem exists_preimage_inducedVector (hTr : Set.range T = cIndSet L) (g : x.G n) (v : L.V) : ∃ s, T s = fv L g v := by
  have h := inducedVector_mem_compactInduction L g v; rw [← hTr] at h; exact h

def sv (hTr : Set.range T = cIndSet L) (g : x.G n) (v : L.V) : σ.V := Classical.choose (exists_preimage_inducedVector hTr g v)

theorem map_sv_eq_fv (hTr : Set.range T = cIndSet L) (g : x.G n) (v : L.V) : T (sv hTr g v) = fv L g v :=
  Classical.choose_spec (exists_preimage_inducedVector hTr g v)

theorem preimageVector_eq (hTi : Function.Injective T) (hTr : Set.range T = cIndSet L) {g : x.G n} {v : L.V} {s : σ.V}
    (h : T s = fv L g v) : sv hTr g v = s := hTi (by rw [map_sv_eq_fv, h])

def phi (hTi : Function.Injective T) (hTr : Set.range T = cIndSet L) (Λ : σ.V →ₗ[ℂ] ℂ) (g : x.G n) :
    L.V →ₗ[ℂ] ℂ where
  toFun v := Λ (sv hTr g v)
  map_add' v w := by
    rw [← map_add]; congr 1; apply preimageVector_eq hTi; rw [map_add, map_sv_eq_fv, map_sv_eq_fv, inducedVector_add]
  map_smul' c v := by
    rw [RingHom.id_apply, ← map_smul]; congr 1; apply preimageVector_eq hTi; rw [map_smul, map_sv_eq_fv, inducedVector_smul]

theorem phi_apply (hTi : Function.Injective T) (hTr : Set.range T = cIndSet L) (Λ : σ.V →ₗ[ℂ] ℂ) (g : x.G n)
    (v : L.V) : phi hTi hTr Λ g v = Λ (sv hTr g v) := rfl

theorem phi_right (hTi : Function.Injective T) (hTr : Set.range T = cIndSet L)
    (hTe : ∀ g a h, T (σ.π g a) h = T a (h * g)) (Λ : σ.V →ₗ[ℂ] ℂ) (g u : x.G n) (v : L.V) :
    Λ (σ.π u (sv hTr g v)) = phi hTi hTr Λ (g * u⁻¹) v := by
  rw [phi_apply]; congr 1; symm; apply preimageVector_eq hTi
  funext h; rw [hTe, map_sv_eq_fv]; exact congrFun (fv_mul_right_eq L g u v) h

theorem phi_left (hTi : Function.Injective T) (hTr : Set.range T = cIndSet L) (Λ : σ.V →ₗ[ℂ] ℂ)
    (g k : x.G n) (hk : k ∈ CenterMulIntegralPoints x n) (v : L.V) : phi hTi hTr Λ (k * g) v = phi hTi hTr Λ g (L.ρ k⁻¹ v) := by
  rw [phi_apply, phi_apply]; congr 1; apply preimageVector_eq hTi; rw [map_sv_eq_fv, fv_mul_left_of_mem_ZK L g k hk]

theorem mackey_aux (hTi : Function.Injective T) (hTr : Set.range T = cIndSet L) (Λ : σ.V →ₗ[ℂ] ℂ)
    (C : Finset (x.G n)) : ∀ s : σ.V, Λ s ≠ 0 → (∀ h, T s h ≠ 0 → ∃ c ∈ C, ∃ k ∈ CenterMulIntegralPoints x n, h = k * c) →
      ∃ g v, phi hTi hTr Λ g v ≠ 0 := by
  induction C using Finset.induction_on with
  | empty =>
    intro s hs hC
    exfalso; apply hs
    have : T s = 0 := funext fun h => by
      by_contra hh; obtain ⟨c, hc, -⟩ := hC h hh; simp at hc
    rw [show s = 0 from hTi (by rw [this, map_zero]), map_zero]
  | insert c C hcC ih =>
    intro s hs hC
    by_cases h0 : phi hTi hTr Λ c (T s c) ≠ 0
    · exact ⟨c, _, h0⟩
    push Not at h0
    have hmem : T s ∈ cIndSet L := hTr ▸ Set.mem_range_self s
    refine ih (s - sv hTr c (T s c)) ?_ ?_
    · rw [map_sub]; change Λ s - phi hTi hTr Λ c (T s c) ≠ 0; rw [h0, sub_zero]; exact hs
    · intro h hh
      rw [map_sub, Pi.sub_apply, map_sv_eq_fv] at hh
      by_cases hm : h * c⁻¹ ∈ CenterMulIntegralPoints x n
      · exfalso; apply hh
        have e1 : T s h = L.ρ (h * c⁻¹) (T s c) := by
          have := hmem.1 (h * c⁻¹) hm c; rwa [inv_mul_cancel_right] at this
        simp only [fv, if_pos hm, e1, sub_self]
      · have hf : fv L c (T s c) h = 0 := by simp only [fv, if_neg hm]
        rw [hf, sub_zero] at hh
        obtain ⟨c', hc', k, hk, rfl⟩ := hC h hh
        rcases Finset.mem_insert.1 hc' with rfl | hc''
        · exact absurd (by rwa [mul_inv_cancel_right]) hm
        · exact ⟨c', hc'', k, hk, rfl⟩

theorem mackey (hTi : Function.Injective T) (hTr : Set.range T = cIndSet L) (Λ : σ.V →ₗ[ℂ] ℂ) (hne : Λ ≠ 0) :
    ∃ g v, phi hTi hTr Λ g v ≠ 0 := by
  obtain ⟨s, hs⟩ : ∃ s, Λ s ≠ 0 := by
    by_contra h; push Not at h; exact hne (LinearMap.ext h)
  have hmem : T s ∈ cIndSet L := hTr ▸ Set.mem_range_self s
  obtain ⟨C, hC⟩ := hmem.2.1
  exact mackey_aux hTi hTr Λ C s hs hC

def genericCharacter₂ (ψ : AddChar x.K Circle) (u : x.G n) : ℂ :=
  (ψ (∑ i : Fin n, ∑ j : Fin n, if i.val + 1 = j.val then u.val i j else 0) : ℂ)

theorem diag_exists (hTi : Function.Injective T) (hTr : Set.range T = cIndSet L)
    (hTe : ∀ g a h, T (σ.π g a) h = T a (h * g)) (ψ : AddChar x.K Circle) (Λ : σ.V →ₗ[ℂ] ℂ)
    (hΛ : ∀ u : x.G n, u.val.BlockTriangular id → (∀ i, u.val i i = 1) → ∀ b, Λ (σ.π u b) = genericCharacter₂ ψ u * Λ b)
    (hne : Λ ≠ 0) : ∃ μ : Fin n → ℤ, phi hTi hTr Λ (SymplecticTransfer.tμ n x.v μ)⁻¹ ≠ 0 := by
  obtain ⟨g, v, hgv⟩ := mackey hTi hTr Λ hne
  obtain ⟨u, μ, k, hk, hu, e⟩ := SymplecticTransfer.iwasawa_GL g⁻¹
  refine ⟨μ, fun h0 => hgv ?_⟩
  have eg : g = (k⁻¹ * (SymplecticTransfer.tμ n x.v μ)⁻¹) * u⁻¹ := by
    rw [← inv_inv g, e]; group
  have hu1 : u.val.BlockTriangular id := fun i j hij => by
    rw [hu i j (le_of_lt hij)]; have hne' : i ≠ j := fun h => by subst h; exact lt_irrefl _ hij
    simp [Matrix.one_apply, hne']
  have hu2 : ∀ i, u.val i i = 1 := fun i => by rw [hu i i le_rfl]; simp
  rw [eg, ← phi_right hTi hTr hTe, hΛ u hu1 hu2, ← phi_apply hTi hTr, phi_left hTi hTr Λ _ _ (mem_centreCompact_of_mem_integralLinearSubgroup (inv_mem hk)), h0,
    LinearMap.zero_apply, mul_zero]

theorem eigen (hTi : Function.Injective T) (hTr : Set.range T = cIndSet L)
    (hTe : ∀ g a h, T (σ.π g a) h = T a (h * g)) (ψ : AddChar x.K Circle) (Λ : σ.V →ₗ[ℂ] ℂ)
    (hΛ : ∀ u : x.G n, u.val.BlockTriangular id → (∀ i, u.val i i = 1) → ∀ b, Λ (σ.π u b) = genericCharacter₂ ψ u * Λ b)
    (Dg u g : x.G n) (hu1 : u.val.BlockTriangular id) (hu2 : ∀ i, u.val i i = 1) (hg : g ∈ CenterMulIntegralPoints x n)
    (hgu : g = Dg⁻¹ * u * Dg) (v : L.V) :
    phi hTi hTr Λ Dg⁻¹ (L.ρ g v) = genericCharacter₂ ψ u * phi hTi hTr Λ Dg⁻¹ v := by
  have e : Dg⁻¹ * u⁻¹ = g⁻¹ * Dg⁻¹ := by rw [hgu]; group
  rw [phi_apply hTi hTr Λ Dg⁻¹ v, ← hΛ u hu1 hu2, phi_right hTi hTr hTe, e, phi_left hTi hTr Λ _ _ (inv_mem_centreCompact hg), inv_inv]

end ArtinGaloisProofs.TorusConjugationUnipotent
