import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.PolarisedExtension.Existence
set_option autoImplicit false
open IsLocalRing Matrix

namespace ArtinGaloisProofs.PolarisedExtension

theorem uniq_ext {G n R : Type} [Group G] [Fintype n] [DecidableEq n] [Nonempty n] [CommRing R]
    [IsLocalRing R] {f : ℕ} [NeZero f] {π : G →* Multiplicative (ZMod f)} (h10 : ArtinGalois.ReciprocityTheoremAssembly.R10_2)
    (h2 : IsUnit (2 : R)) (τ : G) (hτ : π τ = Multiplicative.ofAdd 1) (c : G →* G)
    (hc : ∀ g, π (c g) = π g) (r' : π.ker →* Matrix n n R) (V : G →* Matrix n n (ResidueField R))
    (hsp : ArtinGalois.ReciprocityTheoremAssembly.Spans r') (hVτ : V τ = 1) (r1 r2 : G →* Matrix n n R)
    (h1e : ∀ g : π.ker, r1 g = r' g) (h1p : ArtinGalois.ReciprocityTheoremAssembly.Pol c r1)
    (h1r : ∀ g, (r1 g).map (residue R) = V g)
    (h2e : ∀ g : π.ker, r2 g = r' g) (h2p : ArtinGalois.ReciprocityTheoremAssembly.Pol c r2)
    (h2r : ∀ g, (r2 g).map (residue R) = V g) : r2 = r1 := by
  have hrho1 : ∀ k ∈ π.ker, r1 k = rho π r' k := fun k hk => by
    rw [rho_of_mem π r' hk]; exact h1e ⟨k, hk⟩
  have hrho2 : ∀ k ∈ π.ker, r2 k = rho π r' k := fun k hk => by
    rw [rho_of_mem π r' hk]; exact h2e ⟨k, hk⟩
  have hinv1 : r1 τ * r1 τ⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have hinv1' : r1 τ⁻¹ * r1 τ = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have hZ : ∀ κ : π.ker, (r1 τ⁻¹ * r2 τ) * r' κ = r' κ * (r1 τ⁻¹ * r2 τ) := by
    intro κ
    have hk' : τ * (κ : G) * τ⁻¹ ∈ π.ker := π.normal_ker.conj_mem _ κ.2 τ
    have eq12 : r2 (τ * κ * τ⁻¹) = r1 (τ * κ * τ⁻¹) := by rw [hrho1 _ hk', hrho2 _ hk']
    calc r1 τ⁻¹ * r2 τ * r' κ = r1 τ⁻¹ * (r2 (τ * κ * τ⁻¹) * r2 τ) := by
          rw [← h2e κ, Matrix.mul_assoc, ← map_mul, ← map_mul]
          congr 2; group
      _ = r1 τ⁻¹ * r1 (τ * κ * τ⁻¹) * r2 τ := by rw [eq12, Matrix.mul_assoc]
      _ = r1 κ * r1 τ⁻¹ * r2 τ := by
          rw [← map_mul, ← map_mul]
          congr 2; group
      _ = r' κ * (r1 τ⁻¹ * r2 τ) := by rw [h1e, Matrix.mul_assoc]
  obtain ⟨β, hβ⟩ := comm_scalar h10 r' hsp _ hZ
  have hr2τ : r2 τ = β • r1 τ := by
    calc r2 τ = r1 τ * (r1 τ⁻¹ * r2 τ) := by rw [← Matrix.mul_assoc, hinv1, Matrix.one_mul]
      _ = β • r1 τ := by rw [hβ, Matrix.mul_smul, Matrix.mul_one]
  have hβr : residue R β = 1 := by
    have h := congrArg (fun M => M.map (residue R)) hr2τ
    rw [red_smul, h1r, h2r, hVτ] at h
    exact scalar_eq_one _ h.symm
  have hpow : ∀ g m, (τ ^ m)⁻¹ * g ∈ π.ker → r2 g = β ^ m • r1 g := by
    intro g m hg
    calc r2 g = r2 (τ ^ m * ((τ ^ m)⁻¹ * g)) := by rw [mul_inv_cancel_left]
      _ = β ^ m • r1 (τ ^ m * ((τ ^ m)⁻¹ * g)) := by
          rw [map_mul r2 (τ ^ m) ((τ ^ m)⁻¹ * g), map_mul r1 (τ ^ m) ((τ ^ m)⁻¹ * g),
            map_pow r2, map_pow r1, hr2τ, smul_pow, hrho2 _ hg, hrho1 _ hg, Matrix.smul_mul]
      _ = β ^ m • r1 g := by rw [mul_inv_cancel_left]
  have hf := tau_pow_mem τ hτ
  have hβf : β ^ f = 1 := by
    have h := hpow (τ ^ f) f (by simp)
    rw [hrho1 _ hf, hrho2 _ hf] at h
    have h' := congrArg (· * rho π r' (τ ^ f)⁻¹) h
    simp only [Matrix.smul_mul, ← rho_mul π r' hf (inv_mem hf), mul_inv_cancel, rho_one] at h'
    exact scalar_eq_one _ h'.symm
  obtain ⟨κ, hκ⟩ := exists_unit_trace r' hsp (r1 τ⁻¹) (r1 τ) hinv1'
  have hf1 : 1 ≤ f := Nat.one_le_iff_ne_zero.2 (NeZero.ne f)
  have hD1 : (τ ^ 1)⁻¹ * ((κ : G)⁻¹ * τ) ∈ π.ker := by
    rw [memD_iff τ hτ, map_mul, map_inv, MonoidHom.mem_ker.1 κ.2, inv_one, one_mul, hτ]
    simp
  have hDc : (τ ^ 1)⁻¹ * c ((κ : G)⁻¹ * τ) ∈ π.ker := by
    rw [memD_iff τ hτ, hc]; exact (memD_iff τ hτ _ 1).1 hD1
  have hDi : (τ ^ (f - 1))⁻¹ * ((κ : G)⁻¹ * τ)⁻¹ ∈ π.ker := by
    rw [memD_iff τ hτ, map_inv, (memD_iff τ hτ _ 1).1 hD1, Nat.cast_sub hf1, ZMod.natCast_self]
    simp
  have hT : (r1 ((κ : G)⁻¹ * τ)⁻¹).trace = (r1 τ⁻¹ * r' κ).trace := by
    rw [_root_.mul_inv_rev, inv_inv, map_mul, h1e]
  have e1 := h2p ((κ : G)⁻¹ * τ)
  rw [hpow _ 1 hDc, hpow _ (f - 1) hDi, trace_smul, trace_smul, h1p, hT, smul_eq_mul,
    smul_eq_mul] at e1
  have hβ1 : β = β ^ (f - 1) := by simpa using IsUnit.mul_right_cancel hκ e1
  have hsq : β * β = 1 := by
    calc β * β = β ^ (f - 1) * β := by rw [← hβ1]
      _ = 1 := by rw [← pow_succ, Nat.sub_add_cancel hf1, hβf]
  have hβ1' := eq_one_of_sq h2 β hβr hsq
  ext1 g
  rw [hpow g _ (memD_idx τ hτ g), hβ1', one_pow, one_smul]

end ArtinGaloisProofs.PolarisedExtension

namespace ArtinGalois.ReciprocityTheoremAssembly

theorem r14_1_holds : ArtinGalois.ReciprocityTheoremAssembly.AbstractGroupExtensionLemma := by
  intro h10 G n R _ _ _ _ _ _ _ h2 f _ π τ hτ c hc r' V hsp hconj polarization_condition hV hVτ hVp
  obtain ⟨r, hr1, hr2, hr3⟩ :=
    ArtinGaloisProofs.PolarisedExtension.exists_ext h10 h2 τ hτ c hc r' V hsp hconj polarization_condition hV hVτ hVp
  refine ⟨r, ⟨hr1, hr2, hr3⟩, ?_⟩
  rintro r2 ⟨h1, h2', h3⟩
  exact ArtinGaloisProofs.PolarisedExtension.uniq_ext h10 h2 τ hτ c hc r' V hsp hVτ r r2 hr1 hr2 hr3 h1 h2' h3

end ArtinGalois.ReciprocityTheoremAssembly
