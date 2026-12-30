import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.PolarisedExtension.CyclicExtension
set_option autoImplicit false
open IsLocalRing Matrix

namespace ArtinGaloisProofs.PolarisedExtension

section
variable {G n R : Type} [Group G] [Fintype n] [DecidableEq n] [CommRing R] {f : ℕ}
  {π : G →* Multiplicative (ZMod f)} (r' : π.ker →* Matrix n n R) (τ : G)

theorem V_pow_inv [IsLocalRing R] {V : G →* Matrix n n (ResidueField R)} (hVτ : V τ = 1) (m : ℕ) :
    V (τ ^ m)⁻¹ = 1 := by
  have h : V (τ ^ m) = 1 := by rw [map_pow, hVτ, one_pow]
  calc V (τ ^ m)⁻¹ = V (τ ^ m)⁻¹ * V (τ ^ m) := by rw [h, Matrix.mul_one]
    _ = 1 := by rw [← map_mul, inv_mul_cancel, map_one]

theorem Phi_red [IsLocalRing R] (X : Matrix n n R) {V : G →* Matrix n n (ResidueField R)}
    (hV : ∀ k : π.ker, (r' k).map (residue R) = V k) (hVτ : V τ = 1)
    (hXr : X.map (residue R) = 1) {g : G} {m : ℕ} (hg : (τ ^ m)⁻¹ * g ∈ π.ker) :
    (Phi r' τ X g m).map (residue R) = V g := by
  have e : ∀ M : Matrix n n R, M.map (residue R) = (residue R).mapMatrix M := fun _ => rfl
  rw [e, Phi, map_mul, map_pow, ← e, hXr, one_pow, Matrix.one_mul, ← e, rho_of_mem π r' hg, hV,
    map_mul, V_pow_inv τ hVτ, Matrix.one_mul]

theorem pol_of_form (r : G →* Matrix n n R) (c : G →* G) (Q Qi : Matrix n n R) (hQ1 : Qi * Q = 1)
    (hQ2 : Q * Qi = 1) (h : ∀ g, (r g)ᵀ * Q * r (c g) = Q) : ArtinGalois.ReciprocityTheoremAssembly.Pol c r := by
  intro g
  have hinv : (r g⁻¹)ᵀ * (r g)ᵀ = 1 := by
    rw [← transpose_mul, ← map_mul, mul_inv_cancel, map_one, transpose_one]
  have e : Qi * (r g⁻¹)ᵀ * Q = r (c g) := by
    conv_lhs => rw [← h g]
    rw [show Qi * (r g⁻¹)ᵀ * ((r g)ᵀ * Q * r (c g)) = Qi * ((r g⁻¹)ᵀ * (r g)ᵀ) * Q * r (c g) by
      simp only [Matrix.mul_assoc], hinv, Matrix.mul_one, hQ1, Matrix.one_mul]
  rw [← e, Matrix.trace_mul_cycle, hQ2, Matrix.one_mul, trace_transpose]

variable (X : Matrix n n R) (c : G →* G) (Q : Matrix n n R)

theorem b_mem (hc : ∀ g, π (c g) = π g) (i : ℕ) : (τ ^ i)⁻¹ * c τ ^ i ∈ π.ker := by
  rw [MonoidHom.mem_ker, map_mul, map_inv, map_pow, map_pow, hc, inv_mul_cancel]

theorem Phi_form (hX : ∀ k ∈ π.ker, X * rho π r' k = rho π r' (τ * k * τ⁻¹) * X)
    (hc : ∀ g, π (c g) = π g) (hF1 : Xᵀ * Q * X * rho π r' (τ⁻¹ * c τ) = Q) (i : ℕ) :
    (X ^ i)ᵀ * Q * X ^ i * rho π r' ((τ ^ i)⁻¹ * c τ ^ i) = Q := by
  induction i with
  | zero => simp [rho_one]
  | succ i ih =>
    have hb := b_mem τ c hc i
    have hb' : τ⁻¹ * ((τ ^ i)⁻¹ * c τ ^ i) * τ ∈ π.ker := by
      simpa using π.normal_ker.conj_mem _ hb τ⁻¹
    have hk0 : τ⁻¹ * c τ ∈ π.ker := by simpa using b_mem τ c hc 1
    have e : (τ ^ (i + 1))⁻¹ * c τ ^ (i + 1)
        = (τ⁻¹ * ((τ ^ i)⁻¹ * c τ ^ i) * τ) * (τ⁻¹ * c τ) := by
      rw [pow_succ, pow_succ]; group
    have hXb : ∀ Y : Matrix n n R, X * (rho π r' (τ⁻¹ * ((τ ^ i)⁻¹ * c τ ^ i) * τ) * Y)
        = rho π r' ((τ ^ i)⁻¹ * c τ ^ i) * (X * Y) := by
      intro Y
      rw [← Matrix.mul_assoc, hX _ hb', Matrix.mul_assoc]
      have : τ * (τ⁻¹ * ((τ ^ i)⁻¹ * c τ ^ i) * τ) * τ⁻¹ = (τ ^ i)⁻¹ * c τ ^ i := by group
      rw [this]
    have ih' : ∀ Y : Matrix n n R,
        (X ^ i)ᵀ * (Q * (X ^ i * (rho π r' ((τ ^ i)⁻¹ * c τ ^ i) * Y))) = Q * Y := by
      intro Y
      simpa only [Matrix.mul_assoc] using congrArg (· * Y) ih
    have hF1' : Xᵀ * (Q * (X * rho π r' (τ⁻¹ * c τ))) = Q := by
      simpa only [Matrix.mul_assoc] using hF1
    rw [pow_succ X i, transpose_mul, e, rho_mul π r' hb' hk0]
    simp only [Matrix.mul_assoc, hXb, ih', hF1']

theorem form_of_hom [NeZero f] (hX : ∀ k ∈ π.ker, X * rho π r' k = rho π r' (τ * k * τ⁻¹) * X)
    (hc : ∀ g, π (c g) = π g) (hτ : π τ = Multiplicative.ofAdd 1)
    (hQ : ∀ k ∈ π.ker, (rho π r' k)ᵀ * Q * rho π r' (c k) = Q)
    (hF1 : Xᵀ * Q * X * rho π r' (τ⁻¹ * c τ) = Q) (r : G →* Matrix n n R)
    (hr : ∀ g m, (τ ^ m)⁻¹ * g ∈ π.ker → r g = Phi r' τ X g m) (g : G) :
    (r g)ᵀ * Q * r (c g) = Q := by
  have ha := memD_idx τ hτ g
  set m := (Multiplicative.toAdd (π g)).val
  have hcg : (τ ^ m)⁻¹ * c g ∈ π.ker := by
    rw [memD_iff τ hτ, hc]; exact (memD_iff τ hτ g m).1 ha
  have hca : c ((τ ^ m)⁻¹ * g) ∈ π.ker := by
    rw [MonoidHom.mem_ker, hc]; exact ha
  have e : (τ ^ m)⁻¹ * c g = ((τ ^ m)⁻¹ * c τ ^ m) * c ((τ ^ m)⁻¹ * g) := by
    rw [map_mul, map_inv, map_pow]; group
  rw [hr g m ha, hr (c g) m hcg, Phi, Phi, e, rho_mul π r' (b_mem τ c hc m) hca, transpose_mul]
  have hF := Phi_form r' τ X c Q hX hc hF1 m
  have hQa := hQ _ ha
  calc (rho π r' ((τ ^ m)⁻¹ * g))ᵀ * (X ^ m)ᵀ * Q *
        (X ^ m * (rho π r' ((τ ^ m)⁻¹ * c τ ^ m) * rho π r' (c ((τ ^ m)⁻¹ * g))))
      = (rho π r' ((τ ^ m)⁻¹ * g))ᵀ * ((X ^ m)ᵀ * Q * X ^ m * rho π r' ((τ ^ m)⁻¹ * c τ ^ m)) *
        rho π r' (c ((τ ^ m)⁻¹ * g)) := by simp only [Matrix.mul_assoc]
    _ = Q := by rw [hF, hQa]

end
end ArtinGaloisProofs.PolarisedExtension
