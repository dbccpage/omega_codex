import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.PolarisedExtension.FormPreserved
set_option autoImplicit false
open IsLocalRing Matrix

namespace ArtinGaloisProofs.PolarisedExtension

section
variable {n R : Type} [Fintype n] [DecidableEq n] [CommRing R] [IsLocalRing R]

theorem red_mul (A B : Matrix n n R) :
    (A * B).map (residue R) = A.map (residue R) * B.map (residue R) := map_mul (residue R).mapMatrix A B

theorem red_one : (1 : Matrix n n R).map (residue R) = 1 := map_one (residue R).mapMatrix

theorem red_pow (A : Matrix n n R) (m : ℕ) : (A ^ m).map (residue R) = (A.map (residue R)) ^ m :=
  map_pow (residue R).mapMatrix A m

omit [Fintype n] [DecidableEq n] in
theorem red_smul (s : R) (A : Matrix n n R) :
    (s • A).map (residue R) = residue R s • A.map (residue R) := by
  ext i j; simp

omit [DecidableEq n] in
theorem red_trace (A : Matrix n n R) : (A.map (residue R)).trace = residue R A.trace := by
  simp [Matrix.trace, map_sum]

omit [Fintype n] in
theorem scalar_eq_one [Nonempty n] {K : Type} [CommRing K] (a : K)
    (h : a • (1 : Matrix n n K) = 1) : a = 1 := by
  obtain ⟨i⟩ := ‹Nonempty n›
  simpa using congrFun (congrFun h i) i
end

section
variable {G n R : Type} [Group G] [Fintype n] [DecidableEq n] [Nonempty n] [CommRing R]
  [IsLocalRing R] {f : ℕ} {π : G →* Multiplicative (ZMod f)}

theorem exists_X1 (h10 : ArtinGalois.ReciprocityTheoremAssembly.R10_2) (r' : π.ker →* Matrix n n R) (τ : G)
    (V : G →* Matrix n n (ResidueField R)) (hsp : ArtinGalois.ReciprocityTheoremAssembly.Spans r')
    (hconj : ∀ g g' : π.ker, (g' : G) = τ * g * τ⁻¹ → (r' g').trace = (r' g).trace)
    (hV : ∀ g : π.ker, (r' g).map (residue R) = V g) (hVτ : V τ = 1) :
    ∃ X1 : Matrix n n R, X1.map (residue R) = 1 ∧
      ∀ k ∈ π.ker, X1 * rho π r' k = rho π r' (τ * k * τ⁻¹) * X1 := by
  let ct : π.ker →* π.ker := (MulAut.conjNormal τ).toMonoidHom
  have hct : ∀ k : π.ker, (ct k : G) = τ * k * τ⁻¹ := fun k => rfl
  let r2 : π.ker →* Matrix n n R := r'.comp ct
  have htr : ∀ k, (r' k).trace = (r2 k).trace := fun k => (hconj k (ct k) (hct k)).symm
  have hsp2 : ArtinGalois.ReciprocityTheoremAssembly.Spans r2 := spans_of_trace r' r2 hsp (fun k => (htr k).symm)
  obtain ⟨X0, hX0, -⟩ := h10 π.ker n R r' r2 hsp hsp2 htr
  have hExp_neg_tsum_add_half_pairing : V τ⁻¹ = 1 := by simpa using V_pow_inv τ hVτ 1
  let VK : π.ker →* Matrix n n (ResidueField R) := V.comp π.ker.subtype
  have hspV : ArtinGalois.ReciprocityTheoremAssembly.Spans VK := spans_red r' VK hV hsp
  obtain ⟨a0, ha0⟩ := comm_scalar h10 VK hspV (X0.val.map (residue R)) (fun k => by
    have h1 := congrArg (fun M => M.map (residue R)) (hX0 k)
    rw [red_mul, red_mul, hV] at h1
    have h2 : (r2 k).map (residue R) = V k := by
      show (r' (ct k)).map (residue R) = V k
      rw [hV, hct, map_mul, map_mul, hVτ, hExp_neg_tsum_add_half_pairing, Matrix.one_mul, Matrix.mul_one]
    rw [h2] at h1
    exact h1)
  have hyp360 : a0 ≠ 0 := by
    rintro rfl
    rw [zero_smul] at ha0
    have h := congrArg (fun M => M.map (residue R)) X0.mul_inv
    rw [red_mul, ha0, Matrix.zero_mul, red_one] at h
    obtain ⟨i⟩ := ‹Nonempty n›
    simpa using congrFun (congrFun h i) i
  obtain ⟨a, rfl⟩ := residue_surjective a0
  have ha : IsUnit a := (residue_ne_zero_iff_isUnit a).1 hyp360
  refine ⟨((ha.unit⁻¹ : Rˣ) : R) • X0.val, ?_, ?_⟩
  · rw [red_smul, ha0, smul_smul, ← map_mul, IsUnit.val_inv_mul, map_one, one_smul]
  · intro k hk
    have hk' : τ * k * τ⁻¹ ∈ π.ker := π.normal_ker.conj_mem k hk τ
    rw [Matrix.smul_mul, Matrix.mul_smul, rho_of_mem π r' hk, rho_of_mem π r' hk', hX0 ⟨k, hk⟩]
    rfl

theorem exists_Q (h10 : ArtinGalois.ReciprocityTheoremAssembly.R10_2) (r' : π.ker →* Matrix n n R) (hsp : ArtinGalois.ReciprocityTheoremAssembly.Spans r')
    (c : G →* G) (hc : ∀ g, π (c g) = π g)
    (polarization_condition : ∀ g g' : π.ker, (g' : G) = c g → (r' g').trace = (r' g⁻¹).trace) :
    ∃ Q Qi : Matrix n n R, Qi * Q = 1 ∧ Q * Qi = 1 ∧
      ∀ k ∈ π.ker, (rho π r' k)ᵀ * Q * rho π r' (c k) = Q := by
  let cK : π.ker →* π.ker := (c.comp π.ker.subtype).codRestrict π.ker
    (fun k => MonoidHom.mem_ker.2 (by rw [MonoidHom.comp_apply, hc]; exact MonoidHom.mem_ker.1 k.2))
  have hcK : ∀ k : π.ker, (cK k : G) = c k := fun k => rfl
  let s : π.ker →* Matrix n n R :=
    { toFun := fun k => (r' (cK k⁻¹))ᵀ
      map_one' := by simp
      map_mul' := fun a b => by simp only [_root_.mul_inv_rev, map_mul, transpose_mul] }
  have htr : ∀ k, (r' k).trace = (s k).trace := fun k => by
    show _ = (r' (cK k⁻¹))ᵀ.trace
    rw [trace_transpose, polarization_condition k⁻¹ (cK k⁻¹) (hcK _), inv_inv]
  have hsps : ArtinGalois.ReciprocityTheoremAssembly.Spans s := spans_of_trace r' s hsp (fun k => (htr k).symm)
  obtain ⟨P, hP, -⟩ := h10 π.ker n R r' s hsp hsps htr
  refine ⟨P.valᵀ, (P⁻¹).valᵀ, ?_, ?_, ?_⟩
  · rw [← transpose_mul, P.mul_inv, transpose_one]
  · rw [← transpose_mul, P.inv_mul, transpose_one]
  · intro k hk
    have hck : c k ∈ π.ker := MonoidHom.mem_ker.2 (by rw [hc]; exact MonoidHom.mem_ker.1 hk)
    rw [rho_of_mem π r' hk, rho_of_mem π r' hck]
    have h1 := congrArg Matrix.transpose (hP ⟨k, hk⟩)
    simp only [transpose_mul, transpose_transpose] at h1
    have h3 : r' ⟨c k, hck⟩ = r' (cK ⟨k, hk⟩) := rfl
    rw [h1, h3, Matrix.mul_assoc]
    show P.valᵀ * (r' (cK ⟨k, hk⟩⁻¹) * r' (cK ⟨k, hk⟩)) = P.valᵀ
    rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one, Matrix.mul_one]
end
end ArtinGaloisProofs.PolarisedExtension
