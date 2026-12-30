import Gln.ArtinConjecture.GaloisFields.PadicGroups.InducingDimension.EigenSubspaces
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InducingDimensionUpperBound
open ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.a5_e1a
variable {x : LocalCorrespondence.LF} {n : ℕ} (L : Lam x n) {p : O x} (hp : Valued.v (p : x.K) = WithZero.exp (-1)) {e : ℕ}
  (htriv : ∀ k ∈ (red (n := n) p e).ker, rr L k = LinearMap.id)

include htriv in
theorem rr_eq_of_reduction_eq {g h : GL (Fin n) (O x)} (hgh : red p e g = red p e h) : rr L g = rr L h := by
  have hk : g⁻¹ * h ∈ (red p e).ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, hgh, inv_mul_cancel]
  have : h = g * (g⁻¹ * h) := by group
  rw [this, integralRestriction_mul, htriv _ hk, LinearMap.comp_id]

include htriv in
theorem integralRestriction_comm_of_reduction_comm {g h : GL (Fin n) (O x)} (hgh : red p e (g * h) = red p e (h * g)) (v : L.V) :
    rr L g (rr L h v) = rr L h (rr L g v) := by
  rw [← rr_mul_apply_eq_comp, ← rr_mul_apply_eq_comp, rr_eq_of_reduction_eq L htriv hgh]

include hp htriv in
theorem stage1 (c : ℕ) (hc : 1 ≤ c) (he : c + (e - 1) ≥ e) (he2 : 2 * c ≥ e) (θ : Matrix (Fin n) (Fin n) (O x) → ℂ)
    (a : L.V) (ha0 : a ≠ 0) (ha : ∀ X, rr L (u1 hp (p ^ (e - 2) • X)) a = θ X • a) (he1 : 1 ≤ e - 1) :
    ∃ a1 : L.V, a1 ≠ 0 ∧ (∀ X, rr L (u1 hp (p ^ (e - 2) • X)) a1 = θ X • a1) ∧
      (∀ z : x.Kˣ, ∃ μ : ℂ, L.ρ (RamanujanSelberg.blockScalarDiagonal n z) a1 = μ • a1) ∧
      (∀ X, ∃ l : ℂ, rr L (u1 hp (p ^ (c - 1) • X)) a1 = l • a1) := by
  let uE := fun X : Matrix (Fin n) (Fin n) (O x) => u1 hp (p ^ (e - 2) • X)
  let uc := fun X : Matrix (Fin n) (Fin n) (O x) => u1 hp (p ^ (c - 1) • X)
  have hE : ∀ X, (uE X).val = 1 + p ^ (e - 1) • X := fun X => by
    have := u_val hp he1 X
    rwa [show e - 1 - 1 = e - 2 by omega] at this
  have hC : ∀ X, (uc X).val = 1 + p ^ c • X := fun X => u_val hp hc X
  let W1 := commonEigenspace (fun X => rr L (uE X)) θ
  have haW : a ∈ W1 := (mem_commonEigenspace _ _ a).2 ha
  have hW : W1 ≠ ⊥ := fun h0 => ha0 ((Submodule.mem_bot ℂ).1 (h0 ▸ haW))
  let F : Set (L.V →ₗ[ℂ] L.V) := {f | (∃ z : x.Kˣ, f = L.ρ (RamanujanSelberg.blockScalarDiagonal n z)) ∨ ∃ X, f = rr L (uc X)}
  have hcomm : ∀ f ∈ F, ∀ g ∈ F, ∀ v, f (g v) = g (f v) := by
    rintro f (⟨z, rfl⟩ | ⟨X, rfl⟩) g (⟨z', rfl⟩ | ⟨Y, rfl⟩) v
    · exact rho_dia_commute_of_mem_ZK L z (scalar_dia_mem_ZK z') v
    · exact rho_dia_commute_of_mem_ZK L z (inclusion_mem_centreCompact _) v
    · exact (rho_dia_commute_of_mem_ZK L z' (inclusion_mem_centreCompact _) v).symm
    · exact integralRestriction_comm_of_reduction_comm L htriv (comm_level hp (by omega) (hC X) (hC Y)) v
  have hst : ∀ f ∈ F, ∀ w ∈ W1, f w ∈ W1 := by
    rintro f (⟨z, rfl⟩ | ⟨Y, rfl⟩) w hw <;> rw [mem_commonEigenspace] at hw ⊢ <;> intro X
    · show L.ρ (ι x n (uE X)) (L.ρ (RamanujanSelberg.blockScalarDiagonal n z) w) = θ X • L.ρ (RamanujanSelberg.blockScalarDiagonal n z) w
      rw [← rho_dia_commute_of_mem_ZK L z (inclusion_mem_centreCompact _), show L.ρ (ι x n (uE X)) w = θ X • w from hw X, map_smul]
    · rw [integralRestriction_comm_of_reduction_comm L htriv (comm_level hp (by omega) (hE X) (hC Y)) w]
      show rr L (uc Y) (rr L (uE X) w) = _
      rw [hw X, map_smul]
  obtain ⟨a1, ha1W, ha1, hF⟩ := common_eig' F W1 hW hst (fun f hf g hg w _ => hcomm f hf g hg w)
  exact ⟨a1, ha1, (mem_commonEigenspace _ _ a1).1 ha1W, fun z => hF _ (Or.inl ⟨z, rfl⟩), fun X => hF _ (Or.inr ⟨X, rfl⟩)⟩

include hp htriv in
theorem dualB (hn : 1 ≤ n) (c m : ℕ) (hc : 1 ≤ c) (hm : 1 ≤ m) (hcm : c + m = e) (he2 : 2 * c ≥ e)
    (ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ) (hψ : ψ₀ ≠ 1) (β : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)) (hβ : Irreducible β.charpoly)
    (a1 : L.V) (ha1 : a1 ≠ 0)
    (hθ : ∀ X, rr L (u1 hp (p ^ (e - 2) • X)) a1 = ψ₀ (trace (β * X.map (IsLocalRing.residue (O x)))) • a1)
    (Λf : Matrix (Fin n) (Fin n) (O x) → ℂ) (hΛ : ∀ X, rr L (u1 hp (p ^ (c - 1) • X)) a1 = Λf X • a1) :
    ∃ (Ψ : AddChar (O x) ℂ) (B : Matrix (Fin n) (Fin n) (O x)), (∀ X, Λf X = Ψ (trace (B * X))) ∧
      LinearIndependent (IsLocalRing.ResidueField (O x))
        (fun i : Fin n => (B.map (IsLocalRing.residue (O x))) ^ (i : ℕ)) := by
  let uc := fun X : Matrix (Fin n) (Fin n) (O x) => u1 hp (p ^ (c - 1) • X)
  have hC : ∀ X, (uc X).val = 1 + p ^ c • X := fun X => u_val hp hc X
  have inj := smul_left_injective ℂ ha1
  have hadd : ∀ X Y, Λf (X + Y) = Λf X * Λf Y := by
    intro X Y
    have hr : red p e (uc X * uc Y) = red p e (uc (X + Y)) := by
      refine red_eq_of hp (j := c + c) (by omega) (Z := X * Y) ?_
      rw [Units.val_mul, hC, hC, hC, pow_add]
      simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_smul_comm, smul_add]
      abel
    apply inj
    show Λf (X + Y) • a1 = (Λf X * Λf Y) • a1
    rw [← hΛ, ← rr_eq_of_reduction_eq L htriv hr, rr_mul_apply_eq_comp, hΛ, map_smul, hΛ, smul_smul, mul_comm]
  have h0 : Λf 0 = 1 := by
    apply inj
    show Λf 0 • a1 = (1 : ℂ) • a1
    have : uc 0 = 1 := Units.ext (by rw [hC]; simp)
    rw [← hΛ, one_smul]
    show rr L (uc 0) a1 = a1
    rw [this, integralRestriction_one]; rfl
  have htr : ∀ i j (y : O x), p ^ m ∣ y → Λf (Matrix.single i j y) = 1 := by
    rintro i j _ ⟨w, rfl⟩
    have hk : uc (Matrix.single i j (p ^ m * w)) ∈ (red p e).ker := by
      refine (mem_ker_iff p).2 ⟨Matrix.single i j w, ?_⟩
      rw [hC, Matrix.smul_single, Matrix.smul_single, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← pow_add, hcm]
    apply inj
    show _ • a1 = (1 : ℂ) • a1
    rw [← hΛ, one_smul]
    show rr L (uc _) a1 = a1
    rw [htriv _ hk]; rfl
  let ΛA : AddChar (Matrix (Fin n) (Fin n) (O x)) ℂ :=
    { toFun := Λf, map_zero_eq_one' := h0, map_add_eq_mul' := hadd }
  obtain ⟨Ψ, hΨm, hΨ1, hd⟩ := dual_O hp m hm
  obtain ⟨B, hB⟩ := dual_mat Ψ (fun y => p ^ m ∣ y) hd ΛA htr
  refine ⟨Ψ, B, hB, indep_bar hp hn hm Ψ hΨm hΨ1 ψ₀ hψ β hβ B fun X => ?_⟩
  have e1 : Ψ (p ^ (m - 1) * trace (B * X)) = Λf (p ^ (m - 1) • X) := by
    rw [show Λf (p ^ (m - 1) • X) = ΛA (p ^ (m - 1) • X) from rfl, hB, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have e2 : uc (p ^ (m - 1) • X) = u1 hp (p ^ (e - 2) • X) := Units.ext (by
    have hv := u_val hp (j := e - 1) (by omega) X
    rw [show e - 1 - 1 = e - 2 by omega] at hv
    rw [hC, hv, smul_smul, ← pow_add]
    congr 3; omega)
  rw [e1]
  apply inj
  show Λf _ • a1 = _
  rw [← hΛ, show u1 hp (p ^ (c - 1) • (p ^ (m - 1) • X)) = uc (p ^ (m - 1) • X) from rfl, e2, hθ]

end ArtinGaloisProofs.InducingDimensionUpperBound
