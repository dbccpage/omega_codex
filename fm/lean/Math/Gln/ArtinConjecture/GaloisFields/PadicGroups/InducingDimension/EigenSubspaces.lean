import Gln.ArtinConjecture.GaloisFields.PadicGroups.InducingDimension.SubgroupIndex
import Gln.ArtinConjecture.GaloisFields.PadicGroups.InducingDimension.CommonEigenvector
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InducingDimensionUpperBound
open ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.a5_e1a
variable {x : LocalCorrespondence.LF} {n : ℕ}

def commonEigenspace {V : Type} [AddCommGroup V] [Module ℂ V] {ι : Type} (F : ι → V →ₗ[ℂ] V) (c : ι → ℂ) : Submodule ℂ V :=
  ⨅ i, LinearMap.ker (F i - c i • LinearMap.id)

theorem mem_commonEigenspace {V : Type} [AddCommGroup V] [Module ℂ V] {ι : Type} (F : ι → V →ₗ[ℂ] V) (c : ι → ℂ) (v : V) :
    v ∈ commonEigenspace F c ↔ ∀ i, F i v = c i • v := by
  simp only [commonEigenspace, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, sub_eq_zero]

section rep
variable (L : Lam x n)

def rr (g : GL (Fin n) (O x)) : L.V →ₗ[ℂ] L.V := L.ρ (ι x n g)

theorem integralRestriction_mul (g h : GL (Fin n) (O x)) : rr L (g * h) = rr L g ∘ₗ rr L h := by
  unfold rr; rw [map_mul]; exact L.mul _ (inclusion_mem_centreCompact g) _ (inclusion_mem_centreCompact h)

theorem rr_mul_apply_eq_comp (g h : GL (Fin n) (O x)) (v : L.V) : rr L (g * h) v = rr L g (rr L h v) := by
  rw [integralRestriction_mul]; rfl

theorem integralRestriction_one : rr L 1 = LinearMap.id := by unfold rr; rw [map_one]; exact L.one

theorem scalar_dia_mem_ZK (z : x.Kˣ) : (RamanujanSelberg.blockScalarDiagonal n z : x.G n) ∈ CenterMulIntegralPoints x n :=
  ⟨z, 1, by simpa using map_mem_maximalCompact₂ (x := x) (n := n) 1, by rw [mul_one]⟩

theorem rho_dia_commute_of_mem_ZK (z : x.Kˣ) {g : x.G n} (hg : g ∈ CenterMulIntegralPoints x n) (v : L.V) :
    L.ρ (RamanujanSelberg.blockScalarDiagonal n z) (L.ρ g v) = L.ρ g (L.ρ (RamanujanSelberg.blockScalarDiagonal n z) v) := by
  rw [← LinearMap.comp_apply, ← L.mul _ (scalar_dia_mem_ZK z) _ hg, scalarMatrix_mul_comm_local, L.mul _ hg _ (scalar_dia_mem_ZK z)]; rfl

variable {p : O x} (hp : Valued.v (p : x.K) = WithZero.exp (-1))

theorem u_val {j : ℕ} (hj : 1 ≤ j) (X : Matrix (Fin n) (Fin n) (O x)) :
    (u1 hp (p ^ (j - 1) • X)).val = 1 + p ^ j • X := by
  rw [u1_val, smul_smul, ← pow_succ', Nat.sub_add_cancel hj]

theorem eq_u {j : ℕ} (hj : 1 ≤ j) {X : Matrix (Fin n) (Fin n) (O x)} {g : GL (Fin n) (O x)}
    (h : g.val = 1 + p ^ j • X) : g = u1 hp (p ^ (j - 1) • X) := Units.ext (by rw [h, u_val hp hj])

include hp in
theorem red_eq_of {e j : ℕ} (hej : e ≤ j) {g h : GL (Fin n) (O x)} {Z : Matrix (Fin n) (Fin n) (O x)}
    (hd : g.val - h.val = p ^ j • Z) : red p e g = red p e h := by
  rw [red_eq_iff]
  intro a b
  have := congrFun (congrFun hd a) b
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at this
  rw [this]
  exact dvd_mul_of_dvd_left (pow_dvd_pow p hej) _

include hp in
theorem comm_level {i j e : ℕ} (hij : e ≤ i + j) {g h : GL (Fin n) (O x)} {X Y : Matrix (Fin n) (Fin n) (O x)}
    (hg : g.val = 1 + p ^ i • X) (hh : h.val = 1 + p ^ j • Y) : red p e (g * h) = red p e (h * g) := by
  refine red_eq_of hp hij (Z := X * Y - Y * X) ?_
  rw [Units.val_mul, Units.val_mul, hg, hh]
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_smul_comm, smul_sub, pow_add]
  rw [mul_comm (p ^ j) (p ^ i)]
  abel

theorem triv_e {e : ℕ} (he : 2 ≤ e) (ϖ : x.Kˣ) (hϖ : RamanujanSelberg.Unif x.v ϖ) (ψ₀ : AddChar (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x) ℂ)
    (β : Matrix (Fin n) (Fin n) (ArtinGalois.EllipticPrimeRank.LocalResidueField₂ x)) (hL : L.Has e ϖ ψ₀ β) :
    ∀ k ∈ (red (pO ϖ hϖ) e).ker, rr L k = LinearMap.id := by
  set p := pO ϖ hϖ
  have hp : Valued.v (p : x.K) = WithZero.exp (-1) := valuation_pO_eq_exp_neg_one ϖ hϖ
  obtain ⟨a, ha0, ha⟩ := hL
  let S : Submodule ℂ L.V := commonEigenspace (fun k : (red p e).ker => rr L k.1) (fun _ => 1)
  have hS : ∀ v, v ∈ S ↔ ∀ k ∈ (red p e).ker, rr L k v = v := fun v => by
    rw [mem_commonEigenspace]
    exact ⟨fun h k hk => by simpa using h ⟨k, hk⟩, fun h k => by simpa using h k.1 k.2⟩
  have haS : a ∈ S := by
    rw [hS]
    intro k hk
    obtain ⟨X, hX⟩ := (mem_ker_iff p).1 hk
    have hin : InCongruenceSubgroup₂ ϖ (e - 1) (p • X) (ι x n k) := by
      rw [levelCongruence_inclusion_iff ϖ hϖ, hX, smul_smul, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ e)]
    have := ha _ _ hin
    rw [rr, this]
    have h0 : (p • X).map (IsLocalRing.residue _) = 0 := by
      ext i j; simp [res_p hp]
    simp [thetaV, h0]
  have hstab : ∀ g ∈ CenterMulIntegralPoints x n, ∀ v ∈ S, L.ρ g v ∈ S := by
    intro g hg v hv
    rw [hS] at hv ⊢
    intro k hk
    obtain ⟨z, h, rfl⟩ := exists_eq_dia_mul_of_mem_ZK hg
    have hk' : h⁻¹ * k * h ∈ (red p e).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, MonoidHom.mem_ker.1 hk, mul_one, inv_mul_cancel]
    have e1 : ι x n k * (RamanujanSelberg.blockScalarDiagonal n z * ι x n h) = (RamanujanSelberg.blockScalarDiagonal n z * ι x n h) * ι x n (h⁻¹ * k * h) := by
      rw [map_mul, map_mul, map_inv]
      simp only [mul_assoc, mul_inv_cancel_left]
      rw [← mul_assoc, ← mul_assoc, scalarMatrix_mul_comm_local]
    have hg' : RamanujanSelberg.blockScalarDiagonal n z * ι x n h ∈ CenterMulIntegralPoints x n := hg
    show L.ρ (ι x n k) (L.ρ _ v) = _
    rw [← LinearMap.comp_apply, ← L.mul _ (inclusion_mem_centreCompact k) _ hg', e1, L.mul _ hg' _ (inclusion_mem_centreCompact _), LinearMap.comp_apply]
    exact congrArg _ (hv _ hk')
  have htop : S = ⊤ := (L.irr S hstab).resolve_left fun h0 => ha0 ((Submodule.mem_bot ℂ).1 (h0 ▸ haS))
  intro k hk
  exact LinearMap.ext fun v => (hS v).1 (htop ▸ Submodule.mem_top) k hk
end rep
end ArtinGaloisProofs.InducingDimensionUpperBound
