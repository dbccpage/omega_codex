import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.PolarisedExtension.SquareRoots
set_option autoImplicit false
open IsLocalRing Matrix

namespace ArtinGaloisProofs.PolarisedExtension

section
variable {G n R : Type} [Group G] [Fintype n] [DecidableEq n] [CommRing R] {f : ℕ}

noncomputable def rho (π : G →* Multiplicative (ZMod f)) (r' : π.ker →* Matrix n n R) (g : G) :
    Matrix n n R :=
  if h : g ∈ π.ker then r' ⟨g, h⟩ else 0

variable (π : G →* Multiplicative (ZMod f)) (r' : π.ker →* Matrix n n R)

theorem rho_coe (k : π.ker) : rho π r' k = r' k := by
  rw [rho, dif_pos k.2]

theorem rho_of_mem {a : G} (ha : a ∈ π.ker) : rho π r' a = r' ⟨a, ha⟩ := by
  rw [rho, dif_pos ha]

theorem rho_mul {a b : G} (ha : a ∈ π.ker) (hb : b ∈ π.ker) :
    rho π r' (a * b) = rho π r' a * rho π r' b := by
  rw [rho, dif_pos (mul_mem ha hb), rho, dif_pos ha, rho, dif_pos hb, ← map_mul]; rfl

theorem rho_one : rho π r' 1 = 1 := by
  rw [rho, dif_pos (one_mem _)]; exact map_one r'

variable {π} (τ : G)

theorem memD_iff (hτ : π τ = Multiplicative.ofAdd 1) (g : G) (m : ℕ) :
    (τ ^ m)⁻¹ * g ∈ π.ker ↔ π g = Multiplicative.ofAdd (m : ZMod f) := by
  rw [MonoidHom.mem_ker, map_mul, map_inv, map_pow, hτ, ← ofAdd_nsmul, nsmul_one, inv_mul_eq_one]
  exact eq_comm

theorem tau_pow_mem (hτ : π τ = Multiplicative.ofAdd 1) : τ ^ f ∈ π.ker := by
  rw [MonoidHom.mem_ker, map_pow, hτ, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_self, ofAdd_zero]

theorem pow_intertw (X : Matrix n n R)
    (hX : ∀ k ∈ π.ker, X * rho π r' k = rho π r' (τ * k * τ⁻¹) * X) (m : ℕ) :
    ∀ k ∈ π.ker, X ^ m * rho π r' k = rho π r' (τ ^ m * k * (τ ^ m)⁻¹) * X ^ m := by
  induction m with
  | zero => intro k _; simp
  | succ m ih =>
    intro k hk
    have hk' : τ * k * τ⁻¹ ∈ π.ker := π.normal_ker.conj_mem k hk τ
    rw [pow_succ X m, Matrix.mul_assoc, hX k hk, ← Matrix.mul_assoc, ih _ hk', Matrix.mul_assoc]
    have e : τ ^ m * (τ * k * τ⁻¹) * (τ ^ m)⁻¹ = τ ^ (m + 1) * k * (τ ^ (m + 1))⁻¹ := by
      rw [pow_succ]; group
    rw [e]

noncomputable def Phi (X : Matrix n n R) (g : G) (m : ℕ) : Matrix n n R :=
  X ^ m * rho π r' ((τ ^ m)⁻¹ * g)

variable (X : Matrix n n R) (hX : ∀ k ∈ π.ker, X * rho π r' k = rho π r' (τ * k * τ⁻¹) * X)
include hX

theorem Phi_mul {g h : G} {m l : ℕ} (hg : (τ ^ m)⁻¹ * g ∈ π.ker) (hh : (τ ^ l)⁻¹ * h ∈ π.ker) :
    Phi r' τ X g m * Phi r' τ X h l = Phi r' τ X (g * h) (m + l) := by
  unfold Phi
  have ha' : (τ ^ l)⁻¹ * ((τ ^ m)⁻¹ * g) * τ ^ l ∈ π.ker := by
    have := π.normal_ker.conj_mem _ hg (τ ^ l)⁻¹
    simpa using this
  have e1 : rho π r' ((τ ^ m)⁻¹ * g) * X ^ l
      = X ^ l * rho π r' ((τ ^ l)⁻¹ * ((τ ^ m)⁻¹ * g) * τ ^ l) := by
    rw [pow_intertw r' τ X hX l _ ha']
    have : τ ^ l * ((τ ^ l)⁻¹ * ((τ ^ m)⁻¹ * g) * τ ^ l) * (τ ^ l)⁻¹ = (τ ^ m)⁻¹ * g := by group
    rw [this]
  have e2 : (τ ^ (m + l))⁻¹ * (g * h)
      = ((τ ^ l)⁻¹ * ((τ ^ m)⁻¹ * g) * τ ^ l) * ((τ ^ l)⁻¹ * h) := by
    rw [pow_add]; group
  rw [e2, rho_mul π r' ha' hh, pow_add, Matrix.mul_assoc, ← Matrix.mul_assoc _ (X ^ l), e1]
  simp only [Matrix.mul_assoc]

omit hX in
theorem Phi_one_f (hτ : π τ = Multiplicative.ofAdd 1) (hP : X ^ f = rho π r' (τ ^ f)) :
    Phi r' τ X 1 f = 1 := by
  unfold Phi
  have h1 := tau_pow_mem τ hτ
  rw [mul_one, hP, ← rho_mul π r' h1 (inv_mem h1), mul_inv_cancel, rho_one]

theorem Phi_add_f (hτ : π τ = Multiplicative.ofAdd 1) (hP : X ^ f = rho π r' (τ ^ f)) {g : G}
    {m : ℕ} (hg : (τ ^ m)⁻¹ * g ∈ π.ker) : Phi r' τ X g (m + f) = Phi r' τ X g m := by
  have h1 : (τ ^ f)⁻¹ * 1 ∈ π.ker := by simpa using inv_mem (tau_pow_mem τ hτ)
  have := Phi_mul r' τ X hX hg h1
  rw [Phi_one_f r' τ X hτ hP, Matrix.mul_one, mul_one] at this
  exact this.symm

theorem phi_add_mul_eq (hτ : π τ = Multiplicative.ofAdd 1) (hP : X ^ f = rho π r' (τ ^ f)) {g : G}
    {m : ℕ} (hg : (τ ^ m)⁻¹ * g ∈ π.ker) (j : ℕ) :
    Phi r' τ X g (m + f * j) = Phi r' τ X g m := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hg' : (τ ^ (m + f * j))⁻¹ * g ∈ π.ker := by
      rw [memD_iff τ hτ] at hg ⊢
      rw [hg]; push_cast; rw [ZMod.natCast_self, zero_mul, add_zero]
    rw [Nat.mul_succ, ← add_assoc, Phi_add_f r' τ X hX hτ hP hg', ih]

theorem Phi_congr (hτ : π τ = Multiplicative.ofAdd 1) (hP : X ^ f = rho π r' (τ ^ f)) {g : G}
    {m m' : ℕ} (hg : (τ ^ m)⁻¹ * g ∈ π.ker) (hg' : (τ ^ m')⁻¹ * g ∈ π.ker) :
    Phi r' τ X g m = Phi r' τ X g m' := by
  have hmod : ∀ {k : ℕ}, (τ ^ k)⁻¹ * g ∈ π.ker → Phi r' τ X g k = Phi r' τ X g (k % f) := by
    intro k hk
    have hk' : (τ ^ (k % f))⁻¹ * g ∈ π.ker := by
      rw [memD_iff τ hτ] at hk ⊢; rw [hk, ZMod.natCast_mod]
    conv_lhs => rw [← Nat.mod_add_div k f]
    exact phi_add_mul_eq r' τ X hX hτ hP hk' _
  rw [hmod hg, hmod hg']
  rw [memD_iff τ hτ] at hg hg'
  have : (m : ZMod f) = m' := Multiplicative.ofAdd.injective (hg.symm.trans hg')
  rw [(ZMod.natCast_eq_natCast_iff' m m' f).1 this]

omit hX in
theorem memD_idx [NeZero f] (hτ : π τ = Multiplicative.ofAdd 1) (g : G) :
    (τ ^ (Multiplicative.toAdd (π g)).val)⁻¹ * g ∈ π.ker := by
  rw [memD_iff τ hτ, ZMod.natCast_zmod_val]; rfl

omit hX in
theorem memD_mul (hτ : π τ = Multiplicative.ofAdd 1) {g h : G} {m l : ℕ}
    (hg : (τ ^ m)⁻¹ * g ∈ π.ker) (hh : (τ ^ l)⁻¹ * h ∈ π.ker) :
    (τ ^ (m + l))⁻¹ * (g * h) ∈ π.ker := by
  rw [memD_iff τ hτ] at hg hh ⊢
  rw [map_mul, hg, hh, ← ofAdd_add]; push_cast; rfl

theorem exists_hom [NeZero f] (hτ : π τ = Multiplicative.ofAdd 1) (hP : X ^ f = rho π r' (τ ^ f)) :
    ∃ r : G →* Matrix n n R, ∀ g m, (τ ^ m)⁻¹ * g ∈ π.ker → r g = Phi r' τ X g m := by
  have hD := memD_idx τ hτ
  refine ⟨{ toFun := fun g => Phi r' τ X g (Multiplicative.toAdd (π g)).val,
            map_one' := ?_, map_mul' := ?_ }, ?_⟩
  · have h0 : (τ ^ 0)⁻¹ * (1 : G) ∈ π.ker := by simp
    rw [Phi_congr r' τ X hX hτ hP (hD 1) h0]
    simp [Phi, rho_one]
  · intro g h
    show Phi r' τ X (g * h) _ = Phi r' τ X g _ * Phi r' τ X h _
    rw [Phi_mul r' τ X hX (hD g) (hD h)]
    exact Phi_congr r' τ X hX hτ hP (hD _) (memD_mul τ hτ (hD g) (hD h))
  · intro g m hm
    exact Phi_congr r' τ X hX hτ hP (hD g) hm

end
end ArtinGaloisProofs.PolarisedExtension
