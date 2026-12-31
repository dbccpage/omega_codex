import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData.AnticyclotomicTorus
noncomputable section
namespace ArtinSoluble.R

structure Setting (p : ℕ) [Fact p.Prime] where
  seven_le : 7 ≤ p
  E : ImagQuad p
  F : LimitField p
  K : LimitField p
  Kω : LimitField p
  K1 : LimitField p
  Kc : LimitField p
  ω : 𝔾 p →* ℤˣ
  rot : 𝔾 p → ZMod p
  c : 𝔾 p
  σ : 𝔾 p
  R : Set (Place p)
  d : ℕ
  ξ : ZMod p → 𝔾 p → Multiplicative (Fin d → ℤ_[p])
  K1_fixed : IsFixedField (K1 : Subgroup (𝔾 p))
  F_real : ∀ g : 𝔾 p, g * complexConjugation p * g⁻¹ ∈ F
  K_galois : IsGaloisExt (F : Subgroup (𝔾 p)) K
  not_dvd_relIndex : ¬ p ∣ (K : Subgroup (𝔾 p)).relIndex F
  K_le_E : K ≤ E.E
  eps_K : ∀ g ∈ K, PadicInt.toZMod (eps p g : ℤ_[p]) = 1
  rot_mul : ∀ g ∈ F, ∀ h ∈ F, rot (g * h) = rot g + ((ω g : ℤ) : ZMod p) * rot h
  mem_Kω : ∀ {g}, g ∈ Kω ↔ g ∈ K ∧ ω g = 1
  mem_K1 : ∀ {g}, g ∈ K1 ↔ g ∈ Kω ∧ rot g = 0
  mem_Kc : ∀ {g}, g ∈ Kc ↔ g ∈ K ∨ c⁻¹ * g ∈ K
  rot_surj : ∀ a, ∃ g ∈ Kω, rot g = a
  K1_unram : ∀ w : Place p, w.Unram F K1
  K1_split : ∀ w ∈ pPlaces p, w.Split F K1
  le_locDeg : ∀ w ∈ pPlaces p, 2 * p ≤ w.locDeg K
  c_mem_F : c ∈ F
  c_notMem_E : c ∉ E.E
  eps_c : eps p c = -1
  ω_c : ω c = -1
  rot_c : rot c = 0
  c_central : ∀ g ∈ F, c * g * c⁻¹ * g⁻¹ ∈ K
  Kc_totallyComplex : TotallyComplex (Kc : Subgroup (𝔾 p))
  σ_mem_K : σ ∈ K
  ω_σ : ω σ = -1
  rot_σ : rot σ = 0
  c_sq : c * c ∈ proPKer p (Kω : Subgroup (𝔾 p))
  σ_sq : σ * σ ∈ proPKer p (Kω : Subgroup (𝔾 p))
  c_comm_σ : c * σ * c⁻¹ * σ⁻¹ ∈ proPKer p (Kω : Subgroup (𝔾 p))
  R_primeSet : IsPrimeSet F R
  R_split : ∀ w ∈ R, w.Split F K
  R_deep : ∀ w ∈ R, w.IsDeep K
  R_good' : ∀ w ∈ R, ∃ g : (K : Subgroup (𝔾 p)), (g : 𝔾 p) ∈ w.D ∧ toTor K c (pPlaces p) g ≠ 1
  R_ω : ∀ w ∈ R, ∀ φ, w.IsFrob K φ → ω φ = -1
  le_d : 2 * p ≤ d
  ξ_continuousOn : ∀ j, ContinuousOn (ξ j) K
  ξ_mul' : ∀ j, ∀ g ∈ K, ∀ h ∈ K, ξ j (g * h) = ξ (rot h + ((ω h : ℤ) : ZMod p) * j) g * ξ j h
  ξ_σ : ∀ j, ξ j σ = 1
  ξ_c : ∀ j, ∀ g ∈ K, ξ j (c * g * c⁻¹) = (ξ (-j) g)⁻¹
  ξ_unram : ∀ j, ∀ w ∉ pPlaces p, ∀ g ∈ w.I, g ∈ K → ξ j g = 1
  ξ_open : ∃ m : ℕ, ∀ x : ZMod p → Multiplicative (Fin d → ℤ_[p]),
    ∃ g ∈ K1, eps p g = 1 ∧ ∀ j, ξ j g = x j ^ p ^ m

namespace Setting
variable {p : ℕ} [Fact p.Prime] (D : Setting p) {g h : 𝔾 p}

attribute [simp] eps_c ω_c rot_c ω_σ rot_σ ξ_σ

abbrev GK : Type := (D.K : Subgroup (𝔾 p))
abbrev N : Subgroup (𝔾 p) := proPKer p (D.Kω : Subgroup (𝔾 p))
def kF : LimitField p := D.F ⊓ D.E.E
abbrev W : Type := Multiplicative (Fin D.d → ℤ_[p])
def act (g : 𝔾 p) (j : ZMod p) : ZMod p := D.rot g + ((D.ω g : ℤ) : ZMod p) * j

include D in theorem p_ne_two : p ≠ 2 := by have := D.seven_le; omega
include D in theorem p_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two D.p_ne_two
theorem K1_le_Kω : D.K1 ≤ D.Kω := fun _ h => (D.mem_K1.1 h).1
theorem Kω_le_K : D.Kω ≤ D.K := fun _ h => (D.mem_Kω.1 h).1
theorem K1_le_K : D.K1 ≤ D.K := D.K1_le_Kω.trans D.Kω_le_K
theorem setting_le_conjugationFixedField : D.K ≤ D.Kc := fun _ h => D.mem_Kc.2 (.inl h)
theorem K_le_F : D.K ≤ D.F := D.K_galois.le
theorem K_le_kF : D.K ≤ D.kF := le_inf D.K_le_F D.K_le_E
theorem basicData_Kc_le_F : D.Kc ≤ D.F := fun g h => (D.mem_Kc.1 h).elim (D.K_le_F ·) fun h => by
  simpa using mul_mem D.c_mem_F (D.K_le_F h)
theorem conjugation_mem_conjugationFixedField : D.c ∈ D.Kc := D.mem_Kc.2 (.inr (by simp))
theorem c_notMem_K : D.c ∉ D.K := fun h => D.c_notMem_E (D.K_le_E h)
theorem K_fixed : IsFixedField (D.K : Subgroup (𝔾 p)) := fun g h => D.K1_le_K (D.K1_fixed g h)
theorem K_complex : TotallyComplex (D.K : Subgroup (𝔾 p)) := fun g h => D.Kc_totallyComplex g (D.setting_le_conjugationFixedField h)

theorem ω_mul_self (g : 𝔾 p) : ((D.ω g : ℤ) : ZMod p) * ((D.ω g : ℤ) : ZMod p) = 1 := by
  rcases Int.units_eq_one_or (D.ω g) with h | h <;> simp [h]
@[simp] theorem rot_one : D.rot 1 = 0 := by simpa using D.rot_mul 1 (one_mem _) 1 (one_mem _)
@[simp] theorem act_one (j) : D.act 1 j = j := by simp [act]
@[simp] theorem act_c (j) : D.act D.c j = -j := by simp [act]
@[simp] theorem act_σ (j) : D.act D.σ j = -j := by simp [act]
theorem act_mul (hg : g ∈ D.F) (hh : h ∈ D.F) (j) : D.act (g * h) j = D.act g (D.act h j) := by
  simp [act, D.rot_mul g hg h hh]; ring
theorem act_Kω (hg : g ∈ D.Kω) (j) : D.act g j = D.rot g + j := by simp [act, (D.mem_Kω.1 hg).2]
theorem act_K1 (hg : g ∈ D.K1) (j) : D.act g j = j := by
  simp [D.act_Kω (D.K1_le_Kω hg), (D.mem_K1.1 hg).2]
theorem rot_mul_Kω (hg : g ∈ D.Kω) (hh : h ∈ D.F) : D.rot (g * h) = D.rot g + D.rot h := by
  simp [D.rot_mul g (D.K_le_F (D.Kω_le_K hg)) h hh, (D.mem_Kω.1 hg).2]
theorem rot_pow (hg : g ∈ D.Kω) (n : ℕ) : D.rot (g ^ n) = n * D.rot g := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, D.rot_mul_Kω (pow_mem hg n) (D.K_le_F (D.Kω_le_K hg)), ih]; push_cast; ring
theorem rot_conj (hg : g ∈ D.F) (hh : h ∈ D.Kω) : D.rot (g * h * g⁻¹) = ((D.ω g : ℤ) : ZMod p) * D.rot h := by
  have hF := D.K_le_F (D.Kω_le_K hh)
  have e := D.rot_mul g hg _ (inv_mem hg)
  rw [mul_inv_cancel, rot_one] at e
  rw [mul_assoc, D.rot_mul g hg _ (mul_mem hF (inv_mem hg)), D.rot_mul_Kω hh (inv_mem hg)]
  linear_combination -e

theorem conj_mem_K (hg : g ∈ D.F) (hh : h ∈ D.K) : g * h * g⁻¹ ∈ D.K := D.K_galois.conj_mem g hg h hh
theorem conj_mem_Kω (hg : g ∈ D.F) (hh : h ∈ D.Kω) : g * h * g⁻¹ ∈ D.Kω :=
  D.mem_Kω.2 ⟨D.conj_mem_K hg (D.Kω_le_K hh), by simp [(D.mem_Kω.1 hh).2]⟩
theorem conj_mem_K1 (hg : g ∈ D.F) (hh : h ∈ D.K1) : g * h * g⁻¹ ∈ D.K1 :=
  D.mem_K1.2 ⟨D.conj_mem_Kω hg (D.K1_le_Kω hh), by simp [D.rot_conj hg (D.K1_le_Kω hh), (D.mem_K1.1 hh).2]⟩
theorem pow_p_mem_K1 (hg : g ∈ D.Kω) : g ^ p ∈ D.K1 := D.mem_K1.2 ⟨pow_mem hg _, by simp [D.rot_pow hg]⟩
theorem isGalPExt_K1 : IsGalPExt p (D.Kω : Subgroup (𝔾 p)) D.K1 :=
  ⟨D.K1.isOpen, D.K1_le_Kω, fun _ hg _ hh => D.conj_mem_K1 (D.K_le_F (D.Kω_le_K hg)) hh,
    1, fun _ hg => by simpa using D.pow_p_mem_K1 hg⟩
theorem N_le_K1 : D.N ≤ D.K1 := D.isGalPExt_K1.proPKer_le
theorem N_le_Kω : D.N ≤ D.Kω := D.N_le_K1.trans D.K1_le_Kω
theorem N_le_K : D.N ≤ D.K := D.N_le_K1.trans D.K1_le_K

theorem ξ_mul (hg : g ∈ D.K) (hh : h ∈ D.K) (j) : D.ξ j (g * h) = D.ξ (D.act h j) g * D.ξ j h :=
  D.ξ_mul' j g hg h hh
theorem ξ_mul_K1 (hg : g ∈ D.K) (hh : h ∈ D.K1) (j) : D.ξ j (g * h) = D.ξ j g * D.ξ j h := by
  rw [D.ξ_mul hg (D.K1_le_K hh), D.act_K1 hh]
@[simp] theorem ξ_one (j) : D.ξ j 1 = 1 := by simpa using D.ξ_mul_K1 (one_mem _) (one_mem _) j
theorem ξ_conj (hg : g ∈ D.K) (hh : h ∈ D.K1) (j) : D.ξ (D.act g j) (g * h * g⁻¹) = D.ξ j h := by
  have e := D.ξ_mul (D.conj_mem_K (D.K_le_F hg) (D.K1_le_K hh)) hg j
  rw [inv_mul_cancel_right, D.ξ_mul_K1 hg hh, mul_comm] at e
  exact (mul_right_cancel e).symm

def ξHom (j : ZMod p) : (D.K1 : Subgroup (𝔾 p)) →ₜ* D.W where
  toFun g := D.ξ j g
  map_one' := D.ξ_one j
  map_mul' g h := D.ξ_mul_K1 (D.K1_le_K g.2) h.2 j
  continuous_toFun := (D.ξ_continuousOn j).comp_continuous continuous_subtype_val fun g => D.K1_le_K g.2

def conjGaloisGroupK (g : 𝔾 p) (hg : g ∈ D.F) : D.GK →ₜ* D.GK where
  toFun x := ⟨g * x * g⁻¹, D.conj_mem_K hg x.2⟩
  map_one' := by simp
  map_mul' _ _ := by ext; simp
  continuous_toFun := by fun_prop
def cK : D.GK →ₜ* D.GK := D.conjGaloisGroupK D.c D.c_mem_F
def σK : D.GK := ⟨D.σ, D.σ_mem_K⟩
@[simp] theorem coe_conjGaloisGroupK (hg : g ∈ D.F) (x : D.GK) : (D.conjGaloisGroupK g hg x : 𝔾 p) = g * x * g⁻¹ := rfl
@[simp] theorem coe_conj_complexConjugation (x : D.GK) : (D.cK x : 𝔾 p) = D.c * x * D.c⁻¹ := rfl
@[simp] theorem coe_σK : (D.σK : 𝔾 p) = D.σ := rfl

end Setting
end ArtinSoluble.R
