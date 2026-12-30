import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.PadicCharacterModule.Defs

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section
namespace ArtinGaloisProofs.B3axis

variable {p : ℕ} [hp : Fact p.Prime] {Γ : Type} [Group Γ] [TopologicalSpace Γ]
variable {H : Subgroup Γ} {c : Γ} {Z : Set Γ}

def E (N : Subgroup Γ) (H : Subgroup Γ) (c : Γ) (Z : Set Γ) : Lam p H c Z →ₗ[ℤ_[p]] (Γ ⧸ N → ℤ_[p]) where
  toFun l q := (l : Γ → ℤ_[p]) q.out
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem dvd_key (N : Subgroup Γ) (hNH : N ≤ H) (hN : ∀ l ∈ Lam p H c Z, ∀ n ∈ N, (p : ℤ_[p]) ∣ l n) :
    ∀ k : ℕ, ∀ l ∈ Lam p H c Z, (∀ q : Γ ⧸ N, l q.out = 0) → ∀ h ∈ H, (p : ℤ_[p]) ^ k ∣ l h := by
  intro k
  induction k with
  | zero => intros; simp
  | succ k ih =>
    intro l hl hq h hh
    have hd : ∀ h ∈ H, (p : ℤ_[p]) ∣ l h := by
      intro h hh
      obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul N h
      have e1 := hl.1.hom h hh n (hNH n.2)
      rw [← hn, hq] at e1
      have : l h = -l n := by rw [eq_neg_iff_add_eq_zero, ← e1]
      rw [this]
      exact (hN l hl n n.2).neg_right
    obtain ⟨ν, hν, rfl⟩ := divp hl hd
    have hq' : ∀ q : Γ ⧸ N, ν q.out = 0 := fun q => by
      have := hq q
      simp only [Pi.smul_apply, smul_eq_mul] at this
      exact (mul_eq_zero.1 this).resolve_left p_ne_zero
    obtain ⟨m, hm⟩ := ih ν hν hq' h hh
    exact ⟨m, by simp only [Pi.smul_apply, smul_eq_mul, hm, pow_succ]; ring⟩

theorem E_inj (N : Subgroup Γ) (hNH : N ≤ H) (hN : ∀ l ∈ Lam p H c Z, ∀ n ∈ N, (p : ℤ_[p]) ∣ l n) :
    Function.Injective (E (p := p) N H c Z) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨l, hl⟩ h0
  have hq : ∀ q : Γ ⧸ N, l q.out = 0 := fun q => congrFun h0 q
  apply Subtype.ext
  exact ext_H hl (Submodule.zero_mem _) fun h hh =>
    eq_zero_of_dvd_all fun k => dvd_key N hNH hN k l hl hq h hh

theorem fin_Lam (N : Subgroup Γ) [Finite (Γ ⧸ N)] (hNH : N ≤ H)
    (hN : ∀ l ∈ Lam p H c Z, ∀ n ∈ N, (p : ℤ_[p]) ∣ l n) : Module.Finite ℤ_[p] (Lam p H c Z) := by
  haveI := isNoetherian_of_injective (E (p := p) N H c Z) (E_inj N hNH hN)
  infer_instance

end ArtinGaloisProofs.B3axis
