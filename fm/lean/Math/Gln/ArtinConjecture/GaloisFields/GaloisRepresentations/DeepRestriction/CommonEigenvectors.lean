import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Complex.Basic
set_option autoImplicit false
noncomputable section
open Matrix
namespace ArtinGaloisProofs.deepRes

variable {n : ℕ} {ι : Type} (D : ι → Fin n → ℂ)

def Eig (u : Fin n → ℂ) : Prop := u ≠ 0 ∧ ∃ b, u b ≠ 0 ∧ ∀ w c, u c ≠ 0 → D w c = D w b

def Inv (T : Submodule ℂ (Fin n → ℂ)) : Prop := ∀ w, ∀ u ∈ T, (fun c => D w c * u c) ∈ T

theorem exists_eig (T : Submodule ℂ (Fin n → ℂ)) (hT : Inv D T) (hne : T ≠ ⊥) : ∃ u ∈ T, Eig D u := by
  classical
  have hex : ∃ k, ∃ u ∈ T, u ≠ 0 ∧ (Finset.univ.filter fun c => u c ≠ 0).card = k := by
    obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨_, u, hu, hu0, rfl⟩
  obtain ⟨u, hu, hu0, hk⟩ := Nat.find_spec hex
  obtain ⟨b, hb⟩ : ∃ b, u b ≠ 0 := by
    by_contra h
    push Not at h
    exact hu0 (funext h)
  refine ⟨u, hu, hu0, b, hb, fun w c hc => ?_⟩
  by_contra hne'
  let u' : Fin n → ℂ := (fun c => D w c * u c) - D w b • u
  have hu' : u' ∈ T := T.sub_mem (hT w u hu) (T.smul_mem _ hu)
  have hu'0 : u' ≠ 0 := by
    intro h
    have := congrFun h c
    simp only [u', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    exact hne' (mul_right_cancel₀ hc (sub_eq_zero.1 this))
  have hsub : (Finset.univ.filter fun c => u' c ≠ 0) ⊆ (Finset.univ.filter fun c => u c ≠ 0).erase b := by
    intro c' hc'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hc' ⊢
    refine ⟨?_, ?_⟩
    · rintro rfl
      exact hc' (by simp [u'])
    · intro h0
      exact hc' (by simp [u', h0])
  have hpos : 0 < Nat.find hex := by
    rw [← hk]
    exact Finset.card_pos.2 ⟨b, by simpa using hb⟩
  have hlt : (Finset.univ.filter fun c => u' c ≠ 0).card < Nat.find hex := by
    calc _ ≤ _ := Finset.card_le_card hsub
      _ < _ := by
        rw [Finset.card_erase_of_mem (by simpa using hb), hk]
        omega
  exact Nat.find_min hex hlt ⟨u', hu', hu'0, rfl⟩

theorem le_span_eig (T : Submodule ℂ (Fin n → ℂ)) (hT : Inv D T) :
    T ≤ Submodule.span ℂ {u | u ∈ T ∧ Eig D u} := by
  classical
  induction hk : Module.finrank ℂ T using Nat.strong_induction_on generalizing T with
  | _ k ih =>
  by_cases hne : T = ⊥
  · simp [hne]
  obtain ⟨u, hu, hu0, b, hb, hub⟩ := exists_eig D T hT hne
  let T' : Submodule ℂ (Fin n → ℂ) := T ⊓ LinearMap.ker (LinearMap.proj b)
  have hT' : Inv D T' := by
    intro w x hx
    refine ⟨hT w x hx.1, ?_⟩
    have h2 : x b = 0 := hx.2
    show (LinearMap.proj b : (Fin n → ℂ) →ₗ[ℂ] ℂ) (fun c => D w c * x c) = 0
    simp [h2]
  have hlt : T' < T := by
    refine lt_of_le_of_ne inf_le_left fun h => ?_
    have h3 : u ∈ T' := h ▸ hu
    exact hb (by simpa using h3.2)
  have hrk : Module.finrank ℂ T' < k := hk ▸ Submodule.finrank_lt_finrank_of_lt hlt
  have ih' := ih _ hrk T' hT' rfl
  intro x hx
  have hx' : x - (x b / u b) • u ∈ T' := by
    refine ⟨T.sub_mem hx (T.smul_mem _ hu), ?_⟩
    show (LinearMap.proj b : (Fin n → ℂ) →ₗ[ℂ] ℂ) (x - (x b / u b) • u) = 0
    simp only [LinearMap.proj_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [div_mul_cancel₀ _ hb, sub_self]
  have hmono : Submodule.span ℂ {u | u ∈ T' ∧ Eig D u} ≤ Submodule.span ℂ {u | u ∈ T ∧ Eig D u} :=
    Submodule.span_mono fun y hy => ⟨hy.1.1, hy.2⟩
  have h1 := hmono (ih' hx')
  have h2 : u ∈ Submodule.span ℂ {u | u ∈ T ∧ Eig D u} := Submodule.subset_span ⟨hu, hu0, b, hb, hub⟩
  have hx2 : x = (x - (x b / u b) • u) + (x b / u b) • u := by abel
  rw [hx2]
  exact Submodule.add_mem _ h1 (Submodule.smul_mem _ _ h2)

theorem span_eig {m : ℕ} (A : Matrix (Fin n) (Fin m) ℂ) (hA : Function.Injective A.mulVecLin) (κ : ι → ℂ)
    (hκ : ∀ w, κ w ≠ 0) (Vρ : ι → Matrix (Fin m) (Fin m) ℂ) (h : ∀ w, diagonal (D w) * A = κ w • (A * Vρ w)) :
    Submodule.span ℂ {v : Fin m → ℂ | v ≠ 0 ∧ ∃ b, ∀ w, Vρ w *ᵥ v = ((κ w)⁻¹ * D w b) • v} = ⊤ := by
  have hv : ∀ w v, A *ᵥ (Vρ w *ᵥ v) = (κ w)⁻¹ • (fun c => D w c * (A *ᵥ v) c) := by
    intro w v
    have h1 := congrArg (· *ᵥ v) (h w)
    rw [← mulVec_mulVec, smul_mulVec, ← mulVec_mulVec] at h1
    have h2 : (fun c => D w c * (A *ᵥ v) c) = κ w • (A *ᵥ (Vρ w *ᵥ v)) := by
      rw [← h1]
      ext c
      simp [mulVec_diagonal]
    rw [h2, smul_smul, inv_mul_cancel₀ (hκ w), one_smul]
  let T := LinearMap.range A.mulVecLin
  have hT : Inv D T := by
    rintro w _ ⟨v, rfl⟩
    refine ⟨κ w • (Vρ w *ᵥ v), ?_⟩
    simp only [mulVecLin_apply, mulVec_smul, hv, smul_smul, mul_inv_cancel₀ (hκ w), one_smul]
  have hle := le_span_eig D T hT
  have hS : {u | u ∈ T ∧ Eig D u} = A.mulVecLin '' {v | Eig D (A *ᵥ v)} := by
    ext u
    constructor
    · rintro ⟨⟨v, rfl⟩, he⟩
      exact ⟨v, he, rfl⟩
    · rintro ⟨v, he, rfl⟩
      exact ⟨⟨v, rfl⟩, he⟩
  rw [hS, Submodule.span_image] at hle
  have htop : Submodule.span ℂ {v | Eig D (A *ᵥ v)} = ⊤ := by
    rw [eq_top_iff]
    intro v _
    obtain ⟨v', hv', he⟩ := hle ⟨v, rfl⟩
    rwa [hA he] at hv'
  rw [eq_top_iff, ← htop]
  apply Submodule.span_mono
  rintro v ⟨hv0, b, hb, hub⟩
  refine ⟨fun h0 => hv0 (by simp [h0]), b, fun w => hA ?_⟩
  simp only [mulVecLin_apply]
  rw [hv, mulVec_smul]
  ext c
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases hc : (A *ᵥ v) c = 0
  · simp [hc]
  · rw [hub w c hc]
    ring

end ArtinGaloisProofs.deepRes
