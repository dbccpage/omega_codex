import Gln.AnabelianGeometry.CoveringTowers.Cyclic.Defs
import Gln.AnabelianGeometry.CoveringTowers.Cyclic.Intertwiner

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Cyclic.Intertwiner

open Module

variable {S M C : Type} [CommRing S] [IsDomain S] [CharZero S] [IsNoetherianRing S]
  [UniqueFactorizationMonoid S] [AddCommGroup M] [Module S M] [Module.Finite S M] [IsReflexive S M]
  [Group C] {n : ℕ} {s : S} {ρ : C →* End S M} {τ : C → S} {σ : S →+* S}

theorem exists_deck (F : DualFamily M n s) (hs : s ≠ 0) (hM : finrank S M = n) (hn : n ≠ 0)
    (hρ : ∀ c, HasTrace (ρ c) (τ c)) (hτ : HasCoprimeDiscriminants n τ) (hσ : Function.Bijective σ)
    (hστ : ∀ c, σ (τ c) = τ c) :
    ∃ φ : M →ₛₗ[σ] M, Function.Bijective φ ∧ ∀ c v, φ (ρ c v) = ρ c (φ v) := by
  let ρ₁ := MonoidAlgebra.lift S (End S M) C ρ
  let ρ₀ : MonoidAlgebra S C →+* End S M :=
    MonoidAlgebra.liftNCRingHom ((algebraMap S _).comp σ) ρ fun _ _ => Algebra.commutes _ _
  have e₁ (c a) : ρ₁ (.single c a) = a • ρ c := MonoidAlgebra.lift_single ..
  have e₀ (c a) : ρ₀ (.single c a) = σ a • ρ c := MonoidAlgebra.liftNC_single ..
  have spans (π : S) (hπ : ¬ IsUnit π) : ∃ t, ¬ π ∣ t ∧ SpansRankOne t ρ₀ := by
    have h := mt (hτ π) hπ
    simp only [not_forall] at h
    obtain ⟨x, y, h⟩ := h
    choose a ha using fun l u => (Submodule.mem_span_range_iff_exists_fun S).1 <|
      F.det_smul_mem_span hs (x := fun a => ρ (x a)) (y := fun b => ρ (y b))
        (G := .of fun a b => τ (x a * y b)) (fun a b => map_mul ρ _ _ ▸ hρ _) l u
    choose b hb using hσ.2
    exact ⟨_, h, fun l u => ⟨∑ i, .single (x i) (b (a l u i)), by simp [e₀, hb, ha]⟩⟩
  obtain ⟨t, ht, h₀⟩ := spans 0 not_isUnit_zero
  rw [zero_dvd_iff] at ht
  have htr (z) : s * σ (F.trace (ρ₁ z)) = σ s * F.trace (ρ₀ z) := by
    induction z using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, mul_add, hx, hy]
    | single c a => simp only [e₀, e₁, map_smul, F.trace_eq (hρ c), smul_eq_mul, map_mul, hστ]; ring
  obtain ⟨u, hu⟩ := exists_linearIndependent_of_le_finrank hM.ge
  obtain ⟨φ, hφ⟩ := exists_isGenerator (ρ := ρ₁) (σ.isIntegral_of_surjective hσ.2) F
    ((map_ne_zero_iff σ hσ.1).2 hs) (hM ▸ hn) (fun a v => by simp [e₀])
    (fun z hz => by simpa [hz, hs] using htr z) h₀ ht fun a => Fintype.linearIndependent_iff.1 hu _
  exact ⟨φ, hφ.bijective hσ h₀ ht fun π hπ => spans π hπ.irreducible.not_isUnit,
    fun c v => by simpa [e₀, e₁] using hφ.comm (.single c 1) v⟩

end MainClauses.AnabelianReciprocity.Tower.Cyclic.Intertwiner
