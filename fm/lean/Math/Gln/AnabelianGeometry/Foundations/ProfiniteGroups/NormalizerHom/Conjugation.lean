import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.SumsOfLinearCharacters.Statements
import Gln.AnabelianGeometry.Foundations.GroupTheory.MultisetsOfHomomorphisms.Uniqueness

namespace PadicSections
namespace G

def normalizerConj {G' : Type} [Group G'] (P : Subgroup G') (s : Subgroup.normalizer (P : Set G')) :
    P →* P where
  toFun y := ⟨(s : G') * y * (s : G')⁻¹, (Subgroup.mem_normalizer_iff.1 s.2 y).1 y.2⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [mul_assoc]

theorem normalizerConj_apply {G' : Type} [Group G'] (P : Subgroup G')
    (s : Subgroup.normalizer (P : Set G')) (y : P) :
    ((normalizerConj P s y : P) : G') = (s : G') * y * (s : G')⁻¹ := rfl

theorem exists_conj_mover_of_normalizer {G' Γ A : Type} [Group G'] [Group Γ] {r : ℕ} (hr : r.Prime)
    [AddCommGroup A] [Module (ZMod r) A] (P W : Subgroup G') [W.Normal] (hWi : W.relIndex P ≠ 0)
    (ρ : Γ →* (A ≃ₗ[ZMod r] A)) (ka : P →* Multiplicative A)
    (hW : ∀ y : P, (y : G') ∈ W → ka y = 1) (hcard : Nat.card Γ < r) (hfin : Finite Γ)
    (s : Subgroup.normalizer (P : Set G'))
    (horb : ∀ y : P, ∃ γ : Γ,
      Multiplicative.toAdd (ka (normalizerConj P s y)) = ρ γ (Multiplicative.toAdd (ka y))) :
    ∃ γ : Γ, ∀ y : P,
      Multiplicative.toAdd (ka (normalizerConj P s y)) = ρ γ (Multiplicative.toAdd (ka y)) := by
  classical
  have : (W.subgroupOf P).FiniteIndex := ⟨hWi⟩
  let _ : Fintype (P ⧸ W.subgroupOf P) := Fintype.ofFinite _
  set n := Nat.card Γ
  let eqv : Fin n ≃ Γ := (Finite.equivFin Γ).symm
  have h1 : W.subgroupOf P ≤ ka.ker := fun y hy => hW y hy
  have h2 : W.subgroupOf P ≤ (ka.comp (normalizerConj P s)).ker := by
    intro y hy
    apply hW
    rw [normalizerConj_apply]
    exact ‹W.Normal›.conj_mem _ hy _
  let kab := QuotientGroup.lift (W.subgroupOf P) ka h1
  let kib := QuotientGroup.lift (W.subgroupOf P) (ka.comp (normalizerConj P s)) h2
  let fam : Fin n → (P ⧸ W.subgroupOf P →* Multiplicative A) := fun i =>
    (AddMonoidHom.toMultiplicative (ρ (eqv i)).toLinearMap.toAddMonoidHom).comp kab
  obtain ⟨i, hi⟩ := homEqOfValuesAmongHoms_holds r n (P ⧸ W.subgroupOf P) A hr hcard fam kib (by
    intro y
    induction y using QuotientGroup.induction_on with
    | H y =>
      obtain ⟨γ, hγ⟩ := horb y
      refine ⟨eqv.symm γ, ?_⟩
      simp only [kib, fam, kab, QuotientGroup.lift_mk, MonoidHom.comp_apply,
        Equiv.apply_symm_apply]
      apply Multiplicative.toAdd.injective
      rw [hγ]
      rfl)
  refine ⟨eqv i, fun y => ?_⟩
  have := congrArg (fun f => Multiplicative.toAdd (f (QuotientGroup.mk y))) hi
  simpa [kib, fam, kab] using this

theorem normalizerConj_mul {G' : Type} [Group G'] (P : Subgroup G')
    (a b : Subgroup.normalizer (P : Set G')) (y : P) :
    normalizerConj P (a * b) y = normalizerConj P a (normalizerConj P b y) := by
  ext; simp [normalizerConj_apply, mul_assoc]

theorem exists_hom_normalizerConj_equivariant {G' Γ A : Type} [Group G'] [Group Γ] {r : ℕ} (hr : r.Prime)
    [AddCommGroup A] [Module (ZMod r) A] [Finite A] (P W : Subgroup G') [W.Normal]
    (hWi : W.relIndex P ≠ 0) (ρ : Γ →* (A ≃ₗ[ZMod r] A)) (ka : P →* Multiplicative A)
    (hW : ∀ y : P, (y : G') ∈ W → ka y = 1) (hcard : Nat.card Γ < r)
    (hind : ∃ y₀ : P, LinearIndependent (ZMod r) fun γ : Γ => ρ γ (Multiplicative.toAdd (ka y₀)))
    (horb : ∀ (s : Subgroup.normalizer (P : Set G')) (y : P), ∃ γ : Γ,
      Multiplicative.toAdd (ka (normalizerConj P s y)) = ρ γ (Multiplicative.toAdd (ka y))) :
    ∃ om : Subgroup.normalizer (P : Set G') →* Γ, ∀ (s : Subgroup.normalizer (P : Set G')) (y : P),
      Multiplicative.toAdd (ka (normalizerConj P s y)) = ρ (om s) (Multiplicative.toAdd (ka y)) := by
  have : Fact r.Prime := ⟨hr⟩
  obtain ⟨y₀, hind⟩ := hind
  have hfin : Finite Γ := Finite.of_injective _ hind.injective
  choose f hf using fun s => exists_conj_mover_of_normalizer hr P W hWi ρ ka hW hcard hfin s (horb s)
  have hmul : ∀ (a b : Γ) (v : A), ρ a (ρ b v) = ρ (a * b) v := fun a b v => by
    rw [map_mul]; rfl
  refine ⟨{ toFun := f, map_one' := ?_, map_mul' := ?_ }, hf⟩
  · apply hind.injective
    have h := hf 1 y₀
    have e : normalizerConj P 1 y₀ = y₀ := by ext; simp [normalizerConj_apply]
    rw [e] at h
    simp only [map_one]
    exact h.symm.trans rfl
  · intro a b
    apply hind.injective
    have h := hf (a * b) y₀
    rw [normalizerConj_mul, hf a, hf b, hmul] at h
    exact h.symm

end G
end PadicSections
