import Gln.AnabelianGeometry.CoveringTowers.Exact.Irreducible.Dichotomy
import Gln.AnabelianGeometry.CoveringTowers.Exact.Irreducible.Thin

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact

open Filter Matrix Module

variable {p g n : ℕ} [Fact p.Prime] {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G}
  {Φ : Extension (SurfaceGroup p g) G}

namespace Irreducibility

section DualIsContragredient

variable {Q Q' : Type} [Group Q] [Group Q'] {θ : Q →* Matrix (Fin n) (Fin n) (PadicAlgCl p)}
  {θ' : Q' →* Matrix (Fin n) (Fin n) (PadicAlgCl p)}

theorem contragredient_eq_one {x : Q} (h : θ x = 1) : contragredient θ x = 1 :=
  transpose_eq_one.2 (θ.ker.inv_mem h)

theorem contragredient_eq_smul {x : Q} {y : Q'} {a : PadicAlgCl p} (ha : a ≠ 0) (h : θ x = a • θ' y) :
    contragredient θ x = a⁻¹ • contragredient θ' y := by
  refine congrArg transpose (left_inv_eq_right_inv (a := θ x) (c := a⁻¹ • θ' y⁻¹) ?_ ?_)
  · rw [← map_mul, inv_mul_cancel, map_one]
  · rw [h, smul_mul_smul_comm, ← map_mul, mul_inv_cancel, map_one, mul_inv_cancel₀ ha, one_smul]

end DualIsContragredient

variable {V₀ : derived Φ.kernel 1 →* Matrix (Fin n) (Fin n) (PadicAlgCl p)}
  {ψ : derived Φ.kernel 1 →ₜ* Multiplicative ℤ_[p]} {m : ℕ} {D : RootTwist V₀ ψ m}
  {S S' : Finset (DualModule Φ)} {L : Subgroup Φ.group} {σ : L →* Matrix (Fin n) (Fin n) (PadicAlgCl p)}

variable (D) in
def dualTwist : RootTwist (contragredient V₀) ψ m where
  root := D.root⁻¹
  isPrimitiveRoot := D.isPrimitiveRoot.inv
  level := D.level
  isOpenIn := D.isOpenIn
  rep := contragredient D.rep
  rep_level x hx := contragredient_eq_one (D.rep_level x hx)
  rep_derived x := by
    rw [inv_pow]
    exact contragredient_eq_smul (pow_ne_zero _ (D.isPrimitiveRoot.ne_zero (NeZero.ne _))) (D.rep_derived x)

theorem isDeepTwist_contragredient (hσ : D.IsDeepTwist S σ) :
    (dualTwist D).IsDeepTwist S (contragredient σ) := by
  obtain ⟨h₁, h₂, η, hη, hσ⟩ := hσ
  refine ⟨h₁, h₂, η, hη, fun x => ?_⟩
  rw [contragredient_eq_smul (pow_ne_zero _ (pow_ne_zero _ (D.isPrimitiveRoot.ne_zero (NeZero.ne _))))
    (hσ x), ← inv_pow, ← inv_pow]
  rfl

theorem isDeepTwist_of_subset (hσ : D.IsDeepTwist S σ) (hS : S' ⊆ S) : D.IsDeepTwist S' σ :=
  let ⟨h₁, h₂, η, hη, hσ⟩ := hσ
  ⟨h₁, h₂, η, hη.mono hS, hσ⟩

theorem eventually_le_coboundarySpace_or (h : Setting ρ Φ)
    (hV : IsOpen (V₀.ker : Set (derived Φ.kernel 1)))
    (hs : Submodule.span (PadicAlgCl p) (Set.range V₀) = ⊤) :
    ∀ᶠ S₀ in atTop, ∀ ψ, Avoids ψ S₀ → ∀ᶠ m in atTop, ∀ D : RootTwist V₀ ψ m, ∃ b : ℕ, ∀ᶠ S in atTop,
      ∀ (L : Subgroup Φ.group) (σ : L →* Matrix (Fin n) (Fin n) (PadicAlgCl p)), D.IsDeepTwist S σ →
        ∀ Z, IsStableSpace (magnusCentralizer D.level) σ Z → Z ≤ coboundarySpace σ ∨
          finrank (PadicAlgCl p) (cocycleSpace σ) ≤ finrank (PadicAlgCl p) Z + b := by
  obtain ⟨S₁, h₁⟩ := dichotomyStep h hV hs
  obtain ⟨S₂, h₂⟩ := thinStep h hV
  filter_upwards [eventually_ge_atTop S₁, eventually_ge_atTop S₂] with S₀ hS₁ hS₂ ψ hψ
  filter_upwards [h₁ ψ fun s hs => hψ s (hS₁ hs), h₂ ψ fun s hs => hψ s (hS₂ hs)] with m h₁ h₂ D
  obtain ⟨b, S₁, h₁⟩ := h₁ D
  obtain ⟨S₂, h₂⟩ := h₂ D b
  use b
  filter_upwards [eventually_ge_atTop S₁, eventually_ge_atTop S₂] with S hS₁ hS₂ L σ hσ Z hZ
  exact (h₁ L σ (isDeepTwist_of_subset hσ hS₁) Z hZ).imp_left fun hb z hz =>
    mem_coboundarySpace.2 (h₂ L σ (isDeepTwist_of_subset hσ hS₂) Z hZ hb z hz)

end Irreducibility

open Irreducibility

theorem irreducibleStep (h : Setting ρ Φ) : IrreducibleStep Φ := by
  intro n V₀ hn hV hs
  have hg : 1 ≤ g := one_le_two.trans h.two_le
  have hV' : IsOpen ((contragredient V₀).ker : Set (derived Φ.kernel 1)) :=
    Subgroup.isOpen_mono (fun _ => contragredient_eq_one) hV
  obtain ⟨S₀, h₁, h₂⟩ := ((eventually_le_coboundarySpace_or h hV hs).and
    (eventually_le_coboundarySpace_or h hV' (span_range_contragredient hs))).exists
  refine ⟨S₀, fun ψ hψ => ?_⟩
  filter_upwards [h₁ ψ hψ, h₂ ψ hψ] with m h₁ h₂ D
  obtain ⟨b, h₁⟩ := h₁ D
  obtain ⟨b', h₂⟩ := h₂ (dualTwist D)
  obtain ⟨S₁, hS₁⟩ := exists_isDeep_le_relIndex Φ h.two_le (n + b + b' + 1)
  obtain ⟨S, h₁, h₂, hS⟩ := (h₁.and (h₂.and (eventually_ge_atTop S₁))).exists
  refine ⟨S, fun L σ hσ Z hZ => (h₁ L σ hσ Z hZ).imp (fun h z hz => mem_coboundarySpace.1 (h hz))
    fun hb => ?_⟩
  obtain ⟨_, -, η, hη, -⟩ := id hσ
  have hσ' := isDeepTwist_contragredient hσ
  obtain ⟨Z', hZ', hdim⟩ := hZ.exists_contragredient hg hη.isOpenIn (isOpen_ker_of_isDeepTwist hσ)
    fun c => apply_conj_of_isDeepTwist hσ
  rcases h₂ L _ hσ' Z' hZ' with hle | hb'
  · have := finiteDimensional_cocycleSpace hg hη.isOpenIn σ
    have : Module.Finite (PadicAlgCl p) (coboundarySpace (contragredient σ)) := Module.Finite.range _
    have := Submodule.finrank_mono hle
    exact (Submodule.eq_of_le_of_finrank_le (S₂ := cocycleSpace σ) hZ.isCocycle (by omega)).ge
  · have := (hS₁ L _ (hη.mono hS)).trans
      (le_finrank_cocycleSpace h.two_le hη.isOpenIn (isOpen_ker_of_isDeepTwist hσ') hn)
    have : finrank (PadicAlgCl p) (coboundarySpace (contragredient σ)) ≤ n :=
      (LinearMap.finrank_range_le _).trans (by simp)
    omega

end MainClauses.AnabelianReciprocity.Tower.Exact
