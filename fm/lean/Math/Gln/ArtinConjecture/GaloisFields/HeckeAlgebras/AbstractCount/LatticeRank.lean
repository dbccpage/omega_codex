import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.AbstractCount.PadicRankBound
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
open AutomorphyLiftingStatement LocalLiftingRing
noncomputable section
namespace ArtinGaloisProofs.B3abs
variable {p : ℕ} [Fact p.Prime] {E : Cf p} {Λ : Type} [AddCommGroup Λ] [Module (OE E) Λ] [Module.Finite (OE E) Λ]
  {X κ : Type} (Ψ : Λ →ₗ[OE E] (X → κ → Ql p)) (hΨ : Function.Injective Ψ)
include hΨ

theorem tf : Module.IsTorsionFree (OE E) Λ := ⟨fun o ho x y h => hΨ (by
  have h1 := congrArg Ψ h
  simp only [map_smul, Subring.smul_def] at h1
  exact smul_right_injective _ (fun h0 : (o : Ql p) = 0 => ho.ne_zero (Subtype.ext h0)) h1)⟩

theorem rank_pos (fd : FiniteDimensional ℚ_[p] E) (L : Submodule (OE E) Λ) {x : Λ} (hx : x ∈ L) (h0 : x ≠ 0) :
    0 < Module.finrank (OE E) L := by
  haveI := tf Ψ hΨ
  haveI : IsNoetherianRing (OE E) := noethO fd
  haveI : Module.Finite (OE E) L := Module.Finite.iff_fg.2 (IsNoetherian.noetherian L)
  haveI : Nontrivial L := ⟨⟨⟨x, hx⟩, 0, fun h => h0 (congrArg Subtype.val h)⟩⟩
  exact Module.finrank_pos

theorem rank_le (fd : FiniteDimensional ℚ_[p] E) (hint : ∀ x a i, Ψ x a i ∈ OE E)
    (W : Submodule (Ql p) (X → κ → Ql p)) [FiniteDimensional (Ql p) W] (L : Submodule (OE E) Λ)
    (hL : ∀ x ∈ L, Ψ x ∈ W) : Module.finrank (OE E) L ≤ Module.finrank (Ql p) W := by
  haveI := tf Ψ hΨ
  haveI : IsNoetherianRing (OE E) := noethO fd
  haveI : IsPrincipalIdealRing (OE E) := isPrincipalIdealRing_OE E fd
  haveI : Module.Finite (OE E) L := Module.Finite.iff_fg.2 (IsNoetherian.noetherian L)
  haveI : Module.Free (OE E) L := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis (OE E) L
  let v : Module.Free.ChooseBasisIndex (OE E) L → X × κ → Ql p := fun j z => Ψ (b j : Λ) z.1 z.2
  have hv : LinearIndependent (Ql p) v := by
    refine indep v (fun j z => hint _ _ _) (Fintype.linearIndependent_iff.2 fun a ha => ?_)
    refine Fintype.linearIndependent_iff.1 b.linearIndependent a (Subtype.ext (hΨ ?_))
    funext x i
    have := congrFun ha (x, i)
    simpa [v, map_sum, Subring.smul_def] using this
  let w : Module.Free.ChooseBasisIndex (OE E) L → W := fun j => ⟨Ψ (b j : Λ), hL _ (b j).2⟩
  have hw : LinearIndependent (Ql p) w := Fintype.linearIndependent_iff.2 fun a ha =>
    Fintype.linearIndependent_iff.1 hv a (by
      funext z
      have h1 := congrFun (congrFun (congrArg Subtype.val ha) z.1) z.2
      simpa [v, w] using h1)
  rw [Module.finrank_eq_card_chooseBasisIndex]
  exact hw.fintype_card_le_finrank

end ArtinGaloisProofs.B3abs
