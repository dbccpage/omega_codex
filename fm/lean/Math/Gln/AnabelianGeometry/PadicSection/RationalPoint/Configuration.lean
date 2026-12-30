import Gln.AnabelianGeometry.PadicSection.Basic.Places
import Gln.AnabelianGeometry.PadicSection.RationalPoint.ConfigurationField
import Gln.AnabelianGeometry.PadicSection.RationalPoint.ConfigurationPuncture
import Gln.AnabelianGeometry.PadicSection.RationalPoint.CurveGroupProper
import Gln.AnabelianGeometry.PadicSection.RationalPoint.CurveGroupWeights

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Point
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.CuspidalExtension
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ResiduesAndForms.C.Res (Place)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (gen)
open AbsoluteGrothendieck.CurveSurfaceGroup (Grp Ine)
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open scoped Pointwise

namespace Config
variable {p : ℕ} [Fact p.Prime] {M Ω L : Type} [Field M] [Algebra (RatFunc (Qb p)) M]
  [FiniteDimensional (RatFunc (Qb p)) M] [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
  [Field Ω] [Algebra M Ω] [IsAlgClosure M Ω] [Field L] [Algebra L M] [Algebra L Ω]
  [IsScalarTower L M Ω] [IsGalois L Ω] [Normal L M] {res : (Ω ≃ₐ[L] Ω) →* padicAbsGaloisGroup p}
  {Γ : Subgroup (padicAbsGaloisGroup p)} [Pf Γ] {Δ E P E₂ : Type} [Group Δ] [TopologicalSpace Δ] [Pf Δ] [Group E]
  [TopologicalSpace E] [Pf E] [Group P] [TopologicalSpace P] [Pf P] [Group E₂] [TopologicalSpace E₂]
  [Pf E₂] (h : IsModel M res) (hp : p ≠ 2) (hg : 2 ≤ gen (Qb p) M)
  {N : Mx (cyclotomic Γ) (gen (Qb p) M) 0 Δ E} (U : AddedCusp N (MonoidHom.id E) P E₂)
  {i : (Ω ≃ₐ[L] Ω) →* E} {π : (Ω ≃ₐ[M] Ω) →* Δ} (hc : Continuous i)
  (hres : ∀ γ, (N.π (i γ)).1 = res γ) (hπ : Grp p (∅ : Finset (Place (Qb p) M)) π)
  (hi : ∀ δ, i (δ.restrictScalars L) = N.j (π δ)) {η : Place (Qb p) M} {O : ValuationSubring Ω}
  (hO : O.comap (algebraMap M Ω) = η.1)
include h hg hc hres hπ hi hO

theorem IsModel.exists_fibre (hη : ∀ γ : Ω ≃ₐ[L] Ω, FixesPlace γ η) :
    ∃ (Θ : (Ω ≃ₐ[L] Ω) →* E₂) (π' : (Ω ≃ₐ[M] Ω) →* P), Continuous Θ ∧
      Θ.range = ((MulAction.stabilizer (Ω ≃ₐ[L] Ω) O).map i).comap U.N.π.toMonoidHom ∧
      Grp p {η} π' ∧ (∀ δ, Θ (δ.restrictScalars L) = U.N.j (π' δ)) ∧ (∀ γ, U.f (Θ γ) = i γ) ∧
      ∃ ν, Ine η O ν ∧ π' ν ≠ 1 := by
  have hχ (γ) : cyclotomic Γ (N.π (i γ)) = padicCyclotomicChar (res γ) := congrArg padicCyclotomicChar (hres γ)
  have : IsGroupOf (C := h.fields) N π i := ⟨hg, rfl, hc, fun γ => (hχ γ).trans (h.cyclotomic_eq γ),
    fun γ => by rw [Subtype.ext_iff, hres]; exact h.eq_one_iff γ, hπ, hi⟩
  exact this.exists_fibre hO hη U (continuous_cyclotomic Γ)
    (h.exists_not_isOfFinOrder.imp fun γ => by rw [hχ]; exact id)

include hp in
theorem IsModel.isHodgeTateOver_decomposition :
    IsHodgeTateOver U ((MulAction.stabilizer (Ω ≃ₐ[L] Ω) O).map i) := by
  obtain ⟨L', _, _, _, _, _, _, ρ, ρc, hρ, h', hrange⟩ := h.exists_baseChange η
  have hη (γ : Ω ≃ₐ[L'] Ω) : FixesPlace γ η := fun z z' e =>
    (hrange _).1 ⟨γ, rfl⟩ z z' ((hρ γ _).trans e)
  obtain ⟨Θ, π', Θc, Θr, hπ', Θj, Θf, -⟩ := h'.exists_fibre hg U (i := i.comp ρ) (hc.comp ρc)
    (fun γ => hres _) hπ (fun δ => (congrArg i (AlgEquiv.ext (hρ _))).trans (hi δ)) hO hη
  have hcomap : (MulAction.stabilizer (Ω ≃ₐ[L] Ω) O).comap ρ = MulAction.stabilizer _ O := by
    ext γ
    simp only [Subgroup.mem_comap, MulAction.mem_stabilizer_iff, smul_eq_self_iff, hρ]
  rw [← Subgroup.map_map, ← hcomap, Subgroup.map_comap_eq_self fun γ hγ =>
    (hrange γ).2 (carriesPlace_self_of_stabilises (C := h.fields) hO (smul_eq_self_iff.1 hγ))] at Θr
  exact h'.isHodgeTateOver hp hg U hη Θc Θr
    (fun γ => (congrArg Subtype.val (U.base _)).symm.trans (by rw [Θf]; exact hres _)) hπ' Θj

end Config

open Config in
theorem configurationStep : ConfigurationStep := by
  intro p _ X B hp
  obtain ⟨M, _, _, _, _, _, _, _, _, _, _, h, hg, hplace, hkernel⟩ := exists_isModel B
  have := profinite_of_isOpen B.isOpen
  obtain ⟨Δ, E, _, _, _, _, _, _, N, i, π, hc, hs, hres, hπ, hi, P, E₂, _, _, _, _, _, _, ⟨U⟩⟩ :=
    h.exists_extension hp hg (Γ := B.Γ) (by
      rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2 B.surjective, ← MonoidHom.range_eq_map,
        Subgroup.range_subtype])
  have hgeometric {σ} (e : i σ = 1) : ∃ δ : X.Ω ≃ₐ[M] X.Ω, δ.restrictScalars X.F = σ :=
    (h.eq_one_iff σ).1 (by rw [← hres, e, map_one]; rfl)
  have hker : i.ker = proKernel X ∅ := by
    ext σ
    simp only [hkernel ∅ ∅ (by simp), ← hπ.2.2, ← map_eq_one_iff _ N.inj, ← hi]
    refine ⟨fun e => ?_, fun ⟨δ, e, hδ⟩ => hδ ▸ e⟩
    obtain ⟨δ, rfl⟩ := hgeometric e
    exact ⟨δ, e, rfl⟩
  refine ⟨{ Δ, E, g := _, two_le := hg, M := N, proj := i, continuous := hc, surjective := hs,
            ker := hker, π_proj := fun σ => Subtype.ext (hres σ) },
    h.noNode hp hg N hc hs hres hπ hi,
    ⟨{ P, E₂, U, isHodgeTateOver := fun w hw => ?_, fibre := fun w hw hrational => ?_ }⟩⟩ <;>
    obtain ⟨η, hO⟩ := hplace w hw
  · exact h.isHodgeTateOver_decomposition hp hg U hc hres hπ hi hO
  have hη (σ : X.Galois) : FixesPlace σ η := fun z z' e => by
    obtain ⟨τ, hτ, hστ⟩ := hrational (B.res σ)
    obtain ⟨δ, hδ⟩ := (h.eq_one_iff (σ⁻¹ * τ)).1 (by simp [hστ])
    refine carriesPlace_self_of_stabilises (C := h.fields) hO (smul_eq_self_iff.1 hτ) z z' ?_
    rw [← eq_inv_mul_iff_mul_eq.1 hδ]
    exact (congrArg σ (δ.commutes z)).trans e
  have hfibre (w' : ValuationSubring X.Ω) (η' : Place (Qb p) M)
      (hO' : w'.comap (algebraMap M X.Ω) = η'.1) : w' ∈ X.fibre ⊥ w ↔ η' ∈ ({η} : Finset _) := by
    rw [Finset.mem_singleton]
    constructor
    · intro hw'
      obtain ⟨σ, -, rfl⟩ := Curve.mem_fibre_iff_smul.1 hw'
      refine puncturedCurve_Tr_unique (C := h.fields) (fun z z' e => ?_) (hη σ)
      rw [← hO, ← hO']
      exact (Curve.apply_mem_smul (σ := σ)).symm.trans (congrArg (· ∈ σ • w) e).to_iff
    · rintro rfl f hf
      obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.1 hf
      rw [IsScalarTower.algebraMap_apply X.F M X.Ω]
      exact SetLike.ext_iff.1 (hO'.trans hO.symm) _
  obtain ⟨Θ, π', Θc, Θr, hπ', Θj, Θf, ν, hν, hne⟩ := h.exists_fibre hg U hc hres hπ hi hO hη
  refine ⟨Θ, Θc, Θr, ?_, Θf, ν.restrictScalars X.F, (Curve.inertial_iff hw).2
    ⟨smul_eq_self_iff.2 hν.2, B.ker.le (Subtype.ext ((h.eq_one_iff _).2 ⟨ν, rfl⟩))⟩, ?_⟩
  · ext σ
    simp only [hkernel _ _ hfibre, ← hπ'.2.2, ← map_eq_one_iff _ U.N.inj, ← Θj]
    refine ⟨fun e : Θ σ = 1 => ?_, fun ⟨δ, e, hδ⟩ => hδ ▸ e⟩
    obtain ⟨δ, rfl⟩ := hgeometric (σ := σ) (by rw [← Θf, e, map_one])
    exact ⟨δ, e, rfl⟩
  · rwa [Θj, Ne, map_eq_one_iff _ U.N.inj]

end MainClauses.AnabelianReciprocity.PadicSection.Point
