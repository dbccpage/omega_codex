import Gln.GaussianModel.ArthurParameters.BaseChange.Defs
import Gln.GaussianModel.ArthurParameters.Spectrum.Ultrapower

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Ramified
open NumberField Filter Topology Change Spectrum
open GaussianFoundations.Ideles (Place)
open scoped InnerProductSpace
variable {Γ H H' : Type} [Group Γ] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H']

variable (H) in
def Ultra : Type := SeparationQuotient (Net H (hyperfilter ℕ))
deriving NormedAddCommGroup, InnerProductSpace ℂ

namespace Ultra

def mk : boundedNets ℕ H →ₗ[ℂ] Ultra H := ⟨⟨SeparationQuotient.mk (X := Net H _), fun _ _ => rfl⟩, fun _ _ => rfl⟩

theorem mk_surjective : Function.Surjective (mk (H := H)) := SeparationQuotient.surjective_mk (X := Net H _)

theorem tendsto_norm (x : boundedNets ℕ H) : Tendsto (‖x.1 ·‖) (hyperfilter ℕ) (𝓝 ‖mk x‖) := Net.tendsto x

theorem tendsto_inner (x y : boundedNets ℕ H) : Tendsto (fun k => ⟪x.1 k, y.1 k⟫_ℂ) (hyperfilter ℕ) (𝓝 ⟪mk x, mk y⟫_ℂ) := (Net.exists_lim x y).choose_spec

theorem mk_eq_zero {x : boundedNets ℕ H} : mk x = 0 ↔ Tendsto x.1 (hyperfilter ℕ) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero, ← norm_eq_zero]
  exact ⟨fun e => e ▸ tendsto_norm x, tendsto_nhds_unique (tendsto_norm x)⟩

@[simps] def onNets (A : H →L[ℂ] H') : boundedNets ℕ H →ₗ[ℂ] boundedNets ℕ H' where
  toFun x := ⟨(A <| x.1 ·), x.2.elim fun _ h => ⟨_, fun k => A.le_opNorm_of_le (h k)⟩⟩
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

theorem exists_map (A : H →L[ℂ] H') : ∃ B : Ultra H →ₗ[ℂ] Ultra H', ∀ x, B (mk x) = mk (onNets A x) := by
  obtain ⟨s, e⟩ := (mk (H := H)).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 mk_surjective)
  refine ⟨mk ∘ₗ onNets A ∘ₗ s, fun x => sub_eq_zero.1 ?_⟩
  have : mk (s (mk x) - x) = 0 := by rw [map_sub, sub_eq_zero]; exact congr($e (mk x))
  simpa using mk_eq_zero (x := onNets A (s (mk x) - x)) |>.2 ((A.continuous.tendsto' 0 0 (map_zero A)).comp (mk_eq_zero.1 this))

def map (A : H →L[ℂ] H') : Ultra H →ₗ[ℂ] Ultra H' := (exists_map A).choose

theorem map_mk (A : H →L[ℂ] H') (x) : map A (mk x) = mk (onNets A x) := (exists_map A).choose_spec x

@[simps] def alg : (H →L[ℂ] H) →ₐ[ℂ] Module.End ℂ (Ultra H) where
  toFun := map
  map_one' := LinearMap.ext (mk_surjective.forall.2 (map_mk 1))
  map_mul' A B := LinearMap.ext (mk_surjective.forall.2 fun x => by simp only [Module.End.mul_apply, map_mk]; rfl)
  map_zero' := LinearMap.ext (mk_surjective.forall.2 (map_mk 0))
  map_add' A B := LinearMap.ext (mk_surjective.forall.2 fun x => by simp only [LinearMap.add_apply, map_mk]; rfl)
  commutes' _ := LinearMap.ext (mk_surjective.forall.2 (map_mk _))

theorem norm_map {A : H →L[ℂ] H'} (h : ∀ x, ‖A x‖ = ‖x‖) : ∀ x, ‖map A x‖ = ‖x‖ := mk_surjective.forall.2 fun x =>
  map_mk A x ▸ tendsto_nhds_unique (by simpa [h] using tendsto_norm (onNets A x)) (tendsto_norm x)

end Ultra

def ultra (π : Γ →* H ≃ₗᵢ[ℂ] H) : Γ →* Ultra H ≃ₗᵢ[ℂ] Ultra H :=
  have mul (g h x) : Ultra.alg (op π (g * h)) x = Ultra.alg (op π g) (Ultra.alg (op π h) x) := by rw [map_mul, map_mul]; rfl
  .mk' (fun g => ⟨⟨Ultra.alg (op π g), Ultra.alg (op π g⁻¹), fun x => (mul ..).symm.trans (by simp [-Ultra.alg_apply]),
    fun x => (mul ..).symm.trans (by simp [-Ultra.alg_apply])⟩, Ultra.norm_map (π g).norm_map⟩) fun g h => LinearIsometryEquiv.ext (mul g h)

theorem ultra_apply (π : Γ →* H ≃ₗᵢ[ℂ] H) (g x) : ultra π g x = Ultra.map (op π g) x := rfl

def translates (π : Γ →* H ≃ₗᵢ[ℂ] H) (ξ : H) : Submodule ℂ H := .span ℂ (Set.range (π · ξ))

variable {ι n E : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} (G : Chevalley C n) [Field E] [NumberField E] (v : Place E)

def IwahoriSubgroup₂ : Subgroup (G.points (v.adicCompletion E)) := (G.I (disc v)).subgroupOf _

abbrev forms := (automorphic G E).comp (G.place v)

variable {G v} in
structure IsSteinberg (π : G.points (v.adicCompletion E) →* H ≃ₗᵢ[ℂ] H) (ξ : H) : Prop where
  fixed : ξ ∈ fixed π (IwahoriSubgroup₂ G v)
  sumPanelEqNeg (i) : ∑ᶠ c ∈ MulAction.orbit (IwahoriSubgroup₂ G v) (QuotientGroup.mk ⟨G.N i, G.N_mem i⟩ : _ ⧸ IwahoriSubgroup₂ G v), π c.out ξ = -ξ

def _root_.ArthurParameters.Chevalley.HeckeBound : Prop := ∃ N : ℕ, ∀ (p d : ℕ) (w : C.AffWeyl), p.Prime → ∃ c : ℝ, ∀ᶠ q : ℕ in atTop, ∃ r₀ : ℕ,
  ∀ (E : Type) [Field E] [NumberField E] (v : Place E), (p : 𝓞 E) ∈ v.asIdeal → v.asIdeal.absNorm = q → r₀ ≤ v.asIdeal.ramificationIdx ℤ →
    ∀ ξ, IsSteinberg (ultra (forms G v)) ξ → Module.rank ℂ (translates (ultra (forms G v)) ξ ⊓ fixed (ultra (forms G v)) (IwahoriSubgroup₂ G v) :) ≤ d →
      ∀ x : G.points (v.adicCompletion E), G.pos (disc v) x = w → √q ^ w.length * ‖⟪ξ, ultra (forms G v) x ξ⟫_ℂ‖ ≤ c * q ^ N * ‖ξ‖ ^ 2

variable {G v} in
def Decays (π : G.points (v.adicCompletion E) →* H ≃ₗᵢ[ℂ] H) (c : ℝ) (N : ℕ) : Prop := ∀ ξ, IsSteinberg π ξ → ∀ x : G.points (v.adicCompletion E),
  √v.asIdeal.absNorm ^ (G.pos (disc v) x).length * ‖⟪ξ, π x ξ⟫_ℂ‖ ≤ c * (1 + (G.pos (disc v) x).length) ^ N * ‖ξ‖ ^ 2

def _root_.ArthurParameters.Chevalley.Decay : Prop := ∀ (E : Type) [Field E] [NumberField E] (v : Place E), ∃ c N, Decays (forms G v) c N

end ArthurParameters.Ramified
