import Gln.GaussianModel.ArthurParameters.Ramified.Tempered.Generic
import Gln.GaussianModel.ArthurParameters.Ramified.Tempered.DoubleCosetGrowth

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
noncomputable section
namespace ArthurParameters.Ramified.Tempered
open Change NumberField Matrix Filter Topology Cartan IsDedekindDomain.HeightOneSpectrum
open Chevalley (char diagGL coe_diagGL)
open KatoIdentity (root value)
open GaussianFoundations.Ideles (Place)
open scoped InnerProductSpace ComplexConjugate Pointwise MatrixGroups
variable {ι n E H H' : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} [Field E] [NumberField E] {v : Place E}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
local notation "K" => adicCompletion E v
local notation "O" => adicCompletionIntegers E v
open MeasureTheory
variable {m : Type} [Fintype m] [DecidableEq m]
attribute [local irreducible] IwahoriSubgroup₂ loc affineWeylLift

open Classical in
theorem exists_haar {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [MeasurableSpace Γ] [BorelSpace Γ] {N : Subgroup Γ} (c : IsCompact (N : Set Γ))
    (o : IsOpen (N : Set Γ)) : ∃ (μ : Measure Γ) (_ : μ.IsHaarMeasure) (δ : _), ∀ g, cf (regular Γ μ) δ g = if g ∈ N then 1 else 0 := by
  let k : TopologicalSpace.PositiveCompacts Γ := ⟨⟨N, c⟩, 1, by simp [o.interior_eq]⟩
  have one : Measure.haarMeasure k N = 1 := Measure.haarMeasure_self
  refine ⟨_, inferInstance, indicatorConstLp 2 o.measurableSet (one.trans_ne ENNReal.one_ne_top) 1, fun g => ?_⟩
  rw [matrixCoeff_regular_eq_integral indicatorConstLp_coeFn]
  trans ∫ x, (N : Set Γ).indicator (fun _ => if g ∈ N then 1 else 0) x ∂.haarMeasure k
  · congr! 2 with x; by_cases m : x ∈ N <;> simp [Set.indicator_apply, m, mul_mem_cancel_right]
  · rw [integral_indicator_const _ o.measurableSet, Measure.real, one]; simp

variable {Γ : Subgroup (GL m (v.adicCompletion E))} {p : G.points (v.adicCompletion E) →* Γ} {π : Γ →* H ≃ₗᵢ[ℂ] H} {ρ : Γ →* H' ≃ₗᵢ[ℂ] H'}

variable (p) in
structure IsCover : Prop where
  block : ∃ j, IsBlock (Γ.subtype.comp p) j
  auto (γ : Γ) : ∃ χ g, ∀ x, p (auto G χ g x) = γ * p x * γ⁻¹
  comm : commutator Γ ≤ p.range
  compact : ∃ J : Subgroup Γ, IsCompact (J : Set Γ) ∧ IsOpen (J : Set Γ)

namespace IsCover
variable (h : IsCover p)
include h

theorem continuous : Continuous p := let ⟨_, b⟩ := h.block; continuous_induced_rng.2 b.continuous

theorem isProper (χ g) : IsProper (p.comp (Tempered.auto G χ g)) := by
  obtain ⟨⟨j, b⟩, d, e⟩ := And.intro h.block (twist_conj G χ)
  have e (x) : (p (twist G χ x)).1 = diagGL (d ∘ j) * (p x).1 * (diagGL (d ∘ j))⁻¹ := by
    have eq (x a c) : (p x).1.1 a c = _ := b.eq x a c
    ext a c; simp only [eq, e, ← map_inv, Units.val_mul, coe_diagGL, diagonal_mul, mul_diagonal]; rfl
  exact b.isProper.of_comp ((MulAut.conj (diagGL (d ∘ j) * (p g).1)⁻¹).toMonoidHom.comp Γ.subtype) ((continuous_const.mul continuous_subtype_val).mul continuous_const)
    fun x => by simp [auto_apply, e, mul_assoc]

theorem dense (irr : Unitary.IsIrreducible π) {f} (fix : f ∈ fixed (π.comp p) (IwahoriSubgroup₂ G v)) (ne : f ≠ 0) (ω) (b : ∀ g, BlindOrthogonalToIwahoriFixedTranslate (π.comp p) ω g) : ω = 0 := by
  let Z : Submodule ℂ H := ⨅ g, ⨅ f ∈ fixed (π.comp p) (IwahoriSubgroup₂ G v), (ℂ ∙ π (p g) f)ᗮ
  have mem {ω} : ω ∈ Z ↔ ∀ g, BlindOrthogonalToIwahoriFixedTranslate (π.comp p) ω g := by simp only [Z, Submodule.mem_iInf, Submodule.mem_orthogonal_singleton_iff_inner_left]; rfl
  refine ((irr Z ?_ fun γ ω m => ?_).resolve_right fun e => ?_).le (mem.2 b)
  · simp only [Z, Submodule.coe_iInf]; exact isClosed_iInter fun g => isClosed_iInter fun f => isClosed_iInter fun _ => (ℂ ∙ π (p g) f).isClosed_orthogonal
  · obtain ⟨χ, g, e⟩ := h.auto γ
    refine mem.2 (blind_of_blind_comp_adjointAut (χ := χ) (g := g) fun x f fix => ?_)
    simpa [e] using mem.1 m x (π γ⁻¹ f) fun k m => by simpa [e] using congr(π γ⁻¹ $(fix k m))
  · simpa [ne] using mem.1 (e.ge (Submodule.mem_top (x := f))) 1 f fix

open Classical in
theorem weak {N : Subgroup Γ} (compact : IsCompact (N : Set Γ)) (o : IsOpen (N : Set Γ)) {ξ} (fix : ξ ∈ fixed π N) {χ g} {c : ℝ} {d : ℕ}
    (le : ∀ x, √v.asIdeal.absNorm ^ (loc x).length * ‖cf ((π.comp p).comp (Tempered.auto G χ g)) ξ x‖ ≤ c * (1 + (loc x).length) ^ d * ‖ξ‖ ^ 2)
    {δ} (orth : ∀ g, cf ρ δ g = if g ∈ N then 1 else 0) : Weak ρ (cf π ξ) := by
  have := Subgroup.Normal.of_commutator_le _ h.comm
  have := Subgroup.Normal.of_commutator_le _ (h.comm.trans (le_sup_left (b := N)))
  let : CommGroup (Γ ⧸ p.range ⊔ N) := { mul_comm := (Subgroup.Normal.quotient_commutative_iff_commutator_le.2 (h.comm.trans le_sup_left)).1.1 }
  have ker : N ≤ (QuotientGroup.mk' (p.range ⊔ N)).ker := by simp
  refine weak_of_grows (δ := δ) compact fix ker ((h.isProper χ g).grows (c := c * ‖ξ‖ ^ 2) (d := d) (h.continuous.comp continuous_auto) compact o orth
    (fun g k m => ?_) (fun γ ne => ?_) fun x => le_trans ?_ ((le x).trans_eq (by ring))) o fun k m => ?_
  · simp only [map_mul (QuotientGroup.mk' _), MonoidHom.mem_ker.1 (ker m), mul_one, cf, ← rep_mul, fix k m]
  · obtain ⟨_, ⟨x, rfl⟩, k, m, rfl⟩ := (Subgroup.normal_mul p.range N).le ((QuotientGroup.eq_one_iff γ).1 (by_contra fun n => ne (by simp [n])))
    obtain ⟨x, rfl⟩ := auto_surjective (χ := χ) (g := g) x
    exact ⟨x, (QuotientGroup.mk_mul_of_mem _ m).symm⟩
  · gcongr; split_ifs; exacts [le_rfl, by simp]
  have one := orth 1; have := orth k
  simp only [cf, m, one_mem, ite_true, map_one, LinearIsometryEquiv.coe_one, id] at one this
  exact (eq_of_norm_le_re_inner_eq_norm_sq (𝕜 := ℂ) (by simp) (by rw [LinearIsometryEquiv.norm_map, this, ← one, inner_self_eq_norm_sq])).symm

theorem isTempered (irr : Unitary.IsIrreducible π) (weak : ∀ f, Weak ρ (cf π f)) {c d} (decay : ∀ χ g, Decays ((ρ.comp p).comp (Tempered.auto G χ g)) c d)
    (iw : ∃ f ≠ 0, f ∈ fixed (π.comp p) (IwahoriSubgroup₂ G v)) {ψ : ι → AddChar K ℂ} (nontrivial : ∀ i, ψ i ≠ 1) {w : H →ₗ[ℂ] ℂ} (ne : ∃ f ∈ smooth π, w f ≠ 0)
    (scales : ∀ α : C.Root, α.Pos → ∀ c, Scales (π.comp p) (smooth π) w (root G α c) (∏ i, ψ i (if α = C.simple i then c else 0))) : Unitary.IsTempered π := by
  classical
  obtain ⟨χ, g, f, sm, ne, st⟩ := let ⟨_, m, ne⟩ := ne; let ⟨_, z, fix⟩ := iw
    exists_steinberg (π := π.comp p) (V := smooth π) (fun _ _ => rep_smooth (π := π) _) (fun _ m => IsOpen.preimage h.continuous m) m ne (h.dense irr fix z) nontrivial scales
  obtain ⟨ξ, m, ne, le⟩ := exists_decay (π := (π.comp p).comp (Tempered.auto G χ g)) (decay χ g) (((weak f).comp h.continuous).comp continuous_auto) st ne
  have sm : ξ ∈ smooth π := Submodule.span_le.2 (Set.range_subset_iff.2 fun _ => rep_smooth (π := π) _ sm) m
  obtain ⟨N, compact, o, fix⟩ : ∃ N : Subgroup Γ, IsCompact (N : Set Γ) ∧ IsOpen (N : Set Γ) ∧ ξ ∈ fixed π N :=
    let ⟨J, c, o⟩ := h.compact; ⟨J ⊓ stab π ξ, c.inter_right ((stab π ξ).isClosed_of_isOpen sm), o.inter sm, fun _ => And.right⟩
  let := borel Γ
  have : BorelSpace Γ := ⟨rfl⟩
  obtain ⟨μ, haar, δ, orth⟩ := exists_haar compact o
  refine ⟨μ, haar, (isWeaklyIn_iff (.id Γ)).2 (Weak.all ?_ irr ne)⟩
  rw [MonoidHom.comp_id]; generalize regular Γ μ = σ at orth
  exact h.weak compact o fix le orth

end IsCover
end ArthurParameters.Ramified.Tempered
