import Gln.GaussianModel.ArthurParameters.TraceBound.GroundFields
import Gln.GaussianModel.ArthurParameters.TraceBound.Annihilation
import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Chart.Main
import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Extension.Main
import Gln.GaussianModel.ArthurParameters.Spectrum.Eigenvector
import Gln.GaussianModel.ArthurParameters.Spectrum.HeckeDoubleCosetSum
import Gln.GaussianModel.ArthurParameters.BottSamelson.Cone.DualClasses

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Bound
open Cartan Word Chevalley Ground RamanujanBound Chow Trace _root_.ArthurParameters.Carrier
open scoped MatrixGroups LaurentSeries
variable {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} {𝔊 : Ground}
open NumberField IsDedekindDomain
variable {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} {p : ℕ} [Fact p.Prime] (m : (p : 𝓞 F) ∈ v.asIdeal) {w : List C.Node}

theorem exists_equivariant (𝔖 : Setup G (ground m) w) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {g ρ} {ξ : H} (form : G.IsForm v g ρ ξ) :
    ∃ f : equivariant (base (ground m)) (inclusion 𝔖) (ρ.comp (inclusion 𝔖)), ∀ x : G.points (ground m).F.K, f.1 x = ρ x ξ := by
  refine ⟨⟨Quotient.lift (ρ · ξ) fun x y e => ?_, fun γ x => QuotientGroup.induction_on x fun x => congr($(ρ.map_mul (inclusion 𝔖 γ) x) ξ)⟩, fun _ => rfl⟩
  obtain ⟨k, mem, q⟩ := Spectrum.exists_integral G v (D := base (ground m)) (G.I_le_hyper _ (Subgroup.mem_subgroupOf.1 (QuotientGroup.leftRel_apply.1 e)))
  rw [← mul_inv_cancel_left x y, ← Subtype.ext q, map_mul, Module.End.mul_apply, form.fixed k mem]

theorem exists_gap [Cut.Bound] {𝔖 : Setup G (ground m) w} [𝔖.Wide] {E : Embedding 𝔖} {M : E.Moduli} {S} (A : M.Atlas S) (all : ∀ s, s ∈ w) (lef : M.cover₂.Lefschetz)
    (x : ∀ i, (S i).F.cone.EigenvectorSplitting) (z : (S false).F.cone.Detector) {ℓ k : ℕ} (pos : ∀ i, (x i).Positive k) (profile : (x false).profile z.z ≠ 0)
    (dim : ℓ + ((S false).F.cone.point z.z).dim ≤ M.X.dim) {a b : ℝ} (le : A.carrier.bound x k ≤ a) (lt : a < b) :
    ∃ t ∈ Set.Ioo a b, ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (g ρ) (ξ : H), G.IsForm v g ρ ξ →
      ∀ f : A.carrier.Eigenform x (ρ.comp (inclusion 𝔖)) ℓ k, f.b false * f.b true ≠ t := by
  let := G.translations v 𝔖.lattice.le
  have := (Group.fg_iff_subgroup_fg _).2 𝔖.lattice.fg
  have := G.invariant v (inclusion 𝔖) fun _ _ => rfl
  have := G.isSymmetric v (inclusion 𝔖) fun _ _ => rfl
  have := G.isAdelic v (inclusion 𝔖) (fun _ _ => rfl) fun γ => 𝔖.lattice.algebraic γ γ.2
  have := locallyFinite_ground m
  have := M.isLamination all lef (G.colours F) fun _ => id
  have : M.cover.Smooth := ⟨M.cover_I ▸ M.smooth⟩
  obtain ⟨t, mem, h⟩ := Cut.Bound.out (k := AlgebraicClosure (ZMod p)) p (G.colours F) A.carrier x z (fun i => (S i).F.dual) pos profile dim a b le lt
  exact ⟨t, mem, fun H _ _ g ρ ξ form => h H _ (form.weak (inclusion 𝔖) fun _ _ => rfl)⟩

end ArthurParameters.Bound
