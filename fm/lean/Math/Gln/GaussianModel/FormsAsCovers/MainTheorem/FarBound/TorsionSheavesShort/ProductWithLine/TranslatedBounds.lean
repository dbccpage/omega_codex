import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.ProductWithLine.Bounds
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.ProductWithLine.BaseChange
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.HilbertFunctional.Defs

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Spare
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Filter Topology Transport Tests.Filtration Robustness
open GenericFibreTheory.Rational hiding pre
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Shear (tw)
open Language.Thick (coh)
open Transport.Frame (irreg)
open Robustness.RegularPairs (IsNearThickComplex₂ IsFirm sp spMap)
open Robustness.Covers (In Cvx)
open Summit.Model (dim)
open Summit.Model.Over (Flat IsSteady Kernels IsPlain spread)
open QuaternionForms (Rk)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} [NeZero d] {X' : Summit.Model P d} {I : Type} {l : Filter I}
  [l.IsCountablyGenerated] {ρ ρ' : P → P} {t : I → Test H} {a : ℝ} (f : X.EventualHom X' (· ∘ ρ)) {κ} (same : ∀ᶠ n in atTop, f.change n = κ) (keeps : ∀ u, u ∘ ρ ∈ Deg H ↔ u ∈ Deg H)
include same keeps

theorem deep_moved {D D' : I → Set (P → ℝ)} {p h : I → Deg H} (k : Deep X l (H := fun _ => H) t D p a) (a0 : 0 ≤ a) (am : ∀ i, IsAmple (X.self.all.rich H) (p i))
    (more : ∀ i, IsConvex ((h i).1 - (p i).1 ∘ ρ)) (sub : ∀ i, ∀ z ∈ D i, z ∘ ρ ∈ D' i) : Deep X' l (H := fun _ => H) (ExactTestTheory.moved ρ <| t ·) D' h ((d + 1) * cost d d * a) := by
  have := cost_twist_constant_pos d d
  have dom := (keeps _).2 ((convex P).polar H).2
  have late := same.filter_mono Nat.hyperfilter_le_atTop
  have eq : ⇑(f.isPull.deg dom) = ExactTestTheory.relabel (H := H) ρ := funext fun g => (dif_pos ((keeps _).2 g.2)).symm
  refine Short.deep_of_weight (.of_forall fun i => ((more i).add (f.isPull.convex (am i).nef)).congr fun _ => sub_add_cancel ..) (by positivity) fun ω lim ε ε0 => ?_
  filter_upwards [Short.le_of_deep k (Short.tendsto_pushed lim d d) (show 0 < ε / ((d + 1) * cost d d) by positivity)] with i k Y E m _ fine mod
  obtain ⟨F, rows, good, -, tame⟩ := Short.exists_under (X := X) (κ := κ.trans Y.change) fine mod lim f.isPull (.id Y.Ring) (fun _ => rfl) (f.mem_sec_pull late Y) dom
    (f.isProper_baseChange late Y dom) (am i) (more i)
  rw [eq] at rows
  refine le_of_eq_of_le (congrArg (|t i ·|) rows).symm ((k (E := F) (good (g := p i) (more i) (sub i)) tame).trans ?_)
  grw [tame.size]; exact le_of_eq (by field_simp)

theorem boundary_moved {N : I → ℝ} {𝒵 : I → Set (P → ℝ)} {h b : Deg H} {c : ℝ} (back : ∀ ⦃u⦄, IsConvex u → IsConvex (u ∘ ρ')) (inverse : ∀ q, ρ' (ρ q) = q) (a0 : 0 ≤ a) (c0 : 0 ≤ c)
    (am : IsAmple (X.self.all.rich H) h) (base : IsConvex b.1 ∧ b.1 ∘ ρ = b.1) (each : ∀ i, 0 ≤ N i ∧ ∀ z ∈ 𝒵 i, z ∘ ρ = z)
    (k : ∀ ⦃W⦄ ⦃u : Deg H⦄, IsConvex W → 0 ≤ W → IsConvex (u.1 - c • W) → Deep X l (H := fun _ => H) t (fun i => insert W (𝒵 i)) (fun i => h + u + N i • b) a)
    ⦃W⦄ ⦃u : Deg H⦄ (cW : IsConvex W) (W0 : 0 ≤ W) (more : IsConvex (u.1 - c • W)) :
    Deep X' l (H := fun _ => H) (ExactTestTheory.moved ρ <| t ·) (fun i => insert W (𝒵 i)) (fun i => ExactTestTheory.relabel ρ h + u + N i • b) ((d + 1) * cost d d * a) := by
  have eq (v : P → ℝ) : (v ∘ ρ') ∘ ρ = v := funext fun q => congrArg v (inverse q)
  have cu : IsConvex u.1 := (more.add (cW.const_mul c0)).congr fun _ => sub_add_cancel ..
  refine deep_moved f same keeps (k (u := ⟨u.1 ∘ ρ', (keeps _).1 ((eq _).symm ▸ u.2)⟩) (back cW) (W0 <| ρ' ·) (back more)) a0
    (fun i => Covers.ample_of am one_pos (IsConvex.congr ((back cu).add (base.1.const_mul (each i).1)) fun _ => by dsimp; ring) _) (fun i => IsConvex.zero.congr fun q => ?_)
    fun i => Set.forall_mem_insert.2 ⟨.inl (eq W), fun z m => .inr (((each i).2 z m).symm ▸ m)⟩
  simp [ExactTestTheory.relabel, keeps, inverse, show b.1 (ρ q) = b.1 q from congrFun base.2 q]

end FormsAsCovers.Summit.Far.Spare
