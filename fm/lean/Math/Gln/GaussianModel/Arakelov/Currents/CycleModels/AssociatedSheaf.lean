import Gln.GaussianModel.Arakelov.Currents.SphereIsometries
import Gln.GaussianModel.Arakelov.Currents.CycleModels.GridComparison
import Gln.GaussianModel.Arakelov.Currents.CycleModels.SheafComparison

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Current
open Filter Function Finset MulOpposite QuaternionForms GaussianFoundations.Laurent Locus
open GaussianFoundations (Site)
open GaussianVarieties (Qbar Germs Blocks Problem)
open RamanujanBound (copyAlong)
open Fintype (card)
variable {F R E X α β : Type} [OpField F] [OpField R] [Algebra Qbar F] [Algebra Qbar R] [VField E] [Algebra Qbar ℂ] {γ : Germs F R} {τ : Maass.Scale} [Divisible τ] {S : Blocks} [Nonempty S.ι]
  [Fintype α] [Fintype β]

variable (S) in
def complexify : S.Poly Qbar →+* (S.var ℂ).A := S.locus.reduce.toRingHom.comp (MvPolynomial.map (algebraMap Qbar ℂ))

def marked (m : S.Mark) (i : τ) : Ideal (S.var ℂ).A := .span (complexify S '' {f | (∃ g, f ∈ S.forms Qbar g) ∧ S.reduce f ∈ (m.ideal (S.units (τ.N i))).map S.reduce})

theorem complexify_eq_zero {f} (h : f ∈ S.ideal Qbar) : complexify S f = 0 := (S.embedded ℂ).reduce_eq_zero.2 ((Hodge.ideal_eq_map S).ge (Ideal.mem_map_of_mem _ h))

theorem marked_zero : marked (τ := τ) (.zero : S.Mark) = ⊥ := funext fun i => Ideal.span_eq_bot.2 <| Set.forall_mem_image.2 fun _ h => complexify_eq_zero <|
  Ideal.Quotient.eq_zero_iff_mem.1 ((Blocks.Mark.map_zero fun _ => by unfold Blocks.units; split_ifs <;> simp [τ.N_pos]).le h.2)

class Grid.Fits (Q : Grid X S.locus τ) : Prop where
  moving (i) : S.moving i
  card : card Q.Λ = S.dim
  sees : Q.Sees

namespace Infinite
variable (𝔓 : Infinite τ γ E) (Q : Grid X S.locus τ) [fits : Q.Fits] {W W' : Problem S F α}

variable (α) in
abbrev host : 𝔓.Host S.locus := ⟨(𝔓.space Q.sample).pi α⟩

def sheaf (W : Problem S F α) : Sheaf (𝔓.host α Q) := ⟨𝔓.sol Q (fun w : W => marked w.1.1) fun w => copyAlong (half 1) ∘ w.1.2, stable_sol,
  fixed_sol fun _ _ => (RamanujanBound.lies_copyAlong ..).mono disjoint_half.subset_compl_left, embeds_sol fits.sees⟩

variable {𝔓 Q}

theorem mem_sheaf {D v} : v ∈ (𝔓.sheaf Q W).obj D ↔ (∀ a, v a ∈ 𝔓.mark Q ⊤ D.1 ∧ v a ∈ 𝔓.integral Q.sample D) ∧
    ∀ w ∈ W, 𝔓.row (copyAlong (half 1) ∘ w.2) v ∈ 𝔓.mark Q (marked w.1) D.1 := mem_sol.trans (and_congr_right' Subtype.forall)

theorem sheaf_anti (l : W ⊆ W') : (𝔓.sheaf Q W').obj ≤ (𝔓.sheaf Q W).obj := fun _ _ h => mem_sheaf.2 ((mem_sheaf.1 h).imp_right fun h w m => h w (l m))

omit fits in
variable (𝔓) in
theorem exists_integral {J a} (h : Q.Sees) {w : β → X → E} (m : ∀ b, w b ∈ 𝔓.mark Q J a) : ∃ d : 𝒪 E, rkOf d = 1 ∧ ∀ b, op d • w b ∈ whole X E := by
  obtain ⟨κ, _, x, h⟩ := h a
  obtain ⟨u, i, e, -⟩ := 𝔓.interpolate h J
  obtain ⟨d, unit, l⟩ := exists_denominator fun p : Option (β × κ) => p.elim 1 fun p => w p.1 (x p.2)
  refine ⟨.mk d (by simpa using l none), by simpa using isUnit_iff_rank.1 unit, fun b y => show _ * d ∈ integers E from ?_⟩
  rw [e _ (m b), sum_mul]; exact sum_mem fun k _ => mul_assoc (u k y) .. ▸ mul_mem ((i k).1.2 y) (l (b, k))

end Infinite
end Arakelov.Current
