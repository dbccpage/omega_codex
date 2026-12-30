import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Chart.RationalChambers
import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Covering.Ball
import Gln.GaussianModel.ArthurParameters.ShtukaModuli.UniversalGerm

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Carrier
open Matrix Cartan Word Chevalley Ground
open scoped MatrixGroups LaurentSeries PowerSeries
variable {ι n R T : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} {𝔊 : Ground}
  [CommRing R] [Algebra 𝔊.k R] [IsReduced R] [CommRing T] [Algebra 𝔊.k T] {w : List C.Node} {𝔖 : Setup G 𝔊 w}
open RamanujanBound Variety

namespace Embedding.Moduli
variable {E : Embedding 𝔖} (M : E.Moduli) {x y : M.X.Point} {δ δ' : 𝔖.Γ} {z z' : Path 𝔊.k 𝔖} {N N' : ℕ} {γ γ' : G.points 𝔊.F.K}

theorem pt_mem_Z (z) : (M.germ z).pt ∈ M.cover.Z := M.cover_I.le.trans fun a m =>
  ((M.germ z).pt.homog.out.mem_iff).2 fun g => (M.mem_I ⟨g, _, (DirectSum.decompose M.X.deg a g).2⟩).1 (M.homog.out g m) z

theorem exists_le_pt (h : x ∈ M.cover.Z) : ∃ z, x ≤ (M.germ z).pt := by
  obtain ⟨y, l, m⟩ := x.exists_isMax
  obtain ⟨z, rfl⟩ := M.exists_pt (M.cover_I.ge.trans (le_trans h l)) m
  exact ⟨z, l⟩

structure Through (x : M.X.Point) (δ : 𝔖.Γ) (z : Path 𝔊.k 𝔖) : Prop where
  mem : x ∈ M.cover.Z
  le : x ≤ (M.germ z).pt
  sheet : δ * M.cover.move x (M.germ z).pt = M.sheet z

variable {M}

theorem Through.translate (h : M.Through x δ z) (δ') : ∃ y, M.Through x δ' y ∧ y.ch 0 = 𝔊.const _ (δ' * δ⁻¹).1 * z.ch 0 := by
  obtain ⟨y, e⟩ := z.exists_translate (𝔖.lattice.le (δ' * δ⁻¹).2)
  have m : z.Moves (δ' * δ⁻¹).1 y := fun j _ => by rw [e, inv_mul_cancel]; exact one_mem _
  have p := M.pt_eq.2 ⟨_, (δ' * δ⁻¹).2, m⟩
  exact ⟨y, ⟨h.mem, p ▸ h.le, by rw [M.sheet_eq m, ← h.sheet, p]; group⟩, e 0⟩

theorem exists_through (h : x ∈ M.cover.Z) (δ) : ∃ z, M.Through x δ z :=
  have ⟨_, l⟩ := M.exists_le_pt h
  (Through.translate ⟨h, l, inv_mul_cancel_right ..⟩ δ).imp fun _ => And.left

theorem Through.within (h : M.Through x δ z) (h' : M.Through x δ' z') :
    (𝔊.disc 𝔊.k).Within (G.stride * (2 * 𝔖.small)) ((z.ch 0)⁻¹ * 𝔊.const _ (δ * δ'⁻¹).1 * z'.ch 0) := by
  have : Finite {u : List C.Node // u.length ≤ 𝔖.small} := List.finite_length_le ..
  let b (p : 𝔖.Site × {u : List C.Node // u.length ≤ 𝔖.small}) : Ball 𝔖 := ⟨_, p.1.γ.2, p.2, by have := 𝔖.roomy; have := p.2.2; omega⟩
  choose T mem using fun p => M.piece (b p)
  simp only [Ball.exists_moves] at mem
  obtain ⟨p, ε, m⟩ := Set.mem_iUnion.1 <| by_contra fun no : x ∉ ⋃ p, (T p).base => by
    obtain ⟨y, l, max, no⟩ := x.exists_isMax_mem (isClosed_iUnion_of_finite fun p => (T p).closed).isOpen_compl no
    obtain ⟨y, rfl⟩ := M.exists_pt (M.cover_I.ge.trans (le_trans h.mem l)) max
    obtain ⟨ε, m, c, u, μ, l, p⟩ := y.exists_site
    obtain ⟨y', e⟩ := y.exists_translate (𝔖.lattice.le m)
    rw [(M.pt_eq (z := y')).2 ⟨ε, m, fun j _ => by rw [e, inv_mul_cancel]; exact one_mem _⟩] at no
    exact no (Set.mem_iUnion.2 ⟨(c, ⟨u, l⟩), _, (mem _ _).2 ⟨μ, e 0 ▸ p⟩⟩)
  have near {z} (h : M.Through x ε z) : (𝔊.disc 𝔊.k).Within (G.stride * 𝔖.small) ((𝔊.const _ p.1.γ)⁻¹ * z.ch 0) := by
    obtain ⟨μ, i⟩ := (mem p z).1 (h.sheet ▸ (T p).spec m h.le)
    simpa [b, mul_assoc] using ((G.within_chain _ p.2 μ _).mono (Nat.mul_le_mul_left _ p.2.2)).mul (within_of_mem i)
  obtain ⟨⟨y, a, e⟩, y', a', e'⟩ := And.intro (h.translate ε) (h'.translate ε)
  convert (near a).inv.mul (near a') using 1
  · ring
  · simp [e, e', mul_assoc]

variable (M) in
def Touches (N : ℕ) (γ : G.points 𝔊.F.K) (x : M.X.Point) (δ : 𝔖.Γ) : Prop :=
  ∃ z, M.Through x δ z ∧ (𝔊.disc 𝔊.k).Within (G.stride * N) ((𝔊.const _ γ)⁻¹ * z.ch 0)

variable (M) in
def sheetAt (γ : G.points 𝔊.F.K) (x : M.X.Point) : 𝔖.Γ := (Classical.epsilon (M.Touches 𝔖.radius γ x))⁻¹

theorem eq_of_within (l : N ≤ 100 * 𝔖.radius) (h : (𝔊.disc 𝔊.k).Within (G.stride * N) (𝔊.const _ (γ.1⁻¹ * (δ * δ'⁻¹).1 * γ.1))) : δ = δ' :=
  mul_inv_eq_one.1 (Subtype.ext (𝔖.deep _ (δ * δ'⁻¹).2 _ γ.2 (h.mono (by nlinarith))))

namespace Touches
variable (h : M.Touches N γ x δ)
include h

theorem within (h' : M.Touches N' γ' x δ') : (𝔊.disc 𝔊.k).Within (G.stride * (N + 2 * 𝔖.small + N')) (𝔊.const _ (γ.1⁻¹ * (δ * δ'⁻¹).1 * γ'.1)) := by
  obtain ⟨⟨z, a, p⟩, z', b, q⟩ := And.intro h h'
  simpa [mul_assoc, mul_add] using (p.mul (a.within b)).mul q.inv

theorem sheetAt (l : N ≤ 𝔖.radius) : M.sheetAt γ x = δ⁻¹ :=
  _root_.inv_inj.2 (eq_of_within (by have := 𝔖.roomy; omega) ((Classical.epsilon_spec (p := M.Touches 𝔖.radius γ x)
    ⟨δ, h.imp fun _ p => ⟨p.1, p.2.mono (Nat.mul_le_mul_left _ l)⟩⟩).within h))

theorem up (l : x ≤ y) : M.Touches (N + 2 * 𝔖.small) γ y (δ * M.cover.move x y) := by
  obtain ⟨z, a, p⟩ := h
  obtain ⟨z', b⟩ := exists_through (x := y) (le_trans (α := Ideal _) a.mem l) (δ * M.cover.move x y)
  have : M.Through x δ z' := ⟨a.mem, l.trans b.le, by rw [← b.sheet, mul_assoc, M.cover.move_mul a.mem l b.le]⟩
  exact ⟨z', b, by simpa [mul_assoc, mul_add] using p.mul (a.within this)⟩

theorem down (m : y ∈ M.cover.Z) (l : y ≤ x) : M.Touches N γ y (δ * (M.cover.move y x)⁻¹) :=
  h.imp fun _ ⟨a, p⟩ => ⟨⟨m, l.trans a.le, by rw [← a.sheet, ← M.cover.move_mul m l a.le]; group⟩, p⟩

end Touches

theorem touches_pt {j} (l : j ≤ w.length) (h : (𝔊.const _ γ)⁻¹ * z.ch j ∈ G.I (𝔊.disc 𝔊.k)) : M.Touches w.length γ (M.germ z).pt (M.sheet z) :=
  ⟨z, ⟨M.pt_mem_Z z, le_rfl, by rw [M.cover.move_self (M.pt_mem_Z z), mul_one]⟩, by
    simpa [z.ch_eq j, mul_assoc] using (within_of_mem h).mul ((G.within_chain _ w z.μ j).mono (Nat.mul_le_mul_left _ l)).inv⟩

theorem sheetAt_pt {j} (l : j ≤ w.length) (h : (𝔊.const _ γ)⁻¹ * z.ch j ∈ G.I (𝔊.disc 𝔊.k)) : M.sheetAt γ (M.germ z).pt = (M.sheet z)⁻¹ :=
  (touches_pt l h).sheetAt (by have := 𝔖.roomy; omega)

theorem move_sheetAt (h : M.Touches w.length γ x δ) (l : x ≤ y) : M.cover.move x y * M.sheetAt γ y = M.sheetAt γ x := by
  have := 𝔖.roomy
  rw [h.sheetAt (by omega), (h.up l).sheetAt (by omega)]; group

theorem exists_pair (γ γ') : ∃ ε, ∀ x δ δ', M.Touches w.length γ x δ → M.Touches w.length γ' x δ' → (M.sheetAt γ x)⁻¹ * M.sheetAt γ' x = ε := by
  have := 𝔖.roomy
  by_cases ex : ∃ x δ δ', M.Touches w.length γ x δ ∧ M.Touches w.length γ' x δ'
  swap; exact ⟨1, fun x δ δ' a b => (ex ⟨x, δ, δ', a, b⟩).elim⟩
  obtain ⟨y, ε, ε', p, q⟩ := ex
  refine ⟨ε * ε'⁻¹, fun x δ δ' a b => ?_⟩
  rw [a.sheetAt (by omega), b.sheetAt (by omega), inv_inv]
  have h := (a.within b).mul (p.within q).inv
  rw [← mul_add] at h
  exact eq_of_within (γ := γ) (N := w.length + 2 * 𝔖.small + w.length + (w.length + 2 * 𝔖.small + w.length)) (by omega) (by simpa [mul_assoc] using h)

end Embedding.Moduli
end ArthurParameters.Carrier
