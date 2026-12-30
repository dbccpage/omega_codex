import Gln.GaussianModel.ArthurParameters.TraceBound.Galleries
import Gln.GaussianModel.ArthurParameters.TraceBound.RationalChambers
import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Chart.Sheet
import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Covering.Main
import Gln.GaussianModel.ArthurParameters.Trace.Main

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Bound
open Cartan Word Chevalley Ground RamanujanBound Chow Trace _root_.ArthurParameters.Carrier
open scoped MatrixGroups LaurentSeries
variable {ι n : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} {𝔊 : Ground} {u u' w : List C.Node}
  {𝔖 : Setup G 𝔊 w} {E : Embedding 𝔖} (M : E.Moduli) (S : Side G 𝔊 w) {H : Type} [AddCommGroup H] [Module ℂ H] (ρ : Representation ℂ 𝔖.Γ H)
  {Y Y' : Variety 𝔊.k} [Y.Projective] [Y'.Projective] {g g' : G.points 𝔊.F.K}

def place (g : G.points 𝔊.F.K) : Chow.Cycle M.X →ₗ[ℂ] H →ₗ[ℂ] M.cover.Test ρ := Finsupp.linearCombination ℂ fun x => M.cover.cyc ρ x ∘ₗ ρ (M.sheetAt g x)

theorem place_apply (z f) : place M ρ g z f = test M.cover ρ (fun x => ρ (M.sheetAt g x) f) z := by simp [place, test, Finsupp.linearCombination_apply]

structure Classifies (g : G.points 𝔊.F.K) (p : Y.Point → Prop) (c : Y.Point → ℕ → Mixed G 𝔊) (Φ : Y.Point → M.X.Point) : Prop where
  isMap : IsMap (hull p) Φ
  near (y) : ∃ h : GL n (𝔊.L 𝔊.k), c y S.back.length = h ∧ (𝔊.disc 𝔊.k).Within (G.stride * (𝔖.radius / 2)) h
  lies (y) : IsMax y → p y → ∃ z, Φ y = (M.germ z).pt ∧ Lies S (fun j => 𝔊.const 𝔊.k g.1 • c y j) z

namespace Classifies
variable {M S} {p : Y.Point → Prop} {c c' : Y.Point → ℕ → Mixed G 𝔊} {Φ Φ' : Y.Point → M.X.Point} (h : Classifies M S g p c Φ)
include h

theorem comp {p'} {f : Y'.Point → Y.Point} (m : IsMap (hull p') f) (t : ∀ y, IsMax y → p' y → p (f y)) : Classifies M S g p' (c ∘ f) (Φ ∘ f) :=
  ⟨h.1.comp m (Trace.maps m t), fun _ => h.near _, fun y c a => h.lies _ (m.isMax ((mem_hull c).2 a) c) (t y c a)⟩

theorem mem_Z {y} (m : y ∈ hull p) : Φ y ∈ M.cover.Z := M.mem_of_closed (Variety.isClosed_zeros _) <|
  Trace.maps h.1 (fun y c a => (h.lies y c a).elim fun z e => e.1 ▸ M.pt_mem_Z z) m

theorem touches {y y' z} (m : y ∈ hull p) (l : Φ y ≤ (M.germ z).pt) (e : Lies S (fun j => 𝔊.const 𝔊.k g.1 • c y' j) z) :
    M.Touches (𝔖.radius / 2) g (Φ y) (M.sheet z * (M.cover.move (Φ y) (M.germ z).pt)⁻¹) := by
  obtain ⟨a, q, b⟩ := h.near y'
  have := twist_injective ((e 0 (by omega)).trans (ite_eq_left (by omega)))
  simp only [add_zero, q, MulAction.Quotient.smul_mk, smul_eq_mul] at this
  exact ⟨z, ⟨h.mem_Z m, l, by simp⟩, by simpa [mul_assoc] using b.mul (within_of_mem (QuotientGroup.eq.1 this.symm))⟩

theorem mapsTo (f) : Set.MapsTo Φ (hull p) (M.cover.dom ρ fun x => ρ (M.sheetAt g x) f) := fun y m => ⟨h.mem_Z m, fun x le => by
  obtain ⟨y', l, c⟩ := y.exists_isMax
  obtain ⟨z, e, a⟩ := h.lies y' c (m y' l c)
  have t := h.touches m ((h.1.le m l).trans e.le) a
  have := 𝔖.roomy
  dsimp only
  rw [t.sheetAt (by omega), (t.up le).sheetAt (by omega)]; simp⟩

theorem rat {z z'} (r : z ≡ z' [SMOD Trace.Rat p]) : place M ρ g (push Φ z) = place M ρ g (push Φ z') := LinearMap.ext fun f => by
  have : M.cover.Smooth := ⟨M.cover_I ▸ M.smooth⟩
  rw [place_apply, place_apply, test_rat (h.1.push_rat (h.mapsTo ρ f) r)]

theorem same (h' : Classifies M S g' p c' Φ') (δ : 𝔖.Γ)
    (e : ∀ y, IsMax y → p y → ∀ j ≤ w.length, 𝔊.const 𝔊.k g'.1 • c' y j = 𝔊.const 𝔊.k δ.1 • 𝔊.const 𝔊.k g.1 • c y j) {z} (o : z ∈ OnHull p) (f) :
    place M ρ g' (push Φ' z) (ρ δ f) = place M ρ g (push Φ z) f := by
  have moves {y} (cy : IsMax y) (m : p y) {z z' : Path 𝔊.k 𝔖} (a : Lies S (fun j => 𝔊.const 𝔊.k g.1 • c y j) z)
      (b : Lies S (fun j => 𝔊.const 𝔊.k g'.1 • c' y j) z') : z.Moves δ z' := fun j l => QuotientGroup.eq.1 <| twist_injective <| by
    have := length_side S
    rw [← smul_eq_mul, ← MulAction.Quotient.smul_mk, twist_smul, a j l, b j l]
    dsimp only
    split_ifs <;> rw [e y cy m _ (by omega)] <;> simp
  have eq : ∀ y ∈ hull p, IsMax y → Φ y = Φ' y := fun y m cy => by
    replace m := (mem_hull cy).1 m
    obtain ⟨⟨z, e, a⟩, z', e', b⟩ := And.intro (h.lies y cy m) (h'.lies y cy m)
    rw [e, e', M.pt_eq]; exact ⟨δ, δ.2, moves cy m a b⟩
  rw [← h.1.push_congr h'.1 eq o, place_apply, place_apply]
  refine Finsupp.sum_congr fun x supp => ?_
  obtain ⟨y, m, rfl⟩ := h.1.push_on (Set.mapsTo_image ..) o supp
  obtain ⟨y', l, cy⟩ := y.exists_isMax
  obtain ⟨⟨z, e, a⟩, z', e', b⟩ := And.intro (h.lies y' cy (m y' l cy)) (h'.lies y' cy (m y' l cy))
  have t := (h'.touches m ((h'.1.le m l).trans e'.le) b).sheetAt (by omega)
  rw [← h.1.eqOn h'.1 eq m, ← e', ← eq y' (h.1.upper l m) cy, e, M.sheet_eq (moves cy (m y' l cy) a b)] at t
  simp [t, (h.touches m ((h.1.le m l).trans e.le) a).sheetAt (by omega)]

end Classifies

variable (u) in
def tail (x : (G.B (u ++ S.word) 𝔊.k).Point) (j : ℕ) : Mixed G 𝔊 := mix (u.length + j) x

theorem tail_near (l : u.length ≤ 𝔖.radius / 4) (x) :
    ∃ h : GL n (𝔊.L 𝔊.k), tail u S x S.back.length = h ∧ (𝔊.disc 𝔊.k).Within (G.stride * (𝔖.radius / 2)) h := by
  rw [tail, mix]
  exact ⟨_, rfl, (G.within_chain ..).mono (Nat.mul_le_mul_left _ (by have := 𝔖.roomy; have := length_side S; omega))⟩

variable (g u) in
def classify : (G.B (u ++ S.word) 𝔊.k).Point → M.X.Point := Classical.epsilon (Classifies M S g ((frobenius 𝔊).Over u S.word) (tail u S))

variable (g) in
theorem classifies (l : u.length ≤ 𝔖.radius / 4) : Classifies M S g ((frobenius 𝔊).Over u S.word) (tail u S) (classify u M S g) :=
  Classical.epsilon_spec ((exists_map u M S g (by omega)).imp fun _ h => ⟨h.1, tail_near S l, h.2⟩)

theorem transport (l : u.length ≤ 𝔖.radius / 4) (l' : u'.length ≤ 𝔖.radius / 4) (P : Mor (G.B (u ++ S.word) 𝔊.k) (G.B (u' ++ S.word) 𝔊.k)) {A : GL n (𝔊.L 𝔊.k)} (fix : 𝔊.σ A = A)
    (e : ∀ x, IsMax x → ∀ j ≤ w.length, tail u' S (P x) j = A • tail u S x j) (δ : 𝔖.Γ)
    (mem : (𝔊.const 𝔊.k g'.1 * A)⁻¹ * (𝔊.const _ δ.1 * 𝔊.const _ g.1) ∈ G.I (𝔊.disc 𝔊.k)) {z} (o : z ∈ OnHull Ends) (f) :
    place M ρ g' (push (classify u' M S g') (push P ((frobenius 𝔊).slice u S.word z))) (ρ δ f) =
      place M ρ g (push (classify u M S g) ((frobenius 𝔊).slice u S.word z)) f := by
  have := 𝔖.roomy
  have len := (length_side S).2
  have lies {u' : List C.Node} (l' : u'.length ≤ 𝔖.radius / 4) (P : Mor (G.B (u ++ S.word) 𝔊.k) (G.B (u' ++ S.word) 𝔊.k)) {A : GL n (𝔊.L 𝔊.k)} (fix : 𝔊.σ A = A)
      (e : ∀ x, IsMax x → ∀ j ≤ w.length, tail u' S (P x) j = A • tail u S x j) (x) (c : IsMax x) (o : (frobenius 𝔊).Over u S.word x) :
      (frobenius 𝔊).Over u' S.word (P x) := by
    rw [over_iff (𝔖.lt (by omega)) (by simp [c])] at o ⊢
    exact (e x c 0 (by omega)).trans (.trans (by rw [twist_smul, fix]; exact congrArg _ o) (congrArg twist (e x c _ len.le).symm))
  obtain ⟨Q, q, r⟩ := exists_action (u := u) (w := S.word) (𝔖.lt (by omega)) (inv_mem mem) (by simp [fix])
  replace q (x) (c : IsMax x) (j) (l : j ≤ w.length) := q x c (u.length + j) (by omega)
  have a := lies l Q (by simp [fix]) q
  have b := lies l' P fix e
  rw [← (classifies M S g l).rat ρ (r z o), ← (classifies M S g l).1.push_comp (Q.isMap _) (Trace.maps (Q.isMap _) a) (slice_on _ o),
    ← (classifies M S g' l').1.push_comp (P.isMap _) (Trace.maps (P.isMap _) b) (slice_on _ o)]
  exact ((classifies M S g l).comp (Q.isMap _) a).same ρ ((classifies M S g' l').comp (P.isMap _) b) δ
    (fun x c _ j l => by rw [Function.comp_apply, e x c j l]; simp [tail, q x c j l, mul_smul]) (slice_on _ o) f

end ArthurParameters.Bound
