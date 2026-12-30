import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.CornerBounds.StableFamilyData
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.CornerBounds.MeanExcess

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

noncomputable section
namespace FormsAsCovers.Summit.Far.End
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Filter Topology Words
open GaussianFoundations.TestsBoundedBy (even)
open Grand.Limit (Divisors)
open Ser (C)
open Cone (StableLatticeDatum steps Variable induced graded into)
open Wild.Base (surface Fn ConstantUltraPower)
open Lift.Worlds (Part ruleOf weight)
open scoped NNReal ENNReal FormsAsCovers.Summit.Far.Cone

variable {P Ω₀ Γ J I E κ P₁ P₂ ι : Type} [Graph.Meets 1 P] [AddCommGroup Ω₀] [Module ℚ Ω₀] {Ω : Submodule ℚ Ω₀} {X₀ : Summit.Model P 2} {T : Far.Steady.Strip Ω} {τ : Far.Torus Ω₀ X₀} {Y : X₀.Over}
  [Algebra ℚ (Fn Y)] {r n w : ℕ} {D₀ : (surface Y ⊤).Excess} {Q : Set Site} [Divisors P₁] [Divisors P₂] [Fintype κ] {d d' : ℕ} [NeZero d'] {X : Summit.Model P₁ d} {X' : Summit.Model P₂ d'}
  {H : (Summit.convex P₁).Convex} {H' : (Summit.convex P₂).Convex} {st : Stairs T τ Y r} {v : κ → Γ → ℤ}

local notation "𝐀" => X'.self.all.rich H'

namespace Stairs.StableSubquotientData
variable (x : st.StableSubquotientData J n w D₀ Q) (L : Words.Letters (Lift.Sym (X'.self.all.rich H')) I E (st.stage D₀ n).ρ.cross.degrees Q) (p : κ → Part (X'.self.all.rich H'))

def Exceeds (c : κ → ℝ) (y : Bool → FreeRing (J ⊕ I ⊕ E)) (ε : ℝ) : Prop := ∀ W : Fin (steps n ^ 6) → Words.Pair x.B.N x.B.V,
  (∀ i, (W i).hi = word (length x.B.V) x.B.φ L.ring (x.hi i) ∧ (W i).lo = word (length x.B.V) x.B.φ L.ring (x.lo i)) → ∃ (i : _) (z : κ → ℝ), ∑ k, c k * z k ≤ ε ∧
    ∀ k, Double.Lifted (p k) (W i) (fun s => x.B.φ (QuaternionForms.move L.J (L.arrow s))) (FreeRing.lift (Sum.elim (x.wild · |>.1) (x.B.φ <| L.letter ·)) <| y ·) (z k)

variable {x L p}

theorem exceeds {ω arrow part o y ε U} (count : Q.Countable) (one : (L.letter (.inl o)).1 = 1) (bits : ∀ k a, weight v part k a = 0 ∨ weight v part k a = 1)
    (made : Orders.Made U ((Orders.Formula.map ⊤ (y false)).comap (y true)))
    (le : letI z := (x.item ω L arrow (ruleOf p v)).case.excess part o ((Orders.Formula.map ⊤ (y false)).comap (y true)); z 0 - z 1 ≤ ε) :
    x.Exceeds L p (fun k => weight v part k 0 - weight v part k 1) y ε := fun W eq =>
  exists_piece x.chain ((st.stage D₀ n).letters arrow w) (wild := (x.wild · |>.1)) ω.same (x.item ω L arrow (ruleOf p v)).keeps ω.comm count one bits made le W
    fun i => (eq i).imp_left (·.trans (congrArg _ (x.β.chain_hi _ w (st.fits n) _ i).symm))

end Stairs.StableSubquotientData

variable [Nonempty P₁] [Fintype ι] [DecidableEq ι] {α : Type} [Fintype α] [DecidableEq α] (list : Option α → Subquotient₃.Terms X X') {S : Diagonal.Pairing X'} {π : Far.Lined ι X X'}
  {Λ₀ : Degrees (ConstantUltraPower Y) (Fn Y)} (δ : π.link.Lowering S Λ₀) (N : ℕ) (g : Deg H) (U : P₂ → ℝ) (ψ : Fn Y →ₒ Fn Y) (const : X.k →ₒ ConstantUltraPower Y) {M : ℕ} {G : ℝ} {top : ℝ≥0}

variable (τ r H' v M top) {list δ N g U} in
def IsAccurate (s : Subquotient₃.Script list δ N g U) (part : Fin 3 ↪ Γ) (c m : ℝ≥0) (ε : ℝ) : Prop := ∀ ⦃Ω : Submodule ℚ Ω₀⦄ ⦃T : Far.Steady.Strip Ω⦄ ⦃st : Stairs T τ Y r⦄ ⦃D₀ b good⦄,
  Decides (Subquotient₃.WildSymbols X X' α) (st.stage D₀) c top (s.countable.image even) b (some ∘ part) none good → ∀ ⦃I : Type⦄ ⦃l : Filter I⦄ ⦃n w : I → ℕ⦄
  ⦃x : ∀ i, st.StableSubquotientData (Subquotient₃.WildSymbols X X' α) (n i) (w i) D₀ (even '' s.Q)⦄, Stairs.IsScaleLevelFamily l x m →
  (∀ i a, Laurent.Lies s.Q a → ((x i).wild (.inr a)).1 = (x i).B.φ (ψ (ev (emb _ _ (const a))))) → ∀ ⦃A : Subring (Fn Y)⦄, (∀ n o, (st.stage D₀ n).ρ.cross.degrees.IsTame (Wide.rings b A o)) →
  ∀ ⦃f : Line.Product ι X X'⦄ ⦃fits : f.lines.Fits H H'⦄ ⦃a e⦄ (L : ∀ i, Words.Letters (Lift.Sym 𝐀) (Subquotient₃.OwnSymbol X) (Subquotient₃.Shared X) (st.stage D₀ (n i)).ρ.cross.degrees (even '' s.Q))
  (arrow : ∀ i a, (L i).arrow a ∈ (L i).ring ∨ (L i).arrow a ∈ (st.stage D₀ (n i)).𝔠) (p : I → κ → Part 𝐀),
  (∀ i, (∀ y ∈ s.flat, ψ y ∈ A ⊓ (L i).ring) ∧ ∀ e, (L i).letter e = ψ (s.letter e)) →
  (∀ᶠ i in l, ∀ ω, letI Z := (x i).item ω (L i) (arrow i) (ruleOf (p i) v); good Z ∧ IsGlobal N M A κ fits a c (e / 2 ^ n i) Z) →
    ∀ᶠ i in l, (x i).Exceeds (L i) (p i) (fun k => weight v (some ∘ part) k 0 - weight v (some ∘ part) k 1) (Subquotient₃.polyOf list) ε

variable (τ r H') in
theorem eventually_exceeds [RamanujanBound.IsHard (lin (ConstantUltraPower Y))] {part : Fin 3 ↪ Γ} (bits : ∀ k p, weight v (some ∘ part) k p = 0 ∨ weight v (some ∘ part) k p = 1)
    (rounds : Line.HasRounds ι d d' M N G) (G0 : 0 ≤ G) (far : (Lift.numbers d').N < M ∧ M ≤ N) (big : 3 * (Fintype.card κ * Lift.huge d') ≤ top) {c₀ : ℝ≥0} (c0 : 0 < c₀) (c₁ m : ℝ≥0)
    {ε : ℝ} (pos : 0 < ε) : ∀ᶠ θ in 𝓝[>] 0, ∀ s : Subquotient₃.Script list δ N g U, s.IsTied const θ → ∀ c ∈ Set.Icc c₀ c₁, IsAccurate τ r H' v ψ const M top s part c m ε := by
  refine (eventually_small (V := surface Y ⊤) (r := r) (H' := H') list δ N g U ψ const bits rounds G0 far big c0 c₁ m pos).mono ?_
  intro θ main s tied c bounds Ω T st D₀ b good decides I l n w x steady consts A tame f fits a e L arrow p letters paired
  have lifts i : ∃ ω : (x i).Lifts, ∀ a, Laurent.Lies s.Q a → ω.map (.inr a) = induced (x i).B.φ (C (ψ (ev (emb _ _ (const a))))) :=
    ((x i).exists_lifts (S := .inr '' {a | Laurent.Lies s.Q a}) (a := Sum.elim 0 fun a => ψ (ev (emb _ _ (const a))))
      (Set.forall_mem_image.2 fun a m => ⟨ψ.lies_iff.2 (lies_move even ((emb _ _).lies_iff.2 (const.lies_iff.2 m))), consts i a m⟩)).imp fun _ h a m => h _ ⟨a, m, rfl⟩
  choose ω eq using lifts
  have key := main s tied c bounds decides tame (l := l) (fits := fits) (a := a) (e := e) fun i => (x i).item (ω i) (L i) (arrow i) (ruleOf (p i) v)
  specialize key steady.late (steady.inside ω L arrow _) (steady.stableFamily_norm_bound ω L arrow _ b tame) (steady.size.mono fun i => (x i).len_le)
  specialize key letters (fun i => ⟨p i, rfl⟩) eq (paired.mono fun i h => h (ω i))
  refine key.mono fun i h => ?_
  exact Stairs.StableSubquotientData.exceeds (x := x i) (L := L i) (p := p i) (ω := ω i) (arrow := arrow i) (o := none) (y := Subquotient₃.polyOf list) (s.countable.image _) (((letters i).2 _).trans (map_one ψ)) bits
    (Subquotient₃.made_poly list) h

end FormsAsCovers.Summit.Far.End
