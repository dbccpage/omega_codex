import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.TorusMonomials
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.LocalComparison.ProjectionFormula
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.TorsionSheavesShort.Kernels.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Base.LegPencils

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Far

open Filter GaussianFoundations.Laurent Grand Grand.Limit Main Diagonal.True
open Grand.Variety (emb)
open FormsAsCovers.Graph (Meets)

section

variable {P : Type} {d : ℕ} [Meets d P] {W : Counted P} (A : W.Atlas)

def reached : Submodule ℚ W.E := ⨆ m, (A.piece m).V

variable {A} in
theorem mem_reached {ψ} : ψ ∈ reached A ↔ ∀ᶠ m in atTop, ψ ∈ (A.piece m).V :=
  (Submodule.mem_iSup_of_directed _ A.mono.directed_le).trans ⟨fun ⟨m, h⟩ => (eventually_ge_atTop m).mono fun _ l => A.mono l h, Eventually.exists⟩

instance countable_reached : Countable (reached A) := Set.Countable.to_subtype <| (Set.countable_iUnion (t := fun m => ((A.piece m).V : Set W.E)) fun m =>
  have := (A.piece m).chart.finite; Finsupp.Countable.of_moduleFinite (R := ℚ) (M := (A.piece m).V)).mono fun _ h => Set.mem_iUnion.2 (mem_reached.1 h).exists

def torusOf : Torus (reached A) A.model where
  x := W.x.compAddMonoidHom (reached A).subtype.toAddMonoidHom
  ord := .mk' (fun φ p => -W.val p φ) fun _ _ => funext fun p => by simp [add_comm]
  chart φ := let ⟨m, h⟩ := (mem_reached.1 φ.2).exists; ⟨m, ⟨φ, h⟩, (A.piece m).x _, funext fun _ => (neg_neg _).symm⟩

end

variable {G : Given} {C : Choices G}

abbrev _root_.FormsAsCovers.Summit.Main.Scene.chained (X : Scene G) := Wild.Base.chained X.T X.target.square.full

abbrev _root_.FormsAsCovers.Summit.Main.Scene.exponent (X : Scene G) : Exponent (Graph.base G.n) →+ X.chained.counted.E := Wild.Base.exponent X.T X.target.square.full

variable {A : C.chained.counted.Atlas} {φ : Exponent (Graph.base G.n)} (m : C.exponent φ ∈ reached A)

theorem ord_exponent : (torusOf A).ord ⟨_, m⟩ = fun p => (Wild.Base.chain C.T C.target.square.full p).val φ :=
  funext fun p => neg_eq_iff_eq_neg.2 (Wild.Base.val_exponent _ _ p φ)

theorem pull_ord (ψ) : C.chained.pull ((torusOf A).ord ψ) = fun p => -C.T.val p (C.target.square.full.hom.exp ψ.1) :=
  (map_neg C.chained.pull (C.chained.counted.val · ψ)).trans (congrArg Neg.neg (Counted.Base.descends_unit (B := C.chained) ψ.1).pull_eq)

theorem pull_exponent : C.chained.pull ((torusOf A).ord ⟨_, m⟩) = fun p => (C.pr p).det.val φ := by
  have e : C.exponent φ = C.T.lowExp C.target.square.full (-φ) 0 := by simp [Total.lowExp]; exact (add_zero _).symm.trans (congrArg _ (Pi.single_zero _).symm)
  refine (pull_ord _).trans (funext fun p => ?_)
  exact (congrArg (fun ψ => -C.T.val p (C.target.square.full.hom.exp ψ)) e).trans ((congrArg Neg.neg (C.T.val_lowExp C.target.square.full p (-φ) 0)).trans (by simp))

theorem fn_exponent (Y) : (torusOf A).fn Y ⟨_, m⟩ = (Wild.Base.monomials A Y).x ⟨φ, mem_reached.1 m⟩ := Units.ext rfl

variable (A) in
structure Bases {small} (K : Kernels C small) where
  one : Upon K.one.ready.B.toFibration K.one.ready.Φ.degrees (torusOf A) (small.V.comap (reached A).subtype) C.chained.pull
  two : Upon K.two.ready.B.toFibration K.two.ready.Φ.degrees (torusOf A) (small.V.comap (reached A).subtype) (C.chained.pull · ∘ Twin.π 0)
  projects : Wild.Base.Projects C.total one.isPull.linear ∧ Wild.Base.Projects C.square two.isPull.linear
  eq : one.change = C.target.square.full.hom.change ∧ two.change = C.target.square.fibres.hom.change

theorem val_square (X : Scene G) (ψ) : (Total.HasSquare.val X.T · (X.target.square.fibres.hom.exp ψ)) = X.chained.pull (X.chained.counted.val · ψ) ∘ Twin.π 0 := funext fun p =>
  (congrArg (Total.HasSquare.val X.T p) (expMap_expMap (Square.kinds X.hodge.𝓖 X.𝓗 X.surface 1) (.at' 0) Total.Core.lower ψ).symm).trans
    ((Total.HasSquare.val_expo_eq_val_proj ..).trans (congrFun (Counted.Base.descends_unit (B := X.chained) ψ).pull_eq.symm _))

theorem square_over_chained (X : Scene G) (A : X.chained.counted.Atlas) : ∀ᶠ B in X.target.square.counted.aligned, ∀ ⦃A'⦄ (above : X.target.square.Above A' B),
    ∃ f : A.model.Hom above.model (X.chained.pull · ∘ Twin.π 0), f.change = X.target.square.fibres.hom.change := by
  let k := X.target.square
  obtain ⟨_, f, -⟩ := (X.chained.eventually_hom A).exists
  filter_upwards [A.eventually_maps (W' := k.counted) k.fibres.hom] with B maps _ above
  obtain ⟨⟨a, p, first⟩, b, q, second⟩ := And.intro f.weak (above.over.hom 0).weak
  exact ⟨⟨⟨fun _ => f.isPull.apply _, fun c => (above.over.hom 0).isPull.convex (f.isPull.convex c)⟩, k.fibres.hom.change, (maps · |>.exp), (maps · |>.chart), 
    fun _ ψ => val_square X ψ.1,
    a * b, mul_pos p q, fun x => (first _).trans ((mul_le_mul_of_nonneg_left (second x) p.le).trans (mul_assoc ..).ge)⟩, rfl⟩

theorem big_of_flow_over_base {P P₀ α : Type} [Divisors P] [Divisors P₀] [Fintype α] {d e} {X : Summit.Model P d} {M : Summit.Model P₀ e} {B : Fibred C.𝓖 X α} {Φ : B.Flows} {pull}
    {g : M.Hom X pull} (h : Φ.Footing g) (two : B.e = 2) : ∃ D, IsConvex D ∧ ∃ c > 0, ∀ b : ℕ, c * b ^ 2 ≤ X.vol (X.first + (b : ℝ) • pull D) :=
  h.cube.imp fun _ ⟨convex, le⟩ => ⟨convex, B.big.imp fun _ => .imp_right fun k b => le_trans (by simpa only [two] using! k b) <|
    Summit.Free.vol_mono (X := X) (X.isConvex_first.plus (B.isConvex_Z b)) (X.isConvex_first.plus (Divisors.smul_mem b.cast_nonneg (g.isPull.convex convex)))
      (add_le_add_right (smul_le_smul_of_nonneg_left le b.cast_nonneg) _)⟩

set_option maxHeartbeats 800000 in
theorem eventually_bases (S : ∀ C : Choices G, Set C.target.square.full.source.E) (count : ∀ C, (S C).Countable) (early : ∀ C A, S { C with atlases := A } = S C) :
    ∀ᶠ C : Choices G in Main.choices G, ∃ A : C.chained.counted.Atlas, (∀ ψ ∈ S C, ψ ∈ reached A) ∧
      ∀ s : Finset _, ↑s ⊆ S C → ∀ K : Kernels C (C.smallChart s), Nonempty (Bases A K) := by
  refine eventually_choices.2 fun X => .of_forall fun k => .of_forall fun o => .of_forall fun N => .of_forall fun ε T => .of_forall fun bad => .of_forall fun η =>
    .of_forall fun κ L B => ?_
  obtain no | ⟨⟨some⟩⟩ := isEmpty_or_nonempty (Atlases X)
  · exact .of_forall fun _ => .of_forall fun _ above spare => no.elim ⟨_, _, above, spare⟩
  let C : Choices G := ⟨X, k, o, N, ε, T, η, κ, bad, L, B, some⟩
  have := (Set.countable_ofPred_finite_subset (count C)).to_subtype
  have : Countable {s : Finset X.target.square.full.source.E // ↑s ⊆ S C} :=
    Function.Injective.countable (β := {t | t.Finite ∧ t ⊆ S C}) (f := fun s => ⟨s.1, s.1.finite_toSet, s.2⟩) fun _ _ e => Subtype.ext (Finset.coe_injective (congrArg Subtype.val e))
  let h := X.target.square
  obtain ⟨A, mem, flow_over_base⟩ := (((eventually_countable_ball (count C)).2 fun ψ _ => X.chained.counted.eventually_mem ψ).and <|
    eventually_countable_forall.2 fun s : {s : Finset X.target.square.full.source.E // ↑s ⊆ S C} =>
      (Counted.eventually_flow_over_base (P' := X.T.P) (W := X.T.counted) (W₀ := X.chained.counted) h.full.fibres h.full.hom rfl (X.smallChart s.1)).and
        (Counted.eventually_flow_over_base (P' := Twin X.T.under) (W := h.counted) (W₀ := X.chained.counted) h.fibres h.fibres.hom rfl (X.smallChart s.1))).exists
  filter_upwards [X.chained.eventually_hom A] with one ⟨f, e⟩
  filter_upwards [square_over_chained X A, A.eventually_maps (W' := h.counted) h.fibres.hom] with two second maps above spare
  obtain ⟨g, e'⟩ := second above
  have same := early C ⟨one, two, above, spare⟩
  refine ⟨A, fun ψ m => mem_reached.2 (mem ψ (same.le m)), fun s sub K => ?_⟩
  obtain ⟨⟨a, S₁, x, x', -⟩, b, S₂, y, y', -⟩ := And.intro K.one_eq K.two_eq
  obtain ⟨first, second⟩ := flow_over_base ⟨s, sub.trans same.le⟩
  replace first := first (Y := one.places) a S₁ K.one.ready.Φ f x x' (congrArg (·.hom) e) fun ψ => (Counted.Base.descends_unit (B := X.chained) ψ).pull_eq.symm
  replace second := second (Y := above.places) b S₂ K.two.ready.Φ g y y' (congrArg (·.hom) e') (val_square X)
  refine ⟨⟨f, ?_, receives_of_flow_over_base first⟩, ⟨g, ?_, receives_of_flow_over_base second⟩, ⟨Wild.Base.projects X.chained h.full.covers one A,
    Wild.Base.projects_of above.places g (fun n _ => (maps n).mem) (val_square X) (Square.covers_link h.full.linkTwin h.full.source.𝓢 h.counted.𝓢
      (fun t _ => h.full.flow_twin t) h.full.source.dim h.counted.dim two_pos (by have := G.rank; omega)) (big_of_flow_over_base (C := C) second (by rw [y]))⟩, e, e'⟩
  · rw [x, e]; exact fun ψ m => ⟨_, ((X.smallChart s).emb_x h.full.hom ⟨ψ.1, m⟩).trans (h.full.hom.change_x _).symm⟩
  · rw [y, e']; exact fun ψ m => ⟨_, ((X.smallChart s).emb_x h.fibres.hom ⟨ψ.1, m⟩).trans (h.fibres.hom.change_x _).symm⟩

end FormsAsCovers.Summit.Far
