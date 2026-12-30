import Gln.GaussianModel.AbcAndZeta.Foundations.RankModule.Completion
import Gln.GaussianModel.AbcAndZeta.Foundations.RankModule.Subquotient

open ValuedModule

namespace RankModule

variable {G : Type} [Monoid G]

section Submodule

variable {R : Type} [CommRing R] {M : RankModule R} {T : Type*} (U : T → M.Sub Unit)

theorem exists_hom_generates (top : ⊤ ∈ definableFrom U Unit) (c : M.Action G)
    (keeps : ∀ g a, (c g).app (U a) ∈ definableFrom U Unit) :
    ∃ (N : RankModule R) (φ : N.Hom M) (b : N.Action G) (V : T → N.Sub Unit),
      φ.IsEquivariant b c ∧ (∀ a, φ.app (V a) = U a) ∧
        ∀ ι [Fintype ι], Dense (definableFrom V ι) := by
  have closed := isClosedUnderMatrices_definableFrom U
  let limits : M.Subquotient 1 :=
    { carrier ι _ := closure (definableFrom U ι)
      isClosed _ _ := isClosed_closure
      mapSup_infComap_mem t _ hA _ hB :=
        ⟨closed.closure.mapSup hA t hB, closed.closure.infComap hA t hB⟩
      boundedOrder ι _ :=
        Subtype.boundedOrder (closed.closure.bot ι) (subset_closure (closed.top top ι))
      val_top _ _ := show dim ⊤ - dim ⊥ = _ by simp [dim_top, dim_bot] }
  let N := limits.rankModule (Ideal.Quotient.mk _)
  let φ : N.Hom M :=
    { app := Subtype.val
      app_infComap _ _ _ := Subquotient.coe_infComap rfl
      val_sub A B := by simpa using! (Subquotient.val_sub A B).symm }
  have moves (g ι) [Fintype ι] : Set.MapsTo (c g).app (definableFrom U ι) (definableFrom U ι) :=
    definableFrom_subset ((c g).isClosedUnderMatrices_preimage closed) (keeps g)
  let b : N.Action G := limits.action _ c fun g ι _ => (moves g ι).closure (by fun_prop)
  let V (a) : N.Sub Unit := ⟨U a, subset_closure (mem_definableFrom U a)⟩
  have generated ι [Fintype ι] : Dense (definableFrom V ι) := by
    have onto : definableFrom U ι ⊆ φ.app '' definableFrom V ι :=
      definableFrom_subset (φ.isClosedUnderMatrices_image (isClosedUnderMatrices_definableFrom V))
        fun a => ⟨_, mem_definableFrom V a, rfl⟩
    exact φ.isometry_app.isUniformInducing.isInducing.dense_iff.2 fun X => closure_mono onto X.2
  exact ⟨N, φ, b, V, fun _ _ _ _ => rfl, fun _ => rfl, generated⟩

end Submodule

variable {O K S T : Type} [CommRing O] [IsDomain O] [Field K] [Algebra O K] [IsFractionRing O K]
  [CommRing S] {σ : O →+* S} {M : RankModule K} {N : RankModule S} {U : T → M.Sub Unit}
  {b : M.Action G} {c : N.Action G}

theorem exists_reduction (generated : ∀ ι [Fintype ι], Dense (definableFrom U ι))
    (bot : ⊥ ∈ Set.range U) (V : T → N.Sub Unit)
    (same : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (v : Matrix κ ι O) (a : ι → T),
      dim (Sub.span (v.map σ) fun i => V (a i)) =
        dim (Sub.span (v.mapAlgebraMap K) fun i => U (a i)))
    (m : G → T → T) (hU : ∀ g a, U (m g a) = (b g).app (U a))
    (hV : ∀ g a, V (m g a) = (c g).app (V a)) :
    ∃ r : M.Reduction σ N, r.IsEquivariant b c ∧ ∀ a, r.app (U a) = V a := by
  let φ {ι : Type} [Fintype ι] (w : PositivePrimitiveFormula O T ι) := w.eval (algebraMap O K) U
  let ψ {ι : Type} [Fintype ι] (w : PositivePrimitiveFormula O T ι) := w.eval σ V
  have dim_eq {ι : Type} [Fintype ι] (w : PositivePrimitiveFormula O T ι) : dim (ψ w) = dim (φ w) := by
    simp only [φ, ψ, PositivePrimitiveFormula.eval, dim_map_infKer, ← Matrix.fromRows_map]
    exact congrArg₂ (· - ·) (same w.rows w.label) (same w.eqn w.label)
  have dense ι [Fintype ι] : DenseRange (φ (ι := ι)) :=
    (generated ι).mono fun _ => PositivePrimitiveFormula.exists_eval_eq bot
  obtain ⟨r, -, agree⟩ := exists_extension_of_denseRange (ψ := ψ) σ dense
    (fun w t w' => ⟨w.eval_infComap .., w.eval_infComap ..⟩)
    fun w w' => congrArg₂ (· - ·) (dim_eq w) (dim_eq w')
  have generator (a) : r.app (U a) = V a := by
    simpa [φ, ψ, PositivePrimitiveFormula.eval_box] using agree (.box fun _ : Unit => a)
  refine ⟨r, fun g ι _ A => ?_, generator⟩
  have moves (w : PositivePrimitiveFormula O T ι) : (b g).app (φ w) = φ (w.relabel (m g)) ∧
      (c g).app (ψ w) = ψ (w.relabel (m g)) := by
    simp only [φ, ψ, Hom.app_eval, ← hU, ← hV]
    exact ⟨rfl, rfl⟩
  refine (dense ι).induction_on A (isClosed_eq (by fun_prop) (by fun_prop)) fun w => ?_
  simp only [moves w, agree]

end RankModule
