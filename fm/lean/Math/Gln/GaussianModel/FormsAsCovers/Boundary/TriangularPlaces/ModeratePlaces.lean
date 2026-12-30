import Gln.GaussianModel.FormsAsCovers.Boundary.TriangularPlaces.ChainBlocks
import Gln.GaussianModel.AllRanks.Values.Rank.Main

noncomputable section
namespace Grand.Value
open MeasureTheory Filter Topology
open FormsAsCovers.Boundary.Bars (Whole whole_of_radii)

theorem exists_countable_tests_eq_chain_val (n : ℕ) [NeZero n] : ∃ t : Set (Linked n), t.Countable ∧
    ∀ {A X : Type} [AddCommGroup A] [Module ℚ A] [TopologicalSpace X] [CompactSpace X] [T2Space X] (L : Ball.Laplacian n A X) {G},
      IsOrder G → (∀ d ∈ t, d.Holds L G) → ∃ c : Chain n, Whole c ∧ ∀ φ, c.val φ = G φ.val := by
  obtain ⟨t, B, k, h⟩ := Analysis.exists_list n
  refine ⟨t, k, @fun A X _ _ _ _ _ L G g p => ?_⟩
  let _ : Ball.Space X := { n, A, L }
  obtain ⟨R⟩ := Ball.exists_green X
  obtain ⟨c, e⟩ := Chain.Blocks.exists_loose_fwd (n := n) R.toRadii (NeZero.ne n)
  have green : c.fwd.green = R.green := congrArg (·.green) e
  exact ((h c.fwd.green G fun d m => green ▸ Analysis.passes R g.cont (p d m)).exists_chain_fwd g).imp fun _ =>
    .imp_left fun k => whole_of_radii (k.trans e)

open GaussianFoundations GaussianFoundations.Galois

open GaussianFoundations.Laurent QuaternionForms FunField in
theorem exists_linked_whole (n : ℕ) [NeZero n] : ∃ t : Set (Linked n), t.Countable ∧ ∀ {E : Type} [VField E] (A : Maass.Curve (lin E) (FarGroup n) (FarGroup n)) [A.IsLine] {G},
    IsOrder G → (∀ d ∈ t, d.HoldsOn A G) → ∃ c : Chain n, Whole c ∧ ∀ φ, c.val φ = G φ.val :=
  have ⟨t, c, k⟩ := exists_countable_tests_eq_chain_val n
  ⟨t, c, fun A _ _ g h => have ⟨_, _, _, _, F, _, _, _, z, _, fr, he⟩ := exists_closed A 1 (.id _); k F.laplacian g fun d m => (h d m).holds z fr he⟩

open Maass

namespace Rational

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {n : ℕ} [NeZero n] {P β J : Type} [MulAction (FarGroup n) P] [Points (FarGroup n) P]
  {C : Curve Ω (FarGroup n) P} [C.IsLine] {v : C.Var} {φ : Base.Flow v} {l : Filter (Frame Ω (FarGroup n) P)} [Finite β] {h : β → Lens φ} {c : β → ℝ}
  [Countable J] {𝒰 : Ultrafilter J} [Unbounded (𝒰 : Filter J)] {u : Exponent n → J → InvertibleMatrixClass Ω} (r : Rational φ l) (b : ∀ i, (h i).IsBase (c i) l id)
  (scales : ∀ i, (h i).Scales) (a : AreUnits (fun i => (h i).toHeight) (fun i => (h i).ρ) 𝒰 u) (S : ModeratePlaces (fun i => (h i).toHeight) 𝒰)

include r b scales a

theorem ae_whole (inv : ∀ i (σ : Exponent n), disc ((h i).ρ (Chain.shrink 2 σ.val)) ((h i).ρ σ) = 0) {s : Set (Exponent n)} (count : s.Countable) :
    ∀ᵐ x ∂S.μ, ∃ c : Chain n, Whole c ∧ ∀ σ ∈ s, c.val σ = S.order (u σ) x := by
  obtain ⟨G, m, g, ord⟩ := a.exists_isOrder S inv
  obtain ⟨t, ct, k⟩ := exists_linked_whole n
  filter_upwards [ae_line S fun N => ((r.bases b).frequently_run N.cast_add_one_pos Set.countable_empty).exists.imp fun _ => And.left,
    (ae_ball_iff ct).2 fun d _ => r.ae_holdsOn b scales a S m g ord d, (ae_ball_iff count).2 fun σ _ => ord σ] with x ⟨A, line⟩ holds ord
  have := line.line
  exact (k A (g x) fun d m => holds d m A line).imp fun c => .imp_right fun e σ m => (e σ).trans (ord σ m)

end Rational

open 𝔸

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n]

theorem ae_whole {β J : Type} [Finite β] [Countable J] {𝒰 : Ultrafilter J} [Unbounded (𝒰 : Filter J)] {s : β → FarHeightComposite L n} {H}
    (e : H = fun b => (s b).height) (S : ModeratePlaces H 𝒰) {u : Exponent n → J → InvertibleMatrixClass (Sht (matrices L) n)} (a : ∀ b σ, (s b).Agrees 𝒰 (u σ) σ)
    {t : Set (Exponent n)} (count : t.Countable) : ∀ᵐ x ∂S.μ, ∃ c : Chain n, Whole c ∧ ∀ σ ∈ t, c.val σ = S.order (u σ) x := by
  subst e
  obtain ⟨Z⟩ : Nonempty (Stage (matrices L) n) := inferInstance
  obtain ⟨h, far, rfl⟩ : ∃ (h : β → Lens Z.flow) (far : ∀ b, (Z.sight (h b)).IsFar), s = fun b => ⟨_, far b⟩ := by
    choose h e using fun b => Z.exists_lens (s b).isFar
    exact ⟨h, fun b => e b ▸ (s b).isFar, by simp only [e]⟩
  obtain ⟨l, fresh, ne, base⟩ := Z.exists_base
  choose c base using fun b => base (h b)
  obtain ⟨σ, down⟩ : ∃ σ : PartialFieldEmb Z.var.const (Sht (matrices L) n), ∀ {ι : Type} [Finite ι] (X : Lin.Sub _ ι), σ (Z.ext.emb X) = X := by
    rw [Z.isOver.const_eq]; exact ⟨Z.ext.emb.invOn, by simp⟩
  let T : Place.Transfer (fun b => (h b).toHeight) fun b => FarHeightComposite.height ⟨_, far b⟩ :=
    ⟨σ, Z.flow.le_const, Z.flow.rich.packings, (swaps_baseConstants Z.flow.rich.swaps).mono le_rfl Z.flow.le_old, by rintro _ _ _ ⟨X, m, rfl⟩; rwa [down],
      fun m z => by obtain ⟨X, rfl⟩ := Z.onto m; rwa [down]⟩
  have map {K : Lin} [Tensor K] (ρ : PartialFieldEmb Z.var.const K) (j : SitedFieldEmbedding _ K) (e : ∀ X : Lin.Sub _ (Unit ⊕ Unit), ρ (Z.ext.emb X) = j X) (X) :
      (InvertibleMatrixClass.emb Z.ext.emb X).Over Z.var.const ∧ (InvertibleMatrixClass.emb Z.ext.emb X).map ρ = InvertibleMatrixClass.emb j X := by
    obtain ⟨x, rfl⟩ : ∃ x, matrixClass x = X := ⟨X.rep, by simp⟩
    have m : Z.var.const (Auto.hom Z.ext.emb.toHom x).1.graph := by rw [Auto.graph_hom]; exact Z.isOver.const _
    rw [InvertibleMatrixClass.emb_matrixClass, InvertibleMatrixClass.emb_matrixClass, InvertibleMatrixClass.map_matrixClass _ m]
    exact ⟨InvertibleMatrixClass.over_matrixClass_iff.2 m, congrArg _ (Units.ext (Lin.Map.graph_injective (by rw [Auto.graph_map _ m, Auto.graph_hom, Auto.graph_hom, e])))⟩
  replace up (b) := map (h b).rationalConstantsEmbedding (Z.sight (h b)).emb fun _ => rfl
  replace down := map σ (.id _) down
  have units : AreUnits (fun b => (h b).toHeight) (fun b => (h b).ρ) 𝒰 fun σ j => InvertibleMatrixClass.emb Z.ext.emb (u σ j) :=
    ⟨fun _ _ => (down _).1, fun b σ => (a b σ).congr fun j => congrArg (disc · _) (up b _).2.symm⟩
  filter_upwards [Rational.ae_whole ⟨Z.full, Z.pointed, fun p _ => Z.frame_log p, ne, fresh⟩ base (fun b _ _ _ _ k z p q e c _ => Z.powers (far b) k z p q e c) units (S.comap T)
    (fun b => disc_shrink (far b) (.mk0 2 two_ne_zero)) count, (ae_ball_iff count).2 fun σ _ => S.order_comap T (units.scalarlike σ)] with x ⟨c, whole, e⟩ o
  exact ⟨c, whole, fun σ m => by simp only [e σ m, o σ m, T, (down _).2, InvertibleMatrixClass.emb_id]⟩

theorem ae_fixed_whole {β J : Type} [Finite β] [Countable J] {𝒰 : Ultrafilter J} [Unbounded (𝒰 : Filter J)] {s : β → FarHeightComposite L n} {H}
    (e : H = fun b => (s b).height) (S : ModeratePlaces H 𝒰) {u : Exponent n → J → InvertibleMatrixClass (Sht (matrices L) n)} (a : ∀ b σ, (s b).Agrees 𝒰 (u σ) σ)
    {t : Set (Exponent n)} (count : t.Countable) : ∀ᵐ x ∂S.μ, ∃ c : Chain n, c.IsFixed ∧ Whole c ∧ ∀ σ ∈ t, c.val σ = S.order (u σ) x := by
  obtain ⟨B⟩ := Exponent.HasBasis.out n
  filter_upwards [ae_chain e S a (Set.countable_range B.fn), ae_whole e S a (count.union (Set.countable_range B.fn))] with x ⟨c', f, k⟩ ⟨c, w, h⟩
  exact ⟨c, f.of_val (val_eq_of_basis B fun i => (h _ (.inr ⟨i, rfl⟩)).trans (k _ ⟨i, rfl⟩).symm), w, fun σ m => h σ (.inl m)⟩

end Grand.Value
