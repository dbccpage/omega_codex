import Gln.GaussianModel.AllRanks.ModeratePlaces.MatrixValues
import Gln.GaussianModel.MaassForms.RichFields.GenericMaps
import Gln.GaussianModel.QuaternionForms.Specialisation.Points.Main

noncomputable section

namespace Grand.Place

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Function
open GaussianFoundations.Laurent (lin toOp Op Products)
open QuaternionForms (CField VField consts OpsIn Special HasValue)

variable {Λ Ω : Lin} {ι κ : Type} [Finite ι] [Finite κ] [Tensor Λ] [Tensor Ω] {k F B : SubField Ω}

theorem exists_choice [Complete Ω] (r : k.Rich) {R : Ω.Sub (ι ⊕ κ)} (m : k R) : ∃ f : Ω.Map ι κ, k.HasMap f ∧ ∀ v w, R.Rel v w → R.Rel v (f v) := by
  obtain ⟨f, c, l⟩ := r.exists_map_near_rel m
  have z : (f.graph ⊓ R).comap .inr = ⊥ := by simp [Lin.Sub.comap_inf]
  have e : (f.graph ⊓ R).map .fst = R.map .fst := eq_of_le_of_rk_le (map_mono _ inf_le_right) <| by
    have a := rk_map_fst_add (f.graph ⊓ R)
    have b := rk_sup_add_inf f.graph R
    simp only [z, exc, top_sup_eq, rk_bot, rk_top, Lin.Map.rk_graph] at a b l
    linarith
  refine ⟨f, c, fun v w h => ?_⟩
  obtain ⟨w, p, q⟩ := mem_map_fst.1 (e.ge (mem_map_fst.2 ⟨w, h⟩))
  exact Lin.Map.rel_graph.1 p ▸ q

theorem exists_entries [Complete Λ] [Products Λ] (X Y : Λ.Sub ι) :
    ∃ A : ι → ι → Op Λ, ∀ {Ω : Lin} [Ranked Ω] (x : Spec Λ Ω), (∀ i j, ∃ b, HasValue x (A i j) b) → x (X ⊔ Y) = x X ⊔ x Y := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨f, -, h⟩ := exists_choice Products.out.rich (R := X.comap .snd ⊓ Y.comap (.fst - .snd : Mat (ι ⊕ ι) ι)) trivial
  obtain ⟨A, e⟩ := Op.exists_matrix (Γ := f.graph) (by simp) (by simp)
  replace e (u) : (fun k => ∑ i, A k i (u i)) = f u := funext ((e u _).1 (by simp))
  replace h (u) (m : u ∈ X ⊔ Y) : f u ∈ X ∧ u - f u ∈ Y := by
    obtain ⟨v, p, w, q, rfl⟩ := mem_sup.1 m
    simpa [Lin.Sub.Rel, Pi.add_def] using h (v + w) v (by simpa [Lin.Sub.Rel, Pi.sub_def] using ⟨p, q⟩)
  have sub {L : Lin} (A : ι → ι → Op L) (u : ι → L.M) :
      (fun k => ∑ i, ((if k = i then 1 else 0) - A k i) (u i)) = u - fun k => ∑ i, A k i (u i) := by ext; simp [DFunLike.ite_apply]
  refine ⟨A, fun x v => le_antisymm (fun u m => ?_) (sup_le (x.mono le_sup_left) (x.mono le_sup_right))⟩
  choose b v using v
  refine mem_sup.2 ⟨_, HasValue.matrix v (fun u m => e u ▸ (h u m).1) u m, _, ?_, add_sub_cancel ..⟩
  rw [← sub]
  exact HasValue.matrix (fun k i => HasValue.sub (a := if k = i then 1 else 0) (by split; exacts [.one, .zero]) (v k i))
    (fun u m => by rw [sub, e]; exact (h u m).2) u m

theorem exists_pPoint (x : Point B.lin Λ) : ∃ y : PPoint B Λ, ∀ {ι : Type} [Finite ι] (X : B.lin.Sub ι), y (B.incl X) = x X := by
  have e {ι : Type} [Finite ι] : ∀ X : B.lin.Sub ι, invFun (fun X => B.incl X) (B.incl X) = X := leftInverse_invFun fun _ _ => B.incl.toEmb.eq_iff.1
  refine ⟨⟨⟨fun X => x (invFun (fun X => B.incl X) X), fun m => ?_, fun m n l => ?_⟩, fun g X m => ?_⟩, fun X => congrArg _ (e X)⟩
  all_goals obtain ⟨X, rfl⟩ := B.exists_incl m
  · simp [e]
  · obtain ⟨Y, rfl⟩ := B.exists_incl n
    simpa only [e] using x.le_comap (B.incl.toEmb.le_iff.1 (by simpa using l))
  · dsimp only; rw [← B.incl.map_perm, e, e, x.map_perm]

structure Operators (k B : SubField Ω) where
  L : Type
  [field : CField L]
  products : Products B.lin
  ops : OpsIn L B.lin
  onto : Surjective ops
  const' {a : L} : a ∈ consts L ↔ k (B.incl (ops a).graph)

attribute [instance] Operators.field

theorem nonempty_operators [Complete Ω] {I : Type} {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] {B : SubField (FieldUltrapower 𝒰 Ω)} (r : k.Rich) (s : k.Swaps F)
    (l : k.upow 𝒰 ≤ B) (l' : B ≤ F.upow 𝒰) : Nonempty (Operators (k.upow 𝒰) B) := by
  have swap (g R) {ι : ℕ → Type} [∀ n, Finite (ι n)] (X : ∀ n, (FieldUltrapower 𝒰 Ω).Sub (ι n)) (c f) (m : ∀ n, B (X n)) :=
    (r.upow 𝒰).exists_swap_countable (fun n => le_baseConstants_of_swaps (s.upow 𝒰) (l' (m n))) g (R := R) c f
  have p : Products B.lin := Laurent.HasProducts.lin ⟨(r.upow 𝒰).packings.mono l, fun g R _ _ X c f m => (swap g R X c f m).imp fun _ h => ⟨l h.1, h.2⟩⟩
  have e {a : Op B.lin} : (k.upow 𝒰).HasMap (opIncl B a) ↔ k.upow 𝒰 (B.incl a.graph) := by rw [Class.HasMap, graph_opIncl]
  let _ : CField (Op B.lin) := {
    const := ((k.upow 𝒰).subring Unit).comap (opIncl B)
    isClosed_const := by
      convert ((k.upow 𝒰).closed _).preimage (B.incl.toEmb.continuous.comp Op.continuous_graph)
      exact Set.ext fun _ => e
    smul_const g a m := e.2 (by rw [Op.graph_smul, B.incl.map_perm]; exact (k.upow 𝒰).perm_mem g (e.1 m))
    regular_const {a} m := by
      obtain ⟨f, n, h⟩ := exists_choice (r.upow 𝒰) (R := (opIncl B a).graph.relSymm) (Class.comap _ m)
      obtain ⟨b, rfl⟩ := exists_opIncl (l n)
      refine ⟨b, n, opIncl_injective (Lin.Map.ext fun v => ?_)⟩
      simp only [rel_relSymm, Lin.Map.rel_graph] at h
      simpa using h _ v rfl
    fraction_const := by
      obtain ⟨Φ, p, m⟩ := (r.upow 𝒰).packings Bool
      have m : k.upow 𝒰 (packBase Φ) := Class.comap _ (Class.map _ m)
      obtain ⟨f, n, -, h⟩ := (r.upow 𝒰).exists_general_map_countable (Y := fun _ : Unit => (⊤ : (FieldUltrapower 𝒰 Ω).Sub Unit)) (fun _ => Class.top _) m
      obtain ⟨b, rfl⟩ := exists_opIncl (l n)
      have : rk ((opIncl B b).image ⊤) = ‖b‖ := by rw [Lin.Map.image, relImage_top, graph_opIncl, ← B.incl.map_map, B.incl.rk_eq]; rfl
      exact ⟨b, n, by rw [← this, h (), p.rk_base]; norm_num⟩
    swaps_const g T x c f := by
      obtain ⟨Θ, m, o, p, h⟩ := swap g T (fun n => B.incl (x n).graph) c f fun _ => B.incl_mem _
      obtain ⟨Θ, rfl⟩ := B.exists_incl (l m)
      obtain ⟨θ, u, rfl⟩ := Op.exists_unit (Θ := Θ) (by simpa only [isPacking_iff_rk, ← B.incl.map_map, B.incl.rk_eq] using p)
      exact ⟨θ, e.2 m, u, Op.lies_iff.2 (B.incl.on_iff.1 o), fun n => (Op.turn_graph u).1 (B.incl.toEmb.eq_iff.1 (by simpa [map_turn] using h n))⟩ }
  exact ⟨Op B.lin, p, .of (.id _), surjective_id, e⟩

namespace Operators

variable (O : Operators k B) {a b : O.L}

def map : O.L →+* Ω.Map Unit Unit := (opIncl B).comp O.ops.toRingHom

theorem graph_map (a) : (O.map a).graph = B.incl (O.ops a).graph := graph_opIncl _

theorem mem (a) : B (O.map a).graph := O.graph_map a ▸ B.incl_mem _

theorem injective : Injective O.map := opIncl_injective.comp (QuaternionForms.SpecialPoints.injective O.ops)

theorem exists_map {f : Ω.Map Unit Unit} (m : B f.graph) : ∃ a, O.map a = f := O.onto.exists.1 (exists_opIncl m)

theorem const : a ∈ consts O.L ↔ k (O.map a).graph := O.graph_map a ▸ O.const'

theorem graph_smul (g : Equiv.Perm Site) (a) : (O.map (g • a)).graph = perm g (O.map a).graph := by
  rw [graph_map, graph_map, O.ops.map_smul, Op.graph_smul, B.incl.map_perm]

theorem dist_graph (a b) : dist (O.map a).graph (O.map b).graph = 2 * ‖a - b‖ := by
  rw [graph_map, graph_map, B.incl.toEmb.dist_eq, Op.dist_graph, ← map_sub, O.ops.rank_map]

variable [Complete Ω]

theorem exists_points {J : Type} {E : J → Type} [∀ j, VField (E j)] (z : ∀ j, Special O.L (E j)) : ∃ x : ∀ j, PPoint B (lin (E j)),
    (∀ j a, ((ValuedPoint.mk _ (x j)).Finite (O.map a) ↔ a ∈ (z j).finite) ∧ (ValuedPoint.mk _ (x j)).val (O.map a) = z j a) ∧
    ∀ {ι : Type} [Finite ι] {X Y : Ω.Sub ι}, B X → B Y → ∃ A : ι → ι → O.L, ∀ j, (∀ i k, A i k ∈ (z j).finite) → x j (X ⊔ Y) = x j X ⊔ x j Y := by
  have := O.products
  choose y h using fun j => ((z j).existsUnique_point O.onto (.of (toOp (E j)))).exists
  choose x e using fun j => exists_pPoint (y j)
  have t (j a b) : (ValuedPoint.mk _ (x j)).Takes (O.map a) b ↔ a ∈ (z j).finite ∧ z j a = b :=
    (and_iff_right (O.mem a)).trans <| by
      rw [graph_map]; exact (e j _).congr_left.trans ((h j a _).trans (and_congr_right' (toOp _).injective.eq_iff))
  have f (j a) : (ValuedPoint.mk _ (x j)).Finite (O.map a) ↔ a ∈ (z j).finite := ⟨fun f => ((t j a _).1 f.takes).1, fun f => ((t j a _).2 ⟨f, rfl⟩).finite⟩
  refine ⟨x, fun j a => ⟨f j a, ?_⟩, fun m n => ?_⟩
  · by_cases m : a ∈ (z j).finite
    exacts [((t j a _).2 ⟨m, rfl⟩).val_eq, (ValuedPoint.val_of_not (mt (f j a).1 m)).trans ((z j).junk m).symm]
  obtain ⟨X, rfl⟩ := B.exists_incl m
  obtain ⟨Y, rfl⟩ := B.exists_incl n
  obtain ⟨A, s⟩ := exists_entries X Y
  choose A' q using fun i k => O.onto (A i k)
  exact ⟨A', fun j f => by rw [← B.incl.toHom.map_sup, e, e, e]; exact s _ fun i k => ⟨_, q i k ▸ (h j).hasValue (f i k)⟩⟩

end Operators

end Grand.Place
