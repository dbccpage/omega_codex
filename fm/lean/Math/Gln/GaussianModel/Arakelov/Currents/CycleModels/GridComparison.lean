import Gln.GaussianModel.Arakelov.Currents.CycleModels.ModelExistence

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
noncomputable section
namespace Arakelov.Current
open Filter Topology Function Finset MulOpposite QuaternionForms GaussianFoundations.Laurent Locus Submodule
open GaussianFoundations (Site)
open GaussianVarieties (Qbar Germs)
open Fintype (card)
variable {σ ι A σ' ι' A' σ'' ι'' A'' X X' F R E Λ : Type} [Fintype σ] [Fintype ι] [DecidableEq ι] [Nonempty ι] [CommRing A] [Algebra ℂ A] [Fintype σ'] [Fintype ι'] [DecidableEq ι']
  [Nonempty ι'] [CommRing A'] [Algebra ℂ A'] [Fintype σ''] [Fintype ι''] [DecidableEq ι''] [Nonempty ι''] [CommRing A''] [Algebra ℂ A''] [OpField F] [OpField R] [Algebra Qbar F]
  [Algebra Qbar R] [VField E] [Algebra Qbar ℂ] {γ : Germs F R} {Y : Locus σ ι A} {Y' : Locus σ' ι' A'} {Y'' : Locus σ'' ι'' A''} {τ : Maass.Scale} [Divisible τ] [Fintype Λ] [DecidableEq Λ]
  {p : Y.Map Y'} {q : Y.Map Y''}

namespace Grid

variable (Y τ) in
abbrev full (l : Λ ↪ Site) : Grid (∀ i : τ, (Λ → Fin (τ.N i)) → Y.sphere) Y τ := ⟨l, id⟩

theorem sees_full (l : Λ ↪ Site) (h : ∀ a : ι → ℚ, ∃ C, ∀ᶠ i in τ.𝒰, Module.finrank ℂ (Y.deg (τ.N i • a)) ≤ C * τ.N i ^ card Λ) : (full Y τ l).Sees := fun a => by
  obtain _ | _ := isEmpty_or_nonempty Y.sphere
  · exact ⟨Empty, inferInstance, Empty.elim, fun _ _ => .of_forall fun _ _ _ _ _ => isEmptyElim⟩
  obtain ⟨C, pos, h⟩ : ∃ C > 0, ∀ᶠ i in τ.𝒰, Module.finrank ℂ (Y.deg (τ.N i • a)) ≤ C * τ.N i ^ card Λ :=
    (h a).imp' (· + 1) fun C h => ⟨C.succ_pos, h.mono fun _ h => h.trans (by gcongr; simp)⟩
  choose y g le sum using fun i : τ => Y.exists_fekete isCompact_univ (Y.deg (τ.N i • a)) fun f m z => eq_zero_of_ev m (z · trivial)
  obtain ⟨x, e⟩ := (skolem (P := fun i (x : Fin C × (Λ → Fin (τ.N i)) → Y.sphere) => ∀ n, ∃ k, x k = y i n)).1 <| h.mono fun i l =>
    (Embedding.nonempty_of_card_le (by simpa using l)).elim fun e => ⟨extend e (y i ·) (Classical.arbitrary _), fun n => ⟨_, e.injective.extend_apply ..⟩⟩
  refine ⟨Fin C, inferInstance, fun k i j => x i (k, j), fun ε p => ?_⟩
  filter_upwards [h, e, (Maass.Scale.Poly.mul (.const C) (.pow (σ := τ) .N (card Λ))).le_exp p] with i h e l f m c k v
  grw [← sum i f m, map_sum, norm_sum_le_of_le (n := fun _ => c) _ fun n _ => ?_]
  · simpa using mul_le_mul_of_nonneg_right ((Nat.cast_le.2 h).trans l) ((norm_nonneg _).trans (k ⟨0, pos⟩ 0))
  obtain ⟨j, e⟩ := e n
  simpa [e] using norm_mul_le_of_le (k j.1 j.2) (le i n v trivial)

abbrev map (Q : Grid X Y τ) (p : Y.Map Y') : Grid X Y' τ := ⟨Q.legs, (p.pt <| Q.pt · · ·)⟩

theorem Sees.map {Q : Grid X Y τ} (h : Q.Sees) (s : Surjective p.pt) : (Q.map p).Sees := fun a => let ⟨κ, f, x, h⟩ := h (p.deg a)
  ⟨κ, f, x, fun ε l => (h ε l).mono fun _ h _ m c k => s.forall.2 fun v => by
    rw [← p.ev]; exact h _ (map_nsmul p.deg .. ▸ p.mem m) c (by simpa only [p.ev] using k) v⟩

variable (s : Splits p q) {Q : Grid X Y' τ} {Q' : Grid X' Y'' τ} (d : ∀ a b, Q.legs a ≠ Q'.legs b)

abbrev prod : Grid (X × X') Y τ := ⟨⟨_, Q.legs.injective.sumElim Q'.legs.injective d⟩, fun x i j => s.glue (Q.pt x.1 i (j ∘ .inl)) (Q'.pt x.2 i (j ∘ .inr))⟩

theorem Sees.prod (h : Q.Sees) (k : Q'.Sees) : (prod s d).Sees := fun a => by
  obtain ⟨a, b, rfl⟩ := s.onto a
  obtain ⟨⟨κ, _, x, h⟩, ν, _, y, k⟩ := h a, k b
  refine ⟨κ × ν, inferInstance, Prod.map x y, fun ε l => ?_⟩
  filter_upwards [h _ (half_pos l), k _ (half_pos l)] with i h k f m c le v
  rw [smul_add, ← map_nsmul, ← map_nsmul] at m
  obtain ⟨g, n, e⟩ := s.restrict_deg m (q.pt v)
  rw [← s.glue_pt v, ← e, ← add_halves ε, add_mul, Real.exp_add, mul_assoc]
  refine h g n _ (fun a j => ?_) _
  obtain ⟨g, n, e'⟩ := s.symm.restrict_deg (add_comm (p.deg _) _ ▸ m) (Q.pt (x a) i j)
  simp only [s.glue_symm] at e'
  rw [e, ← e']; exact k g n _ (fun b l => e' _ ▸ le (a, b) (Sum.elim j l)) _

end Grid

namespace Infinite
variable (𝔓 : Infinite τ γ E) {J : τ → Ideal A}

theorem exists_restrict (l : Λ ↪ Site) {Q : Grid X Y τ} (sees : Q.Sees) (e : Λ ≃ Q.Λ) : ∃ g : _ →ₗ[(𝒪 E)ᵐᵒᵖ] X → E,
    (∀ f w, g ((𝔓.space (Grid.full Y τ l).sample).form f w) = (𝔓.space Q.sample).form f (g w)) ∧ ((∀ x w, g (𝔓.coef x • w) = 𝔓.coef x • g w) ∧ ∀ w ∈ whole _ E, g w ∈ whole X E) ∧
      ∀ J a, ∀ w ∈ 𝔓.mark (.full Y τ l) J a, g w ∈ 𝔓.mark Q J a ∧ (g w = 0 → w = 0) := by
  obtain ⟨u, m, int, ⟨_, n, inv⟩, swap⟩ := exists_swap 𝔓 l (e.toEmbedding.trans Q.legs)
  have swap f : u * .ofMatrix l f = .ofMatrix Q.legs (fun i => (f i).submatrix (· ∘ e) (· ∘ e)) * u := (swap f).trans <| congrArg (· * u) <| Legs.mk_congr fun i =>
    (Rows.shift_shift ..).symm.trans <| congrArg (Rows.shift _) <| by
      ext x y
      exact (Rows.Lens.hom_apply ..).trans (ite_eq_left (e.surjective.injective_comp_right (extend_comp e.injective ..)))
  let π (x : X) (i : τ) (j : Λ → Fin (τ.N i)) := Q.pt x i (j ∘ e.symm)
  refine ⟨Module.toModuleEnd _ _ (𝔓.legs.op u) ∘ₗ .funLeft _ E π, fun ⟨f, t⟩ w => funext fun x => ?_, ⟨fun c _ => funext fun _ => (𝔓.commute _ c.unop).left_comm _,
    fun _ h _ => (integers E).mul_mem int (h _)⟩, fun J a w i =>
    ⟨(mark_le (L := .comap _ (𝔓.mark Q J a))).2 (fun f h c => ?_) i, fun z => ?_⟩⟩
  · change _ * (𝔓.legs.op _ * w _) = 𝔓.legs.op _ * (_ * w _)
    rw [← mul_assoc, ← mul_assoc, ← 𝔓.op_mul m (Sample.hom_mem _ _ t), ← 𝔓.op_mul (Sample.hom_mem _ _ t) m]
    obtain ⟨f, -, -, rfl⟩ := id t
    rw [show Q.sample.hom x f = _ from diag_eq Q.legs _, show (Grid.full Y τ l).sample.hom (π x) f = _ from diag_eq l _]
    simp only [Grid.sample_pt, extend_comp Q.legs.injective, extend_comp l.injective, vary_const, swap]
    congr; ext; simp [Matrix.diagonal_apply, π, comp_assoc, e.surjective.injective_comp_right.eq_iff]
  · have k : Q.Holds J a fun i j => f i (j ∘ e) := h.imp fun _ h => h.mono fun _ h _ => h _
    refine mem_mark k (𝔓.legs.op u * c) fun x => ?_
    change _ * (𝔓.legs.op _ * c) = 𝔓.legs.op _ * _
    rw [← mul_assoc, ← mul_assoc, ← 𝔓.op_mul m (h.mem _), ← 𝔓.op_mul (k.mem _) m, swap]; congr; ext; simp [Grid.table, π, comp_assoc]
  obtain ⟨κ, _, x, h⟩ := sees a
  obtain ⟨v, -, eq, -⟩ := 𝔓.interpolate (Q := .full Y τ l) (a := a) (x := π ∘ x) (fun ε p => (h ε p).mono fun _ h f m c k => h f m c fun n j => by simpa [π, comp_assoc] using k n (j ∘ e)) J
  have unit : IsUnit (𝔓.legs.op u) := .of_mul_eq_one _ ((𝔓.op_mul m n).symm.trans (by simp [inv]))
  exact funext fun y => (eq w i y).trans (sum_eq_zero fun k _ => mul_eq_zero_of_right _ (unit.mul_right_eq_zero.1 (congrFun z (x k))))

variable {𝔓}

theorem mark_map {Q : Grid X Y τ} {I : τ → Ideal A'} (l : ∀ i, I i ≤ (J i).comap p.ring) (a) : 𝔓.mark (Q.map p) I a ≤ 𝔓.mark Q J (p.deg a) := mark_le.2 fun f h c =>
  mem_mark (f := (p.ring <| f · ·)) (h.imp fun _ h => h.mono fun i h k => ⟨l i (h k).1, map_nsmul p.deg .. ▸ p.mem (h k).2.1, fun _ => p.ev .. ▸ (h k).2.2 _⟩) c fun _ => by
    unfold vector Grid.table; simp

theorem mul_mark (s : Splits p q) {Q : Grid X Y' τ} {Q' : Grid X' Y'' τ} (d : ∀ a b, Q.legs a ≠ Q'.legs b) {I I' a b v w} (l : ∀ i, ∀ f ∈ I i, ∀ g ∈ I' i, p.ring f * q.ring g ∈ J i)
    (m : v ∈ 𝔓.mark Q I a) (n : w ∈ 𝔓.mark Q' I' b) (off : Lies (𝔓.owner ⁻¹' Q'.sample.legs)ᶜ v) : (fun x => v x.1 * w x.2) ∈ 𝔓.mark (.prod s d) J (p.deg a + q.deg b) := by
  refine (mark_le (L := .comap (.mulLeft _ (v ∘ Prod.fst) ∘ₗ .funLeft _ E Prod.snd) (𝔓.mark (.prod s d) J _))).2 (fun g k c => ?_) n
  have comm {v : E} (h : Lies (𝔓.owner ⁻¹' Q'.sample.legs)ᶜ v) y : Commute (𝔓.vector Q' g y) v := ((𝔓.legs_lie (k.mem y)).apart h disjoint_compl_right).commute
  suffices (fun x => 𝔓.vector Q' g x.2 * v x.1) ∈ 𝔓.mark (.prod s d) J (p.deg a + q.deg b) by simpa only [(comm (off.apply _) _).eq, mul_assoc] using! mul_mem_mark this c
  refine (mark_le (L := .comap (.mulLeft _ (𝔓.vector Q' g ∘ Prod.snd) ∘ₗ .funLeft _ E Prod.fst) (𝔓.mark (.prod s d) J _))).2 (fun f h c => ?_) m
  refine mem_mark (f := fun i j => p.ring (f i (j ∘ .inl)) * q.ring (g i (j ∘ .inr))) ⟨h.choose + k.choose, ?_⟩ c fun x => (mul_assoc ..).symm.trans (congrArg (· * c) ?_)
  · filter_upwards [h.choose_spec, k.choose_spec] with i h k j
    exact ⟨l i _ (h _).1 _ (k _).1, by simpa only [map_nsmul, smul_add] using Locus.mul_mem (p.mem (h _).2.1) (q.mem (k _).2.1), fun v => by
      simpa only [map_mul, Map.ev, Nat.cast_add, add_mul, Real.exp_add] using norm_mul_le_of_le ((h _).2.2 _) ((k _).2.2 _)⟩
  refine (comm ((𝔓.legs_lie (h.mem x.1)).mono ?_) _).trans ((𝔓.op_mul (h.mem _) (k.mem _)).symm.trans (congrArg _ ((ofMatrix_mul (Grid.prod s d).legs ..).trans (congrArg _ ?_))))
  · intro; simp; grind
  · ext; simp [Grid.table]

end Infinite
end Arakelov.Current
