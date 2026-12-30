import Gln.GaussianModel.Arakelov.MatrixModules.BundleTensorProduct
import Gln.GaussianModel.Arakelov.Digits.AdmissibleForms

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov
open Filter Topology RamanujanBound RamanujanBound.Variety Arakelov.Graded Graded.Mod
open Maass (Scale)
open GaussianFoundations (Site)
open QuaternionForms (Gauge)
open Fintype (card)
open scoped ENNReal
variable {τ : Scale} {k σ K Λ : Type} [CommRing k] [Countable k] [Ring K] {X : Variety k} [X.Projective] {r c : ℕ} {a b e : X.G}

theorem exists_hotel {S T : Set Site} (s : S.Countable) (t : T.Countable) :
    ∃ e : Site ↪ Site, (∀ x, e x ∉ S) ∧ {x | e x ≠ x}.Countable ∧ ∀ x ∈ T \ S, e x = x := by
  classical
  have := s.to_subtype
  obtain ⟨u, i, n⟩ := Site.exists_new (S × ℕ) (s.union t)
  let v : S × ℕ ↪ Site := ⟨fun p => if p.2 = 0 then p.1 else u p, fun p q => by have := n p; have := n q; have := @i p q; grind⟩
  let e := Function.extend v (fun p => v (p.1, p.2 + 1)) id
  have E (x) : (∃ p, v p = x ∧ e x = v (p.1, p.2 + 1)) ∨ x ∉ Set.range v ∧ e x = x :=
    (em _).imp (.imp fun p h => ⟨h, h ▸ v.injective.extend_apply ..⟩) fun h => ⟨h, Function.extend_apply' _ _ _ h⟩
  refine ⟨⟨e, fun x y h => ?_⟩, fun x m => ?_, (Set.countable_range v).mono fun x h => ?_, fun x m => ?_⟩ <;> obtain ⟨p, rfl, a⟩ | a := E x
  · obtain ⟨q, rfl, b⟩ | b := E y <;> simp_all [Prod.ext_iff]
  · obtain ⟨q, rfl, b⟩ | b := E y; exacts [(a.1 ⟨_, b.symm.trans (h.symm.trans a.2)⟩).elim, a.2.symm.trans (h.trans b.2)]
  · exact n (p.1, p.2 + 1) (.inl (Set.mem_of_eq_of_mem a.symm m))
  · exact a.1 ⟨(⟨x, a.2 ▸ m⟩, 0), rfl⟩
  · exact ⟨p, rfl⟩
  · exact (h a.2).elim
  · have := n p; simp only [v, Function.Embedding.coeFn_mk] at m; grind
  · exact a.2

variable (Λ) in
theorem exists_layout [Countable Λ] : ∃ L : Layout Λ, {x | L.spare x ≠ x}.Countable :=
  have l : Λ ↪ Site := Classical.arbitrary _
  have ⟨e, h, c, _⟩ := exists_hotel (Set.countable_range l) Set.countable_empty
  ⟨⟨l, e, fun j s k => h s ⟨j, k⟩⟩, c⟩

instance [Countable Λ] : Inhabited (Layout Λ) := ⟨(exists_layout Λ).choose⟩

variable (τ) in
abbrev _root_.Maass.Scale.unit (i : τ) : ℕ+ := ⟨τ.N i, τ.N_pos i⟩

namespace Digit

variable (τ X) in
abbrev adm : Forms τ X.A X.G := forms X (.ofUnit τ.N .refl)

theorem adm_pow {f} (h : f ∈ X.deg a) : (adm τ X).deg a fun i => f ^ τ.N i := ⟨(Digits.power f .refl).admissible .refl, .of_forall fun _ => X.pow_mem h _⟩

variable (τ) in
abbrev axes (x : X.System (Fin (r + 1))) (cone : AddSubmonoid X.G := ⊤) (h : x.deg ∈ cone := by trivial) : (adm τ X).Axes r := ⟨cone, x.deg, h, _, fun j => adm_pow (x.mem j)⟩

variable {x : X.System σ} {y : (adm τ X).Axes r}

variable (x y) in
structure Among : Prop where
  unit : y.unit = x.deg
  val (j) : ∃ s, ∀ i, y.val j i = x.val s ^ τ.N i

theorem among (x : X.System (Fin (r + 1))) {cone h} : Among x (axes τ x cone h) := ⟨rfl, fun j => ⟨j, fun _ => rfl⟩⟩

section
variable {U V W : ℕ+ → Type} [∀ n, Fintype (U n)] [∀ n, Fintype (V n)] [∀ n, Fintype (W n)] {f : ∀ n, Matrix (U n) (V n) X.A} {g : ∀ n, Matrix (V n) (W n) X.A}

theorem Matrices.germ (h : Matrices X PNat.val a f) : Entries ((adm τ X).deg a) fun i => f (τ.unit i) := h.entries τ.unit .refl (.of_forall fun _ => rfl)

theorem IsSplit.germ (h : IsSplit x PNat.val c (b - a) f) (o : Among x y) : y.IsSplit c a b fun i => f (τ.unit i) := ⟨h.1.germ, fun j =>
  have ⟨s, e⟩ := o.val j; have ⟨_, m, k⟩ := h.out s; ⟨_, o.unit ▸ m.germ, .of_forall fun i => by rw [k, e, pow_mul']; rfl⟩⟩

theorem IsExact.germ [∀ n, DecidableEq (V n)] (h : IsExact x PNat.val c (b - a) (e - b) f g) (o : Among x y) : y.IsExact c a b e (f <| τ.unit ·) (g <| τ.unit ·) :=
  ⟨h.left.germ, h.right.germ, .of_forall fun _ => h.zero _, fun j =>
    have ⟨s, e⟩ := o.val j; have ⟨_, _, m, n, k⟩ := h.out s; ⟨_, _, o.unit ▸ m.germ, o.unit ▸ n.germ, .of_forall fun i => by rw [k, e, pow_mul']; rfl⟩⟩
end

theorem Arrow.Fits.rows {f : Arrow X} {T n} (h : f.Fits x T c n) : Arakelov.Fits (f.V <| τ.unit ·) n := h.card_le.imp fun _ h => .of_forall fun _ => le_self_add.trans (h _)
theorem Arrow.Fits.cols {f : Arrow X} {T n} (h : f.Fits x T c n) : Arakelov.Fits (f.W <| τ.unit ·) n := h.card_le.imp fun _ h => .of_forall fun _ => le_add_self.trans (h _)

variable (T : (adm τ X).graded.Mod K) (μ : Gauge K)

def count (n : ℕ) (f : Arrow X) : ℝ := (T.rank μ n f.a f.b (f.mat <| τ.unit ·)).toReal

theorem count_line : count T μ 0 (.line a) = T.len μ a := by
  have e {V : τ → Type} [∀ i, DecidableEq (V i)] : Entries ((adm τ X).deg (a - a)) fun i => (1 : Matrix (V i) (V i) X.A) := (Entries.one (adm τ X).one).cast
  refine congrArg ENNReal.toReal (.trans (le_antisymm (T.rank_mono μ .full .full e (.of_forall fun _ => ⟨default, default, by ext; simp [Matrix.one_apply]⟩))
    (T.rank_mono μ ⟨1, by simp⟩ ⟨1, by simp⟩ e (.of_forall fun _ => ⟨default, default, by ext; simp [Matrix.one_apply, eq_iff_true_of_subsingleton]⟩))) ?_)
  rw [T.rank_eq μ (Classical.arbitrary _) (.full τ _) (.full τ _) e, show Place.mat _ (.full τ (Fin 0)) (.full τ _) _ = 1 by ext; simp [Legs.mat_full, ← Pi.one_def],
    Mod.matrixRangeENNRank, LinearMap.range_eq_top.2 fun m => ⟨m, T.mat_one m⟩, length_rows]; simp

variable {T μ}

theorem isCount (o : Among x y) (dvd : ∀ q : ℕ+, ∀ᶠ i in τ.𝒰, (q : ℕ) ∣ τ.N i) {S} (fin : T.Finite μ S) (reg : ∀ a ∈ y.graded.near (Axes.span r c) S, T.koszulDefect μ y.graded a = 0) :
    IsCount x S c (τ.𝒰.map τ.unit) (count T μ) := by
  have len {V W : ℕ+ → Type} [∀ n, Fintype (V n)] [∀ n, Fintype (W n)] [∀ n, DecidableEq (V n)] [∀ n, DecidableEq (W n)] {n a b} {f : ∀ n, Matrix (V n) (W n) X.A}
      (h : Arrow.Fits ⟨a, b, f⟩ x S c n) (L : Layout (Fin n)) (P Q) : count T μ n ⟨a, b, f⟩ + (μ (T.arrow L P Q a b (f <| τ.unit ·)).ker ⊥).toReal = count T μ n (.free a V) := by
    have e := μ.range_add_ker (T.arrow L P Q a b (f <| τ.unit ·))
    rw [length_range μ h.split.1.germ (n := n), ← Mod.length, length_times μ (n := n)] at e
    have := ENNReal.add_ne_top.1 (e ▸ T.rank_ne_top μ h.rows h.rows (Entries.one (adm τ X).one).cast (fin _ h.left))
    exact (ENNReal.toReal_add this.1 this.2).symm.trans (congrArg _ e)
  have gap {U V W : τ → Type} [∀ n, Fintype (U n)] [∀ n, Fintype (V n)] [∀ n, Fintype (W n)] [∀ n, DecidableEq (U n)] [∀ n, DecidableEq (V n)] [∀ n, DecidableEq (W n)]
      {n a b e f g} (L : Layout (Fin n)) (O : Place _ U) (P : Place _ V) (Q : Place _ W) (h : y.IsExact c a b e f g) (m : b ∈ S) (Z) :
      μ (T.arrow L P Q b e g).ker Z = μ (T.arrow L O P a b f).range Z := by
    refine le_antisymm ((μ.triangle _ _ Z).trans (add_le_of_nonpos_left ((h.gap_le T L O P Q μ).trans ?_))) (μ.mono_left (h.range_le T L O P Q))
    simp [show T.defect μ y.graded _ = 0 from le_bot_iff.1 (iSup₂_le fun _ k => (reg _ (Axes.near_mono (Set.singleton_subset_iff.2 m) le_rfl k)).le)]
  refine ⟨fun q => (dvd q :), @fun U V W _ _ _ _ n a b e f g p q h => ?_, @fun U V V' W _ _ _ _ _ _ n a b e f g p q h p' q' => ?_,
    fun L _ _ h _ l => T.rank_times μ h.rows h.cols h.split.1.germ (fin _ h.left) (l.comp tendsto_map), @fun V W _ _ a b f _ => ⟨T.len μ a, fun m n t h l => ?_⟩⟩
  all_goals have L : Layout (Fin n) := Classical.arbitrary _
  · classical
    rw [← len q L q.rows.place q.cols.place, gap L p.rows.place _ _ (h.germ o) q.left, length_range μ h.left.germ (n := n), add_comm]; rfl
  · classical
    let O := (p.rows (τ := τ)).place; let P := (q.rows (τ := τ)).place; let Q := (q.cols (τ := τ)).place
    let P₁ := (p'.cols (τ := τ)).place; let P₂ := (q'.rows (τ := τ)).place
    obtain ⟨u, v, i, ex, hu, hv⟩ := T.exists_blocks L P P₁ P₂ b
    have k := μ.map_add_ker v (T.arrow L P Q b e (g <| τ.unit ·)).ker
    rw [μ.map_bot, gap L O _ _ (h.germ o) q.left, ← μ.map_bot, ← LinearMap.range_comp, hv O h.left.germ, length_range μ p'.split.1.germ (n := n),
      ex.linearMap_ker_eq, inf_comm, ← Submodule.map_comap_eq, μ.map_bot, LinearMap.ker_eq_bot.2 i, ← LinearMap.ker_comp, hu Q h.right.germ,
      gap L O _ _ (h.germ o) q.left, length_range μ h.left.germ (n := n)] at k
    have := ENNReal.add_ne_top.1 (k ▸ T.rank_ne_top μ p.rows p.cols h.left.germ (fin _ p.left))
    rw [← len q' L P₂ Q, count, ← k, ENNReal.toReal_add this.1 this.2, add_assoc, add_comm (count T μ n ⟨b, e, _⟩)]; rfl
  classical
  obtain ⟨s, ⟨-, le⟩, lim⟩ := (isCompact_Icc (a := 0) (b := t)).ultrafilter_le_nhds' (τ.𝒰.map fun i => (card (V (m, τ.unit i)) / τ.N i ^ n : ℝ)) <|
    (eventually_map.1 l).mono (q := fun i => (card (V (m, τ.unit i)) / τ.N i ^ n : ℝ) ∈ Set.Icc 0 t) fun i l => ⟨by positivity, (div_le_iff₀ (by have := τ.N_pos i; positivity)).2 ((le_add_of_nonneg_right (by positivity)).trans l)⟩
  have e {V : τ → Type} [∀ i, DecidableEq (V i)] : Entries ((adm τ X).deg (a - a)) fun i => (1 : Matrix (V i) (V i) X.A) := (Entries.one (adm τ X).one).cast
  have one : Arakelov.Fits (τ := τ) (fun _ => Unit) 0 := ⟨1, by simp⟩
  have k := T.rank_times μ one one e (fin _ h.left) lim
  have fits := one.prod h.rows
  simp only [zero_add, Matrix.one_kronecker_one] at k fits
  refine (abs_of_nonneg ENNReal.toReal_nonneg).trans_le ((ENNReal.toReal_mono (T.rank_ne_top μ fits fits e (fin _ h.left)) ?_).trans (k.trans_le ?_))
  · exact (T.rank_factor μ h.rows h.rows e e h.split.1.germ (by simp)).trans (T.rank_mono μ fits fits e (.of_forall fun _ => ⟨((), ·), ((), ·), by ext; simp [Matrix.one_apply]⟩))
  · rw [mul_comm, ← count_line]; exact mul_le_mul_of_nonneg_left le ENNReal.toReal_nonneg

end Digit
end Arakelov
