import Gln.AbelianVarieties.PadicPeriodBound.GradedLattices.GradedLatticeStatements
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.ComplexReduction.Main

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundGradedLattices
open AbcFoundations HCone HeightLimitLattices
universe u v
namespace Pl
variable {U : Ultrafilter ℕ} {f g a b c d a' b' c' d' : ℕ → ℝ}

def LeUpToNullSequence (U : Ultrafilter ℕ) (f g : ℕ → ℝ) : Prop := ∀ ε > 0, ∀ᶠ j in (U : Filter ℕ), f j ≤ g j + ε
theorem LeUpToNullSequence.of_ev (h : ∀ᶠ j in (U : Filter ℕ), f j ≤ g j) : LeUpToNullSequence U f g := fun _ e => h.mono fun _ k => by linarith
theorem LeUpToNullSequence.rfl : LeUpToNullSequence U f f := .of_ev (.of_forall fun _ => le_rfl)
theorem LeUpToNullSequence.add (h : LeUpToNullSequence U a b) (h' : LeUpToNullSequence U c d) : LeUpToNullSequence U (fun j => a j + c j) fun j => b j + d j := fun ε e => by
  filter_upwards [h (ε / 2) (by positivity), h' (ε / 2) (by positivity)] with j x y
  linarith
theorem LeUpToNullSequence.ev (h : LeUpToNullSequence U a b) (k : ∀ᶠ j in (U : Filter ℕ), f j - g j ≤ a j - b j) : LeUpToNullSequence U f g := fun ε e => by
  filter_upwards [h ε e, k] with j x y
  linarith
theorem LeUpToNullSequence.lin (h : LeUpToNullSequence U a b) (k : ∀ j, f j - g j ≤ a j - b j := by intro j; linarith) : LeUpToNullSequence U f g := h.ev (.of_forall k)
theorem LeUpToNullSequence.trans (h : LeUpToNullSequence U a b) (h' : LeUpToNullSequence U b c) : LeUpToNullSequence U a c := (h.add h').lin
theorem le_of_to {x : ℝ} (h : Tendsto f U (𝓝 x)) : LeUpToNullSequence U f (fun _ => x) ∧ LeUpToNullSequence U (fun _ => x) f :=
  ⟨fun ε e => (h.eventually_lt_const (by linarith : x < x + ε)).mono fun _ k => k.le,
    fun ε e => (h.eventually_const_lt (by linarith : x - ε < x)).mono fun _ k => by linarith⟩
theorem to_of_le {x : ℝ} (h : LeUpToNullSequence U f fun _ => x) (h' : LeUpToNullSequence U (fun _ => x) f) : Tendsto f U (𝓝 x) :=
  Metric.tendsto_nhds.2 fun ε e => by
    filter_upwards [h (ε / 2) (by positivity), h' (ε / 2) (by positivity)] with j p q
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
theorem LeUpToNullSequence.const {x y : ℝ} (h : LeUpToNullSequence U (fun _ => x) fun _ => y) : x ≤ y :=
  le_of_forall_pos_le_add fun ε e => (h ε e).exists.elim fun _ k => k
theorem le_of_diag {m : ℕ → ℕ} (hm : Tendsto m U atTop)
    (h : ∀ᶠ j in (U : Filter ℕ), f j ≤ g j + 1 / ((m j : ℝ) + 1)) : LeUpToNullSequence U f g :=
  (le_of_to (tendsto_one_div_add_atTop_nhds_zero_nat.comp hm)).1.ev (h.mono fun j k => by
    simp only [Function.comp]; linarith)

structure Soft (U : Ultrafilter ℕ) (X : Type 1) where
  R : X → X → Prop
  add : X → X → X
  meet : X → X → X
  l : X → ℕ → ℝ
  refl : ∀ x, R x x
  trans : ∀ {x y z}, R x y → R y z → R x z
  inl : ∀ x y, R x (add x y)
  inr : ∀ x y, R y (add x y)
  sup : ∀ {x y z}, R x z → R y z → R (add x y) z
  fst : ∀ x y, R (meet x y) x
  snd : ∀ x y, R (meet x y) y
  inf : ∀ {x y z}, R z x → R z y → R z (meet x y)
  mono : ∀ {x y}, R x y → LeUpToNullSequence U (l x) (l y)
  m₁ : ∀ x y, LeUpToNullSequence U (fun j => l (add x y) j + l (meet x y) j) fun j => l x j + l y j
  m₂ : ∀ x y, LeUpToNullSequence U (fun j => l x j + l y j) fun j => l (add x y) j + l (meet x y) j
  diag : ∀ a : ℕ → X, ∃ q : ℕ → ℕ → Prop, (∀ n, ∀ᶠ j in (U : Filter ℕ), q n j) ∧ ∀ m : ℕ → ℕ, Tendsto m U atTop →
    (∀ᶠ j in (U : Filter ℕ), q (m j) j) → ∃ b, ∀ j, l b j = l (a (m j)) j ∧
      ∀ z, l (add z b) j = l (add z (a (m j))) j ∧ l (add b z) j = l (add (a (m j)) z) j

namespace Soft
variable {X : Type 1} {P : Soft U X} {x y z : X}
def le (P : Soft U X) (x y : X) : Prop := LeUpToNullSequence U (P.l (P.add x y)) (P.l y)
theorem of_R (h : P.R x y) : P.le x y := P.mono (P.sup h (P.refl y))
theorem anti (x) (h : P.R y z) : LeUpToNullSequence U (fun j => P.l (P.add x z) j + P.l y j) fun j => P.l (P.add x y) j + P.l z j :=
  (((P.mono (P.inf (P.fst x y) (P.trans (P.snd x y) h))).add (P.m₂ x y)).add (P.m₁ x z)).lin
theorem le.trans (h : P.le x y) (h' : P.le y z) : P.le x z :=
  ((((anti x (P.inl y z)).add (P.mono (P.sup (P.inl x (P.add y z)) (P.trans (P.inr y z) (P.inr x _))))).add h).add h').lin
theorem le.sup (h : P.le x z) (h' : P.le y z) : P.le (P.add x y) z :=
  ((((anti x (P.inr y z)).add (P.mono (P.sup (P.sup (P.inl x (P.add y z)) (P.trans (P.inl y z) (P.inr x _)))
    (P.trans (P.inr y z) (P.inr x _))))).add h).add h').lin
theorem le.inf (h : P.le z x) (h' : P.le z y) : P.le z (P.meet x y) :=
  (((((LeUpToNullSequence.add ((of_R (P.fst z x)).trans h') (P.mono (P.inf (P.trans (P.fst (P.meet z x) y) (P.fst z x))
    (P.inf (P.trans (P.fst (P.meet z x) y) (P.snd z x)) (P.snd (P.meet z x) y))))).add h).add (P.m₂ z x)).add
    (P.m₂ (P.meet z x) y)).add (P.m₁ z (P.meet x y))).lin
theorem le.len (h : P.le x y) : LeUpToNullSequence U (P.l x) (P.l y) := (P.mono (P.inl x y)).trans h
theorem le.rev (h : P.le x y) (k : LeUpToNullSequence U (P.l y) (P.l x)) : P.le y x :=
  ((P.mono (P.sup (P.inr _ _) (P.inl _ _))).trans h).trans k
theorem le.left (h : P.le x y) (z) : P.le x (P.add y z) := h.trans (of_R (P.inl _ _))
theorem le.right (h : P.le x y) (z) : P.le x (P.add z y) := h.trans (of_R (P.inr _ _))

theorem exists_int (hU : (U : Filter ℕ) ≤ atTop) (P : Soft U X) {lo hi : X} (h : P.le lo hi) {M : ℝ}
    (hM : LeUpToNullSequence U (P.l hi) fun j => P.l lo j + M) : ∃ (G : Type 1) (_ : RkLat G) (cls : {x // P.le lo x ∧ P.le x hi} → G),
    (∀ x, Tendsto (fun j => P.l x.1 j - P.l lo j) U (𝓝 (val (cls x)))) ∧ (∀ x y, P.le x.1 y.1 → cls x ≤ cls y) ∧
    (∀ x y z, z.1 = P.add x.1 y.1 → cls z = cls x ⊔ cls y) ∧ ∀ x, P.le hi x.1 → cls x = ⊤ := by
  let I := {x // P.le lo x ∧ P.le x hi}
  let L : I → ℝ := fun x => ulim U fun j => P.l x.1 j - P.l lo j
  have tL : ∀ x : I, Tendsto (fun j => P.l x.1 j - P.l lo j) U (𝓝 (L x)) := fun x => tendsto_ultralimit_of_bounded U (C := |M| + 2) (by
    filter_upwards [x.2.1.len 1 one_pos, x.2.2.len 1 one_pos, hM 1 one_pos] with j p q r
    rw [abs_le]; constructor <;> linarith [le_abs_self M, abs_nonneg M])
  have e₁ := fun x => (le_of_to (tL x)).1
  have e₂ := fun x => (le_of_to (tL x)).2
  have iff : ∀ x y : I, L x ≤ L y ↔ LeUpToNullSequence U (P.l x.1) (P.l y.1) := fun x y =>
    ⟨fun k => ((e₁ x).add (e₂ y)).lin, fun k => LeUpToNullSequence.const (U := U) ((k.add (e₂ x)).add (e₁ y)).lin⟩
  let ad : I → I → I := fun x y => ⟨P.add x.1 y.1, x.2.1.left _, x.2.2.sup y.2.2⟩
  let me : I → I → I := fun x y => ⟨P.meet x.1 y.1, x.2.1.inf y.2.1, (of_R (P.fst _ _)).trans x.2.2⟩
  have dg : ∀ (a u v : ℕ → I) (c : ℝ), (∀ m n, m ≤ n → P.le (u m).1 (a n).1 ∧ P.le (a n).1 (v m).1) →
      Tendsto (fun n => L (a n)) atTop (𝓝 c) → ∃ b : I, (∀ n, P.le (u n).1 b.1 ∧ P.le b.1 (v n).1) ∧ L b = c := by
    intro a u v c H hc
    obtain ⟨q, hq, hb⟩ := P.diag fun n => (a n).1
    obtain ⟨m, hm, k⟩ := exists_diag U hU (fun n j => (q n j ∧ P.l (a n).1 j - P.l lo j ≤ L (a n) + 1 / ((n : ℝ) + 1) ∧
        L (a n) ≤ P.l (a n).1 j - P.l lo j + 1 / ((n : ℝ) + 1)) ∧ ∀ i ∈ Finset.range (n + 1),
        P.l (P.add (u i).1 (a n).1) j ≤ P.l (a n).1 j + 1 / ((n : ℝ) + 1) ∧
        P.l (P.add (a n).1 (v i).1) j ≤ P.l (v i).1 j + 1 / ((n : ℝ) + 1)) fun n =>
      ((hq n).and ((e₁ _ _ (by positivity)).and (e₂ _ _ (by positivity)))).and ((eventually_all_finset _).2 fun i hi =>
        have := H i n (by have := Finset.mem_range.1 hi; omega)
        (this.1 _ (by positivity)).and (this.2 _ (by positivity)))
    obtain ⟨b, e⟩ := hb m hm (k.mono fun j p => (p _ le_rfl).1.1)
    have k' : ∀ n, P.le (u n).1 b ∧ P.le b (v n).1 := fun n => by
      constructor <;> refine le_of_diag hm ?_ <;> filter_upwards [k, hm.eventually_ge_atTop n] with j p r <;>
        have := (p _ le_rfl).2 n (Finset.mem_range.2 (by omega))
      · rw [((e j).2 _).1, (e j).1]; exact this.1
      · rw [((e j).2 _).2]; exact this.2
    have t := le_of_to (hc.comp hm)
    refine ⟨⟨b, (u 0).2.1.trans (k' 0).1, (k' 0).2.trans (v 0).2.2⟩, k', ultralimit_eq_of_tendsto₂ (to_of_le
      (LeUpToNullSequence.trans (le_of_diag hm (k.mono fun j p => ?_)) t.1) (t.2.trans (le_of_diag hm (k.mono fun j p => ?_))))⟩
    · rw [(e j).1]; exact (p _ le_rfl).1.2.1
    · rw [(e j).1]; exact (p _ le_rfl).1.2.2
  let tp : I := ⟨hi, h, of_R (P.refl _)⟩
  let bt : I := ⟨lo, of_R (P.refl _), h⟩
  obtain ⟨G, _, cls, -, hv, hR, ha, -, ht, -⟩ := PreLat.exists_rkLat (X := I)
    { R := fun x y => P.le x.1 y.1, add := ad, meet := me, top := tp, bot := bt, L := L
      refl := fun _ => of_R (P.refl _), trans := le.trans, inl := fun _ _ => of_R (P.inl _ _)
      inr := fun _ _ => of_R (P.inr _ _), sup := le.sup, fst := fun _ _ => of_R (P.fst _ _)
      snd := fun _ _ => of_R (P.snd _ _), inf := le.inf, le_top := fun x => x.2.2, bot_le := fun x => x.2.1
      mono := fun k => (iff _ _).2 k.len
      modular := fun x y => le_antisymm
        (LeUpToNullSequence.const (U := U) (((((P.m₁ x.1 y.1).add (e₂ (ad x y))).add (e₂ (me x y))).add (e₁ x)).add (e₁ y)).lin)
        (LeUpToNullSequence.const (U := U) (((((P.m₂ x.1 y.1).add (e₁ (ad x y))).add (e₁ (me x y))).add (e₂ x)).add (e₂ y)).lin)
      L_bot := ultralimit_eq_of_tendsto₂ (by simpa [bt] using tendsto_const_nhds)
      up := fun a k c hc => (dg a a (fun _ => tp) c (fun m n l => ⟨(iff (ad _ _) _).1 (k m n l), (a n).2.2⟩) hc).imp
        fun b p => ⟨fun n => (iff (ad _ _) _).2 (p.1 n).1, p.2⟩
      down := fun a k c hc => (dg a (fun _ => bt) a c (fun m n l => ⟨(a n).2.1, (iff (ad _ _) _).1 (k m n l)⟩) hc).imp
        fun b p => ⟨fun n => (iff (ad _ _) _).2 (p.1 n).2, p.2⟩ }
  exact ⟨G, inferInstance, cls, fun x => hv x ▸ tL x, hR, fun x y z e => (congrArg cls (Subtype.ext e)).trans (ha x y),
    fun x k => top_le_iff.1 (ht ▸ hR tp x k)⟩
end Soft
end Pl

end PeriodBoundGradedLattices
