import Gln.GaussianModel.AllRanks.Growth.Main
import Gln.GaussianModel.AllRanks.ShtukaLowerBound.Preliminaries
import Gln.GaussianModel.AllRanks.Base.BoundedHeights

noncomputable section

namespace Grand.Sht

open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Far Lower

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {ι κ : Type} [Finite ι] [Finite κ] {ε : ℝ}

structure Bounded (A : (Sht (matrices L) n).Sub ι) : Prop where
  bdl (s : FarHeightComposite L n) : Bdl (s.emb A)
  uniform (H : FarHeight (matrices L) n) (μ : Mirror (matrices L) n) : Tendsto H.excess H.𝒰 atTop →
    ∃ b, ∀ R > 0, ht (H.emb (act _ (widen n R) A)) ≤ R ^ n * b ∧ ht (H.emb (μ (act _ (widen n R) A))) ≤ b

variable {A B : (Sht (matrices L) n).Sub ι}

omit [NeZero n] in
theorem Bounded.of_le (a : Bounded A) (b : Bounded B) {C : (Sht (matrices L) n).Sub κ}
    (h : ∀ (M : Lin) [World M] (σ : SitedFieldEmbedding _ M), Bdl (σ A) → Bdl (σ B) → HasSize (σ C) (ht (σ A) + ht (σ B)) 0) : Bounded C := by
  simp only [hasSize_zero] at h
  refine ⟨fun s => (h _ s.emb (a.bdl s) (b.bdl s)).1, fun H μ t => ?_⟩
  obtain ⟨⟨x, u⟩, y, v⟩ := And.intro (a.uniform H μ t) (b.uniform H μ t)
  refine ⟨x + y, fun R p => ⟨?_, ?_⟩⟩
  · exact (h _ _ (a.bdl ((FarHeightComposite.second H).act (widen n R))) (b.bdl _)).2.trans (mul_add (R ^ n) x y ▸ add_le_add (u R p).1 (v R p).1)
  · exact (h _ _ (a.bdl ((FarHeightComposite.first μ H).act (widen n R))) (b.bdl _)).2.trans (add_le_add (u R p).2 (v R p).2)

omit [NeZero n] in
theorem Bounded.mono (a : Bounded A) {C : (Sht (matrices L) n).Sub κ} (h : ∀ (M : Lin) [World M] (σ : SitedFieldEmbedding _ M) s, HasSize (σ A) s 0 → HasSize (σ C) s 0) : Bounded C :=
  a.of_le a fun M _ σ b _ => h M σ _ (.of_height_le₂ b (le_add_of_nonneg_left (Degrees.ht_nonneg b)))

theorem bounded_const (C : (Const L).Sub ι) : Bounded (const (matrices L) n C) :=
  ⟨fun s => (s.neutral_const C).1, fun H _ _ => ⟨0, by simp [(H.neutral_coeff C).2]⟩⟩

def Tame : GaussianFoundations.Class (Sht (matrices L) n) where
  Mem A := Short A ∧ Bounded A
  top {ι} _ := ⟨Short.top, by simpa using bounded_const (L := L) (n := n) (ι := ι) ⊤⟩
  inf a b := ⟨Short.inf a.1 b.1, a.2.of_le b.2 fun _ _ _ x y => by simpa using (HasSize.of_height_le₂ x le_rfl).inf (.of_height_le₂ y le_rfl)⟩
  map a := ⟨Short.map a.1, a.2.mono fun _ _ _ _ x => by simpa using x.map _⟩
  comap a := ⟨Short.comap a.1, a.2.mono fun _ _ _ _ x => by simpa using x.comap _⟩

theorem consts_le_tame : (consts (matrices L) n).toClass ≤ Tame := by rintro _ _ _ ⟨C, -, rfl⟩; exact ⟨short_const C, bounded_const C⟩

theorem tame_perm (g) (a : Tame A) : Tame (perm g A) := ⟨short_perm g a.1, a.2.mono fun _ _ σ _ x => by simpa [σ.map_perm] using x⟩

theorem tame_flow (ξ : ℝ) (a : Tame A) : Tame (flow _ n ξ A) := by
  have size (s : FarHeightComposite L n) := hasSize_zero.1 ((hasSize_of_scale ξ.exp_pos fun _ => s.tiltHt_flow A ξ).2 (.of_height_le₂ (a.2.bdl s) le_rfl))
  refine ⟨short_flow ξ a.1, fun s => (size s).1, fun H μ t => ?_⟩
  obtain ⟨b, h⟩ := a.2.uniform H μ t
  exact ⟨ξ.exp * b, fun R p => ⟨(size ((FarHeightComposite.second H).act (widen n R))).2.trans ((mul_le_mul_of_nonneg_left (h R p).1 ξ.exp_nonneg).trans_eq (mul_left_comm ..)),
    (size ((FarHeightComposite.first μ H).act (widen n R))).2.trans (mul_le_mul_of_nonneg_left (h R p).2 ξ.exp_nonneg)⟩⟩

theorem dense_tame : Dense {A : (Sht (matrices L) n).Sub ι | Tame A} := fun A => by
  obtain _ | _ := isEmpty_or_nonempty ι
  · exact subset_closure (top_unique (a := A) (fun y _ => Subsingleton.elim 0 y ▸ zero_mem A) ▸ Tame.top)
  have unit (X : (Sht (matrices L) n).Sub Unit) : Tame.closure X := Metric.mem_closure_iff.2 fun ε p =>
    let ⟨_, _, _, _, b, r, lip, d, x, y⟩ := vote_dense_bounded_height_coordInvariant X p
    ⟨_, ⟨vote_short_of_eq_coordInvariant (isGeneric _ n) b r lip (by rw [emb_model]; rfl), x, y⟩, (dist_comm ..).trans_lt d⟩
  obtain ⟨S, c, o⟩ := exists_on A
  obtain ⟨Φ, packs, m, off⟩ := Class.Ample.exists_packing ⟨⟨(consts _ n).closed, (consts _ n).perm_mem⟩, packings (matrices L) n⟩ ι c
  have := Tame.closure.unpack (subset_closure (consts_le_tame m)) (unit (pack Φ A))
  rw [packs.packs.unpack_pack] at this
  exact Class.IsCopyClosedClass.of_inf_pow (P := Tame.closure) ⟨fun _ _ => isClosed_closure, fun g _ m => map_mem_closure (perm g).continuous m fun _ => tame_perm g⟩
    ⟨S, o, (On _).packBase off⟩ packs.base_ne_bot this

theorem finiteOnLegs {A : (Sht (matrices L) n).Sub Unit} (a : Tame A) : FiniteOnLegs A := fun H μ => ⟨a.2.bdl (.second H), a.2.bdl (.first μ H)⟩

variable (L n)

theorem dimLe : (scaling (matrices L) n).DimLe (2 * frank n) := dimLe_of_dense (dense_tame.mono fun _ a => ⟨a.1, finiteOnLegs a⟩)

def tameData : TameData L n := ⟨Tame, consts_le_tame, fun A _ p => (dense_tame.exists_dist_lt A p).imp fun _ => And.imp_right (dist_comm ..).trans_lt,
  fun a => a.2.bdl, fun μ a => a.2.uniform _ μ, dimLe L n⟩

variable {L n} {X Y : Sys (Sht (matrices L) n)}

def IsTame (X : Sys (Sht (matrices L) n)) : Prop := ∃ A ≠ ⊤, Tame A ∧ sys ⊤ A = X

namespace IsTame

theorem «over» : IsTame X → X.Over (consts _ n) ⊤ | ⟨_, ne, _, e⟩ => e ▸ Count.over_top.2 ne

protected theorem one : IsTame (1 : Sys (Sht (matrices L) n)) := ⟨⊥, (Count.over_top (k := consts _ n)).1 .one, Tame.bot, rfl⟩

protected theorem mul (x : IsTame X) (y : IsTame Y) : IsTame (X * Y) := by
  have o := x.over.mul y.over
  obtain ⟨⟨A, -, a, rfl⟩, B, -, b, rfl⟩ := And.intro x y
  obtain ⟨g, S, on, off⟩ := exists_indep A B
  have e : sys ⊤ (A ⊔ perm g B) = sys ⊤ A * sys ⊤ B := by rw [← sys_perm g ⊤ B, sys_mul (by simp) on (by simp) off]; simp
  exact ⟨_, Count.over_top.1 (e ▸ o), Tame.sup a (tame_perm g b), e⟩

protected theorem flow (t) : IsTame X → IsTame ((scaling _ n).flow t X)
  | ⟨A, ne, a, e⟩ => ⟨flow _ n t.log A, by simpa using (flow _ n t.log).isometry.injective.ne ne, tame_flow _ a, by simp [← e]⟩

protected theorem grows : IsTame X → (scaling _ n).Grows (growthExp n) X | ⟨_, ne, a, e⟩ => e ▸ grows a.1 (finiteOnLegs a) ne

end IsTame

end Grand.Sht
