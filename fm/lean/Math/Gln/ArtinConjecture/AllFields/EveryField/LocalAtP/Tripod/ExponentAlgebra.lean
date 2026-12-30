import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.Defs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.AlgebraUnits
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Summands.DiagonalBlocks
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TripodSolutions
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing Function
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n k : ℕ} {S : D.K.Lev}
  {J : Type} [Fintype J] {d : Exp J n} {H : Subgroup (𝔾 p)} {Q Z : Set (Fin n ⊕ J)} {e : Fin (k + 1) → Fin (n + 1)} {π : Equiv.Perm (Fin (n + 1))} {E : Scal O}
variable {R R' : Type} [CommRing R] [CommRing R'] {τ : Fin n ⊕ J → R} {c m : ℕ}

theorem ex_inl (j : Fin n) (i k) : ex d (.inl j) i k = if k.1 ≤ j.1 ∧ j.1 < i.1 then 1 else 0 := rfl
theorem ex_self (ok : d.Ok) (i) : ∀ q, ex d q i i = 0
  | .inl j => by rw [ex_inl, if_neg (by omega)]
  | .inr a => ok.self a i
theorem ex_tri (ok : d.Ok) (i m k) : ∀ q, ex d q i k ≤ ex d q i m + ex d q m k
  | .inl j => by simp only [ex_inl]; split_ifs <;> omega
  | .inr a => ok.tri a i m k
theorem ex_symm (ok : d.Ok) (i m k) : ∀ q, ex d q i m + ex d q m k + ex d q k i = ex d q k m + ex d q m i + ex d q i k
  | .inl j => by simp only [ex_inl, ← not_le]; by_cases a : i.1 ≤ j <;> by_cases b : m.1 ≤ j <;> by_cases c : k.1 ≤ j <;> simp only [a, b, c] <;> simp
  | .inr a => ok.symm a i m k

theorem mon_eq (i k) : mon d Q τ i k = ∏ q, τ q ^ Q.indicator (ex d · i k) q := by
  rw [mon, Finset.prod_filter]; exact Finset.prod_congr rfl fun q _ => by by_cases h : q ∈ Q <;> simp [h]
theorem mon_self (ok : d.Ok) (i) : mon d Q τ i i = 1 := by simp [mon, ex_self ok]
theorem map_mon (f : R →+* R') (i k) : f (mon d Q τ i k) = mon d Q (f ∘ τ) i k := by simp [mon]
theorem map_figureMatrix (f : R →+* R') (y) : (figureMatrix d Q e τ y).map f = figureMatrix d Q e (f ∘ τ) (y.map f) := by ext; simp [figureMatrix, map_mon]
theorem map_figureParam (f : R →+* R') : f ∘ figureParam d Q e τ = figureParam d Q e (f ∘ τ) := by ext; simp [figureParam, map_mon]
theorem figureMatrix_apply (y i j) : figureMatrix d Q e τ y i j = mon d Qᶜ τ (e i) (e j) * y (e i) (e j) := rfl
theorem dvd_mon {q i k} (m : q ∈ Q) (h : 0 < ex d q i k) : τ q ∣ mon d Q τ i k :=
  (dvd_pow_self _ h.ne').trans (Finset.dvd_prod_of_mem (fun q => τ q ^ ex d q i k) (by simp [m]))
theorem dvd_figureParam {q} {j : Fin k} (m : q ∈ Q) (h : 0 < ex d q (e j.castSucc) (e j.succ) + ex d q (e j.succ) (e j.castSucc)) : τ q ∣ figureParam d Q e τ j :=
  (Nat.add_pos_iff_pos_or_pos.1 h).elim (fun h => (dvd_mon m h).mul_right _) fun h => (dvd_mon m h).mul_left _
theorem mon_ne [IsDomain R] {i k} (h : ∀ q ∈ Q, τ q = 0 → ex d q i k = 0) : mon d Q τ i k ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun q m => by simpa using h q (by simpa using m)

theorem figureMatrix_empty (t : Fin n → R) (l y) : figureMatrix d ∅ id (Sum.elim t l) y = toMat t (scale d l y) := by
  ext; simp [figureMatrix, mon_eq, ex, toMat_apply, scale, wt, mul_assoc]
theorem scaledStructureConst_eq (t : Fin n → R) (l i m j) : scaledStructureConst d t l i m j = ∏ q, Sum.elim t l q ^ (ex d q i m + ex d q m j - ex d q i j) := by
  rw [Fintype.prod_sum_type]
  refine congrArg (· * _) (Finset.prod_congr rfl fun q _ => ?_)
  simp only [ex_inl, ← not_le]; by_cases a : i.1 ≤ q <;> by_cases b : m.1 ≤ q <;> by_cases c : j.1 ≤ q <;> simp only [a, b, c] <;> simp

variable (d Q e τ) in
@[simps] def figureLinearMap : Mat n R →ₗ[R] Mat k R :=
  ⟨⟨figureMatrix d Q e τ, fun _ _ => by ext; simp [figureMatrix, mul_add]⟩, fun _ _ => by ext; simp [figureMatrix, mul_left_comm]⟩
theorem figureMatrix_one (ok : d.Ok) (inj : Injective e) : figureMatrix d Q e τ 1 = 1 := by
  ext i j; by_cases h : i = j <;> simp [figureMatrix, Matrix.one_apply, inj.eq_iff, h, mon_self ok]
theorem figureMatrix_sub (ok : d.Ok) (inj : Injective e) (y) : figureMatrix d Q e τ y - 1 = figureMatrix d Q e τ (y - 1) := by
  simpa [figureMatrix_one ok inj, -map_sub] using ((figureLinearMap d Q e τ).map_sub y 1).symm

theorem wt_pow {ι : Type} [Fintype ι] (τ : ι → R) {F : ι → Fin (k + 1) → ℕ} (mo : ∀ q, Monotone (F q)) (i j) :
    wt (fun j => ∏ q, τ q ^ (F q j.succ - F q j.castSucc)) i j = ∏ q, τ q ^ (F q i - F q j) := by
  have le {i} (h : i ≤ j) (t : Fin k → R) : wt t i j = ∏ q, τ q ^ (F q i - F q j) := by
    simp [wt_of_le t h, fun q => Nat.sub_eq_zero_of_le (mo q h)]
  induction i using Fin.induction with
  | zero => exact le (Fin.zero_le _) _
  | succ i ih =>
    obtain h | h := le_or_gt i.succ j
    · exact le h _
    rw [← Fin.le_castSucc_iff] at h
    have (t : Fin k → R) : wt t i.succ j = t i * wt t i.castSucc j := by
      rw [← one_mul (wt t i.succ j), ← cst_of_btw t (.inr ⟨h, i.castSucc_le_succ⟩), ← wt_mul]
      congr 1
      rw [wt, Fintype.prod_eq_single i fun a h => if_neg (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)]; simp
    rw [this, ih, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun q _ => by rw [← pow_add, Nat.sub_add_sub_cancel (mo q i.castSucc_le_succ) (mo q h)]

theorem cst_eq_wt (t : Fin k → R) (i m j) : cst t i m j = wt t (min i j) m * wt t m (max i j) := by
  rw [wt, wt, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun q _ => by simp only [Fin.coe_min, Fin.coe_max]; split_ifs <;> first | omega | simp

theorem charpoly_pow {ι : Type} [Fintype ι] (τ : ι → R) {a b : ι → Fin (k + 1) → Fin (k + 1) → ℕ} (u : ι → Fin (k + 1) → ℕ) (z : ∀ q i, b q i i = 0)
    (h : ∀ q i j, a q i j + u q j = u q i + b q i j) (y : Mat k R) :
    (Matrix.of fun i j => (∏ q, τ q ^ a q i j) * y i j).charpoly = (Matrix.of fun i j => (∏ q, τ q ^ b q i j) * y i j).charpoly := by
  have ch (b : ι → Fin (k + 1) → Fin (k + 1) → ℕ) (z : ∀ q i, b q i i = 0) (σ : Equiv.Perm (Fin (k + 1))) :
      ∏ i, (Matrix.of fun i j => (∏ q, τ q ^ b q i j) * y i j).charmatrix (σ i) i = .C (∏ q, τ q ^ ∑ i, b q (σ i) i) * ∏ i, y.charmatrix (σ i) i := by
    simp only [← Finset.prod_pow_eq_pow_sum]
    rw [Finset.prod_comm, map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by by_cases h : σ i = i <;> simp [h, z]
  simp only [Matrix.charpoly, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have this (q) : ∑ i, a q (σ i) i = ∑ i, b q (σ i) i := by
    have := Fintype.sum_congr _ _ fun i => h q (σ i) i
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Equiv.sum_comp σ (u q)] at this; omega
  rw [ch b z, ch a fun q i => by simpa [z] using h q i i]; simp only [this]

theorem sh_castSucc (le : c + m ≤ k) (j : Fin m) : sh c j.castSucc = (Summands₂.ed le j).castSucc := Fin.ext (Summands₂.sh_val le _)
theorem sh_succ (le : c + m ≤ k) (j : Fin m) : sh c j.succ = (Summands₂.ed le j).succ := Fin.ext (Summands₂.sh_val le _)

variable (d Q e) in
structure IsPre : Prop where
  ok : d.Ok
  inj : Injective e
  add : ∀ q ∈ Q, ∀ i m j, i ≤ m → m ≤ j → ex d q (e i) (e m) + ex d q (e m) (e j) = ex d q (e i) (e j)
  pos : ∀ j : Fin k, ∃ q ∈ Q, 0 < ex d q (e j.castSucc) (e j.succ) + ex d q (e j.succ) (e j.castSucc)
theorem IsFigure.pre (h : IsFigure d Q Z e) : IsPre d Q e := ⟨h.ok, h.inj, h.add, h.pos⟩
theorem sh_mono (le : c + m ≤ k) : StrictMono (sh c : Fin (m + 1) → Fin (k + 1)) := fun i j h => by simp only [Fin.lt_def, Summands₂.sh_val le]; omega

namespace IsPre
variable (h : IsPre d Q e)
include h
theorem sub (le : c + m ≤ k) : IsPre d Q (e ∘ (sh c : Fin (m + 1) → Fin (k + 1))) :=
  ⟨h.ok, h.inj.comp (Summands₂.sh_inj le), fun q m _ _ _ a b => h.add q m _ _ _ ((sh_mono le).monotone a) ((sh_mono le).monotone b),
    fun j => by simpa only [comp_apply, sh_castSucc le, sh_succ le] using h.pos (Summands₂.ed le j)⟩

theorem exists_potential₂ (τ : Fin n ⊕ J → R) : ∃ u w : Fin n ⊕ J → Fin (k + 1) → ℕ, (∀ q, Monotone (u q) ∧ Monotone (w q)) ∧
    (∀ q i j, Q.indicator (ex d · (e i) (e j)) q = (u q j - u q i) + (w q i - w q j)) ∧
    ∀ i j, wt (figureParam d Q e τ) i j = ∏ q, τ q ^ ((u q i - u q j) + (w q i - w q j)) := by
  have this (q) : ∃ u w : Fin (k + 1) → ℕ, (Monotone u ∧ Monotone w) ∧ ∀ i j, Q.indicator (ex d · (e i) (e j)) q = (u j - u i) + (w i - w j) := by
    by_cases m : q ∈ Q
    swap; · exact ⟨0, 0, ⟨monotone_const, monotone_const⟩, by simp [m]⟩
    have a {i j} (l : i ≤ j) := And.intro (h.add q m 0 i j (Fin.zero_le _) l) (ex_symm h.ok (e 0) (e i) (e j) q)
    refine ⟨fun i => ex d q (e 0) (e i), fun i => ex d q (e i) (e 0), ⟨fun i j l => ?_, fun i j l => ?_⟩, fun i j => ?_⟩
    iterate 2 have := a l; dsimp only; omega
    simp only [Set.indicator_of_mem m]
    obtain l | l := le_total i j <;> have := a l <;> omega
  choose u w mo eq using this
  refine ⟨u, w, mo, eq, fun i j => ?_⟩
  have a (q) {i j} (l : i ≤ j) := And.intro ((mo q).1 l) ((mo q).2 l)
  have : figureParam d Q e τ = fun j => ∏ q, τ q ^ (u q j.succ + w q j.succ - (u q j.castSucc + w q j.castSucc)) := by
    ext j; simp only [figureParam, mon_eq, eq, ← Finset.prod_mul_distrib, ← pow_add]
    exact Finset.prod_congr rfl fun q _ => congrArg _ (by have := a q j.castSucc_le_succ; omega)
  rw [this, wt_pow τ fun q => (mo q).1.add (mo q).2]
  exact Finset.prod_congr rfl fun q _ => congrArg _ (by obtain l | l := le_total i j <;> have := a q l <;> omega)

theorem conj (y i j) : toMat (figureParam d Q e τ) (figureMatrix d Q e τ y) i j * mon d Q τ (e 0) (e j) = mon d Q τ (e 0) (e i) * figureMatrix d ∅ e τ y i j := by
  suffices wt (figureParam d Q e τ) i j * mon d Qᶜ τ (e i) (e j) * mon d Q τ (e 0) (e j) = mon d Q τ (e 0) (e i) * mon d ∅ᶜ τ (e i) (e j) by
    simp only [toMat_apply, figureMatrix_apply]; linear_combination y (e i) (e j) * this
  obtain ⟨u, w, mo, eq, W⟩ := h.exists_potential₂ τ
  simp only [W, mon_eq, ← Finset.prod_mul_distrib, ← pow_add, Set.compl_empty, Set.indicator_univ]
  refine Finset.prod_congr rfl fun q _ => congrArg _ ?_
  have s := Set.indicator_self_add_compl_apply Q (ex d · (e i) (e j)) q
  simp only [eq, fun i => Nat.sub_eq_zero_of_le ((mo q).2 (Fin.zero_le i))] at s ⊢
  have := (mo q).1 i.zero_le; have := (mo q).1 j.zero_le; omega

theorem charpoly_eq (y) : (toMat (figureParam d Q e τ) (figureMatrix d Q e τ y)).charpoly = (figureMatrix d ∅ e τ y).charpoly := by
  obtain ⟨u, w, mo, eq, W⟩ := h.exists_potential₂ τ
  refine .trans (congrArg _ ?_) ((charpoly_pow τ (a := fun q i j => u q i - u q j + (w q i - w q j) + Qᶜ.indicator (ex d · (e i) (e j)) q)
    (b := fun q i j => ex d q (e i) (e j)) u (fun _ _ => ex_self h.ok ..) (fun q i j => ?_) (y.submatrix e e)).trans (congrArg _ ?_))
  · ext; simp only [toMat_apply, figureMatrix_apply, W, mon_eq, ← mul_assoc, ← Finset.prod_mul_distrib, ← pow_add]; rfl
  · have s := Set.indicator_self_add_compl_apply Q (ex d · (e i) (e j)) q
    simp only [eq] at s ⊢; omega
  · ext; simp only [figureMatrix_apply, mon_eq, Set.compl_empty, Set.indicator_univ]; rfl

theorem charpoly_sub (y) : (toMat (figureParam d Q e τ) (figureMatrix d Q e τ y) - 1).charpoly = (figureMatrix d ∅ e τ y - 1).charpoly := by
  rw [figureMatrix_sub h.ok h.inj, ← h.charpoly_eq, ← figureMatrix_sub h.ok h.inj]
  have (s : Fin k → R) (y) : toMat s y - 1 = toMat s (y - 1) := (((toMatLin s).map_sub y 1).trans (congrArg _ (toMat_one s))).symm
  rw [this]
end IsPre

namespace IsFigure
variable (h : IsFigure d Q Z e)
include h
theorem one : figureMatrix d Q e τ 1 = 1 := figureMatrix_one h.ok h.inj

theorem mono {Z'} (l : Z ⊆ Z') (u : Z' ⊆ Q) : IsFigure d Q Z' e :=
  ⟨h.ok, h.inj, h.add, h.pos, h.cut.imp id fun ⟨q, m, r⟩ => ⟨q, l m, r⟩, fun _ m n => (n (u m)).elim⟩

theorem charpoly_eq (y) : (toMat (figureParam d Q e τ) (figureMatrix d Q e τ y)).charpoly = (figureMatrix d ∅ e τ y).charpoly := h.pre.charpoly_eq y

theorem mul {t : Fin n → R} {l} (z : ∀ q ∈ Z, Sum.elim t l q = 0) (x y) : figureMatrix d Q e (Sum.elim t l) (scaledMul d t l x y) =
    triangularAlgebraMul (figureParam d Q e (Sum.elim t l)) (figureMatrix d Q e (Sum.elim t l) x) (figureMatrix d Q e (Sum.elim t l) y) := by
  ext i j
  simp only [figureMatrix_apply, orderMul_apply, dmul_apply_eq_sum, scaledStructureConst_eq, Finset.mul_sum]
  generalize Sum.elim t l = τ at *
  refine (Fintype.sum_of_injective e h.inj _ _ (fun m hm => ?_) fun m => ?_).symm
  · obtain ⟨q, hq, a, b⟩ := h.cut.resolve_left fun s => hm (s m)
    rw [Finset.prod_eq_zero (Finset.mem_univ q)]; · simp
    rw [z q hq, a, zero_pow]
    have := b.imp (· i m hm) (· j m hm); omega
  suffices cst (figureParam d Q e τ) i m j * mon d Qᶜ τ (e i) (e m) * mon d Qᶜ τ (e m) (e j) =
      mon d Qᶜ τ (e i) (e j) * ∏ q, τ q ^ (ex d q (e i) (e m) + ex d q (e m) (e j) - ex d q (e i) (e j)) by
    linear_combination x (e i) (e m) * y (e m) (e j) * this
  obtain ⟨u, w, mo, eq, W⟩ := h.pre.exists_potential₂ τ
  simp only [cst_eq_wt, W, mon_eq, ← Finset.prod_mul_distrib, ← pow_add]
  refine Finset.prod_congr rfl fun q _ => congrArg _ ?_
  have k (a b c : ℕ) : min a c - b + (b - max a c) + (a - c) = a - b + (b - c) ∧ min a c - b + (b - max a c) + (c - a) = b - a + (c - b) := by omega
  have s (i j) := Set.indicator_self_add_compl_apply Q (ex d · (e i) (e j)) q
  simp only [eq] at s
  simp only [(mo q).1.map_min, (mo q).2.map_min, (mo q).1.map_max, (mo q).2.map_max]
  linarith [(k (u q i) (u q m) (u q j)).2, (k (w q i) (w q m) (w q j)).1, s i m, s m j, s i j, Nat.sub_add_cancel (ex_tri h.ok (e i) (e m) (e j) q)]

end IsFigure

variable {Q Z : Set (Fin (n₃ D) ⊕ Fin 3)}
theorem ex_l0 (i k) : ex (d₃ D) (.inr 0) i k = if i = k then 0 else 1 := rfl
theorem ex_l1' (i k) : ex (d₃ D) (.inr 1) i k = if (swapFirstTwoBlocks D i).1 ≤ 2 * D.b ∧ 2 * D.b < (swapFirstTwoBlocks D k).1 then 1 else 0 := rfl
theorem ex_l1 (i k) : ex (d₃ D) (.inr 1) i k = if (2 * D.b < i.1 ∧ i.1 ≤ 4 * D.b + 1) ∧ ¬ (2 * D.b < k.1 ∧ k.1 ≤ 4 * D.b + 1) then 1 else 0 := by
  rw [ex_l1']; exact if_congr (by simp only [swapFirstTwoBlocks_val]; split_ifs <;> omega) rfl rfl
theorem ex_l2 (i k) : ex (d₃ D) (.inr 2) i k = Nat.dist (swapFirstTwoBlocks D i) (swapFirstTwoBlocks D k) := rfl
@[simp] theorem swapFirstTwoBlocks_involutive (i) : swapFirstTwoBlocks D (swapFirstTwoBlocks D i) = i := (swapFirstTwoBlocks D).symm_apply_apply i
theorem three {P : Fin 3 → Prop} (a : P 0) (b : P 1) (c : P 2) : ∀ i, P i := fun | 0 => a | 1 => b | 2 => c

theorem ok₃ : (d₃ D).Ok := by
  have e (a) : d₃ D a = ex (d₃ D) (.inr a) := rfl
  refine ⟨three (disc_ok.self ()) ?_ ?_, three (disc_ok.tri ()) ?_ ?_, three (disc_ok.symm ()) ?_ ?_⟩ <;> intros <;>
    simp only [e, ex_l1', ex_l2, Nat.dist] <;> grind
theorem compl₂ {q} : q ∉ Q₂ D ↔ q = .inr 0 ∨ q = .inr 2 := by simp only [Q₂, Set.mem_setOf_eq]; tauto
theorem symm₂ : Symm (d₃ D) (Q₂ D) := fun q h i j => by
  obtain rfl | rfl := compl₂.1 h
  · simp only [ex_l0, eq_comm (a := i)]
  · exact Nat.dist_comm ..
theorem sIx_mem : ∀ a, sIx D a ∈ Q₂ D := by apply three <;> simp [sIx, Q₂]

theorem isFigure_of_mono {e : Fin (k + 1) → Fin (n₃ D + 1)} (mo : StrictMono e) (t : ∀ j, .inl j ∈ Q) (le : Q ⊆ Q₂ D) (s : Z ⊆ Q)
    (add : .inr 1 ∈ Q → ∀ i m j, (e i).1 ≤ 2 * D.b → 2 * D.b < (e m).1 → (e m).1 ≤ 4 * D.b + 1 → (e j).1 ≤ 4 * D.b + 1)
    (cut : Surjective e ∨ ∃ a, sIx D a ∈ Z ∧ ∃ P : Prop, ∀ m, m ∈ Set.range e ↔ (P ↔ m ∈ Set.range (vx D a))) : IsFigure (d₃ D) Q Z e := by
  refine ⟨ok₃, mo.injective, fun q hq i m j a b => ?_, fun j => ?_, cut.imp id fun ⟨a, m, P, h⟩ => ⟨_, m, ?_⟩, fun _ m n => (n (s m)).elim⟩
  · have a := mo.monotone a; have b := mo.monotone b
    obtain q | q := q
    · simp only [ex_inl]; split_ifs <;> omega
    obtain rfl : q = 1 := by have := le hq; simp only [Q₂, Set.mem_setOf_eq, ne_eq, Sum.inr.injEq] at this; omega
    have := add hq i m j
    simp only [ex_l1]; split_ifs <;> omega
  · have := mo (Fin.castSucc_lt_succ (i := j))
    exact ⟨.inl ⟨e j.castSucc, by omega⟩, t _, by simp [ex_inl, this]⟩
  have r (m) : m ∈ Set.range (vx D a) ↔ a * (2 * D.b + 1) ≤ m.1 ∧ m.1 ≤ a * (2 * D.b + 1) + 2 * D.b :=
    ⟨by rintro ⟨i, rfl⟩; rw [vx_val]; omega, fun h => ⟨⟨m - a * (2 * D.b + 1), by omega⟩, Fin.ext (by simp only [vx_val]; omega)⟩⟩
  obtain ⟨P', k⟩ : ∃ P : Prop, ∀ i j, ex (d₃ D) (sIx D a) i j = 0 ↔ ((P ↔ i ∈ Set.range (vx D a)) → (P ↔ j ∈ Set.range (vx D a))) := by
    refine ⟨a ≠ 0, fun i j => ?_⟩
    have hi : i.1 < 6 * D.b + 3 := i.2; have hj : j.1 < 6 * D.b + 3 := j.2
    rw [r, r]; clear * - hi hj; revert a; apply three <;> simp [sIx, ex_inl, ex_l1] <;> omega
  have he (i) := (h (e i)).1 ⟨i, rfl⟩
  simp only [Nat.pos_iff_ne_zero, ne_eq, k, h, ← he]
  generalize Set.range (vx D a) = X
  by_cases P <;> by_cases P' <;> simp_all only [true_iff, false_iff, not_not, not_true, not_false_iff, imp_self, implies_true, true_imp_iff, imp_false, true_or, or_true, and_self]

theorem mem_range_vx_iff {a m} : m ∈ Set.range (vx D a) ↔ a * (2 * D.b + 1) ≤ m.1 ∧ m.1 ≤ a * (2 * D.b + 1) + 2 * D.b :=
  ⟨by rintro ⟨i, rfl⟩; rw [vx_val]; omega, fun h => ⟨⟨m - a * (2 * D.b + 1), by omega⟩, Fin.ext (by simp only [vx_val]; omega)⟩⟩
theorem vx_strictMono {a} : StrictMono (vx D a) := fun i j h => by simp only [Fin.lt_def, vx_val]; omega
theorem ab_mono : StrictMono (ab D) := fun _ _ h => h
theorem bc_strictMono : StrictMono (bc D) := fun i j h => by simp only [Fin.lt_def, bc_val]; omega
theorem ac_mono : StrictMono (ac D) := fun i j h => by simp only [Fin.lt_def, ac_val]; split_ifs <;> omega

theorem isFigure_vx {a} (m : sIx D a ∈ Z) (s : Z ⊆ Q₂ D) : IsFigure (d₃ D) (Q₂ D) Z (vx D a) :=
  isFigure_of_mono vx_strictMono (by simp [Q₂]) le_rfl s (fun _ i m j => by simp only [vx_val]; omega) (.inr ⟨a, m, True, fun _ => by rw [true_iff]⟩)
theorem isFigure_bc (m : sIx D 0 ∈ Z) (s : Z ⊆ Q₂ D) : IsFigure (d₃ D) (Q₂ D) Z (bc D) := by
  refine isFigure_of_mono bc_strictMono (by simp [Q₂]) le_rfl s (fun _ i m j => by simp only [bc_val]; omega) (.inr ⟨_, m, False, fun m => ?_⟩)
  have hm : m.1 < 6 * D.b + 3 := m.2
  rw [false_iff, mem_range_vx_iff, Fin.val_zero]
  exact ⟨by rintro ⟨i, rfl⟩; rw [bc_val]; omega, fun h => ⟨⟨m - (2 * D.b + 1), by omega⟩, Fin.ext (by simp only [bc_val]; omega)⟩⟩
theorem isFigure_ac (m : sIx D 1 ∈ Z) (s : Z ⊆ Q₂ D) : IsFigure (d₃ D) (Q₂ D) Z (ac D) := by
  refine isFigure_of_mono ac_mono (by simp [Q₂]) le_rfl s (fun _ i m j _ => by rw [ac_val]; split_ifs <;> omega) (.inr ⟨_, m, False, fun m => ?_⟩)
  have hm : m.1 < 6 * D.b + 3 := m.2
  rw [false_iff, mem_range_vx_iff, Fin.val_one]
  exact ⟨by rintro ⟨i, rfl⟩; rw [ac_val]; split_ifs <;> omega, fun h => ⟨⟨if m.1 ≤ 2 * D.b then m else m - (2 * D.b + 1), by split_ifs <;> omega⟩,
    Fin.ext (by simp only [ac_val]; split_ifs <;> omega)⟩⟩
theorem isFigure_ab (m : sIx D 2 ∈ Z) (s : Z ⊆ Q₂ D) : IsFigure (d₃ D) (Q₂ D) Z (ab D) := by
  refine isFigure_of_mono ab_mono (by simp [Q₂]) le_rfl s (fun _ i m j => by simp only [ab_val]; omega) (.inr ⟨_, m, False, fun m => ?_⟩)
  have hm : m.1 < 6 * D.b + 3 := m.2
  rw [false_iff, mem_range_vx_iff, Fin.val_two]
  exact ⟨by rintro ⟨i, rfl⟩; rw [ab_val]; omega, fun h => ⟨⟨m, by omega⟩, rfl⟩⟩
theorem isFigure_abc : IsFigure (d₃ D) (.range .inl) ∅ (1 : Equiv.Perm (Fin (n₃ D + 1))) :=
  isFigure_of_mono strictMono_id Set.mem_range_self (by simp [Q₂, Set.range_subset_iff]) (Set.empty_subset _) (by simp) (.inl surjective_id)
theorem isFigure_swapFirstTwoBlocks : IsFigure (d₃ D) {.inr 1, .inr 2} ∅ (swapFirstTwoBlocks D) := by
  refine ⟨ok₃, (swapFirstTwoBlocks D).injective, ?_, fun j => ⟨.inr 2, .inr rfl, by simp [ex_l2, Nat.dist]⟩, .inl (swapFirstTwoBlocks D).surjective, nofun⟩
  rintro _ (rfl | rfl) i m j a b
  · simp only [ex_l1', swapFirstTwoBlocks_involutive]; split_ifs <;> omega
  · simp only [ex_l2, swapFirstTwoBlocks_involutive, Nat.dist]; omega

variable (τ : Fin (n₃ D) ⊕ Fin 3 → R)
theorem figureParam_edge {e : Fin (k + 1) → Fin (n₃ D + 1)} {j : Fin k} {j' : Fin (n₃ D)} (a : (e j.castSucc).1 = j') (b : (e j.succ).1 = j' + 1) :
    figureParam (d₃ D) (Q₂ D) e τ j = τ (.inl j') * if j'.1 = 2 * D.b ∨ j'.1 = 4 * D.b + 1 then τ (.inr 1) else 1 := by
  simp only [figureParam, mon_eq, ← Finset.prod_mul_distrib, ← pow_add]
  have m (j) : .inl j ∈ Q₂ D := by simp [Q₂]
  rw [Fintype.prod_sum_type, Fintype.prod_eq_single j', Fintype.prod_eq_single (1 : Fin 3)]
  · congr 1
    · simp [m, ex_inl, a, b]
    · simp only [Set.indicator_of_mem (show .inr 1 ∈ Q₂ D from sIx_mem 1), ex_l1, a, b]; split_ifs <;> first | omega | simp
  · apply three <;> simp [Q₂]
  · intro q h; simp only [Set.indicator_of_mem (m q), ex_inl, a, b]; split_ifs <;> first | omega | simp
theorem figureParam_vx {a} {j : Fin (2 * D.b)} {j' : Fin (n₃ D)} (e : j'.1 = (vx D a j.castSucc).1) : figureParam (d₃ D) (Q₂ D) (vx D a) τ j = τ (.inl j') := by
  rw [figureParam_edge τ e.symm (by rw [e]; rfl), if_neg, mul_one]
  rw [e]; clear e; revert a; apply three <;> simp only [vx_val, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_castSucc] <;> omega
theorem figureParam_ab {j : Fin _} {j' : Fin (n₃ D)} (e : j'.1 = j.1) : figureParam (d₃ D) (Q₂ D) (ab D) τ j = τ (.inl j') * if j.1 = 2 * D.b then τ (.inr 1) else 1 := by
  rw [figureParam_edge τ (e := ab D) (j := j) e.symm (by rw [e]; rfl)]; exact congrArg _ (if_congr (by omega) rfl rfl)
theorem mon₂ (i k) : mon (d₃ D) (Q₂ D)ᶜ τ i k = τ (.inr 0) ^ (if i = k then 0 else 1) * τ (.inr 2) ^ Nat.dist (swapFirstTwoBlocks D i) (swapFirstTwoBlocks D k) := by
  rw [← ex_l0, ← ex_l2]; simp [mon_eq, Q₂, Fin.prod_univ_three]
theorem mon_vx_eq_mon_vx_zero (a i k) : mon (d₃ D) (Q₂ D)ᶜ τ (vx D a i) (vx D a k) = mon (d₃ D) (Q₂ D)ᶜ τ (vx D 0 i) (vx D 0 k) := by
  have : ∀ a, Nat.dist (swapFirstTwoBlocks D (vx D a i)) (swapFirstTwoBlocks D (vx D a k)) = Nat.dist i k := by
    apply three <;> simp only [swapFirstTwoBlocks_val, vx_val, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.dist] <;> split_ifs <;> omega
  simp only [mon₂, this, vx_strictMono.injective.eq_iff]

end ArtinAllFields.EF.LocalAtP.TripodSolutions
