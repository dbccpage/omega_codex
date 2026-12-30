import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Lattice.WordSpanning

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Long
open GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Diagonal.LatticeTranslates Submodule Boxes
open Grand.Limit (Divisors IsConvex)

variable {K F P J : Type} [OpField K] [OpField F] [Consts K F] {S : Surface K F P} {r k₁ k₂ : ℕ} {A R v D : P → ℝ}

section
variable {D₀} {B : Boxes.Bundle S r D₀}

def Twisted.iSup {ι : Type} (Z : ι → Twisted B) : Twisted B :=
  ⟨(⨆ i, (Z i).row ·), fun _ _ l => iSup_mono fun i => (Z i).mono l, fun D m s => (Submodule.map_iSup ..).trans_le (iSup_mono fun i => (Z i).keeps D m s),
    fun a b c => (iSup_mono fun i => (Z i).skoda a b c).trans iSup_sup_eq.le⟩

variable (B) in
def Twisted.free (m : D ∈ S.cone) : Twisted B := ⟨(B.row <| D + ·), fun _ _ l => B.mono (add_le_add le_rfl l), fun _ m s => (B.keeps _ m s).trans (B.mono (add_assoc ..).le),
  fun a b c => by simpa only [add_assoc] using B.skoda (add_mem m a) b c⟩

theorem Twisted.Divides.sup {Y Z : Twisted B} (a : Y.Divides v) (b : Z.Divides v) : (Y.sup Z).Divides v := fun D m => (sup_le_sup (a D m) (b D m)).trans (sup_sup_sup_comm ..).le

theorem Twisted.divides_free (m : D ∈ S.cone) (k : v ∈ S.cone) (mem) : (free (D := D + r • v⁺) B mem).Divides v := fun E e => by
  simpa only [free, add_right_comm D _ E, ← add_assoc, add_zero, sup_comm, posPart_def] using B.skoda (add_mem m e) k (zero_mem _)

variable (S A R v) in
structure Bounds : Prop where
  mem : A ∈ S.cone ∧ R ∈ S.cone ∧ v ∈ S.cone
  flat : R⁺ ≤ A
  fast : v⁺ ≤ A

variable (h : Bounds S A R v)
include h

theorem Bounds.le {a b : ℕ} (l : a ≤ b) : a • A ≤ b • A := nsmul_le_nsmul_left ((posPart_nonneg R).trans h.flat) l

theorem Bounds.room (n : ℕ) : n • v⁺ ∈ S.cone := nsmul_mem (S.sup_mem h.mem.2.2 (zero_mem _)) n

variable (B k₁ k₂) in
abbrev Bounds.deep : Twisted B := .free B (add_mem (add_mem (nsmul_mem h.mem.1 k₂) (nsmul_mem h.mem.2.1 k₁)) (h.room r))

theorem Bounds.deep_le : (h.deep k₁ k₂ B).row D ≤ B.row (D + (k₂ + k₁ + r) • A) := B.mono <| by
  grw [(le_posPart R).trans h.flat, h.fast]; exact le_of_eq (by module)

theorem Bounds.le_deep : B.row (D + k₁ • R + k₂ • A) ≤ (h.deep k₁ k₂ B).row D := B.mono ((le_add_of_nonneg_right (nsmul_nonneg (posPart_nonneg v) r)).trans_eq (by module))

variable (k₁) (Y N : Twisted B) (top : ∀ D ∈ S.cone, Y.row D ⊔ N.row D ≤ B.row (D + k₂ • A))

def Bounds.deepSubquotient : TwistedSubquotient B A R (k₂ + k₁ + r) where
  Y := Y.sup (N.sup (h.deep k₁ k₂ B))
  N := N.sup (h.deep k₁ k₂ B)
  le _ := le_sup_right
  top m := (sup_assoc ..).ge.trans (sup_le ((top _ m).trans (B.mono (add_le_add le_rfl (h.le (by omega))))) h.deep_le)
  kill {D} m := le_iSup_of_le (k₂ + k₁ + r) <| le_sup_of_le_right <| (sup_assoc ..).ge.trans <| sup_le ((top _ (add_mem m (nsmul_mem h.mem.2.1 _))).trans <| le_trans (B.mono fun p => by
    simp only [Pi.add_apply, Pi.smul_apply, Pi.posPart_apply, add_nsmul]
    linarith [nsmul_le_nsmul_right (le_posPart (R p)) k₂, nsmul_le_nsmul_right (le_posPart (R p)) r, nsmul_nonneg (posPart_nonneg (R p)) k₁]) h.le_deep)
      ((h.deep k₁ k₂ B).mono (add_le_add le_rfl (nsmul_le_nsmul_right (le_posPart R) _)))
  free _ := le_sup_of_le_right <| le_trans (B.mono fun p => by
    have a : R p ≤ A p := (le_posPart R).trans h.flat p; have b : 0 ≤ A p := (posPart_nonneg R).trans h.flat p
    simp only [Pi.add_apply, Pi.smul_apply, add_nsmul]
    linarith [nsmul_le_nsmul_right a k₂, nsmul_le_nsmul_right a r, nsmul_nonneg b k₁, nsmul_nonneg b k₂]) h.le_deep

theorem Bounds.piece_le (m : D ∈ S.cone) : (h.deepSubquotient k₁ Y N top).Y.piece R D ≤ Y.row (D + (k₁ + r) • R⁺) ⊔ (h.deepSubquotient k₁ Y N top).N.piece R D :=
  iSup_sup_eq.trans_le <| sup_le (Y.piece_le h.mem.2.1 m k₁ fun n => le_iSup_of_le n <| le_sup_of_le_right <| (le_sup_left.trans
    (top _ (add_mem (add_mem m (nsmul_mem (S.sup_mem h.mem.2.1 (zero_mem _)) n)) (nsmul_mem h.mem.2.1 _)))).trans h.le_deep) le_sup_right

end

variable {Q N : Type} [Divisors Q] {X : Summit.Model Q r} {V : Bound.Flat.Values} [AddCommGroup N] [Module V.R N] {w : X.self.flat.Fn →+* Module.End V.R N} {π : Boxes.Link S X} {D₀}
  (B : J → Boxes.Rows S r D₀ (Boxes.space V (w.comp π.j)))

local notation "𝐬" => spanned (Model.Over.wide (Model.self X)) w

variable (A R v) in
structure Tower extends Bounds S A R v where
  (H a : Q → ℝ)
  lv : J → NNReal
  gen : J → ℕ → Submodule V.R N
  rel : ℕ → Submodule V.R N
  (g m k : ℕ)
  convex : IsConvex H ∧ IsConvex a ∧ 0 ≤ H
  mono (j : J) : Monotone (gen j) ∧ Monotone rel
  step (j : J) {i : ℕ} {D : Q → ℝ} : i < m → IsConvex (D - a) → 𝐬 (gen j i) (D + π.pull (g • A)) ≤ 𝐬 (gen j (i + 1)) D ⊔ 𝐬 (rel (i + 1)) D
  raise (i : ℕ) {D : Q → ℝ} : IsConvex (D - a) → 𝐬 (rel i) (D + π.pull (g • A)) ≤ 𝐬 (rel (i + 1)) D
  keeps (j j' : J) (D E : P → ℝ) : (lv j : ℝ) ≤ lv j' → 𝐬 ((B j).row D) ((lv j' - lv j : ℝ) • H + π.pull E) ≤ (B j').row (D + E)
  top (j : J) (D : P → ℝ) : D ∈ S.cone → 𝐬 (gen j m) (a + (lv j : ℝ) • H + π.pull D) ≤ (B j).row (D + k • A)

namespace Tower
variable {B} (T : Tower A R v B) (j : J)

abbrev hull (Z : Submodule V.R N) (D : P → ℝ) := 𝐬 Z (T.a + (T.lv j : ℝ) • T.H + π.pull D)

theorem hull_mono {Y Z E} (l : Y ≤ Z) (k : D ≤ E) : T.hull j Y D ≤ T.hull j Z E := (spanned_le fun _ m _ i => mem_spanned m (l i)).trans (spanned_mono (add_le_add le_rfl (π.mono k)))

def short : Submodule V.R N := T.hull j (T.rel T.m) 0 ⊓ (B j).row (T.g • A + T.k • A)

def shorts : Twisted (B j).bundle := .iSup fun i : {i // (T.lv i : ℝ) ≤ T.lv j} =>
  .span (B j) (T.short i) (isConvex_add₂ (T.convex.1.const_mul (sub_nonneg.2 i.2)) (π.convex (T.room r)) : IsConvex ((T.lv j - T.lv i : ℝ) • T.H + π.pull (r • v⁺)))

variable (k₁) in
def blockSubquotient : TwistedSubquotient (B j).bundle A R (T.g + T.k + r + k₁ + r) := T.toBounds.deepSubquotient k₁ (.span (B j) (T.gen j 0) (isConvex_add₂ T.convex.2.1 (isConvex_smul T.convex.1 (T.lv j)))) (T.shorts j) fun D m =>
  sup_le (((T.hull_mono j ((T.mono j).1 T.m.zero_le) le_rfl).trans (T.top j D m)).trans ((B j).mono (add_le_add le_rfl (T.le (by omega))))) <| iSup_le fun i =>
    (spanned_le fun _ m _ (k : _ ∈ T.short i) => T.keeps i j (T.g • A + T.k • A) (r • v⁺ + D) i.2 (mem_spanned (by rwa [π.pull.map_add, ← add_assoc]) k.2)).trans
      ((B j).mono (by grw [T.fast]; exact le_of_eq (by module)))

theorem hull_le_blockSubquotient_row (D) : T.hull j (T.gen j 0) D ≤ (T.blockSubquotient k₁ j).Y.row D := le_sup_left

theorem short_le : T.short j ≤ (T.blockSubquotient k₁ j).N.piece R 0 := fun x m => (T.blockSubquotient k₁ j).N.le_piece (U := 0) 0 (by simp) <| mem_sup_left <| mem_iSup_of_mem ⟨j, le_rfl⟩ <|
  spanned_mono (show 0 ≤ _ by simpa [← Pi.zero_def] using π.mono (nsmul_nonneg (posPart_nonneg v) r)) (by simpa using mem_spanned (w := w) (X.self.wide.one le_rfl) m)

theorem divides : (T.blockSubquotient k₁ j).N.Divides v := .sup (fun D m => (iSup_mono fun i => Twisted.divides_span _ _ _ T.mem.2.2
  (by rw [map_nsmul, add_sub_cancel_right]; exact T.convex.1.const_mul (sub_nonneg.2 i.2)) D m).trans iSup_sup_eq.le)
    (Twisted.divides_free (add_mem (nsmul_mem T.mem.1 _) (nsmul_mem T.mem.2.1 _)) T.mem.2.2 _)

theorem divides_top (room : IsConvex (T.a - r • π.pull v⁺)) : (T.blockSubquotient k₁ j).Y.Divides v :=
  .sup (Twisted.divides_span _ _ _ T.mem.2.2 (isConvex_congr (isConvex_add₂ room (isConvex_smul T.convex.1 (T.lv j))))) (T.divides j)

theorem hull_le {i} (l : i ≤ T.m) (k : D ≤ T.g • A) : T.hull j (T.gen j i) D ≤ (B j).row (T.g • A + T.k • A) := (T.hull_mono j ((T.mono j).1 l) k).trans (T.top j _ (nsmul_mem T.mem.1 _))

theorem torsion_le : T.hull j (T.gen j T.m) 0 ⊓ T.hull j (T.rel T.m) 0 ≤ (T.blockSubquotient k₁ j).N.piece R 0 :=
  fun _ m => T.short_le j ⟨m.2, T.hull_le j le_rfl (zero_nsmul A ▸ T.le T.g.zero_le) m.1⟩

theorem rung {i} (l : i < T.m) (k : D ≤ T.g • A) : T.hull j (T.gen j i) D ≤ T.hull j (T.gen j (i + 1)) 0 ⊔ (T.blockSubquotient k₁ j).N.piece R 0 := by
  refine le_trans ?_ (sup_le_sup_left (T.short_le j) _)
  rw [short, ← sup_inf_assoc_of_le _ (T.hull_le j l (zero_nsmul A ▸ T.le T.g.zero_le))]
  refine le_inf ((T.hull_mono j le_rfl k).trans (le_trans ?_ (sup_le_sup_left (T.hull_mono j ((T.mono j).2 l) le_rfl) _))) (T.hull_le j l.le k)
  simp only [hull, map_zero, add_zero]; exact T.step j l (isConvex_congr (isConvex_smul T.convex.1 (T.lv j)))

theorem spans {ξ} (h : IsScalar S v ξ) {s t : ℕ} (room : r ≤ s) (wide : 2 * s + (k₁ + r) ≤ T.g) (pos : 0 < T.m) (le : t ≤ T.m * s) :
    (T.blockSubquotient k₁ j).Y.piece R (t • v⁺) ≤ T.hull j (T.gen j T.m) 0 ⊔ (T.blockSubquotient k₁ j).N.piece R (t • v⁺) := by
  have := (T.blockSubquotient k₁ j).ladder h T.mem.2.1 (b := fun i => T.hull j (T.gen j (i + 1)) 0) (fun _ _ l => T.hull_mono j ((T.mono j).1 (by omega)) le_rfl) room
    (fun t l => (T.toBounds.piece_le _ _ _ _ (T.room t)).trans (sup_le ((T.rung j pos (by grw [T.fast, T.flat, ← add_nsmul]; exact T.le (by omega))).trans
      (sup_le_sup_left ((T.blockSubquotient k₁ j).N.piece_mono (nsmul_nonneg (posPart_nonneg v) t)) _)) le_sup_right)) (T.m - 1)
    (fun i l => ((Twisted.span (B j) (T.gen j (i + 1)) (isConvex_add₂ T.convex.2.1 (isConvex_smul T.convex.1 (T.lv j)))).map_row h 0 s).trans_le
      (T.rung j (by omega) (by grw [zero_add, (le_posPart v).trans T.fast]; exact T.le (by omega)))) t (le.trans (Nat.mul_le_mul_right _ (by omega)))
  rwa [Nat.sub_add_cancel pos] at this

theorem raise_le (i) : ∀ n : ℕ, T.hull j (T.rel i) ((n * T.g) • A) ≤ T.hull j (T.rel (i + n)) 0
  | 0 => by simp
  | n + 1 => by
    rw [show i + (n + 1) = i + 1 + n by omega, hull, Nat.succ_mul, add_nsmul, map_add, ← add_assoc]
    exact (T.raise i (isConvex_congr (isConvex_add₂ (isConvex_smul T.convex.1 (T.lv j)) (π.convex (nsmul_mem T.mem.1 (n * T.g)))))).trans (raise_le _ n)

theorem blockSubquotient_row_le_hull {t n : ℕ} (far : r + t ≤ n * T.g) (deep : (B j).row ((T.g + T.k + r + r + t) • A + k₁ • R) ≤ T.hull j (T.rel (T.m + n)) 0) :
    (T.blockSubquotient k₁ j).N.row (t • A) ≤ T.hull j (T.rel (T.m + n)) 0 :=
  sup_le (iSup_le fun _ => le_trans (b := T.hull j (T.rel T.m) (r • v⁺ + t • A))
    (spanned_le fun _ m _ k => spanned_keeps (Model.Over.wideSec_mono (le_of_eq (by rw [map_zero, map_add]; ext; simp; ring)) m) k.1)
      ((T.hull_mono j le_rfl (by grw [T.fast, ← add_nsmul]; exact T.le far)).trans (T.raise_le j _ n)))
    (((B j).mono (by grw [T.fast]; exact le_of_eq (by module))).trans deep)

theorem wild {j' x} {c : ℝ} (mem : x ∈ X.self.wideSec (c • T.H)) (le : c ∈ Set.Icc 0 (T.lv j' - T.lv j : ℝ)) (sub : T.gen j 0 ≤ T.gen j' 0) (D) :
    (T.blockSubquotient k₁ j).Y.row D ≤ ((T.blockSubquotient k₁ j').Y.row D).comap (w x) ∧ (T.blockSubquotient k₁ j).N.row D ≤ ((T.blockSubquotient k₁ j').N.row D).comap (w x) := by
  replace mem {E} (e : (T.lv j' - T.lv j : ℝ) • T.H = E) : x ∈ X.self.wideSec E := e ▸ Model.Over.wideSec_mono (smul_le_smul_of_nonneg_right le.2 T.convex.2.2) mem
  have low : (T.blockSubquotient k₁ j).N.row D ≤ ((T.blockSubquotient k₁ j').N.row D).comap (w x) :=
    sup_le (iSup_le fun i _ m => mem_sup_left (mem_iSup_of_mem ⟨i, i.2.trans (sub_nonneg.1 (le.1.trans le.2))⟩ (spanned_keeps (mem (by ext; simp; ring)) m)))
      fun _ m => mem_sup_right ((B j').mono (add_zero _).le (T.keeps j j' _ 0 (sub_nonneg.1 (le.1.trans le.2)) (mem_spanned (mem (by simp)) m)))
  exact ⟨sup_le (fun _ m => mem_sup_left (T.hull_mono j' sub le_rfl (spanned_keeps (mem (by module)) m))) (low.trans (comap_mono le_sup_right)), low⟩

end Tower
end FormsAsCovers.Summit.Far.Long
