import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Norm.ThickComplexes.CutPreservesThickness

namespace FormsAsCovers.Infinity.True.Finite

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes FormsAsCovers.Tests FormsAsCovers.Tests.Mods
open RamanujanBound.Descent (cone toCone tri_cone ext_cone coneCongr coneMap ext_comp nine)
open Finset Real
open Thickness (Kept)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {M X Y W : 𝔸.Mod R} {σ : Stability (𝔸.Mod R)} {θ : ℝ} {K y z : Form 𝒜} {Z : Set (Form 𝒜)}
  {Q : 𝔸.Mod R → Prop} {g : G}

def Gentle (σ : Stability (𝔸.Mod R)) (Q : 𝔸.Mod R → Prop) (g : G) : Prop := ∀ ⦃θ⦄ ⦃X : 𝔸.Mod R⦄, Q X → σ.above θ X → σ.above (θ - π / 8) ((tw g).obj X)

def Obeys (Q : 𝔸.Mod R → Prop) (Z : Set (Form 𝒜)) (X : 𝔸.Mod R) : Prop := Q X ∧ ∀ z ∈ Z, Kills z (𝟙 X.obj)

section

variable (kept : Kept σ Q) (h : ∀ z ∈ Z, Gentle σ Q z.g)
include kept

theorem kills_cuts (c : σ.Cuts θ X Y W) (s : Gentle σ Q y.g) (v : Q Y) (k : Kills y (𝟙 Y.obj)) : Kills y (𝟙 X.obj) ∧ Kills y (𝟙 W.obj) :=
  let ⟨_, _, t⟩ := c.isExt
  have w := s (kept.ext₃ c.isExt (kept.cuts c v) v) c.above
  ⟨kills_sub t c.below w k.tgt, kills_quot t c.below w k.src⟩

include h

theorem Obeys.cuts (c : σ.Cuts θ X Y W) (k : Obeys Q Z Y) : Obeys Q Z X ∧ Obeys Q Z W :=
  have q z m := kills_cuts kept c (h z m) k.1 (k.2 z m)
  ⟨⟨kept.cuts c k.1, fun z m => (q z m).1⟩, kept.ext₃ c.isExt (kept.cuts c k.1) k.1, fun z m => (q z m).2⟩

theorem step (q : Obeys Q Z X) (b : σ.Between θ (θ + π / 4) X) (a : σ.above θ ((tw y.g).obj X)) (sy : Gentle σ Q y.g) (sz : Gentle σ Q z.g)
    (k : Kills (y * z) (𝟙 X.obj)) : ∃ L I, IsExt L X I ∧ (Obeys Q Z L ∧ Kills y (𝟙 L.obj) ∧ σ.Between θ (θ + π / 2) L) ∧ Obeys Q Z I ∧
      Kills z (𝟙 I.obj) ∧ σ.Between θ (θ + π / 4) I ∧ ∀ e, Gentle σ Q e → σ.above θ ((tw (y.g + e)).obj X) → σ.above θ ((tw e).obj I) := by
  let f : X ⟶ (tw y.g).obj X := ObjectProperty.homMk (X.obj.times y.cen y.g)
  obtain ⟨I, p, i, e, m, ti, _, tp⟩ := Slicing.exists_image (θ := θ - π / 2) (tri_cone f) b.below.mono a.mono
  obtain ⟨j, tk⟩ := tp.inv
  have lo := (σ.below_lo (θ - π / 2) (cone f)).shift (θ := θ + π / 2) (-1)
  have hi := σ.above_hi (θ - π / 2) (cone f)
  have vc := kept.ext₃ (ext_cone f) q.1 (kept.twist _ q.1)
  have vl := kept.cuts (σ.cuts (θ - π / 2) (cone f)) vc
  have vh := kept.ext₃ (σ.isExt (θ - π / 2) (cone f)) vl vc
  have vi := kept.ext₂ tp.isExt q.1 vl
  have ai : σ.above θ I := ti.isExt.above₁ a hi
  have bi : σ.below (θ + π / 4) I := tp.isExt.below₂ b.below (σ.below_lo ..).mono
  replace e : p.hom ≫ i.hom = X.obj.times y.cen y.g := congr(($e).hom)
  rw [kills_mul, Category.id_comp, ← e] at k
  refine ⟨_, I, tk.isExt, ⟨⟨kept.shift _ vl, fun w m => kills_sub tk lo (h w m vi ai) (q.2 w m).tgt⟩, kills_sub tk lo (sy vi ai) ?_,
    tk.isExt.above₁ b.above ai, lo⟩, ⟨vi, fun w m => kills_quot tk lo (h w m vi ai) (q.2 w m).src⟩,
    kills_sub ti bi (sz vh hi) (kills_quot (V := (tw y.g).obj X) tk lo (sz (kept.twist _ q.1) a) k), ⟨ai, bi⟩,
    fun e s a => (ti.isExt.map (tw e)).above₁ (a.of_iso (twAdd X rfl).symm) (s vh hi)⟩
  rw [Kills, ← e, (FinPart.isTri_iff.1 tk).zero_assoc, zero_comp]

variable {y : ℕ → Form 𝒜} {d : ℕ → G} {k : ℕ} (e : ∀ i, (y i).g = d (i + 1) - d i) (s : ∀ i j, i ≤ j → j ≤ k → Gentle σ Q (d j - d i))

include e s in
theorem thin (q : Obeys Q Z X) (b : σ.Between θ (θ + π / 4) X) (a : ∀ j ≤ k, σ.above θ ((tw (d j - d 0)).obj X)) (n : Kills (∏ i ∈ range k, y i) (𝟙 X.obj)) :
    Pieces σ.mass (fun N => Obeys Q Z N ∧ ∃ i < k, Kills (y i) (𝟙 N.obj)) (2 * σ.proj (θ + π / 4) X) X := by
  have le {L} (b : σ.Between θ (θ + π / 2) L) : σ.mass L ≤ 2 * σ.proj (θ + π / 4) L := by
    have := σ.mass_mul_cos_le' (θ := θ + π / 4) (w := π / 3) ⟨b.above.mono, b.below.mono⟩ (by angles) (by angles)
    rw [cos_pi_div_three] at this; linarith
  induction k generalizing X y d with
  | zero => exact .zero (FinPart.isZero_iff.2 ((avoids_one _).isZero (nil_of_kills n))) ((σ.mass_nonneg X).trans (le ⟨b.above, b.below.mono⟩))
  | succ k ih =>
    rw [prod_range_succ', mul_comm] at n
    obtain ⟨L, I, t, ⟨ql, kl, bl⟩, qi, ki, bi, ai⟩ := step kept h q b (e 0 ▸ a 1 (by simp)) (e 0 ▸ s 0 1 (by simp) (by simp))
      (Respects.prod_g (d := fun i => d (i + 1)) (fun i => e (i + 1)) k ▸ s 1 (k + 1) (by simp) le_rfl) n
    have := ih (d := fun i => d (i + 1)) (fun i => e (i + 1)) (fun i j _ _ => s _ _ (by omega) (by omega)) qi bi
      (fun j _ => ai _ (s _ _ (by omega) (by omega)) (by rw [e, sub_add_sub_cancel']; exact a _ (by omega))) ki
    exact .ext t (.of ⟨ql, 0, k.succ_pos, kl⟩ (le bl)) (this.imp fun N ⟨q, i, _, n⟩ => ⟨q, i + 1, by omega, n⟩) (by linarith [σ.proj_additive (θ + π / 4) t])

include e s in
theorem cut (X : 𝔸.Mod R) : Obeys Q Z X → Kills (∏ i ∈ range k, y i) (𝟙 X.obj) →
    Pieces σ.mass (fun N => Obeys Q Z N ∧ ∃ i < k, Kills (y i) (𝟙 N.obj)) (2 * σ.mass X) X := by
  induction X using σ.thin_induction (w := π / 8) (by positivity) with
  | thin θ X b =>
    exact fun q n => (thin kept h e s (θ := θ - π / 8) q ⟨b.above.mono, b.below.mono⟩ (fun j l => s 0 j j.zero_le l q.1 b.above) n).mono
      (by grw [σ.proj_le, σ.norm_Z_le])
  | cut θ X Y W c a b =>
    intro q n
    have n := kills_cuts kept c (Respects.prod_g e k ▸ s 0 k k.zero_le le_rfl) q.1 n
    exact .ext c.isExt (a (q.cuts kept h c).1 n.1) (b (q.cuts kept h c).2 n.2) (by linarith [σ.mass_cuts c])

theorem layers (s : ∀ n : ℕ, Gentle σ Q (n • g)) (l : List (Form 𝒜)) (n : ∀ z ∈ l, z.g = g ∧ ∃ b : ℕ, z ^ b ∈ Z) (q : Obeys Q Z X) :
    Pieces σ.mass (Obeys Q (Z ∪ {z | z ∈ l})) (2 ^ l.length * σ.mass X) X := by
  induction l with
  | nil => exact .of (by simpa) (by simp)
  | cons z l ih =>
    obtain ⟨⟨e, b, m⟩, n⟩ := List.forall_mem_cons.1 n
    have h' : ∀ z ∈ Z ∪ {z | z ∈ l}, Gentle σ Q z.g := fun z m => m.elim (h z) fun m => by simpa [(n z m).1] using s 1
    rw [List.length_cons, pow_succ', mul_assoc]
    refine (ih n).bind zero_le_two fun N q => (cut kept h' (y := fun _ => z) (d := (· • g)) (k := b) (fun i => by rw [e]; module)
      (fun i j l _ => by simpa [sub_nsmul _ l, sub_eq_add_neg] using s (j - i)) N q (by simpa using q.2 _ (.inl m))).imp ?_
    rintro N ⟨q, -, -, k⟩
    exact ⟨q.1, by have := q.2; grind⟩

end

variable [Module ℝ G] (A : Ample 𝔸)

def TwistActsTrivially (Q : 𝔸.Mod R → Prop) (g : G) : Prop := ∀ (c : ℝ) X, Q X → Nonempty ((tw (c • g)).obj X ≅ X)

def NefOn (Q : 𝔸.Mod R → Prop) (g : G) : Prop := ∃ v ∈ A.nef, TwistActsTrivially Q (g - v)

variable {A}

noncomputable def TwistActsTrivially.iso (h : TwistActsTrivially Q g) (q : Q X) (c : ℝ) {a b} (e : c • g + a = b) : (tw a).obj X ≅ (tw b).obj X :=
  (tw a).mapIso (h c X q).some.symm ≪≫ twAdd _ e

theorem NefOn.smul (h : NefOn A Q g) {c : ℝ} (p : 0 ≤ c) : NefOn A Q (c • g) :=
  let ⟨_, n, i⟩ := h; ⟨_, A.nef.smul_mem p n, fun a => by simpa only [mul_smul, smul_sub] using i (a * c)⟩

theorem NefOn.add {g'} (h : NefOn A Q g) (k : NefOn A Q g') : NefOn A Q (g + g') :=
  let ⟨_, n, i⟩ := h; let ⟨_, m, j⟩ := k
  ⟨_, add_mem n m, fun c X q => ⟨(i.iso q c (by module)).symm ≪≫ (j c X q).some⟩⟩

theorem NefOn.of (h : g ∈ A.nef) : NefOn A Q g := ⟨g, h, fun _ X _ => ⟨twZero X (by simp)⟩⟩

theorem NefOn.gentle (h : NefOn A Q (𝔸.h - g)) (m : IsMild σ) : Gentle σ Q g := fun _ _ q a =>
  let ⟨v, n, i⟩ := h; (A.lowers (g := 𝔸.h - v) m (by simpa) a).of_iso (i.iso q (-1) (by module))

theorem NefOn.avoids (h : NefOn A Q K.g) (s : Gentle σ Q K.g) (m : IsMild σ) (kept : Kept σ Q) : Kept σ fun X => Q X ∧ Avoids K X.obj := by
  have T := (avoidsClass (𝔸 := 𝔸) (R := R) K).fin
  refine ⟨⟨fun z => ⟨kept.zero z, T.zero z⟩, fun n => .imp (kept.shift n) (T.shift n), fun t a b => ⟨kept.ext₂ t a.1 b.1, T.ext₂ t a.2 b.2⟩⟩,
    fun g a => ⟨kept.twist g a.1, a.2.twist g⟩, fun {θ X M Y} c ⟨q, k⟩ => ⟨kept.cuts c q, ?_⟩⟩
  obtain ⟨v, nef, i⟩ := h
  obtain ⟨f, p, t⟩ := FinPart.isExt_iff.1 c.isExt
  obtain ⟨u, -, n⟩ := nine t (t.map (𝔸.twist R K.g)) (comp_times (x := K.cen) f)
  let C : 𝔸.Mod R := ⟨cone u, fin_cone Y.property u⟩
  have e : IsExt Y ((tw K.g).obj Y) C := FinPart.isExt_iff.2 (ext_cone u)
  have n : IsExt (res K X) (res K M) C := FinPart.isExt_iff.2 n
  have hi : σ.above (θ - π) C := e.rot.above₂ (s (kept.ext₃ c.isExt (kept.cuts c q) q) c.above).mono (c.above.shift 1)
  have lo : σ.below θ (res K X) := (ext_res K X).rot.below₂ ((A.below m nef c.below).of_iso (i.iso (kept.cuts c q) 1 (by simp))) (c.below.shift 1)
  exact avoids_iff.2 (FinPart.isZero_iff.1 (lo.perp (n.inv.above₂ (hi.shift (θ := θ) (-1)) (.zero (FinPart.isZero_iff.2 (avoids_iff.1 k))))).isZero)

theorem NefOn.layers (h : NefOn A Q K.g) (h' : NefOn A Q (K.g - y.g)) (s : NefOn A Q (𝔸.h - K.g)) (m : IsMild σ) (kept : Kept σ Q) (q : Q M)
    (a : Avoids K M.obj) (n : Nil y M.obj) : Pieces σ.mass (fun N => Q N ∧ Kills (y ^ 3 ^ (r + 1)) (𝟙 N.obj)) (2 ^ (r + 1) * σ.mass M) M := by
  obtain ⟨w, nef, i⟩ := h'
  obtain ⟨f, d, z⟩ := A.sections nef
  obtain ⟨b, e⟩ := nil_iff.1 n
  have up (j : ℕ) : Gentle σ (fun X => Q X ∧ Avoids K X.obj) (j • (y.g + w)) := fun _ _ q a =>
    (a.of_iso ((q.2.pow j).iso ≪≫ i.iso q.1 (-j) (by simp only [pow_g]; module))).mono
  have := Finite.layers (Z := .range fun i => (y * f i) ^ b) (h.avoids (s.gentle m) m kept) (by rintro _ ⟨i, rfl⟩; simpa [d] using up b) up (X := M)
    (.ofFn fun i => y * f i) (List.forall_mem_ofFn_iff.2 fun i => ⟨by simp [d], b, i, rfl⟩)
    ⟨⟨q, a⟩, by rintro _ ⟨i, rfl⟩; exact e.of_dvd (pow_dvd_pow_of_dvd (dvd_mul_right ..) b)⟩
  rw [List.length_ofFn] at this
  refine this.imp fun N q => ⟨q.1.1, ?_⟩
  simpa only [List.length_ofFn] using (covers_ofFn z N.obj).kills (w := y) (List.forall_mem_ofFn_iff.2 fun i => ⟨1, q.2 _ (.inr (List.mem_ofFn.2 ⟨i, by simp⟩))⟩)

end FormsAsCovers.Infinity.True.Finite
