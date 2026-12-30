import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Layers.RoofSupport
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Band.BoundedAngleCut

noncomputable section

namespace FormsAsCovers.Infinity.True.Layers

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes Tests Tests.Mods Real ExcessMassBand
open RamanujanBound.Descent (cone toCone tri_cone ext_cone ext_comp)
open Thickness (Kept ext_of Thick isTriClass_thick)
open scoped ZeroObject

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {p q x y w p' q' y' w' : Form 𝒜} {X Y Z X' Y' Z' : 𝔸.Mod R} {σ : Stability (𝔸.Mod R)}
  {a b c κ θ δ T : ℝ} {Q : 𝔸.Mod R → Prop} {m n k : ℕ} {ψ : 𝔸.Mod R → ℝ}

inductive Sifted (σ : Stability (𝔸.Mod R)) (Q : 𝔸.Mod R → Prop) (p q y w : Form 𝒜) : ℕ → ℝ → 𝔸.Mod R → 𝔸.Mod R → Prop
  | deep {n : ℕ} {c : ℝ} {X : 𝔸.Mod R} : Q X → IsKilledByForm p X → IsKilledByForm q X → IsKilledByForm w X → 1 ≤ n → σ.mass X ≤ c → Sifted σ Q p q y w n c X X
  | shallow {n : ℕ} {c : ℝ} {Z X : 𝔸.Mod R} : Q X → IsKilledByForm p X → IsKilledByForm q X → IsKilledByForm y X → 1 ≤ n → σ.mass X ≤ c → IsZero Z → Sifted σ Q p q y w n c Z X
  | ext {m n k : ℕ} {a b c : ℝ} {X Y Z X' Y' Z' : 𝔸.Mod R} : IsExt X Y Z → IsExt X' Y' Z' → Sifted σ Q p q y w m a X' X → Sifted σ Q p q y w n c Z' Z → m + n ≤ k → a + c ≤ b →
    Sifted σ Q p q y w k b Y' Y

def Adds (Q : 𝔸.Mod R → Prop) (ψ : 𝔸.Mod R → ℝ) : Prop := ∀ ⦃X Y Z : 𝔸.Mod R⦄, IsExt X Y Z → Q X → Q Z → ψ Y = ψ X + ψ Z

theorem Adds.zero (add : Adds Q ψ) (kept : Kept σ Q) (z : IsZero X) : ψ X = 0 := by simpa using add (.id_zero X z) (kept.zero z) (kept.zero z)

theorem Adds.iso (add : Adds Q ψ) (kept : Kept σ Q) (e : X ≅ Y) (x : Q X) : ψ Y = ψ X := by
  simpa [add.zero kept (isZero_zero _)] using add ((IsExt.id_zero X (isZero_zero _)).iso₂ e) x (kept.zero (isZero_zero _))

theorem IsKilledByForm.biprod (h : IsKilledByForm p X) (k : IsKilledByForm p Y) : IsKilledByForm p (X ⊞ Y) :=
  kills_iff (f := 𝟙 (X ⊞ Y)) |>.2 (biprod.hom_ext' _ _ (by simpa using kills_iff.1 h.src) (by simpa using kills_iff.1 k.src))

namespace Sifted

variable (h : Sifted σ Q p q y w n c X' X)

include h

theorem one_le : 1 ≤ n := by induction h <;> omega

theorem mem (kept : Kept σ Q) : Q X' ∧ Q X := by
  induction h with
  | deep x => exact ⟨x, x⟩
  | shallow x _ _ _ _ _ z => exact ⟨kept.zero z, x⟩
  | ext t t' _ _ _ _ a b => exact ⟨kept.ext₂ t' a.1 b.1, kept.ext₂ t a.2 b.2⟩

theorem mass_le : σ.mass X' ≤ c := by
  induction h with
  | deep => assumption
  | shallow _ _ _ _ _ l z => exact (σ.mass_zero z).trans_le ((σ.mass_nonneg _).trans l)
  | ext _ t => linarith [σ.isNorm.le_add t]

theorem map (F : 𝔸.Mod R → 𝔸.Mod R) (e : ∀ {X Y Z}, IsExt X Y Z → IsExt (F X) (F Y) (F Z)) (pos : 0 ≤ κ) (le : ∀ X, σ.mass (F X) ≤ κ * σ.mass X)
    (k : ∀ X, Q X → IsKilledByForm p X → IsKilledByForm q X → Q (F X) ∧ IsKilledByForm p' (F X) ∧ IsKilledByForm q' (F X) ∧ (IsKilledByForm y X → IsKilledByForm y' (F X)) ∧ (IsKilledByForm w X → IsKilledByForm w' (F X))) :
    Sifted σ Q p' q' y' w' n (κ * c) (F X') (F X) := by
  induction h with
  | deep x a b d o l => obtain ⟨x, a, b, -, k⟩ := k _ x a b; exact .deep x a b (k d) o (by grw [le, l])
  | shallow x a b d o l z =>
    obtain ⟨x, a, b, k, -⟩ := k _ x a b
    exact .shallow x a b (k d) o (by grw [le, l]) (σ.isZero_of_mass (by grw [le, σ.mass_zero z, mul_zero]))
  | ext t t' _ _ o l a b => exact .ext (e t) (e t') a b o (by grw [← mul_add, l])

theorem mono (dp : p ∣ p') (dq : q ∣ q') (dy : y ∣ y') (dw : w ∣ w') : Sifted σ Q p' q' y' w' n c X' X :=
  one_mul c ▸ h.map id id zero_le_one (by simp) fun _ x a b => ⟨x, a.mono dp, b.mono dq, (·.mono dy), (·.mono dw)⟩

theorem ext₃ (kept : Kept σ Q) (t : IsExt X Y Z) (k : Sifted σ Q p q y w m b Y' Y) : ∃ Z', IsExt X' Y' Z' ∧ Sifted σ Q p q y w (m + n) (b + c) Z' Z :=
  ⟨_, ext_cone (0 : X' ⟶ Y'), .ext t.rot (ext_cone _).rot k (h.map (·⟦(1 : ℤ)⟧) (·.shift 1) zero_le_one (by simp)
    fun _ x a b => ⟨kept.shift _ x, a.shift _, b.shift _, (·.shift _), (·.shift _)⟩) le_rfl (by simp)⟩

theorem sum (kept : Kept σ Q) : ∃ X', Sifted σ Q p q y w n c X' X ∧ IsKilledByForm p X' ∧ IsKilledByForm q X' ∧ IsKilledByForm w X' := by
  induction h with
  | deep x a b d o l => exact ⟨_, .deep x a b d o l, a, b, d⟩
  | shallow x a b d o l z => exact ⟨_, .shallow x a b d o l z, .zero z, .zero z, .zero z⟩
  | ext t _ _ _ o l a b =>
    obtain ⟨⟨X, s, a, b, c⟩, Y, s', a', b', c'⟩ := And.intro a b
    exact ⟨_, .ext t (.biprod X Y) s s' o l, a.biprod a', b.biprod b', c.biprod c'⟩

theorem abs_sub_le (kept : Kept σ Q) (add : Adds Q ψ) (pos : 0 ≤ a) (le : ∀ N, Q N → IsKilledByForm y N → |ψ N| ≤ a * σ.mass N) : |ψ X - ψ X'| ≤ a * c := by
  induction h with
  | deep _ _ _ _ _ l => simpa using mul_nonneg pos ((σ.mass_nonneg _).trans l)
  | shallow x _ _ d _ l z => grw [add.zero kept z, sub_zero, le _ x d, l]
  | ext t t' s s' _ l a b =>
    grw [add t (s.mem kept).2 (s'.mem kept).2, add t' (s.mem kept).1 (s'.mem kept).1, add_sub_add_comm, abs_add_le, a, b, ← mul_add, l]

end Sifted

def Sorted (σ : Stability (𝔸.Mod R)) (Q : 𝔸.Mod R → Prop) (p q y w : Form 𝒜) (ψ : 𝔸.Mod R → ℝ) (k : ℕ) (T δ : ℝ) (n : ℕ) (c t : ℝ) (W : 𝔸.Mod R) : Prop :=
  ∃ X Y, IsExt X W Y ∧ Q X ∧ IsKilledByForm (y ^ (3 * n)) Y ∧ (∀ z ∈ [p, q, w], IsKilledByForm (z ^ n) X) ∧
    ∀ j : ℕ, j + n ≤ k → σ.mass ((tw (-(j • y.g))).obj X) ≤ T * c ∧ |ψ ((tw (-(j • y.g))).obj X) - t| ≤ δ * c

theorem Sorted.mono {t} (h : Sorted σ Q p q y w ψ k T δ m a t X) (pT : 0 ≤ T) (pδ : 0 ≤ δ) (l : m ≤ n) (le : a ≤ c) : Sorted σ Q p q y w ψ k T δ n c t X :=
  let ⟨X, Y, e, x, d, s, b⟩ := h
  ⟨X, Y, e, x, d.mono (pow_dvd_pow _ (by omega)), fun z m => (s z m).mono (pow_dvd_pow _ l), fun j _ => by grw [← le]; exact b j (by omega)⟩

theorem Sifted.sorted (h : Sifted σ Q p q y w n c X' X) (kept : Kept σ Q) (add : Adds Q ψ) (pT : 0 ≤ T) (pδ : 0 ≤ δ)
    (piece : ∀ N, Q N → (∀ z ∈ [p, q, w], IsKilledByForm z N) → ∀ j ≤ k, σ.mass ((tw (-(j • y.g))).obj N) ≤ T * σ.mass N ∧ |ψ ((tw (-(j • y.g))).obj N) - ψ N| ≤ δ * σ.mass N)
    {t} (e : IsExt X Y Z) (s : Sorted σ Q p q y w ψ k T δ m a t Z) : Sorted σ Q p q y w ψ k T δ (m + n) (a + c) (ψ X' + t) Y := by
  induction h generalizing m a t Y Z with
  | @deep n c X x dp dq dw o l =>
    obtain ⟨U, W, f, u, d, s, b⟩ := s
    obtain ⟨V, v, e⟩ := e.assoc' f
    have all : ∀ z ∈ [p, q, w], IsKilledByForm z X := by simpa using ⟨dp, dq, dw⟩
    refine Sorted.mono (m := m + 1) (a := σ.mass X + a) ⟨V, W, e, kept.ext₂ v x u, d.mono (pow_dvd_pow _ (by omega)),
      fun z i => pow_succ' z m ▸ (all z i).ext₂ v (s z i), fun j _ => ?_⟩ pT pδ (by omega) (by linarith)
    obtain ⟨⟨a₁, a₂⟩, b₁, b₂⟩ := And.intro (piece X x all j (by omega)) (b j (by omega))
    replace v := v.map (tw (-(j • y.g)))
    exact ⟨by grw [σ.isNorm.le_add v, a₁, b₁, mul_add], by grw [add v (kept.twist _ x) (kept.twist _ u), add_sub_add_comm, abs_add_le, a₂, b₂, mul_add]⟩
  | @shallow n c _ X x _ _ dy o l z =>
    obtain ⟨U, W, f, u, d, s, b⟩ := s
    obtain ⟨V, ⟨_, _, v⟩, e⟩ := e.assoc' f
    obtain ⟨g, rot⟩ := v.rot
    obtain ⟨O, i, _, ti, zero, dO⟩ := exists_cone g (dy.shift 1)
    obtain ⟨j, rfl⟩ := rot.lift i zero
    obtain ⟨_, _, oct, -⟩ := (tri_cone j).exists_octahedron rot ti
    obtain ⟨W', e, f⟩ := (ext_cone j).assoc e
    refine Sorted.mono (m := m + 1) (a := a) ⟨_, W', e, kept.twist _ u, ((dy.ext₂ oct.isExt.of_rot dO).ext₂ f d).mono (by rw [← pow_three, ← pow_add]; exact pow_dvd_pow _ (by omega)),
      fun z i => ((s z i).twist _).mono (pow_dvd_pow _ (by omega)), fun j _ => ?_⟩ pT pδ (by omega) (by linarith [σ.mass_nonneg X])
    have i := twAdd (a := -y.g) (b := -(j • y.g)) (c := -((j + 1) • y.g)) U (by module)
    rw [σ.mass_iso i, ← add.iso kept i (kept.twist _ (kept.twist _ u)), add.zero kept z, zero_add]
    exact b _ (by omega)
  | ext f f' x z o l first rest =>
    obtain ⟨V, e₁, e₂⟩ := f.assoc e
    rw [add f' (x.mem kept).1 (z.mem kept).1, add_assoc]
    exact (first e₁ (rest e₂ s)).mono pT pδ (by omega) (by linarith)

structure Faint (σ : Stability (𝔸.Mod R)) (Q : 𝔸.Mod R → Prop) (p q y w : Form 𝒜) (ψ : 𝔸.Mod R → ℝ) (k : ℕ) (T δ : ℝ) : Prop where
  add : Adds Q ψ
  one_le : 1 ≤ T
  nonneg : 0 ≤ δ
  twist : ∀ j ≤ k, ∀ N : 𝔸.Mod R, σ.mass ((tw (-(j • y.g))).obj N) ≤ T * σ.mass N
  le {N : 𝔸.Mod R} : Q N → IsKilledByForm (y ^ (3 * k)) N → (∀ z ∈ [p, q, w], IsKilledByForm (z ^ (3 * k)) N) → |ψ N| ≤ δ * σ.mass N

theorem Sifted.null (h : Sifted σ Q p q y w n c X' X) (kept : Kept σ Q) (f : Faint σ Q p q y w ψ k T δ) (l : n ≤ k) (z : IsZero X) : |ψ X'| ≤ 3 * T * δ * c := by
  have := h.one_le; have one := f.one_le; have pδ := f.nonneg
  have s := h.sorted (k := k) (T := T) (δ := δ * (2 * T)) (m := 0) (a := 0) (t := 0) kept f.add (by positivity) (by positivity) (fun N x d j l => ⟨f.twist j l N, by
    have e := ext_res' (y ^ j) N
    have m := kept.twist (-(y ^ j).g) (kept_res kept x (y ^ j))
    have b := f.le m (((IsKilledByForm.self ..).twist _).mono (pow_mul y .. ▸ pow_dvd_pow _ (by omega))) fun z i => (((d z i).cone _).twist _).mono (pow_dvd_pow _ (by omega))
    generalize (tw (-(y ^ j).g)).obj (res (y ^ j) N) = O at e m b
    rw [show (y ^ j).g = j • y.g by simp] at e
    grw [f.add e (kept.twist _ x) m, sub_add_cancel_left, abs_neg, b, mul_assoc]
    gcongr δ * ?_
    linarith [σ.isNorm.le₃ e, f.twist j l N, le_mul_of_one_le_left (σ.mass_nonneg N) one]⟩) (.id_zero X z)
    ⟨X, X, .id_zero X z, kept.zero z, .zero z, fun _ _ => .zero z, fun j _ => by
      rw [σ.mass_zero ((tw _).map_isZero z), f.add.zero kept ((tw _).map_isZero z)]; simp⟩
  obtain ⟨U, W, e, u, d, s, b⟩ := s
  have i := twZero (a := -((0 : ℕ) • y.g)) U (by simp)
  replace b := b 0 (by omega)
  rw [σ.mass_iso i, ← f.add.iso kept i (kept.twist _ u), zero_add, add_zero, abs_sub_comm] at b
  linarith [f.le u (((IsKilledByForm.zero (p := 1) z).ext₁ e d).mono (by rw [one_mul]; exact pow_dvd_pow _ (by omega))) fun z i => (s z i).mono (pow_dvd_pow _ (by omega)),
    mul_le_mul_of_nonneg_left b.1 pδ, b.2, abs_sub_abs_le_abs_sub (ψ X') (ψ U)]

variable [Module ℝ G] {A : Ample 𝔸}

def Sieves (A : Ample 𝔸) (σ : Stability (𝔸.Mod R)) (Q : 𝔸.Mod R → Prop) (x y w : Form 𝒜) (n : ℕ) : Prop :=
  ∀ ⦃p q : Form 𝒜⦄ ⦃θ : ℝ⦄ ⦃X : 𝔸.Mod R⦄, Small A 1 p.g → Small A 1 q.g → p ∣ x → Q X ∧ IsKilledByForm p X ∧ IsKilledByForm q X ∧ σ.Between (θ - π - π) (θ + π) X →
    ∃ X', Sifted σ Q p q y w n (2 * σ.mass X) X' X ∧ IsKilledByForm p X' ∧ IsKilledByForm q X' ∧ IsKilledByForm w X'

theorem exists_sieve (kept : Kept σ Q) (h : Respects σ 1 {p, q}) {f : ℕ → Form 𝒜} {d : ℕ → G} (e : ∀ i, (f i).g = d (i + 1) - d i)
    (s : ∀ i ≤ k, ∀ j ≤ k, Slight σ 1 (d j - d i)) (side : ∀ i, f i ∣ y ∨ f i ∣ w) (x : Q X) (v : Mods.Within 1 {p, q} X) (b : σ.Between θ (θ + π / 4) X)
    (a : ∀ j ≤ k, σ.above θ ((tw (d j - d 0)).obj X)) (n : IsKilledByForm (∏ i ∈ Finset.range k, f i) X) : ∃ X', Sifted σ Q p q y w (k + 1) (2 * σ.proj (θ + π / 4) X) X' X := by
  induction k generalizing X f d with
  | zero => have z := IsKilledByForm.isZero n; exact ⟨X, .deep x (.zero z) (.zero z) (.zero z) le_rfl (Near.mass_le_proj b.mono)⟩
  | succ k ih =>
    rw [Finset.prod_range_succ', mul_comm] at n
    obtain ⟨L, I, l, t, ⟨vl, kl, bl⟩, vi, ki, bi, ai⟩ := Thickness.step h kept x v b (e 0 ▸ a 1 (by simp)) (e 0 ▸ s 0 (by simp) 1 (by simp))
      (Respects.prod_g (d := fun i => d (i + 1)) (fun i => e (i + 1)) k ▸ s 1 (by simp) (k + 1) le_rfl) n
    obtain ⟨I', rest⟩ := ih (d := fun i => d (i + 1)) (fun i => e (i + 1)) (fun i _ j _ => s _ (by omega) _ (by omega)) (fun i => side (i + 1)) (kept.ext₃ t l x) vi bi
      (fun j _ => ai _ (s _ (by omega) _ (by omega)) (by rw [e, sub_add_sub_cancel']; exact a _ (by omega))) ki
    obtain ⟨L', first⟩ : ∃ L', Sifted σ Q p q y w 1 (σ.mass L) L' L := (side 0).elim
      (fun d => ⟨_, .shallow l (vl.2 _ (by simp)) (vl.2 _ (by simp)) (kl.of_dvd d) le_rfl le_rfl (isZero_zero _)⟩)
      fun d => ⟨_, .deep l (vl.2 _ (by simp)) (vl.2 _ (by simp)) (kl.of_dvd d) le_rfl le_rfl⟩
    exact ⟨_, .ext t (.biprod ..) first rest (by omega) (by linarith [σ.proj_additive (θ + π / 4) t, Near.mass_le_proj bl])⟩

theorem Usual.sieves (U : Usual A σ κ) (kept : Kept σ Q) (dy : y' ∣ y) (dw : w' ∣ w) (sy : Small A 4⁻¹ y'.g) (sv : ∀ j ≤ n, Small A 4⁻¹ (j • (y'.g + w'.g))) :
    Sieves A σ Q ((y' * w') ^ n) y w (24 * (2 * n + 1) + 1) := by
  rintro p q θ X sp sq dvd ⟨x, dp, dq, b⟩
  let f (i : ℕ) := if i % 2 = 0 then y' else w'
  let d (i : ℕ) := (i / 2) • (y'.g + w'.g) + (i % 2) • y'.g
  have small i (l : i ≤ 2 * n) : Small A 2⁻¹ (d i) := (sv _ (by omega)).add (b := 4⁻¹) (sy.nsmul _ (mul_le_of_le_one_left (by simp) (by norm_cast; omega)))
  have e i : (f i).g = d (i + 1) - d i := by
    obtain e | e := Nat.mod_two_eq_zero_or_one i
    · simp [f, d, e, show (i + 1) / 2 = i / 2 by omega, show (i + 1) % 2 = 1 by omega]
    · simp only [f, d, e, show (i + 1) / 2 = i / 2 + 1 by omega, show (i + 1) % 2 = 0 by omega, one_ne_zero, ↓reduceIte]; module
  have prod (n) : ∏ i ∈ Finset.range (2 * n), f i = (y' * w') ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [mul_add, Finset.prod_range_succ, Finset.prod_range_succ, ih, pow_succ, mul_assoc]; simp [f]
  suffices ∀ (m : ℕ) θ, σ.Between θ (θ + m * (π / 8)) X → ∃ X', Sifted σ Q p q y w (m * (2 * n + 1) + 1) (2 * σ.mass X) X' X from
    (this 24 _ (b.mono le_rfl (by push_cast; linarith))).elim fun _ s => s.sum kept
  clear b
  intro m θ b
  induction m generalizing θ X with
  | zero => exact ⟨X, .deep x dp dq (.zero (b.isZero (by simp))) (by simp) (by linarith [σ.mass_nonneg X])⟩
  | succ m ih =>
    have c := σ.cuts (θ + π / 8) X
    have b₁ := b.above.between_lo (θ + π / 8)
    obtain ⟨⟨p₁, p₂⟩, q₁, q₂⟩ := And.intro (U.cuts sp c dp) (U.cuts sq c dq)
    obtain ⟨_, rest⟩ := ih (kept.ext₃ c.1 (kept.cuts c x) x) p₂ q₂ (θ + π / 8) ((b.below.between_hi _).mono le_rfl (by push_cast; linarith))
    obtain ⟨_, first⟩ := exists_sieve (p := p) (q := q) (y := y) (w := w) (θ := θ - π / 8) (k := 2 * n) kept
      ⟨fun _ _ => ⟨avoids_one _, avoids_one _⟩, by simpa using ⟨U.slight sp, U.slight sq⟩⟩ e (fun i a j b => U.slight ((small j b).sub (small i a)))
      (fun i => by simp only [f]; split; exacts [.inl dy, .inr dw]) (kept.cuts c x) ⟨avoids_one _, by simpa using ⟨p₁, q₁⟩⟩ b₁.mono
      (fun j l => (U.gentle ((small j l).sub (small 0 (by simp)))).lowers b₁.above) (prod n ▸ p₁.mono dvd)
    exact ⟨_, .ext c.1 (.biprod ..) first rest (by linarith) (by grw [σ.proj_le, σ.norm_Z_le, σ.mass_cuts c, mul_add])⟩

theorem Close.sieve {a' β} (h : Close X Y σ c Q) (U : Usual A σ κ) (kept : Kept σ Q) (cuts : Sieves A σ Q x y w n) (sp : Small A 6⁻¹ p.g) (sq : Small A 6⁻¹ q.g)
    (dvd : p ^ 6 ∣ x) (hx : IsKilledByForm p X ∧ IsKilledByForm q X ∧ σ.Between (θ - π) (θ + π) X) (hy : IsKilledByForm p Y ∧ IsKilledByForm q Y ∧ σ.Between (θ - π) (θ + π) Y)
    (s : Sifted σ Q (p ^ 6) (q ^ 6) y w m a X' X) (s' : Sifted σ Q (p ^ 6) (q ^ 6) y w k a' Y' Y) (l : m + k ≤ 3 * n) (f : Faint σ Q (p ^ 6) (q ^ 6) y w ψ (5 * n) T δ)
    (pos : 0 ≤ β) (le : ∀ N, Q N → IsKilledByForm (p ^ 6) N ∧ IsKilledByForm (q ^ 6) N ∧ IsKilledByForm w N → |ψ N| ≤ β * σ.mass N) :
    |ψ X' - ψ Y'| ≤ β * (2 * ((2 * κ + 1) ^ 2 * c)) + 3 * T * δ * (a + a' + 2 * ((2 * κ + 1) ^ 2 * c)) := by
  obtain ⟨O, E, F, t, t', m, hE, hF⟩ := h.exists U kept sp sq hx hy
  obtain ⟨E', e, de⟩ := cuts (sp.pow 6) (sq.pow 6) dvd hE
  obtain ⟨F', e', df⟩ := cuts (sp.pow 6) (sq.pow 6) dvd hF
  obtain ⟨O₁, t₁, o₁⟩ := s.ext₃ kept t e
  obtain ⟨O₂, t₂, o₂⟩ := s'.ext₃ kept t' e'
  obtain ⟨Z, t₃, o₃⟩ := o₁.ext₃ kept (.id_zero O (isZero_zero _)) o₂
  have := f.one_le; have := f.nonneg
  have : ψ X' - ψ Y' = ψ E' - ψ F' + ψ Z := by
    linarith [f.add t₁ (s.mem kept).1 (o₁.mem kept).1, f.add t₂ (s'.mem kept).1 (o₂.mem kept).1, f.add t₃ (o₁.mem kept).1 (o₃.mem kept).1]
  grw [this, abs_add_le, abs_sub, o₃.null kept f (by omega) (isZero_zero _), le _ (e.mem kept).1 de, le _ (e'.mem kept).1 df, e.mass_le, e'.mass_le, ← m]
  apply le_of_eq; ring

end FormsAsCovers.Infinity.True.Layers
