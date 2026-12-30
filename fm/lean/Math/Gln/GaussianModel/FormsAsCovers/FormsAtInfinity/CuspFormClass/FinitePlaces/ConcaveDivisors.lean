import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.FinitePlaces.ClosedClasses
import Gln.GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.ReesAlgebra

namespace FormsAsCovers.Infinity.True.Finite

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes FormsAsCovers.Tests FormsAsCovers.Tests.Mods
open RamanujanBound.Descent (cone toCone tri_cone ext_cone coneCongr coneMap ext_comp nine)
open Cox

section

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {M X Y : 𝔸.Mod R} [Module ℝ G] {y K : Form 𝒜} {d : ℕ}

theorem nil_cuts (A : Ample 𝔸) (nef : K.g ∈ A.nef) (small : 𝔸.h - K.g ∈ A.nef) (concavity : d • K.g - y.g ∈ A.nef) (z : 𝔸.NoZero {K.x, y.x}) {σ : Stability (𝔸.Mod R)} {θ}
    (m : IsMild σ) (c : σ.Cuts θ X M Y) (n : Nil y M.obj) : Nil y X.obj := nil_iff.2 <| (nil_iff.1 n).imp fun j k => by
  obtain ⟨_, _, t⟩ := c.isExt
  have := lowers_of_raises (ε := 0) (g := -(j • (d • K.g - y.g))) (fun _ _ b => (A.below m (by simpa using nsmul_mem concavity j) b).mono)
    (c.above.of_iso ((A.avoids_cuts m nef small c (avoids_of_nil z n)).2.pow (j * d)).iso)
  exact Mods.kills_sub t c.below (this.of_iso (twAdd _ (by simp only [pow_g]; module))) k.tgt

theorem nef_veronese (A : Ample 𝔸) {g} (h : 𝔸.h - g ∈ A.nef) (n) : (veronese A n).h - g ∈ A.nef := by
  convert add_mem h (nsmul_mem A.mem n) using 1; simp only [veronese]; module

theorem isClosed_nil [NeZero r] {P : Type} (K : Cox 𝔸 P) {g k} (a : k ∈ K.nef) (b : k - g ∈ K.nef) (z : K.ord k ⊓ K.ord g = 0) :
    IsClosed K.toAmple fun M : 𝔸.Mod R => Nil (K.form g) M.obj := by
  obtain ⟨d, p, small⟩ := K.toAmple.exists_small k
  refine ⟨(nilClass _).fin, fun _ n => n.twist, fun u c n => nil_move (nil_cuts (veroneseAmple _ _) (K := K.form ((d : ℝ)⁻¹ • k)) (d := d)
    (K.nef.smul_mem (by positivity) a) (nef_veronese _ small _) ?_ (noZero_pow (K.noZero ?_) _) u.mild c (nil_move_iff.1 n))⟩
  · simpa [← Nat.cast_smul_eq_nsmul ℝ, p.ne', veroneseAmple] using b
  · ext x
    have : 0 ≤ K.ord k x → 0 ≤ (d : ℝ)⁻¹ * K.ord k x := mul_nonneg (by positivity)
    have := congrFun z x
    simp only [map_smul, Pi.inf_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢; grind

end

open Filtration

variable {X A : Type} [Ring A] {Y : Tests.Space X} {d : ℕ} {F : Tests.Filtration Y d A} {H : Y.Convex} {I : Ideal (F.Alg H)} {e g : Y.under H} {u v : X → ℝ}

variable (I e u) in
def Holds : Prop := ∀ s ∈ F.sec (e.1 - u), F.of e s ∈ I

theorem mem_of_sub {s D} (p : 0 ≤ u) (m : s ∈ F.sec (D - u)) : s ∈ F.sec D := by simpa using F.mul m (F.one p)

theorem Holds.of (p : 0 ≤ g.1) (m : ((F.cox H).form g).x ∈ I) : Holds I e g := fun s k => by
  rw [← mul_one s, of_mul (g := e - g) k (F.one p) (sub_add_cancel e g), ← show ((F.cox H).form g).x = F.of g 1 from ite_eq_left p]
  exact I.mul_mem_left _ m

theorem Holds.inf (a : Holds I e u) (b : Holds I e v) (p : 0 ≤ u) (q : 0 ≤ v) (x : e.1 - (d + 1) • u ∈ Y.Convex) (y : e.1 - (d + 1) • v ∈ Y.Convex) :
    Holds I e ((d + 1) • (u ⊓ v)) := fun s m => by
  obtain ⟨L, eq⟩ : ∃ L, (d + 1) • L = e.1 := ⟨((d + 1 : ℕ) : ℝ)⁻¹ • e.1, by rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (by positivity)]⟩
  have cv {u} (x : e.1 - (d + 1) • u ∈ Y.Convex) : L - u ∈ Y.Convex := by
    rw [← eq, ← smul_sub, ← Nat.cast_smul_eq_nsmul ℝ] at x
    exact inv_smul_smul₀ (Nat.cast_ne_zero (R := ℝ) |>.2 d.succ_ne_zero) (L - u) ▸ Y.Convex.smul_mem (by positivity) x
  have := F.skoda (s := s) (cv x) (cv y)
  have k w : L - w + d • (L - u ⊓ v) = e.1 - w - d • (u ⊓ v) := by rw [← eq]; module
  rw [← sub_inf, k, k, smul_sub, eq] at this
  obtain ⟨α, i, β, j, f, k, rfl⟩ := this m
  have pos (n : ℕ) := nsmul_nonneg (le_inf p q) n
  replace i := mem_of_sub (pos _) i; replace j := mem_of_sub (pos _) j; replace k := mem_of_sub (pos _) k
  rw [of_add (add_mem (mem_of_sub p i) (mem_of_sub q j)) (X_mem k), of_X k, add_zero, of_add (mem_of_sub p i) (mem_of_sub q j)]
  exact add_mem (a _ i) (b _ j)

theorem eventually_sub (g : Y.under H) : ∀ᶠ n : ℕ in .atTop, (n • (F.axes H).h).1 - g ∈ Y.Convex := let ⟨c, _, k⟩ := g.2
  (tendsto_natCast_atTop_atTop.eventually_ge_atTop c).mono fun n l => by
    change n • H.1 - g ∈ _
    convert add_mem k (Y.Convex.smul_mem (sub_nonneg.2 l) H.2) using 1; module

theorem nsmul_inf (n : ℕ) : n • (u ⊓ v) = (n • u) ⊓ (n • v) := by ext; simp [mul_min_of_nonneg]

variable {R : Type} [Ring R] [BigLength R]

variable (F) in
theorem isSharp_nil (Z : Tests.Space X) {Ω : Set X} (p : 0 ≤ g.1) (h : ∀ x, 0 < g.1 x → x ∈ Ω) :
    IsSharp (F.cox H) Z Ω fun M : (F.axes H).Mod R => Nil ((F.cox H).form g) M.obj := by
  intro a b (x : 0 ≤ a.1) (y : 0 ≤ b.1) _ z M k i j
  obtain ⟨n, u, v, u', v', w⟩ := ((eventually_sub (F := F) ((d + 1) • a)).and ((eventually_sub (F := F) ((d + 1) • b)).and ((eventually_sub (F := F) ((d + 1) • (d + 1) • a)).and
    ((eventually_sub (F := F) ((d + 1) • (d + 1) • b)).and (eventually_sub (F := F) ((d + 1) • g)))))).exists
  refine FinPart.isZero_iff.2 (isZero_of_nil (s := {s | ∃ y : Form (F.deg H), y.x = s ∧ Nil y M.obj}) (fun l => ⟨n, ?_⟩) fun _ => id)
  obtain ⟨s, m, e⟩ := exists_of (SetLike.pow_mem_graded n ((F.axes H).mem l))
  rw [← e]
  have one {g : Y.under H} (p : 0 ≤ g.1) (k : Nil ((F.cox H).form g) M.obj) :=
    Holds.of (e := n • (F.axes H).h) p (Ideal.subset_span (s := {s | ∃ y : Form (F.deg H), y.x = s ∧ Nil y M.obj}) ⟨_, rfl, k⟩)
  refine ((one x i).inf (one y j) x y u v).inf (one p k)
    (nsmul_nonneg (le_inf x y) _) p (by rw [nsmul_inf, nsmul_inf, sub_inf]; exact Y.sup_mem u' v') w s ?_
  rwa [show ((d + 1) • (a.1 ⊓ b.1)) ⊓ g.1 = 0 from le_antisymm (fun q => ?_) (le_inf (nsmul_nonneg (le_inf x y) _) p), smul_zero, sub_zero]
  exact (le_or_gt (g.1 q) 0).elim min_le_of_right_le fun l => min_le_of_left_le (smul_eq_zero_of_right (d + 1) (z ⟨q, h q l⟩)).le

end FormsAsCovers.Infinity.True.Finite
