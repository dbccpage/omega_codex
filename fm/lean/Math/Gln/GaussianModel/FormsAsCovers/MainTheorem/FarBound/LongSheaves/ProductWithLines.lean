import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Frobenius.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.Layers.Thickening
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.Factors.DivisorScales
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Walls.ProductWithLine
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Shifts.Slopes

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Long
open Filter Topology Set Layers
open Grand.Limit (Divisors IsConvex)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {k : ℕ} {L u B Z : P → ℝ}

macro "at_place" : tactic => `(tactic| simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, posPart_def, Pi.sup_apply, Pi.zero_apply, Function.comp_apply])

variable (X k L) in
structure Lined : Type 1 where
  {ι P₀ : Type}
  [fin : Fintype ι]
  [dec : DecidableEq ι]
  [div : Divisors P₀]
  {d₀ : ℕ}
  {X₀ : Summit.Model P₀ d₀}
  f : Line.Product ι X₀ X
  [perfect : f.IsPerfect]
  under : Under X₀ X (· ∘ f.fst)
  eq : ∃ c > (0 : ℝ), L = c • ∑ i, |f.υ i|
  spreads ⦃A⦄ ⦃c : ℝ⦄ : X₀.IsBig A → 0 < c → Spreads under k A (A ∘ f.fst + c • L)

def productWithTwoLines (X : Summit.Model P d) : Lined X.line.line 2 fun p => |p.1.2| + |p.2| where
  f := (Line.Product.refl X).line.line
  under := (Under.refl X.line.line).forget.forget
  eq := ⟨1, one_pos, funext fun p => by simp only [one_smul, Finset.sum_apply, Fintype.sum_option, Fintype.sum_empty, add_zero]; exact add_comm ..⟩
  spreads A c big c0 := by
    have one := big_box big c0
    obtain ⟨⟨S₁, g₁⟩, S₂, g₂⟩ := And.intro (exists_coaction X) (exists_coaction X.line)
    obtain ⟨T, l⟩ := S₁.exists_line
    exact Eq.subst (motive := Spreads _ 2 A) (funext fun _ => by simp only [box, Pi.add_apply, Pi.smul_apply, smul_add, add_assoc]; rfl)
      (((Spreads.refl (big_box one c0).nonneg).forget S₂ g₂ one c0).forget T (fun w f => l (g₁ w f)) big c0)

def productWithFourLines (X : Summit.Model P d) : Lined X.line.line.line.line 4 fun p => |p.1.1.1.2| + |p.1.1.2| + |p.1.2| + |p.2| where
  f := (Line.Product.refl X).line.line.line.line
  under := (Under.refl X.line.line.line.line).forget.forget.forget.forget
  eq := ⟨1, one_pos, funext fun p => by
    simp only [one_smul, Finset.sum_apply, Fintype.sum_option, Fintype.sum_empty, add_zero]; change _ = |p.2| + (|p.1.2| + (|p.1.1.2| + |p.1.1.1.2|)); ring⟩
  spreads A c big c0 := by
    have one := big_box big c0
    obtain ⟨S, g⟩ := exists_coaction X
    obtain ⟨S, x⟩ := S.exists_line
    obtain ⟨S, y⟩ := S.exists_line
    obtain ⟨S, z⟩ := S.exists_line
    exact Eq.subst (motive := Spreads _ 4 A) (funext fun _ => by simp only [box, Pi.add_apply, Pi.smul_apply, smul_add, add_assoc]; rfl)
      ((spreads_three one c0 c0 c0).forget S (fun w f => z (y (x (g w f)))) big c0)

namespace Lined
attribute [instance] fin dec div perfect
variable (Λ : Lined X k L)

instance : Nonempty Λ.P₀ := Divisors.nonempty _

def scale {c : ℝ} {L'} (c0 : 0 < c) (e : L' = c • L) : Lined X k L' := { Λ with
  eq := Λ.eq.elim fun x h => ⟨c * x, mul_pos c0 h.1, by rw [e, mul_smul, ← h.2]⟩
  spreads _ _ big p := by rw [e, smul_smul]; exact Λ.spreads big (mul_pos p c0) }

abbrev σ (r : ℕ) : P → P := Λ.f.stretch (r + 1 : ℕ)

def hom (r : ℕ) : X.Hom X (· ∘ Λ.σ r) := (Λ.f.frobenius (by positivity)).hom

def IsLineInvariant (u : P → ℝ) : Prop := ∀ r p, u (Λ.σ r p) = u p

def New (u : P → ℝ) : Prop := ∀ r p, u (Λ.σ r p) = (r + 1 : ℕ) * u p

theorem new : Λ.New L := fun r p => by
  obtain ⟨c, -, e⟩ := Λ.eq
  rw [congrFun e, congrFun e]; simp [abs_of_pos (r.cast_add_one_pos (α := ℝ)), ← Finset.mul_sum, mul_left_comm]

include Λ in
theorem nonneg : 0 ≤ L := let ⟨_, p, e⟩ := Λ.eq; (smul_nonneg p.le (Finset.sum_nonneg fun _ _ => abs_nonneg _)).trans e.ge

include Λ in
theorem isConvex : IsConvex L := let ⟨_, p, e⟩ := Λ.eq; Set.mem_of_eq_of_mem e <| (convex P).Convex.smul_mem p.le <| sum_mem fun i _ =>
  (IsConvex.max (Λ.f.lines.convex_unit 1 i) (Λ.f.lines.convex_unit (-1) i)).congr fun _ => by simp; rfl

theorem exists_near (c : IsConvex u) : ∃ M ≥ (0 : ℝ), ∀ p, |u p - u (Λ.f.pair (Λ.f.fst p) 0)| ≤ M * L p := by
  obtain ⟨x, x0, eq⟩ := Λ.eq
  obtain ⟨M, M0, le⟩ := ((eventually_ge_atTop (0 : ℝ)).and (eventually_all.2 fun e => eventually_ge_atTop (Λ.f.lines.slope u e))).exists
  have sum (g : Λ.ι × Bool → _) : ∑ e, Λ.f.lines.slope u (g e) • Line.pole Λ.f.υ e ≤ (M / x) • L := by
    refine (Finset.sum_le_sum fun e _ => smul_le_smul_of_nonneg_right (le (g e)) le_sup_right).trans_eq (.trans ?_ (congrArg _ eq.symm))
    rw [smul_smul, div_mul_cancel₀ _ x0.ne', ← Finset.smul_sum, Fintype.sum_prod_type]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => (Fintype.sum_bool _).trans (posPart_add_negPart _))
  exact ⟨M / x, by positivity, fun p => abs_sub_le_iff.2 ⟨sub_le_iff_le_add'.2 ((Λ.f.lines.le_prod c).trans (add_le_add le_rfl (sum id)) p),
    sub_le_iff_le_add'.2 ((Λ.f.lines.prod_le c).trans (add_le_add le_rfl (sum _)) p)⟩⟩

theorem exists_stretch (c : IsConvex u) (r) : ∃ M ≥ (0 : ℝ), |u ∘ Λ.σ r - u| ≤ M • L := by
  obtain ⟨M, M0, near⟩ := Λ.exists_near c
  refine ⟨M * (r + 1 : ℕ) + M, by positivity, fun p => (abs_sub_le _ (u (Λ.f.pair (Λ.f.fst p) 0)) _).trans ?_⟩
  have := near (Λ.σ r p)
  rw [Λ.new, Λ.f.fst_stretch] at this
  exact (add_le_add this ((abs_sub_comm ..).trans_le (near p))).trans_eq (by dsimp; ring)

structure Walls (Z : P → ℝ) (K : ℝ) (B : P → ℝ) where
  (b l : P → ℝ)
  old : Λ.IsLineInvariant b
  new : Λ.New l
  low : b ∈ X.lows Z ∧ B ∈ X.lows Z
  convex : IsConvex l ∧ IsConvex (K • L - l)
  le : B ≤ b + l
  ge : X.Pseudo (B - l + b)

variable {Λ} {K K' : ℝ} {B' : P → ℝ}

def Walls.add (v : Λ.Walls Z K B) (w : Λ.Walls Z K' B') : Λ.Walls Z (K + K') (B + B') :=
  ⟨v.b + w.b, v.l + w.l, fun r p => by simp [v.old r p, w.old r p], fun r p => by simp [v.new r p, w.new r p, mul_add], ⟨add_mem v.low.1 w.low.1, add_mem v.low.2 w.low.2⟩,
    ⟨v.convex.1.add w.convex.1, (v.convex.2.add w.convex.2).congr fun _ => by dsimp; ring⟩, (add_le_add v.le w.le).trans_eq (by module), (v.ge.add w.ge).mono (le_of_eq (by module))⟩

def Walls.base (old : Λ.IsLineInvariant B) (low : B ∈ X.lows Z) : Λ.Walls Z 0 B :=
  ⟨B, 0, old, by simp [New], ⟨low, low⟩, by simpa using! IsConvex.zero, by simp, .of_nonneg (by simpa using add_nonneg low.2.1 low.2.1)⟩

def Walls.lines (new : Λ.New B) (low : B ∈ X.lows Z) (le : IsConvex (K • L - B)) : Λ.Walls Z K B :=
  ⟨0, B, fun _ _ => rfl, new, ⟨zero_mem _, low⟩, ⟨low.1, le⟩, by simp, .of_nonneg (by simp)⟩

theorem Walls.exists_le (w : Λ.Walls Z K B) : ∃ M ≥ (0 : ℝ), w.l ≤ M • L := (Λ.exists_stretch w.convex.1 1).imp fun _ => .imp_right fun l =>
  le_of_eq_of_le (funext fun p => by simp [w.new 1 p]; ring) ((le_abs_self _).trans l)

end Lined

end FormsAsCovers.Summit.Far.Long
