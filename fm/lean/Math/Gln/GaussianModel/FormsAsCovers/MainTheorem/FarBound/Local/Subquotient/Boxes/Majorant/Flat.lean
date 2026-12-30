import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.HalfBall.GoodPrime
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.Majorant.UpperBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.Majorant.BoundedUnits
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.CoverTower.SurfaceBands

noncomputable section
namespace FormsAsCovers.Summit.Far.Boxes
open Grand Grand.Limit FormsAsCovers.Graph NumberField
open GaussianFoundations (Lin World)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Grand.Setting L n} [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)]
  {𝓗 : Grand.Setting L (Graph.base n)} {S : Summit.Total.Surface L n} {T : Summit.Total 𝓖 𝓗 S} (full : T.IsFull)

def Flattens {P : Type} [Divisors P] (A : P → ℝ) : Prop := ∃ G, IsConvex G ∧ IsConvex (-G) ∧ majorant ≤ G + A

theorem Flattens.mono {P : Type} [Divisors P] {A B : P → ℝ} (h : Flattens A) (l : A ≤ B) : Flattens B := h.imp fun _ => .imp_right <| .imp_right (·.trans (add_le_add le_rfl l))

theorem IsTamed.exists_poles {𝒮} (h : IsTamed T.bases.K' (T.place · |>.1.det) 𝒮) (regular : Summit.Total.Regular T.base) :
    ∃ A : (T.tameBase full).Place → ℝ, (IsConvex A ∧ 0 ≤ A ∧ ∀ p, p.1 ∈ 𝒮 → A p = 0) ∧ Flattens A := by
  obtain ⟨o, large, G, flat, le⟩ := (T.isTame full).flat fun i => (regular i).imp fun _ l p => l _ (T.mem_base p)
  obtain ⟨⟨g, all⟩, a, eq⟩ := And.intro (h large) (Exact.exists_anomaly (base n))
  obtain ⟨_, _, _, exponent⟩ := Build.exists_exponent (HasField.pos (base n)).ne' 0
  obtain ⟨φ, -, val⟩ := exponent ((1 + a.gauge o + a.mirror.gauge o) • g)
  have unit : (fun p : (T.tameBase full).Place => (T.place p.1).1.det.val φ) ∈ Divisors.units _ := ⟨T.lowExp full φ 0, funext fun p => (T.val_lowExp full p.1 φ 0).trans (by simp)⟩
  have convex t m := Counted.Base.Descends.isConvex (B := T.tameBase full) ⟨(flat t m).1, (flat t m).2, |t|,
    fun p => (abs_mul ..).trans_le (mul_le_mul_of_nonneg_left (le p).1 (abs_nonneg t))⟩
  have concavity := (convex (-1) (by simp)).add (Divisors.unit_mem (neg_mem unit))
  refine ⟨_, ⟨Divisors.sup_mem (IsConvex.add Divisors.majorant_mem concavity) IsConvex.zero, le_sup_right, fun p m => max_eq_right ?_⟩, _, (convex 1 (by simp)).add (Divisors.unit_mem unit),
    concavity.congr fun _ => by dsimp; ring, fun p => sub_le_iff_le_add'.1 (le_max_of_le_left (le_of_eq (by dsimp; ring)))⟩
  obtain ⟨pos, bound⟩ := all _ m
  have leg f := max_le (le_of_abs_le (bound f)) (mul_nonneg (f.gauge_nonneg o) pos)
  have top : majorant p ≤ _ := (le p.1).2 _ pos bound
  rw [← eq, ← eq, Chain.mirror_G] at top
  simp only [Pi.neg_apply, Pi.smul_apply, ← val, map_smul, smul_eq_mul]; linarith [leg a, leg a.mirror]

theorem isTamed_ball {Q Q' : Type} [Divisors Q'] {i : 𝓞 (Fld n)} (hi : i * i = -1) (two : fdeg n = 2) {K : Infinity.Patch.Complexify (base n) 1} (rot : K.rot = GraphBandOrders.acting (base n) i)
    {N o r ψ V} {pr : Q' → Pair n} {A : Exact.TubeFamily N pr r} (band : A.IsBand o ψ V) (smooth : ContDiff ℝ 1 ψ) (near : ∀ σ, ψ σ ≠ 0 → |σ| ≤ 1 / 5) (one : ψ ≤ 1)
    {c : Q → Chain (base n)} {ρ : Q → Q'} (γ : GL (Fin (base n)) 𝔸) (moved : ∀ p, (pr (ρ p)).det = γ • c p) {z g 𝒰 w l e e'} {B : Scales.Ball z V g 𝒰 w l} {L : B.Lens e e'}
    (h : L.IsTrue (pr · |>.det)) : IsTamed K c {p | 0 < B.wide (ρ p)} :=
  (isTamed_pole (Scales.isPolar hi two rot band smooth near one).choose_spec).move γ moved fun _ m =>
    ⟨(h.ratio m).1, (mul_nonneg l.cast_nonneg (L.nonneg.1 _)).trans_lt (B.on m).2⟩

end FormsAsCovers.Summit.Far.Boxes
