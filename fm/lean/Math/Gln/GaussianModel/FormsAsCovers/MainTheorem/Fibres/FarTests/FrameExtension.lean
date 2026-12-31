import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.SlowDecay
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.TestFunctionals.Defs

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Fibres
open FormsAsCovers.Summit.Transport Filter Topology
open Real (exp exp_pos)
open Grand.Limit (Divisors IsConvex majorant)

variable {P P' : Type} [Divisors P] [Divisors P'] {d d' r k : ℕ} {X : Summit.Model P d} {X' : Summit.Model P' d'} {f U Q Z Z' a v : P → ℝ} {s : Fin r → P → ℝ} {i : Fin r}
  {H : (Summit.convex P).Convex} {H' : (Summit.convex P').Convex} {A : ℝ} {ρ : P' → P}

variable (X Z a) in
structure Padding where
  (tiny wall : ℕ → P → ℝ)
  isConvex (L) : IsConvex (tiny L) ∧ IsConvex (wall L)
  nonneg (L) : 0 ≤ tiny L ∧ 0 ≤ wall L
  small : ∀ ε > (0 : ℝ), ∀ᶠ L : ℕ in atTop, tiny L ≤ ε • majorant ∧ X.Pseudo (ε • (Z + exp (L / 9) • a) - wall L)

theorem eventually_pair {ι : Type} {l : Filter ι} {L : ι → ℕ} {N : ι → ℝ} {p : ℕ → ℝ → Prop} (lim : Tendsto (fun n => (L n, N n)) l (atTop.curry atTop))
    (h : ∀ᶠ L in atTop, ∀ᶠ N in atTop, p L N) : ∀ᶠ n in l, p (L n) (N n) := lim.eventually (p := p.uncurry) h

namespace Padding

instance instAdd : Add (Padding X Z a) := ⟨fun p q => ⟨p.tiny + q.tiny, p.wall + q.wall, fun L => ⟨(p.3 L).1.add (q.3 L).1, (p.3 L).2.add (q.3 L).2⟩,
  fun L => ⟨add_nonneg (p.4 L).1 (q.4 L).1, add_nonneg (p.4 L).2 (q.4 L).2⟩, fun _ z => ((p.5 _ (half_pos z)).and (q.5 _ (half_pos z))).mono fun _ ⟨a, b⟩ =>
    ⟨(add_le_add a.1 b.1).trans_eq (by module), (a.2.add b.2).mono (le_of_eq (by rw [Pi.add_apply]; module))⟩⟩⟩

def pull (p : Padding X Z a) (hom : X.Hom X' (· ∘ ρ)) {c : ℝ} (pos : 0 < c) (maj : majorant ∘ ρ ≤ c • majorant) {Z'} (le : Z ∘ ρ ≤ Z') : Padding X' Z' (a ∘ ρ) :=
  ⟨(p.tiny · ∘ ρ), (p.wall · ∘ ρ), fun L => (p.3 L).imp hom.isPull.convex hom.isPull.convex, fun L => (p.4 L).imp (· <| ρ ·) (· <| ρ ·), fun ε z =>
    ((p.5 _ (div_pos z pos)).and (p.5 ε z)).mono fun _ ⟨a, b⟩ => ⟨fun q => (a.1 _).trans ((mul_le_mul_of_nonneg_left (maj q) (div_pos z pos).le).trans_eq (by simp [field])),
      (b.2.pull hom).mono fun q => by dsimp; gcongr; exact le q⟩⟩

def Bears (p : Padding X Z a) (k : ℕ) (H : (Summit.convex P).Convex) (Q v a : P → ℝ) (x y A : ℝ) : (ℕ → ∀ H : (Summit.convex P).Convex, Test H) → Prop :=
  HasUniformTameNorm k X H A fun m L N => y • (Q + N • v) + (x * exp (L / 9) * N) • a + (m + 1 : ℝ)⁻¹ • (p.tiny L + N • p.wall L)

theorem Bears.more {p q : Padding X Z a} {x y t} (h : p.Bears k H Q v a x y A t) (le : ∀ L, IsConvex (q.tiny L - p.tiny L) ∧ IsConvex (q.wall L - p.wall L)) :
    q.Bears k H Q v a x y A t := fun m κ z ε pos => (h m κ z ε pos).mono fun L => .filter_mono <| above_mono fun N n =>
  (((le L).1.add ((le L).2.const_mul n)).const_mul (c := (m + 1)⁻¹) (by positivity)).congr fun _ => by dsimp; ring

open Products.Lat in
theorem Bears.bounds {ι : Type} {F : Products.Lat.Frame ι X H} {p : Padding X Z a} {x y t} {w : Point} {L : ι → ℕ} {N : ι → ℝ} {c : ℕ → ℝ} (h : p.Bears k H Q v a x y A t)
    (plain : w .round = 0 ∧ w .rest = 0) (pc : ∀ L, 0 < c L) (lim : Tendsto (fun n => (L n, N n)) F.𝒰 (atTop.curry atTop))
    (le : ∀ᶠ n in F.𝒰, IsConvex ((F.deg w n).1 - (y • (Q + N n • v) + (x * exp (L n / 9) * N n) • a)) ∧
      IsConvex ((F.rest n).1 - (p.tiny (L n) + N n • p.wall (L n)) - c (L n) • H.1)) :
    F.Bounds w (fun n => (exp (L n / 9) * N n ^ (k + 1)) • t (L n) H) |A| := by
  refine ⟨plain, abs_nonneg A, .of_forall fun m κ z ε pos => ?_⟩
  have all := (h m κ z ε pos).mono fun L k => eventually_above.1 k _ (mul_pos (inv_pos.2 m.cast_add_one_pos) (pc L))
  filter_upwards [eventually_pair lim all, le] with n all ⟨main, rest⟩
  have slim : 0 < (m + 1 : ℝ)⁻¹ := by positivity
  have := (all (F.deg (w + Products.Lat.reciprocalStep m) n) ((main.add ((rest.add (F.convex_deg (Function.update 1 .rest 0) n)).const_mul slim.le)).congr fun q => by
    simp [Products.Lat.Frame.deg, Products.Lat.Frame.dir, Products.Lat.reciprocalStep, show (Finset.univ : Finset Dir) = {.one, .two, .fast, .slow, .round, .rest} from rfl]; ring)).mono
      1 le_rfl (B := |A|) (ε' := ε) (by simp [le_abs_self]) (by simp)
  rwa [one_smul] at this

end Padding

theorem Extras.exists_padding (e : Extras X f s i) (grid : X.IsGrid f s) (big : X.IsBig U) {M : ℕ → ℕ} (lim : Tendsto M atTop atTop) :
    ∃ p : Padding X (f + ∑ j, s j) (s i), ∀ᶠ L in atTop, ∀ N, e.rest U (M L) L N = p.tiny L + N • p.wall L := by
  obtain ⟨K, pK, walls⟩ := e.exists_broad grid
  obtain ⟨L₀, good⟩ := eventually_atTop.1 ((walls.mono fun _ h => h.nonneg).and (e.eventually_convex.and (e.tiny 1 one_pos)))
  obtain ⟨nonneg, good⟩ := forall₂_and.1 good
  let u (L : ℕ) := (M L : ℝ)⁻¹ • U + (L : ℝ) • e.E L
  let w (L : ℕ) := (M L : ℝ)⁻¹ • (e.W L + (exp (-(L / 2)) + exp (-(L / 4))) • f)
  refine ⟨⟨(u <| max · L₀), (w <| max · L₀), fun L => ⟨(big.convex.const_mul (by positivity)).add ((e.convex _).const_mul (Nat.cast_nonneg _)),
    ((good _ (le_max_right ..)).1.add (grid.first.convex.const_mul (by positivity))).const_mul (by positivity)⟩,
    fun L => ⟨add_nonneg (smul_nonneg (by positivity) big.nonneg) (smul_nonneg (Nat.cast_nonneg _) (good _ (le_max_right ..)).2.1), ?_⟩, fun ε pos => ?_⟩,
    (eventually_ge_atTop L₀).mono fun L l N => by simp only [max_eq_left l, u, w, Extras.rest]; module⟩
  · exact smul_nonneg (by positivity) (add_nonneg (nonneg _ (le_max_right ..)) (smul_nonneg (by positivity) grid.first.nonneg))
  obtain ⟨S, size⟩ := big.convex.exists_size
  have small (c : ℝ) := (((tendsto_natCast_atTop_atTop.comp lim).inv_tendsto_atTop).mul_const c).eventually_le_const ((zero_mul c).trans_lt (half_pos pos))
  filter_upwards [eventually_ge_atTop L₀, walls, e.tiny _ (half_pos pos), small S, small (2 * K + 2)] with L l wall tiny x y
  rw [max_eq_left l]
  have inv : 0 ≤ (M L : ℝ)⁻¹ := by positivity
  dsimp at x y
  refine ⟨fun p => ?_, ((wall.pseudo grid (by positivity) L.cast_nonneg).smul inv).mono fun p => ?_⟩
  · have := Grand.Limit.majorant_pos p
    have one : L * exp (-L) ≤ 1 := by rw [Real.exp_neg, mul_inv_le_iff₀ (exp_pos _)]; linarith [Real.add_one_le_exp L]
    dsimp [u]
    grw [tiny.2 p, le_of_abs_le (size p)]; dsimp; nlinarith [mul_pos pos this]
  have z (j) : 0 ≤ s j p := (grid.segment j).nonneg p
  have : 0 ≤ f p := grid.first.nonneg p
  have total := Finset.sum_nonneg (s := .univ) fun j _ => z j
  have one {x : ℝ} (h : 0 ≤ x) : exp (-x) ≤ 1 := by simpa
  simp only [w, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  have := z i
  grw [one (by positivity), one (by positivity), ← y.trans (half_le_self pos.le), ← sub_nonneg]
  ring_nf; positivity

theorem ample_polar (Y : X.Over) : IsAmple (Y.all.rich H) (Tests.Space.polar H) := ⟨1, one_pos, show IsConvex (H.1 - (1 : ℝ) • H.1) from IsConvex.zero.congr (by simp)⟩

def Matches (X : Summit.Model P d) (X' : Summit.Model P' d') (ρ : P' → P) (t : Test H) (t' : Test H') : Prop := ∀ (π : Deg H →ₗ[ℝ] Deg H'), (∀ g, (π g).1 = g.1 ∘ ρ) →
  ∀ {Y : X.Over} {Y' : X'.Over} (F : Y.Cx H) (E : Y'.Cx H'), Transport.IsThick F → Transport.IsThick E → F.obj.chi = E.obj.chi ∘ π → value t F = value t' E

variable (d d') in
theorem exists_hasUniformTameNorm_pull : ∃ C : ℝ, ∀ {X : Summit.Model P d} {X' : Summit.Model P' d'} {ρ} {H : (Summit.convex P).Convex} {H' k A b t t'}, X.Hom X' (· ∘ ρ) → H.1 ∘ ρ ∈ Deg H' →
    HasUniformTameNorm k X H A b t → (∀ m L, ∀ N ≥ 0, IsConvex (b m L N) ∧ b m L N ∈ Deg H) → (∀ L, Matches X X' ρ (t L H) (t' L H')) → HasUniformTameNorm k X' H' (C * |A|) (b · · · ∘ ρ) t' := by
  refine ⟨(d + 1) * cost d' d, fun {X X' ρ H H' k A b t t'} hom dom h mem same m κ z ε pos => ?_⟩
  obtain ⟨δ, pδ, small⟩ := exists_pos_mul_lt pos ((2 + cost d 1) * 2 * ((d + 1) * cost d' d * (1 + cost d' 1)))
  obtain ⟨R, (pR : 0 < R), -, (under : IsConvex (R • H'.1 - H.1 ∘ ρ))⟩ := ((eventually_gt_atTop 0).and ((ample_polar (H := H') X'.self).eventually ⟨_, dom⟩)).exists
  filter_upwards [h m _ (lt_min z one_pos) δ pδ] with L h
  rw [eventually_above] at h ⊢
  intro c pc
  filter_upwards [h _ (div_pos pc pR), eventually_ge_atTop 0] with N h pN g more Y E ω fine slim
  obtain ⟨q, e⟩ : ∃ q : Deg H, q.1 = b m L N + (c / R) • H.1 := ⟨⟨_, (mem m L N pN).2⟩ + (c / R) • Tests.Space.polar H, rfl⟩
  have ample : IsAmple (X.self.all.rich H) q := ⟨c / R, by positivity, show IsConvex (q.1 - (c / R) • H.1) by simpa [e] using (mem m L N pN).1⟩
  obtain ⟨F, rows, good, le, tame⟩ := (Polytope.IsSlim.slower slim (min_le_left κ 1)).exists_image ⟨lt_min z one_pos, min_le_right ..⟩ fine hom dom ample
    ((more.add (under.const_mul (div_pos pc pR).le)).congr fun _ => by simp [e]; field_simp; ring)
  have := Polytope.IsSlim.nonneg slim; have := size_nonneg q F
  have eq (c : ℝ) : value (c • t' L H') E = value (c • t L H) F := congrArg (c * ·) (same L _ (fun _ => rfl) F E good.thick fine.thick rows).symm
  refine (congrArg abs (eq _)).trans_le ((h q (IsConvex.zero.congr (by simp [e])) good tame).trans (add_le_add ?_ (by nlinarith)))
  exact (mul_le_mul (le_abs_self A) le this (abs_nonneg A)).trans_eq (by ring)

end FormsAsCovers.Summit.Fibres
