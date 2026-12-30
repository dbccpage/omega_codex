import Gln.GaussianModel.FormsAsCovers.Boundary.GenericSheaves.Duality.PlacesExist
import Gln.GaussianModel.FormsAsCovers.Boundary.GenericSheaves.Cuts.Basic
import Gln.GaussianModel.FormsAsCovers.Boundary.GenericSheaves.ModelAlgebras

noncomputable section

namespace FormsAsCovers.Boundary.Long.Mirror

open Grand Grand.Limit NumberField Filter FormsAsCovers.Tests FormsAsCovers.Tests.Global Metric
open _root_.FormsAsCovers.Graph (graph band)
open FormsAsCovers.Tests.Cusp (IsTame weight)

variable {P : Type} {r n₀ : ℕ} [NeZero r]

section
variable {Y : Space P} {W : Ground P} {B : P → ℝ} {t t' t'' : ∀ T : Sheaves P, (T.Ob → ℝ) → T.Ob → ℝ}

variable (Y W B) in
def Contains : Prop := W.τ ∈ Y.Div ∧ ∃ m, W.z m ∈ Y.Div ∧ ∃ c ≥ (0 : ℝ), ∀ p, W.τ p - W.z m p ≤ c * B p

open RamanujanBound RamanujanBound.Axes FormsAsCovers.Tests.Mods Grand.GradedComplexes in
theorem Contains.liesOn : Contains Y W B → ∀ᶠ M in models r n₀ Y, ∀ v X, W.Generic (M.T v) X → (M.T v).LiesOn B X
  | ⟨a, m, b, c, pos, le⟩ => by
    filter_upwards [all_values ((Space.eventually_div b).and (Space.eventually_eff (sub_mem a b)))] with M h v X gen
    induction X using Cox.IsomorphismClass.ind with | _ X =>
    obtain ⟨z, p, e⟩ := M.K.of_eff (show (M.T v).Eff _ from ⟨(h v).1, W.nonneg m⟩)
    obtain ⟨g, q, f⟩ := M.K.of_eff (h v).2
    have av := Cuts.mass_cone_eq_zero.1 (gen.avoids m)
    rw [← e, Flat.eqn_ord] at av
    obtain ⟨k, kill⟩ := (M.K.liesOn_ord (g := g + z) (by rw [map_add]; exact add_nonneg q p)).1 <| gen.lies.mono fun p _ => by
      rw [map_add, e, f]; exact sub_le_iff_le_add.1 (le_max_left ..)
    refine Objects.LiesOn.of_le (T := M.T v) ((M.K.liesOn_ord q).2 ⟨k, ?_⟩) c (fun p o => ?_) pos
    · have eff {g} (p : 0 ≤ M.K.ord g) : (M.T v).Eff (M.K.ord g) := ⟨M.K.mem_div.2 ⟨_, rfl⟩, p⟩
      have many {g} (p : 0 ≤ M.K.ord g) : 0 ≤ M.K.ord (k • g) := map_nsmul M.K.ord k g ▸ nsmul_nonneg p k
      have pow {g} (p : 0 ≤ M.K.ord g) : M.K.form (k • g) = M.K.form g ^ k := by
        simpa only [← map_nsmul, Flat.eqn_ord] using Flat.Acts.eqn_nsmul (K := M.K) ⟨g, p, rfl⟩ k
      have := Big.isKilledBy_of_kills (reg := M.reg) (M := X.obj) (many (g := g + z) (by rw [map_add]; exact add_nonneg q p))
        (by rw [pow (by rw [map_add]; exact add_nonneg q p)]; exact (CategoryTheory.Category.id_comp _).trans kill)
      rw [smul_add, map_add] at this
      refine (CategoryTheory.Category.id_comp _).symm.trans (Mods.kills_iso (y := M.K.form g ^ k) (Big.iterZero M.K X.obj) ?_)
      simpa only [Cox.deg_ord, pow q] using (this.cancel (many p) (pow p ▸ av.pow k) (eff (many q))).kills
    rw [f] at o ⊢
    exact (max_eq_left (by simpa using o : 0 < (W.τ - W.z m) p).le).trans_le (le p)

variable (Y W r n₀ t t') in
def Alike : Prop := ∀ᶠ M in models r n₀ Y, ∀ v X, W.Generic (M.T v) X → M.test t v X = M.test t' v X

theorem Alike.symm (h : Alike r n₀ Y W t t') : Alike r n₀ Y W t' t := h.mono fun _ e v X g => (e v X g).symm

theorem Alike.trans (h : Alike r n₀ Y W t t') (k : Alike r n₀ Y W t' t'') : Alike r n₀ Y W t t'' := (h.and k).mono fun _ e v X g => (e.1 v X g).trans (e.2 v X g)

theorem Alike.le (h : Alike r n₀ Y W t t') : ∀ᶠ M in models r n₀ Y, ∀ D a, (W.norms M.T).le D (M.test t') a → (W.norms M.T).le D (M.test t) a :=
  h.mono fun _ e _ _ => Exists.imp fun _ l v X m g => e v X g ▸ l v X m g

end

variable {n m N : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N] [HasField m] [Graph.RankOne m] [IsPrincipalIdealRing (𝓞 (Fld m))] [Divisors P] [NeZero m]
  [Graph.IsGauss (Fld m)] {S : Set P} {c : P → Chain n} {d : P → Chain m} {φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ} {σ : ℝ} {χ : ℝ → ℂ} {ψ ψ' : ℝ → ℝ} {W : Ground S}

variable (W c) in
structure HasLegs : Prop where
  band : W.τ ∈ (space S).Div
  div (j) : W.z j ∈ (space S).Div
  le {u} : Small (fun p : S => c p) u → ∃ j, u ≤ W.z j

theorem HasLegs.contains (w : HasLegs c W) {C : ℝ} (pos : 0 ≤ C) {c' : P → Chain n} (z : Small (fun p : S => c p) fun p => (c' p).zp N) (le : ∀ p, W.τ p ≤ C * Graph.band (d p) ψ) :
    Contains (space S) W (strict N S c' d ψ) :=
  have ⟨j, l⟩ := w.le (z.smul C)
  ⟨w.band, j, w.div j, C, pos, fun p => by grw [le, ← l p, strict, ← le_max_left, mul_sub]; rfl⟩

variable (h : IsSharp S c d) (K : Charts S c (fun p => graph (d p)) N) (tame : IsTame N φ) (l : LocallyLipschitz χ) (s : χ.support ⊆ closedBall σ (1 / 4)) (b : IsShort σ ψ)
include h tame l s b

theorem IsSharp.alike_fmirror (K' : Charts S (fun p => (c p).fieldMirror) (fun p => graph (d p).fieldMirror) N) (b' : IsShort (-σ) ψ') :
    letI B' := strict N S (fun p => (c p).fieldMirror) (fun p => (d p).fieldMirror) ψ'
    Contains (space S) W (strict N S c d ψ) → Contains (space S) W B' →
      Alike r n₀ (space S) W (K.net.test · (weight N φ χ) (strict N S c d ψ)) (K'.net.test · (weight N (form φ) (factor (frank n) χ)) B') := fun x y => by
  filter_upwards [x.liesOn, y.liesOn, all_values (test_fmirror K h.chains h.dets h.finite h.tropical tame l s b K' b')] with M x y e v X g
  exact e v _ _ (M.K.isTest_chi M.reg _) X (x v X g) (y v X g)

theorem IsSharp.alike_charts (K' : Charts S c (fun p => graph (d p)) N) (b' : IsShort σ ψ') (w : HasLegs c W) (e : ∀ p, W.τ p = band (d p) ψ)
    (y : Contains (space S) W (strict N S c d ψ')) : Alike r n₀ (space S) W (K.net.test · (weight N φ χ) (strict N S c d ψ)) (K'.net.test · (weight N φ χ) (strict N S c d ψ')) := by
  obtain ⟨L, -⟩ := exists_charts_fmirror (N := N) h.chains h.dets h.finite h.tropical (K.patch 1).two_le one_pos
  have z := FinitePlaceVanishing.small_primeOrder (S := ⟨fun p : S => c p, 0, by simp, {0}, by simp, directedOn_singleton _⟩) (NeZero.ne N)
  have x := w.contains (inv_pos.2 (σ - 1).exp_pos).le (N := N) (c' := fun p => (c p).fieldMirror) (d := fun p => (d p).fieldMirror) (ψ := profile ((σ - 1).exp • ψ))
    (by simpa only [Chain.fmirror_zp_eq_mirror_zp] using z.2) fun p => by rw [e, band_dual_profile (h.dets.1 p)]; simp [band, mul_left_comm _ (σ - 1).exp, tsum_mul_left]
  exact (h.alike_fmirror K tame l s b L b.mirror (w.contains zero_le_one z.1 (by simp [e])) x).trans (h.alike_fmirror K' tame l s b' L b.mirror y x).symm

end FormsAsCovers.Boundary.Long.Mirror
