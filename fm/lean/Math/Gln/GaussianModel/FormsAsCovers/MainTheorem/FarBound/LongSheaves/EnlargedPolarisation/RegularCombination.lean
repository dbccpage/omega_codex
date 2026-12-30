import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.EnlargedPolarisation.ImageRegularity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.ThreeReductions
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.ModuleComplexSpans
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Polytopes.ExcessVolume

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Long.Wider
open CategoryTheory QuaternionForms RamanujanBound Ram Filter Topology Transport Transport.Frame GenericFibreTheory.Rational
open Grand.Limit (Divisors IsConvex)
open Robustness.Covers (Cvx In)
open FormsAsCovers.Rate.Fast (toSpaces HasRows len_toSpaces)
open FormsAsCovers.Language.Thick (coh)
open FormsAsCovers.Shear (tw)
open Summit.Model (dim reach)
open Summit.Model.Over (mem_step)
open Tame (miss)

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {a b e h v : Deg H} {J K r x ε ρ : ℝ} {D : Set (P → ℝ)}

theorem Low.effective (l : Low h e K a b) (p : 0 ≤ x) : X.Effective ↑((x * K) • h - x • a) :=
  (Summit.Model.Effective.of_convex (l.win.smul p).2).mono (sub_le_sub_left (smul_le_smul_of_nonneg_left l.le p) _)

theorem rank_by {N : Y.Mod H} (fin : HasRows N) (a b s) : rank (by' (toSpaces.obj ⟨N, fin⟩) a b s) = reach N a b s :=
  (Language.Thick.rank_eq_erank _ _ (.refl _)).trans (congrArg _ (Robustness.Sub.erank_eq _))

theorem isoError_iso {U V : Spaces Y.Cᵐᵒᵖ} {f : U ⟶ V} (_ : IsIso f) : isoError f = 0 := by linarith [isoError_eq f, rank_of_mono f, rank_of_epi f]

section
variable (Y) (pos : 0 < r)

abbrev free (h : Deg H) := (toSpaces.obj ⟨Free.module Y pos H, (Free.sheaf Y pos H).finite⟩).twist h

theorem rank_free {s} (m : s ∈ Y.flat.all.sec ↑(b - a)) (u : IsUnit s) : rank (by' (free Y pos h) a b s) = len ((free Y pos h).obj a) := by
  have := rank_by (N := Free.module Y pos H) (Free.sheaf Y pos H).finite (a + h) (b + h) s
  rw [by', add_sub_add_right_eq_sub] at this
  refine (this.trans (congrArg ENNReal.toReal ((Rk.range_left ..).trans ?_))).trans (len_toSpaces _ (a + h)).symm
  exact (congrArg _ (LinearMap.ker_eq_bot.2 (Free.injective (a := a + h) (b := b + h) (by simpa using m) (u.map _))))

variable (ch : Cvx h)
include ch

theorem len_free (c : Cvx a) : len ((free Y pos h).obj a) = r * X.vol ↑(a + h) := (len_toSpaces _ (a + h)).trans (Free.dim_module (c.add ch))

theorem len_free_le (l : Low h e J a b) (J0 : 0 ≤ J) : len ((free Y pos h).obj a) ≤ (J + 1) ^ d * (r * X.vol h) := by
  grw [len_free Y pos ch l.1, ((l.effective zero_le_one).mono (w := (J + 1) • h.1 - (a + h).1) (le_of_eq (by push_cast; module))).vol_le (by exact l.1.add ch) (Divisors.smul_mem (by positivity) ch),
    X.vol_smul ch (by positivity), mul_left_comm]

theorem len_step (ca : Cvx a) (cb : Cvx b) (p : 0 ≤ x) (eff : X.Effective ↑(a + x • h - b)) :
    len ((free Y pos h).obj b) ≤ len ((free Y pos h).obj a) + |(1 + x) ^ d - 1| * len ((free Y pos h).obj a) := by
  have := len_nonneg ((free Y pos h).obj a)
  grw [← le_abs_self, len_free Y pos ch ca, len_free Y pos ch cb, ((eff.add (.of_convex (ca.smul p))).mono (w := (1 + x) • (a + h).1 - (b + h).1)
    (le_of_eq (by push_cast; module))).vol_le (by exact cb.add ch) (Divisors.smul_mem (by positivity) (ca.add ch)), X.vol_smul (ca.add ch) (by positivity)]
  linarith

theorem free_le [NeZero d] (l : Low h e K a b) (K0 : 0 ≤ K) : letI F := (tw _ _ h).obj (Free.sheaf Y pos H).cx; letI Λ := (d + 1) * ((1 + K) ^ d * ((d * K + 1) ^ d * (r * X.vol h)))
    size a F ≤ Λ ∧ ∀ θ ∈ Set.Icc 0 1, thinAt a θ F ≤ θ * Λ := by
  obtain ⟨(j : free Y pos h ⟶ _), iso⟩ := Tame.exists_toCoh (Free.sheaf Y pos H) (Free.sheaf Y pos H).finite h
  generalize (tw _ _ h).obj (Free.sheaf Y pos H).cx = F at *
  have row {c} (k : Cvx c) : isoError (j.app c) = 0 ∧ irreg F c = 0 ∧ len ((free Y pos h).obj c) = len ((coh 0 F).obj c) := have z := isoError_iso (iso c (k.add ch)).1
    ⟨z, (iso c (k.add ch)).2, eq_of_abs_sub_nonpos ((Tame.len_near j c).trans z.le)⟩
  have le {n} (m : n ∈ Finset.range (d + 1)) : len ((free Y pos h).obj (n • a)) ≤ (d * K + 1) ^ d * (r * X.vol h) := by
    have : 0 ≤ r * X.vol h := by simpa using (len_nonneg _).trans_eq (len_free Y pos ch .zero)
    grw [len_free_le Y pos ch (l.nsmul n) (by positivity), Finset.mem_range_succ_iff.1 m]
  refine ⟨(size_eq_sum ..).trans_le ((Finset.sum_le_card_nsmul _ _ _ fun n m => ?_).trans_eq (by rw [Finset.card_range, nsmul_eq_mul, Nat.cast_succ])), fun θ t => ?_⟩
  · obtain ⟨-, z, e⟩ := row (l.nsmul n).1
    rw [sub_eq_zero.1 z, ← e]; exact (le m).trans (le_mul_of_one_le_left ((len_nonneg _).trans (le m)) (one_le_pow₀ (by linarith)))
  have θ0 := t.1; have := (len_nonneg _).trans (le (n := 0) (by simp))
  refine thin_le_units (by positivity) fun s m i => (Finset.sum_le_card_nsmul _ _ (θ * (1 + K) ^ d * ((d * K + 1) ^ d * (r * X.vol h))) fun n k => ?_).trans_eq (by simp; ring)
  have low := (l.nsmul n).1; have high := low.add (l.1.smul θ0)
  have e := rank_free Y pos (h := h) (mem_step m (n • a)) i
  have f := (abs_le.1 (Tame.miss_near j (n • a) (n • a + θ • a) (Y.flat.all.of (θ • a) s))).1
  have step := len_step Y pos ch low high (mul_nonneg θ0 K0) ((l.effective θ0).mono (le_of_eq (by push_cast; module)))
  have := len_nonneg ((free Y pos h).obj (n • a))
  grw [abs_of_nonneg (sub_nonneg.2 (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))),
    show (1 + θ * K) ^ d - 1 ≤ θ * (1 + K) ^ d by simpa using Tame.add_pow_le_linear zero_le_one K0 t d] at step
  nth_grw 2 [le k] at step
  rw [by', add_sub_cancel_left] at e; rw [miss, miss] at f
  grw [Tame.lossAt_le_irreg, isoError_eq]; linarith [row low, row high]

end

theorem Mirrors.exists_complex [NeZero d] {N : Y.flat.Mod H} {E : Y.Cx H} (k : Mirrors h J D N E) (am : IsAmple (Y.all.rich H) h) (J1 : 1 ≤ J) (fin) :
    ∃ (Q : Y.flat.Cx H) (Z : _) (u : Z ⟶ toSpaces.obj ⟨N, fin⟩) (v : Z ⟶ coh 0 Q), IsThick Q ∧ Q.obj.chi = E.obj.chi ∧
      ∀ ⦃a⦄, In ((d + 2) * (J + 1)) h a → isoError (u.app a) ≤ 0 ∧ isoError (v.app a) ≤ 0 ∧ irreg Q a = 0 := by
  obtain ⟨ω, m, lim, deep⟩ := k.deep
  have d0 := d.cast_nonneg (α := ℝ)
  have l : d + 1 ≤ (d + 2) * (J + 1) := by nlinarith
  have am' : IsAmple (Y.flat.all.rich H) h := am
  obtain ⟨L, -⟩ := (deep.mono (K := 2 * ((d + 2) * (J + 1))) am' (by linarith)).rounding am' l
  obtain ⟨Z, u, v, iso⟩ := Robustness.Covers.exists_span_rounding L fin
  refine ⟨L.cx, Z, u, v, L.isThick am' l fun ε q => ?_, congr(⇑$(polyFun_ext_range (am'.smul (one_pos.trans_le J1)) (p := Grand.GradedComplexes.hilbert L.cx) (q := Grand.GradedComplexes.hilbert E)
    fun a x => (L.chi_eq (In.mono (K := J) x am.nef (by nlinarith))).trans (k.dim x))),
    fun a x => ⟨(isoError_iso (iso a x).1).le, (isoError_iso (iso a x).2).le, (L.regular (A := Y.flat.all.rich H) fun _ => id).irreg x⟩⟩
  filter_upwards [lim.eventually_le_const q, Ioc_mem_nhdsGT one_pos] with θ a b n i using (deep.kernels n (Finset.mem_range_succ_iff.1 i) θ b).mono a

theorem exists_longer (d : ℕ) [NeZero d] (K : ℝ) : ∀ᶠ c : ℝ in atTop, ∀ ⦃P : Type⦄ [Divisors P] ⦃X : Summit.Model P d⦄ ⦃Y : X.Over⦄ ⦃H h D t r⦄ ⦃E : Y.Cx H⦄, X.IsBig H →
    IsAmple (Y.all.rich H) h → AreSmall Y D (c⁻¹ • h) → IsFine D h E → 0 ≤ r → (∀ F : Y.flat.Cx H, IsFine D (K • h) F → Traces h c F E → |value t F| ≤ r) → |value t E| ≤ c * r := by
  obtain ⟨C, z, one, sum, all⟩ := exists_sharp d
  obtain ⟨c₀, I, _, u, traces⟩ := exists_traces d K one sum all
  filter_upwards [eventually_ge_atTop c₀, eventually_ge_atTop (∑ i, |u i|), tendsto_inv_atTop_zero.eventually_le_const (tiny_spec (d := d) one).1]
    with c le total tiny P _ X Y H h D t r E big am small fine r0 bound
  obtain ⟨σ, f⟩ : ∃ σ : Stability (Y.Cx H), IsSharp (Y.all.rich H) h C z σ := all ⟨Y.all.rich H, ⟨Y.Cᵐᵒᵖ⟩⟩ _ am
  replace small := Tame.small_mono small am.nef tiny
  obtain ⟨y, seen⟩ := seen_of_fine fine f small
  obtain ⟨F, good, chi⟩ := traces (γ := 1) (E := E) big f small ⟨y, fun ε p L δ m => seen ε p L δ (m.imp_left fun e => e.trans (funext fun M => congrArg offField (by
    simp only [turn, show MulSemiringAction.toRingHom (Equiv.Perm GaussianFoundations.Site) Y.C 1 = .id _ from RingHom.ext (one_smul _)]; rfl)))⟩
    ((f.narrow fine.regular).mono (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])) fine.thick
  grw [value, chi, map_sum, Finset.abs_sum_le_sum_abs, ← total, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => by grw [map_smul, smul_eq_mul, abs_mul, ← bound _ (good i).1 ((good i).2.mono le)]

end FormsAsCovers.Summit.Far.Long.Wider
