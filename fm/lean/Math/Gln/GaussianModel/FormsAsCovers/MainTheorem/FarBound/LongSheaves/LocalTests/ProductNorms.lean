import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.LocalTests.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.GraphTest

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Scales
open CategoryTheory RamanujanBound RamanujanBound.Axes Filter Topology Transport
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Tests (Cox Sheaves Filtration)
open FormsAsCovers.Near.Copy (whole)
open Fibres (derive polars)
open Layers (DegreeFunctionEnd limit)

variable {P ι : Type} [Divisors P] {d : ℕ} [NeZero d] {H : (convex P).Convex} {U Z : P → ℝ} {s : Set (P → ℝ)} {a b e : ℝ} {k : List ι}

theorem limit_add (C) (θ ξ : ℕ → Tests.Poly P) : limit H C (θ + ξ) = limit H C θ + limit H C ξ := by
  refine LinearMap.ext fun f => funext fun g => .trans (congrArg Fibres.exists_linearLimit.choose (funext fun j => ?_)) (map_add ..)
  simp

theorem limit_sub (C) (θ ξ : ℕ → Tests.Poly P) : limit H C (θ - ξ) = limit H C θ - limit H C ξ := eq_sub_of_add_eq (by rw [← limit_add, sub_add_cancel])

theorem limit_const (C) (π : Tests.Poly P) : limit H C (fun _ => π) = derive H C π := by
  refine LinearMap.ext fun f => funext fun g => (Fibres.exists_linearLimit.choose_spec tendsto_const_nhds).trans ?_
  have := congr($(Layers.derive_mem (H := H) (C := C) π _ ⟨.single g 1, rfl⟩) f 0)
  simp only [Module.End.mul_apply, Layers.translate_single, one_smul, add_comm g, zero_add] at this
  exact this.symm

theorem product_const (π : ι → Tests.Poly P) : product d H k (fun i _ => π i) = .proj 0 ∘ₗ derive H (Cox.const d 0) (k.map π).prod := by
  simp [product, limit_const, map_list_prod, Function.comp_def]

theorem prod_smul (N : ℝ) (f : ι → DegreeFunctionEnd H) : (k.map (N • f ·)).prod = N ^ k.length • (k.map f).prod := by
  induction k with
  | nil => simp
  | cons i k ih => rw [List.map_cons, List.prod_cons, ih, smul_mul_smul_comm]; simp [pow_succ']

variable (d) in
def Always (H : (convex P).Convex) (U : P → ℝ) (s : Set (P → ℝ)) (Φ : (P → ℝ) → (Deg H → ℝ) → ℝ → Prop) : Prop :=
  ∀ ⦃A : Type⦄ [Ring A] ⦃F : Filtration (convex P) d A⦄ ⦃R : Type⦄ [Ring R] [Algebra ℚ R] [BigLength R] ⦃h : Deg H⦄ ⦃E : (F.axes H).Mod R⦄,
    IsAmple (F.rich H) h → IsConvex (h.1 - U) → IsThickOnMajorant E → (∀ C ∈ s, Lies C E) → Φ h E.obj.chi (size h E)

namespace HasLimitingNorm
variable {θ : ℕ → Tests.Poly P} (h : HasLimitingNorm d U Z s θ a b)
include h

theorem mono {a' b'} (x : a ≤ a') (y : b ≤ b') : HasLimitingNorm d U Z s θ a' b' := Eventually.mono h fun _ h f u N l z ε p =>
  (h f u N l z ε p).mono fun _ h _ _ _ v t => (h v t).of_le (by have := t.2; gcongr)

theorem mild (cU : IsConvex U) (cZ : IsConvex Z) (a0 : 0 ≤ a) (b0 : 0 ≤ b) : ∀ᶠ T in (whole P).rich, ∀ ⦃H⦄ ⦃A : Type⦄ [Ring A] ⦃F : Filtration (convex P) d A⦄ ⦃R : Type⦄
    [Ring R] [Algebra ℚ R] [BigLength R] ⦃g : Deg H⦄ (S : Stage F R g), S.T = T → IsConvex (g.1 - U) → ∀ N ≥ (1 : ℝ), IsConvex (g.1 - N • Z) →
      Mild (fun M => ∀ C ∈ s, S.T.LiesOn C M) (N • limit H (Cox.const d 0) θ) (a + N * b) := by
  filter_upwards [h]
  rintro _ h H A _ F R _ _ _ g S rfl u N one z
  have N0 := one_pos.trans_le one
  have mem {u} (c : IsConvex u) (k : IsConvex (g.1 - u)) : S.T.H - u ∈ S.T.Nef := by simpa using S.sub_mem (r := 1) c (by simpa)
  convert (Mild.of_limit S.div (h S.fit (mem cU u) N one (mem (cZ.const_mul N0.le) z)) (by positivity)).smul N using 1
  · rw [S.const]
  · rw [abs_of_pos N0]; field_simp

end HasLimitingNorm

theorem Mild.within {T : Sheaves P} {Q : T.Ob → Prop} {Φ : DegreeFunctionEnd H} {M} (h : Mild Q Φ a) (q : Q M) : Layers.Within Φ M (a * T.mass M) := fun _ _ _ t => h.le t q

theorem Mild.everywhere {T : Sheaves P} {Q : T.Ob → Prop} {Φ : DegreeFunctionEnd H} (h : Mild Q Φ a) (p : 0 < a) (q : ∀ M, Q M) : Layers.Mild T Φ a :=
  ⟨h.1, p, fun _ _ x m w _ _ _ t => (h.3 m ⟨w.nonneg, fun c _ _ _ t => ge_of_tendsto (x := 𝓝[>] c) (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.mul_const x))
    (eventually_mem_nhdsWithin.mono fun _ l => w (t.2.trans_lt l) ((t.mono fun M _ => q M).of_le (le_of_lt l)))⟩).2 t (t.mono fun _ _ => trivial)⟩

variable {θ : ι → ℕ → Tests.Poly P} {Z : ι → P → ℝ} (cU : IsConvex U) (a0 : 0 ≤ a) (slim : ∀ i ∈ k, IsConvex (Z i) ∧ HasLimitingNorm d U (Z i) s (θ i) a 0)
include cU a0 slim

theorem eventually_norm : ∀ᶠ H in polars P, Always d H U s fun h χ m =>
    ∀ N ≥ (1 : ℝ), (∀ i ∈ k, IsConvex (h - N • Z i)) → N ^ k.length * |product d H k θ χ| ≤ a ^ k.length * m := by
  filter_upwards [eventually_stage (d := d) (k.finite_toSet.eventually_all.2 fun i m => (slim i m).2.mild cU (slim i m).1 a0 le_rfl)] with H all A _ F R _ _ _ h E am u thick on N one z
  obtain ⟨S, all⟩ := all R am
  obtain ⟨M, e, mass, chi⟩ := S.exists_out thick
  have := S.le (M := M) (.prod fun i m => all i m S rfl u N one (z i m)) fun C m => S.lies.2 (e ▸ on C m)
  simpa [prod_smul, abs_of_pos (one_pos.trans_le one), mass, chi, product] using this

theorem exists_finite (low : ∀ i ∈ k, IsConvex (U - Z i)) (near : ∀ i ∈ k, ∀ ε > 0, ∃ π, HasLimitingNorm d U 0 s (θ i · - π) 0 ε) {ε : ℝ} (ε0 : 0 < ε) : ∃ π, ∀ᶠ H in polars P,
    Always d H U s fun _ χ m => |product d H k θ χ - derive H (Cox.const d 0) π χ 0| ≤ ε * m := by
  obtain ⟨η, η0, small, one⟩ := ((Hall.Angles.Ordinary.small_mul (k.length * (a + 1) ^ k.length) ε0).and (Hall.Angles.Ordinary.small_mul 1 one_pos)).exists_gt
  choose! π near using fun i m => near i m η η0
  refine ⟨(k.map π).prod, ?_⟩
  filter_upwards [eventually_stage (d := d) (k.finite_toSet.eventually_all.2 fun i m => ((slim i m).2.mild cU (slim i m).1 a0 le_rfl).and
    ((near i m).mild cU .zero le_rfl η0.le))] with H all A _ F R _ _ _ h E am u thick on
  obtain ⟨S, all⟩ := all R am
  obtain ⟨M, e, mass, chi⟩ := S.exists_out thick
  have := S.le (M := M) (.change (a := a + 1) (b := η) (l := k) (f := (limit H (Cox.const d 0) <| θ ·)) (g := fun i => limit H (Cox.const d 0) fun _ => π i)
    (Q := fun M => ∀ C ∈ s, S.T.LiesOn C M) fun i m => by
      have x := (all i m).1 S rfl u 1 le_rfl ((u.add (low i m)).congr fun _ => by simp)
      have y := (all i m).2 S rfl u 1 le_rfl (by simpa using u.add cU)
      rw [one_smul] at x y
      replace y := limit_sub (H := H) _ (θ i) (fun _ => π i) ▸ y
      exact ⟨x.mono (by simp), (sub_sub_cancel (limit H _ (θ i)) _ ▸ x.sub y).mono (by linarith), y.mono (by nlinarith)⟩) fun C m => S.lies.2 (e ▸ on C m)
  rw [mass, chi] at this
  exact (congrArg (|_ - · E.obj.chi|) (product_const (d := d) (k := k) π)).ge.trans (this.trans (mul_le_mul_of_nonneg_right small.le (size_nonneg h E)))

end FormsAsCovers.Summit.Far.Scales
