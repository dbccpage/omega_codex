import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.CutPolynomialGrowth
import Gln.GaussianModel.FormsAsCovers.HallTheorem.Angles.RankInHeart

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Boundary.Good
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes Real FormsAsCovers.Tests FormsAsCovers.Tests.Mods MeasureTheory Set
open RamanujanBound.Descent (cone tri_cone ext_cone)
open FormsAsCovers.Hall.Angles (rank_of_above rank_of_below rank_of_below' dim_rankFn)
variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [IsTriangulated D] {τ : Stability D} {c θ φ : ℝ}

theorem mass_le_proj {X : D} (h : τ.Between (φ - 1 / 2) (φ + 1 / 2) X) : τ.mass X ≤ 2 * τ.proj φ X := by
  have := two_le_pi
  have := τ.mass_mul_cos_le' (θ := φ) (w := π / 3) h.mono (by angles) (by angles)
  rw [cos_pi_div_three] at this; linarith

theorem mass_across {I J K : D} (t : IsExt I J K) (i : τ.Between (φ - 1 / 100) (φ + 1 / 100) I) (j : τ.Between (φ - 1 / 100) (φ + 1 / 100) J)
    (k : τ.Between (φ - π / 2 - 1 / 2) (φ - π / 2 + 1 / 2) K) : 16 * τ.mass K ≤ τ.mass I := by
  have := two_le_pi
  have cos : -(1 / 100) ≤ cos (1 / 100 + π / 2) := by rw [cos_add_pi_div_two, neg_le_neg_iff]; exact sin_le (by norm_num)
  have a := τ.mass_mul_cos_le (θ := φ - π / 2) (w := 1 / 100 + π / 2) i.mono (by angles)
  have b := τ.mass_mul_cos_le (θ := φ - π / 2 + π) (w := 1 / 100 + π / 2) j.mono (by angles)
  rw [τ.proj_add_pi] at b
  nlinarith [mass_le_proj k, mass_le_proj (φ := φ) j.mono, τ.proj_additive φ t, τ.proj_additive (φ - π / 2) t, τ.mass_nonneg I, τ.mass_nonneg J,
    (τ.proj_le φ I).trans (τ.norm_Z_le I), (τ.proj_le φ K).trans (τ.norm_Z_le K)]

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {σ : Stability (𝔸.Mod R)} {y z : Axes.Form 𝒜} {Q : 𝔸.Mod R → Prop} {t : 𝔸.Mod R → ℝ}
  {M X Y : 𝔸.Mod R} {U : 𝔸.Mod R ⥤ D} [U.CommShift ℤ] [U.IsTriangulated]

def mulBy (y : Axes.Form 𝒜) (M : 𝔸.Mod R) : M ⟶ (tw y.g).obj M := ObjectProperty.homMk (M.obj.times y.cen y.g)

theorem mulBy_comm (f : X ⟶ Y) : f ≫ mulBy y Y = mulBy y X ≫ (tw y.g).map f := ObjectProperty.hom_ext _ (comp_times _)

variable (σ y Q t) in
structure Misses (c : ℝ) : Prop where
  tri : IsTriClass Q
  twist {M : 𝔸.Mod R} : Q M → Q ((tw y.g).obj M)
  lo {M : 𝔸.Mod R} (θ : ℝ) : Q M → Q (σ.lo θ M)
  narrow : σ.Lowers σ.toSlicing (tw y.g).obj (1 / 200)
  add {X M Y : 𝔸.Mod R} : IsExt X M Y → Q X → Q Y → t M = t X + t Y
  nonneg : 0 ≤ c
  le {M : 𝔸.Mod R} : Q M → |t M| ≤ c * σ.mass M
  zero {M : 𝔸.Mod R} : Q M → Kills y (𝟙 M.obj) → t M = 0

variable (σ τ U) in
structure Gentle : Prop where
  turns : σ.Turns τ.toSlicing U.obj (1 / 200)
  le (M : 𝔸.Mod R) : σ.mass M ≤ τ.mass (U.obj M)
  ge (M : 𝔸.Mod R) : τ.mass (U.obj M) ≤ 2 * σ.mass M

namespace Misses
variable (h : Misses σ y Q t c)
include h

theorem thin (g : Gentle τ σ U) (q : Q X) (b : σ.Between θ (θ + 1 / 200) X) (m : φ ∈ Ioc θ (θ + 1 / 200)) :
    |t X| ≤ 3 * c * (τ.rankFn φ).r (U.map (mulBy y X)) := by
  obtain ⟨_, _⟩ := m
  have := two_le_pi
  have a := h.narrow b.above
  obtain ⟨α, hα⟩ : ∃ α, α = φ - π / 2 - 1 / 200 := ⟨_, rfl⟩
  obtain ⟨I, p, i, e, -, ti, _, tp⟩ := Slicing.exists_image (θ := α) (tri_cone (mulBy y X)) b.below.mono a.mono
  obtain ⟨j, tk⟩ := tp.inv
  have lo := σ.below_lo α (cone (mulBy y X))
  have hi := σ.above_hi α (cone (mulBy y X))
  have bi : σ.Between (θ - 1 / 200) (θ + 1 / 200) I := ⟨ti.isExt.above₁ a hi, tp.isExt.below₂ b.below lo.mono⟩
  obtain ⟨J, p', i', rfl, -, tj, _, tq⟩ := Slicing.exists_image (θ := α + 1 / 100) ti bi.below.mono a.mono
  have bk := hi.between_lo (α + 1 / 100)
  have bj : σ.Between (θ - 1 / 200) (θ + 1 / 200) J := ⟨tj.isExt.above₁ a (σ.above_hi ..), tq.isExt.below₂ bi.below bk.below.mono⟩
  have ql := h.lo α (h.tri.ext₃ (ext_cone (mulBy y X)) q (h.twist q))
  have qi := h.tri.ext₂ tp.isExt q ql
  have kills := kills_sub (y := y) tk (lo.shift (θ := α + π) (-1)) (h.narrow bi.above) (by
    rw [Kills, ← show p.hom ≫ (p' ≫ i').hom = X.obj.times y.cen y.g from congr(($e).hom), (FinPart.isTri_iff.1 tk).zero_assoc, zero_comp])
  have mass := mass_le_proj (φ := φ) (g.turns.between bi).mono
  rw [← τ.rk_eq_proj (g.turns.between bi).mono] at mass
  rw [h.add tk.isExt (h.tri.shift _ ql) qi, h.zero (h.tri.shift _ ql) kills, zero_add, ← e, U.map_comp, U.map_comp,
    (τ.rankFn φ).onto_comp (rank_of_below (tp.map U) (g.turns.below lo)), (τ.rankFn φ).comp_inj _ (rank_of_above (tj.map U) (g.turns.above (σ.above_hi ..)))]
  obtain ⟨k, back⟩ := (tq.map U).inv
  have sum := (τ.rankFn φ).exact back
  have error := (τ.rankFn φ).le_src k
  rw [dim_rankFn] at sum error
  grw [τ.rk_le_mass, τ.mass_shift, g.ge] at error
  have : σ.mass I ≤ 3 * (τ.rankFn φ).r (U.map p') := by linarith [mass_across (φ := φ) tq.isExt bi.mono bj.mono bk.mono, g.le I, σ.mass_nonneg I]
  nlinarith [h.le qi, h.nonneg]

theorem abs_le_integral (g : Gentle τ σ U) {F : ℝ → ℝ} (int : Integrable F) (q : Q M) (le : ∀ φ, (τ.rankFn φ).r (U.map (mulBy y M)) ≤ F φ) :
    1 / 200 * |t M| ≤ 3 * c * ∫ φ, F φ := by
  have := h.nonneg
  have := two_le_pi
  have pos (φ) : 0 ≤ F φ := ((τ.rankFn φ).nonneg _).trans (le φ)
  obtain ⟨θ, a⟩ := σ.exists_above M
  obtain ⟨n, b⟩ : ∃ n : ℕ, σ.below (θ + 1 / 200 + n * (1 / 200)) M := by
    obtain ⟨φ, b⟩ := σ.exists_below M
    obtain ⟨n, l⟩ := exists_nat_ge (200 * (φ - θ))
    exact ⟨n, b.mono⟩
  grw [← setIntegral_le_integral (s := Ioi θ) int (.of_forall pos)]
  have slice {θ X} (q : Q X) (b : σ.Between θ (θ + 1 / 200) X) (le : ∀ φ ∈ Ioc θ (θ + 1 / 200), (τ.rankFn φ).r (U.map (mulBy y X)) ≤ F φ) :
      1 / 200 * |t X| ≤ 3 * c * ∫ φ in Ioc θ (θ + 1 / 200), F φ := by
    rw [← integral_const_mul]
    refine le_trans ?_ (setIntegral_ge_of_const_le (c := |t X|) measurableSet_Ioc (by simp) (fun φ m => by grw [h.thin g q b m, le φ m]) (int.const_mul _).integrableOn)
    rw [volume_real_Ioc_of_le (by linarith), add_sub_cancel_left, smul_eq_mul]
  replace le (φ) (_ : θ < φ) := le φ
  induction n generalizing M θ with
  | zero => exact (slice q ⟨a, b.mono (by simp)⟩ fun φ m => le φ m.1).trans <|
      mul_le_mul_of_nonneg_left (setIntegral_mono_set int.integrableOn (.of_forall pos) Ioc_subset_Ioi_self.eventuallyLE) (by positivity)
  | succ n ih => ?_
  have tri := σ.isTri (θ + 1 / 200) M
  have hi := σ.above_hi (θ + 1 / 200) M
  have ql := h.lo (θ + 1 / 200) q
  have qh := h.tri.ext₃ tri.isExt ql q
  rw [h.add tri.isExt ql qh, ← Ioc_union_Ioi_eq_Ioi (show θ ≤ θ + 1 / 200 by linarith),
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi int.integrableOn int.integrableOn]
  grw [abs_add_le, mul_add, mul_add]
  refine add_le_add (slice ql (a.between_lo _) fun φ ⟨l, _⟩ => le_trans ?_ (le φ l))
    (ih qh _ hi ((b.between_hi _).below.mono (by push_cast; linarith)) fun φ l => le_trans ?_ (le φ (by linarith)))
  · rw [← (τ.rankFn φ).comp_inj _ (rank_of_above ((tri.map (tw y.g)).map U) (g.turns.above (h.narrow hi))), ← U.map_comp, ← mulBy_comm, U.map_comp]
    exact (τ.rankFn φ).right ..
  · rw [← (τ.rankFn φ).onto_comp (rank_of_below' (tri.map U) (g.turns.below (σ.below_lo ..))), ← U.map_comp, mulBy_comm, U.map_comp]
    exact (τ.rankFn φ).left ..

theorem abs_le (g : Gentle τ σ U) (q : Q M) {Z : D} {u : U.obj M ⟶ Z} {v} (e : u ≫ v = U.map (mulBy y M)) : |t M| ≤ 1200 * c * τ.mass Z := by
  have := h.abs_le_integral g (τ.integrable_rk Z) q fun φ => by grw [← e, (τ.rankFn φ).left, (τ.rankFn φ).le_tgt]; simp
  rw [τ.integral_rk] at this
  linarith

theorem abs_le_cone (q : Q M) (k : Kills (y * z) (𝟙 M.obj)) : |t M| ≤ 1200 * c * σ.mass (res z ((tw y.g).obj M)) := by
  rw [kills_mul, Category.id_comp] at k
  obtain ⟨u, v, e⟩ := Mods.exists_factor k
  let i := FinPart.shiftIso (res z ((tw y.g).obj M)) (-1)
  have g : Gentle σ σ (𝟭 _) := ⟨⟨fun _ _ b => b.mono, fun _ _ b => b.mono⟩, fun _ => le_rfl, fun M => le_mul_of_one_le_left (σ.mass_nonneg M) one_le_two⟩
  simpa using h.abs_le g (Z := (res z ((tw y.g).obj M))⟦(-1 : ℤ)⟧) q (u := ObjectProperty.homMk (u ≫ i.inv)) (v := ObjectProperty.homMk (i.hom ≫ v))
    (ObjectProperty.hom_ext _ (by simpa [mulBy] using e))

end Misses
end FormsAsCovers.Boundary.Good
