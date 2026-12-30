import Gln.GaussianModel.FormsAsCovers.FibrePowers.Comparison.ConstantExtension
import Gln.GaussianModel.FormsAsCovers.FibrePowers.JointVariety.Numbers

namespace FormsAsCovers.Cover.Model
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Grand Grand.Count Filter Topology FormsAsCovers.Powers
open Grand.Volume (Exact Counter)
open Grand.Variety (late)
open scoped Pointwise Grand.Volume
noncomputable section
variable {F Ω : Lin} [Tensor F] [Tensor Ω] {k₀ : SubField F} {k : SubField Ω} {σ : SitedFieldEmbedding F Ω} {φ₀ : Powers.Flow k₀} {φ : Powers.Flow k} {𝓣₀ : Smallness φ₀} {𝓣 : Smallness φ}
  {W₀ N : ℕ → Sys F} {W₁ : ℕ → Sys Ω} {𝓢₀ : 𝓣₀.Stable late W₀} {𝓢 : 𝓣.Stable late W₁} {c v Λ : ℝ}

variable (σ 𝓢₀ 𝓢 c) in
structure Scales : Prop where
  const {ι : Type} [Finite ι] {A : F.Sub ι} : k₀ A → k (σ A)
  flow (t) (A : F.Sub Unit) : σ (φ₀.emb t A) = φ.emb t (σ A)
  negligible {Z} : 𝓣₀.Negligible late Z → 𝓣.Negligible late (famMap σ Z)
  dim : 𝓢.D = 𝓢₀.D
  pos : 0 < c
  big : ∃ W, Systems k₀ late W ∧ 𝓣₀.Bounded late W ∧ ∃ v > 0, (∀ Λ > 0, 𝓢₀.hull W Λ = min v Λ) ∧ ∀ Λ > 0, 𝓢.hull (famMap σ W) Λ = min (c * v) Λ

theorem hull_along_min (x : Systems k₀ late N) (e : ∀ Λ > 0, 𝓢₀.hull N Λ = min v Λ) {t : ℚ} (p : 0 < t) (l : 0 < Λ) :
    𝓢₀.hull (φ₀.along t N) Λ = min ((t : ℝ) ^ 𝓢₀.D * v) Λ := by
  have q : 0 < (t : ℝ) ^ 𝓢₀.D := by positivity
  rw [← mul_div_cancel₀ Λ q.ne', 𝓢₀.flow x (by positivity) p, e _ (by positivity), mul_min_of_nonneg _ _ q.le]

variable [Complete F] [Complete Ω]

variable (𝓢₀) in
theorem exists_meter (l : List (ℕ → Sys F)) : ∃ (P : _) (κ : ℕ → ℝ), 𝓣₀.Negligible late P ∧ (∀ n, 0 < κ n) ∧ l.Forall fun N => Systems k₀ late N →
    ∀ Λ ≥ 0, Tendsto (fun n => (P n * N n).hull k₀ (Λ * κ n) / κ n) late (𝓝 (𝓢₀.hull N Λ)) := by
  obtain ⟨P, κ, -, neg, pos, b⟩ := 𝓢₀.bases l.finite_toSet.countable
  exact ⟨P, κ, neg, pos, List.forall_iff_forall_mem.2 fun N m x Λ l => (b N m x).eq l ▸ tendsto_hullIn (neg.systems.mul x) pos l⟩

theorem Scales.hull_le (h : Scales σ 𝓢₀ 𝓢 c) (x : Systems k₀ late N) (l : 0 ≤ Λ) : 𝓢.hull (famMap σ N) (c * Λ) ≤ c * 𝓢₀.hull N Λ := by
  obtain ⟨W, w, bounded, v, v0, eq, eq'⟩ := h.big
  have c0 := h.pos
  have map {N} (x : Systems k₀ late N) : Systems k late (famMap σ N) := x.mono fun _ => over_emb h.const
  refine ge_of_tendsto (x := 𝓝[>] 0) (f := fun ε => c * (𝓢₀.hull N Λ + ε + 9 * ε * Λ)) ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by simp)] with ε ⟨e0, e1⟩
  obtain ⟨δ, δ0, first⟩ := 𝓢₀.small x l e0
  obtain ⟨η, η0, second⟩ := 𝓢₀.small (Λ := 2 * v) (ε := ε ^ 4 * v / 2) w (by positivity) (by positivity)
  obtain ⟨t, t0 : 0 < t, a, b⟩ := (eventually_mem_nhdsWithin.and ((bounded δ δ0).and (bounded η η0))).exists
  replace first := first _ a
  replace second := second _ b
  have y := w.along (φ := φ₀) t0
  have u0 : 0 < (t : ℝ) ^ 𝓢₀.D * v := by positivity
  have one {Λ} := hull_along_min (Λ := Λ) w eq t0
  have two {Λ} := hull_along_min (Λ := Λ) (map w) eq' t0
  rw [show φ.along t (famMap σ W) = famMap σ (φ₀.along t W) from funext fun n => by
    obtain ⟨_, _, e⟩ := (W n).exists_rep; simp only [famMap_apply, Powers.Flow.along_apply, ← e, Powers.Flow.flow_sys, sysMap_sys, h.flow], h.dim, mul_left_comm] at two
  clear a b
  generalize φ₀.along t W = Y, (t : ℝ) ^ 𝓢₀.D * v = u at *
  obtain ⟨P, κ, neg, p, A, B, C⟩ := exists_meter 𝓢₀ [Y, Y * W, Y * N]
  obtain ⟨S, μ, neg', q, A', B', C'⟩ := exists_meter 𝓢 [famMap σ (P * Y), famMap σ W, famMap σ N]
  have less {y : ℝ} (z : 0 < y) : (1 - ε ^ 2) * y < y := mul_lt_of_lt_one_left z (sub_lt_self _ (by positivity))
  refine (le_of_tendsto_of_tendsto (C' (map x) _ (by positivity)) (((C (y.mul x) Λ l).add_const (9 * ε * Λ)).const_mul c) ?_).trans (by gcongr)
  have z : 0 < 2 / ε ^ 4 * (c * u) := by positivity
  filter_upwards [neg'.systems, neg.systems.mul y, w, x, (A y u u0.le).eventually_const_le ((less u0).trans_eq (by simp [one u0])),
    (A' (map (neg.systems.mul y)) _ z.le).eventually_le_const (u := (1 + ε ^ 2) * (c * u)) (by
      grw [map_mul, 𝓢.negligible_mul_le (h.negligible neg) (map y) z.le, two z, min_le_left]
      exact lt_mul_left (by positivity) (by simp; positivity)),
    (B' (map w) (c * v) (by positivity)).eventually_const_le ((less (mul_pos c0 v0)).trans_eq (by simp [eq' _ (mul_pos c0 v0)])),
    (B (y.mul w) (2 * v) (by positivity)).eventually_lt ((B (y.mul w) v v0.le).add_const (ε ^ 4 * v)) (by
      have := 𝓢₀.hull_le_of_le (.of_under (.mul_self 𝓢₀.rich w y)) w (y.mul w) v0.le
      grw [second, ← this, eq v v0, eq _ (by positivity), min_self, min_le_left]
      linarith [show 0 < ε ^ 4 * v by positivity])] with n s o w x full few lo hi
  specialize p n
  specialize q n
  have un (y : ℝ) : c * μ n / κ n * (y * κ n) = c * y * μ n := by field_simp
  simp only [famMap_apply, Pi.mul_apply, mul_comm (S n), ← mul_assoc (P n)] at o few lo hi ⊢
  have := Commands.hull_le (ρ := c * μ n / κ n) h.const 𝓢₀.rich 𝓢.rich s ((isReadingFunction_hull h.const 𝓢₀.rich 𝓢.rich s).commands (u := u * κ n) (v := v * κ n) o w e0 e1
    (by positivity) (by positivity) (by positivity) (by rwa [← mul_assoc, ← le_div_iff₀ p]) (by rwa [un, ← mul_assoc _ _ (μ n), ← mul_assoc _ _ (μ n), ← div_le_iff₀ q])
    (fun b l => le_trans (by rwa [un, ← mul_assoc _ _ (μ n), ← le_div_iff₀ q]) (Sys.hull_mono (by positivity) l))
    (by rw [div_lt_iff₀ p, add_mul, div_mul_cancel₀ _ p.ne', mul_assoc 2, mul_assoc (ε ^ 4)] at hi; exact hi.le)) o x e0.le (by positivity) (mul_nonneg l p.le)
  rw [un] at this
  grw [this]
  generalize Sys.hull _ k₀ (Λ * κ n) = a
  exact le_of_eq (by field)

variable [Products F] [Products Ω]

def image (σ : SitedFieldEmbedding F Ω) (M : ℕ → Finset (Op F)) : ℕ → Finset (Op Ω) := fun n => (M n).image (OpHom.ofFEmb σ)

variable [Exact k₀] [Exact k]

theorem Scales.tail_le (h : Scales σ 𝓢₀ 𝓢 c) (M) (l : 0 < Λ) : 𝓢.counter.tail (image σ M) (c * Λ) ≤ 𝓢₀.counter.tail M Λ := by
  choose X r using fun n => Volume.exists_sys k₀ (M n)
  have share : Volume.share k late (image σ M) = Volume.share k₀ late M := tendsto_nhds_unique (Volume.tendsto_share ..) <| (Volume.tendsto_share ..).congr fun n => by
    obtain ⟨⟨z, m, d⟩, f, e⟩ := Variety.exists_sample (K := Op k₀.lin) (M n).finite_toSet, exists_constHom h.const
    rw [Volume.tail_one_eq m d, Volume.tail_one_eq (S := image σ M n) (map_mem_span_image₂ f (OpHom.ofFEmb σ).toRingHom e m) (Finset.forall_mem_image.2 fun s m => map_dvd _ (d s m))]
    exact ((OpHom.ofFEmb σ).rank_map z).symm
  refine (𝓢.stableTail_eq (M := image σ M) (X := famMap σ X) (fun n => rep_emb h.const (r n)) (mul_pos h.pos l)).trans_le (le_of_le_of_eq ?_ (𝓢₀.stableTail_eq r l).symm)
  rw [share]
  by_cases z : Volume.share k₀ late M = 0
  · simp [z]
  have := h.pos
  refine mul_le_mul_of_nonneg_left ?_ (ge_of_tendsto' (Volume.tendsto_share ..) fun _ => Volume.tail_nonneg)
  grw [h.hull_le (Volume.systems_of_share r z) l.le, mul_div_mul_left _ _ this.ne']

section
variable {σ τ : SitedFieldEmbedding Ω Ω} {𝓒 : Counter (Op k.lin) (Op Ω) late} (inv : ∀ A : Ω.Sub (Unit ⊕ Unit), σ (τ A) = A)
include inv

theorem image_image (M) : image σ (image τ M) = M := funext fun n => by
  have (a : Op Ω) : OpHom.ofFEmb σ (OpHom.ofFEmb τ a) = a := Op.graph_inj.1 (by simp only [graph_ofFEmb, inv])
  simp [image, Finset.image_image, Function.comp_def, this]

theorem Scales.tail_eq (h : Scales τ 𝓢 𝓢 c) (h' : Scales σ 𝓢 𝓢 c⁻¹) (M) (l : 0 < Λ) : 𝓢.counter.tail (image τ M) (c * Λ) = 𝓢.counter.tail M Λ :=
  (h.tail_le M l).antisymm (by simpa only [image_image inv, inv_mul_cancel_left₀ h.pos.ne'] using h'.tail_le (image τ M) (mul_pos h.pos l))

theorem tendsto_image (c0 : 0 < c) (h : ∀ M, ∀ Λ > 0, 𝓒.tail (image σ M) (c * Λ) = 𝓒.tail M Λ) : Tendsto (image σ) 𝓒.small 𝓒.small := by
  have copy (g : ℕ → Laurent.Sym) (M) : image σ (g • M) = g • image σ M := funext fun n => Finset.image_smul_comm _ _ _ (map_smul _ _)
  have mul (Z M) {Λ} (l : 0 < Λ) : 𝓒.tail (Variety.familyProduct (image σ Z) (image σ M)) (c * Λ) = 𝓒.tail (Variety.familyProduct Z M) Λ := by
    obtain ⟨g, g', a, e⟩ := Variety.exists_familyProduct Z M
    rw [← Vol.tail_familyProduct (g := g) (h := g') (mul_pos c0 l) (by rw [← copy, ← copy]; exact ⟨fun n => sep_image _ (a.1 n)⟩), ← h _ Λ l, e, ← copy, ← copy]
    exact congrArg (𝓒.tail · _) (funext fun n => (Finset.image_mul _).symm)
  refine Vol.tendsto_small.2 ⟨Vol.one_le_small.mono fun Z o n => Finset.one_subset.2 (Finset.mem_image.2 ⟨1, Finset.one_subset.1 (o n), map_one _⟩), fun M Λ l ε e => ?_⟩
  filter_upwards [(Vol.tendsto_small.1 tendsto_id).2 (image τ M) _ (div_pos l c0) ε e] with Z le
  rwa [← mul _ _ (div_pos l c0), ← h _ _ (div_pos l c0), image_image inv, mul_div_cancel₀ _ c0.ne'] at le

theorem agree_map (c0 : 0 < c) (h : ∀ M, ∀ Λ > 0, 𝓒.tail (image σ M) (c * Λ) = 𝓒.tail M Λ) {a b} (x : Vol.Agree 𝓒 a b) :
    Vol.Agree 𝓒 (OpHom.ofFEmb σ ∘ a) (OpHom.ofFEmb σ ∘ b) := by
  let f : (ℕ → ℕ → Op Ω) →* ℕ → ℕ → Op Ω := ((OpHom.ofFEmb σ).toRingHom.toMonoidHom.compLeft ℕ).compLeft ℕ
  have val (a m n) : f a m n = OpHom.ofFEmb σ (a m n) := rfl
  have same {a b} : Vol.Same 𝓒 a b → Vol.Same 𝓒 (f a) (f b) := by
    rintro ⟨d, ⟨unit, small⟩, rfl⟩
    exact ⟨f d, ⟨unit.map f, ((tendsto_image inv c0 h).comp small).congr fun m => funext fun n => by simp [image, Volume.single, val, ← Finset.singleton_one]⟩, (map_mul ..).symm⟩
  refine ⟨⟨x.central.unit.map f, fun g => ?_⟩, same x.same, same x.left, same x.right⟩
  convert same (x.central.copy g) using 1
  exacts [funext₂ fun m n => (map_smul (OpHom.ofFEmb σ) ..).symm, rfl]

end
end
end FormsAsCovers.Cover.Model
