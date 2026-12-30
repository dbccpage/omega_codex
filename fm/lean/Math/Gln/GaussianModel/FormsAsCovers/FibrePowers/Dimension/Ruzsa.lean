import Gln.GaussianModel.FormsAsCovers.FibrePowers.Dimension.UpperBound
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Dimension.Petridis

noncomputable section
namespace FormsAsCovers.Powers
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Hulls Grand Grand.Count Filter Topology
open Grand.Variety (late)
open Grand.Volume (vol)

variable {F Ω : Lin} [Tensor F] [Tensor Ω] [Complete F] [Complete Ω] {k₀ : SubField F} {k : SubField Ω} {σ : SitedFieldEmbedding F Ω} {Λ a b t u v : ℝ}

section
variable (c : ∀ {ι : Type} [Finite ι] {A : F.Sub ι}, k₀ A → k (σ A)) (r₀ : k₀.Rich) (r : k.Rich)
include c r₀ r

theorem HasFewFunctionsInMean.foreign {I : Type} {𝒰 : Ultrafilter I} {S : I → Sys Ω} {X V : I → Sys F} {κ μ : I → ℝ} (f : HasFewFunctionsInMean k 𝒰 ((sysMap σ <| X ·) * S) μ b) (o : Systems k 𝒰 S)
    (x : Systems k₀ 𝒰 X) (y : Systems k₀ 𝒰 V) (p : ∀ n, 0 < κ n) (q : ∀ n, 0 < μ n) (u0 : 0 < u) (v0 : 0 ≤ v) (full : u ≤ hullIn k₀ 𝒰 X κ u)
    (flat : HasFewFunctionsInMean k₀ 𝒰 (X * V) κ (hullIn k₀ 𝒰 (X * V) κ v)) : HasFewFunctionsInMean k 𝒰 ((sysMap σ <| V ·) * S) μ (b / u * v) := by
  have ox : Systems k 𝒰 ((sysMap σ <| X ·) * S) := Systems.mul (x.mono fun _ => over_emb c) o
  have ov : Systems k 𝒰 ((sysMap σ <| V ·) * S) := Systems.mul (y.mono fun _ => over_emb c) o
  intro L L0
  refine ge_of_tendsto (((continuous_mul_const v).tendsto (b / u)).mono_left (nhdsWithin_le_nhds (s := .Ioi (b / u)))) (eventually_mem_nhdsWithin.mono fun t lt => ?_)
  have t0 : 0 < t := (div_nonneg f.nonneg u0.le).trans_lt lt
  obtain ⟨Λ, l, big⟩ := ((eventually_ge_atTop v).and (eventually_ge_atTop (L / t))).exists
  have z := v0.trans l
  obtain ⟨γ, γ0, gap⟩ := exists_pos_mul_lt (sub_pos.2 ((div_lt_comm₀ u0 t0).1 lt)) u
  refine (hullIn_mono ov q L0 ((div_le_iff₀' t0).1 big)).trans ?_
  have lim : Tendsto (fun a : ℝ => t * v + t * Λ * (b / a) / γ) atTop (𝓝 (t * v)) := by
    simpa using ((((tendsto_const_nhds (x := b)).div_atTop tendsto_id).const_mul (t * Λ)).div_const γ).const_add (t * v)
  refine ge_of_tendsto lim ((eventually_gt_atTop 0).mono fun a a0 => ?_)
  refine (le_of_tendsto_of_tendsto (tendsto_hullIn ov q (by positivity)) ((((((tendsto_hullIn (x.mul y) p z).sub (tendsto_hullIn (x.mul y) p v0)).const_mul t).add
    (((tendsto_hullIn ox q a0.le).div_const a).const_mul (t * Λ))).div_const γ).const_add (t * v)) ?_).trans (by grw [flat Λ z, f a a0.le]; simp)
  filter_upwards [o, x, y, ((tendsto_hullIn x p u0.le).sub ((tendsto_hullIn ox q a0.le).div_const t)).eventually_const_le
    (show u * γ < _ by grw [f a a0.le, ← full]; exact gap)] with n o x y share
  have := p n
  have := q n
  obtain ⟨s, lo, hi⟩ := (isReadingFunction_hull c r₀ r o).exists_share (t := t * μ n / κ n) x y (mul_pos a0 (q n)) (by positivity) (mul_nonneg v0 (p n).le) (mul_le_mul_of_nonneg_right l (p n).le)
  have un (y : ℝ) : t * μ n / κ n * (y * κ n) = t * y * μ n := by field_simp
  specialize lo (u * κ n) (by positivity)
  have d := sub_nonneg.2 ((X n * V n).hull_mono (k := k₀) (mul_nonneg v0 (p n).le) (mul_le_mul_of_nonneg_right l (p n).le))
  have e := (sysMap σ (X n) * S n).hull_nonneg (k := k) (mul_pos a0 (q n)).le
  simp only [un, Pi.mul_apply, ← sub_div] at hi share ⊢
  generalize (X n * V n).hull k₀ (Λ * κ n) - _ = A, Sys.hull _ k (a * μ n) = B, Sys.hull _ k (t * Λ * μ n) = C at *
  have le : γ ≤ s := le_of_mul_le_mul_left (by grw [share, lo]; exact le_of_eq (by field)) u0
  obtain h | h := le_total C (t * v * μ n)
  · exact le_add_of_le_of_nonneg ((div_le_iff₀ this).2 h) (by positivity)
  · replace hi := (mul_le_mul_of_nonneg_right le (sub_nonneg.2 h)).trans hi
    field_simp at hi ⊢; linarith

end

theorem Compositum.hull_le_ratio {φ : Flow k} {J : Type} [Fintype J] {𝓕 : J → Factor} {𝓚 : Compositum 𝓕 φ} {W M : ℕ → Sys Ω} (𝓢 : 𝓚.smallness.Stable late W)
    {j : J} {X V : ℕ → Sys (𝓕 j).F} {P Q : Val (𝓕 j).E → ℝ} (p : IsPolytope P) (q : IsPolytope Q) (x : (𝓕 j).isUnits.Fills (𝓕 j).stable X (Toric.points P))
    (y : (𝓕 j).isUnits.Fills (𝓕 j).stable V (Toric.points Q)) (big : 0 < vol (𝓕 j).numbers P) (m : Systems k late M) (h : ∀ Λ ≥ 0, 𝓢.hull (𝓚.image j X * M) Λ ≤ b)
    (l : 0 ≤ Λ) : 𝓢.hull (𝓚.image j V * M) Λ ≤ b / vol (𝓕 j).numbers P * vol (𝓕 j).numbers (P + Q) := by
  have both := Toric.points_add p q ▸ x.mul y
  have v0 : 0 ≤ vol (𝓕 j).numbers (P + Q) := by simpa [both.hull_eq (p.add q)] using (𝓕 j).stable.hull_nonneg both.systems zero_le_one
  obtain ⟨Z, κ, first, second⟩ := (𝓕 j).stable.exists_reads₂ x.systems both.systems
  have neg : 𝓚.smallness.Negligible late (𝓚.image j Z) := fun δ d => 𝓚.small_emb j (first.negligible δ d)
  have o := (𝓚.systems_image x.systems).mul m
  obtain ⟨S, μ, a, c⟩ := 𝓢.exists_base₂ (neg.systems.mul o) ((𝓚.systems_image y.systems).mul m)
  rw [← c.eq l, mul_left_comm]
  refine HasFewFunctionsInMean.foreign (𝓚.const j) (𝓕 j).stable.rich 𝓢.rich (X := Z * X) (fun L z => ?_) (a.negligible.systems.mul m) first.systems y.systems first.pos a.pos big v0
    (by simp [first.eq big.le, x.hull_eq p big.le]) (fun L z => ?_) Λ l
  · change hullIn k late (𝓚.image j (Z * X) * _) μ L ≤ b
    grw [mul_left_comm, map_mul, mul_assoc, a.eq z, 𝓢.negligible_mul_le neg o z, h L z]
  · simp [mul_assoc, second.eq z, second.eq v0, both.hull_eq (p.add q) z, both.hull_eq (p.add q) v0]

end FormsAsCovers.Powers
