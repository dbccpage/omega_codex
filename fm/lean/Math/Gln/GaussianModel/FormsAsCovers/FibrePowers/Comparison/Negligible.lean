import Gln.GaussianModel.FormsAsCovers.FibrePowers.Fraction.Defs
import Gln.GaussianModel.AllRanks.Variety.Cover.Units
import Gln.GaussianModel.AllRanks.Variety.CommonDenominators

noncomputable section
namespace FormsAsCovers.Powers
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Count Filter Topology
open GaussianFoundations.Laurent (Op OpHom Products)
open Grand.Variety (late ev od)
open Grand.Variety.Cover (Row)
open Grand.Volume (Exact sp)
open scoped Pointwise Grand.Volume

variable {F Ω : Lin} [Tensor F] [Tensor Ω] [Complete F] [Complete Ω] [Products F] [Products Ω] {k₀ : SubField F} {k : SubField Ω} [Exact k₀] [Exact k] {σ : SitedFieldEmbedding F Ω}

theorem covers_of_mem {X Y : Sys Ω} {N M : Set (Op Ω)} {q y : Op Ω} (ox : X.Over k ⊤) (oy : Y.Over k ⊤) (a : Row k X N) (b : Row k Y M) (u : IsUnit q)
    (h : ∀ s ∈ N, q * s ∈ Submodule.span (Op k.lin)ᵐᵒᵖ M ⊔ Variety.ideal (Op k.lin) y) : Sys.Covers k ‖y‖ Y X := fun C o Λ l => by
  obtain rfl | l := l.eq_or_lt
  · simp
  lift N to Finset (Op Ω) using a.finite
  lift M to Finset (Op Ω) using b.finite
  obtain ⟨S, ⟨-, Q, const, rep⟩, one, sep⟩ := Fraction.exists_row o (N ∪ M ∪ (q • N ∪ {y}))
  simp only [Volume.sep_union] at sep
  have row : Row k C S := ⟨Q, S, const, rep, one, rfl⟩
  have := Volume.tail_le_norm_add (Λ := Λ) (Volume.hull_mul_le_sup_ideal (K := Op k.lin) (S := q • N) (T := M) (Volume.finsetSpan_le.2 (Finset.forall_mem_image.2 h)) sep.2.1 sep.1.2 sep.2.2)
  rw [Fraction.smul_mul_set, tail_unit_smul u] at this
  simp only [Volume.tail, Finset.coe_mul, (a.mul sep.1.1 row).excess_eq (ox.mul o) l, (b.mul sep.1.2 row).excess_eq (oy.mul o) l] at this
  exact ((div_le_iff₀ l).1 this).trans_eq (by field)

variable (c : ∀ {ι : Type} [Finite ι] {A : F.Sub ι}, k₀ A → k (σ A))
include c

theorem covers_of_absorbs {X P : Sys F} {μ C θ : ℝ} {m : ℕ} (x : X.Over k₀ ⊤) (o : P.Over k₀ ⊤) (μ0 : 0 < μ) (C0 : 0 < C) (m0 : 0 < m) (full : 1 - θ ≤ X.hull k₀ μ / μ)
    (h : (C + 1) * ((P * X).hull k₀ (μ * C) / (μ * C)) < θ + C * (X.hull k₀ (μ * C) / (μ * C))) : Sys.Covers k ((m + 2) * θ + (m : ℝ)⁻¹) (sysMap σ X) (sysMap σ P) := by
  have row {X : Sys F} (x : X.Over k₀ ⊤) : ∃ S, Row k₀ X S := have ⟨Q, S, q, r, o⟩ := Volume.exists_rep x; ⟨_, Q, S, q, r, o, rfl⟩
  have map {X : Sys F} {S} : Row k₀ X S → Row k (sysMap σ X) (OpHom.ofFEmb σ '' S) := fun ⟨Q, A, q, r, o, e⟩ =>
    ⟨_, _, const_emb c q, map_mul (sysMap σ) X Q ▸ rep_emb c r, Finset.mem_image.2 ⟨1, o, map_one _⟩, by simp [e]⟩
  obtain ⟨⟨A, a⟩, N, n⟩ := And.intro (row x) (row o)
  have sum := Variety.excess_add_le (K := Op k₀.lin) μ0 C0 (Variety.tens N A) (od '' A)
  rw [Set.union_eq_right.2 (Variety.one_tens (T := A) ▸ Variety.tens_mono (Set.one_subset.2 n.one_mem) le_rfl), (n.tens a).excess_eq (o.mul x) (mul_pos μ0 C0),
    Row.excess_eq (S := od '' A) x (mul_pos μ0 C0) (a.move _)] at sum
  obtain ⟨q, -, u, g, y, small, mem⟩ := Variety.exists_unit_denominator (K := Op k₀.lin) (θ := θ) n.finite a.finite a.finite μ0 (by linarith) m0
  rw [a.excess_eq x μ0] at small
  obtain ⟨f, e⟩ := exists_constHom c
  refine (covers_of_mem (y := OpHom.ofFEmb σ y) (over_emb c o) (over_emb c x) (map (S := ev '' N) (n.move _)) (map (a.copy g)) ((u.map od).map (OpHom.ofFEmb σ))
    (Set.forall_mem_image.2 (Set.forall_mem_image.2 fun s i => ?_))).mono (by rw [OpHom.rank_map]; linarith)
  obtain ⟨z, i, _, ⟨w, rfl⟩, eq⟩ := Submodule.mem_sup.1 (mem s i)
  rw [← map_mul, ← (Variety.commute_evenEmbedding_oddEmbedding s q).eq, ← eq, map_add]
  exact Submodule.add_mem_sup (Variety.map_mem_span f (OpHom.ofFEmb σ).toRingHom.toAddMonoidHom (by simp [e]) i) (by simp)

def famMap (σ : SitedFieldEmbedding F Ω) : (ℕ → Sys F) →* ℕ → Sys Ω := (sysMap σ).compLeft ℕ

omit c [Complete F] [Complete Ω] [Products F] [Products Ω] in
theorem famMap_apply (N n) : famMap σ N n = sysMap σ (N n) := rfl

namespace Compositum
variable {J : Type} [Fintype J] {𝓕 : J → Factor} {φ₀ : Flow k₀} {φ : Flow k} {𝓚₀ : Compositum 𝓕 φ₀} {𝓚 : Compositum 𝓕 φ}
  (same : ∀ j (A : (𝓕 j).F.Sub Unit), σ (𝓚₀.emb j A) = 𝓚.emb j A)
include same

omit c in
theorem sysMap_prod (N) : sysMap σ (𝓚₀.prod N) = 𝓚.prod N := by
  simp only [prod_apply, map_prod]
  exact Finset.prod_congr rfl fun j _ => by rw [← (N j).sys_source]; simp only [sysMap_sys, same]

theorem negligible_map {P} (neg : 𝓚₀.smallness.Negligible late P) : 𝓚.smallness.Negligible late (famMap σ P) := fun δ d => by
  have r := Exact.rich k₀
  obtain ⟨Z, z, under⟩ := 𝓚₀.exists_under neg
  obtain ⟨m, big⟩ := exists_nat_one_div_lt (half_pos d)
  obtain ⟨θ, θ0, lt⟩ := exists_pos_mul_lt (half_pos d) (m + 3)
  obtain ⟨T, T0, _, C, C0, rays⟩ := hasRays 𝓕 (θ / 4) (by positivity) (δ / 3) (by positivity) 1
  obtain ⟨M, many⟩ := exists_nat_gt C
  filter_upwards [neg.systems, under (θ / 4 / (C + 1)) (by positivity), eventually_all.2 fun j => ((z j).pow M).within T0.le one_pos,
    (eventually_all_finset (.range M)).2 fun i _ => eventually_all.2 fun j => (z j).pow i (δ / 3) (by positivity), 𝓚₀.systems_family fun j => (z j).systems]
    with n o cov all small (y : (𝓚₀.prod (Z · n)).Over k₀ ⊤)
  obtain ⟨μ, μ1, L, V, v, one, rich, size, few⟩ := rays 𝓚₀ r ((Z · n) ^ M) all
  have μ0 := one_pos.trans_le μ1
  replace rich : (1 - θ / 4) * μ ≤ (𝓚₀.prod (∏ l ∈ .range L, V l ^ 2 ^ l)).hull k₀ μ := by
    refine le_trans (by simpa using rich 0) ?_
    obtain _ | L := L
    · simp [one 0]
    · rw [Finset.prod_range_succ', map_mul, pow_zero, pow_one, map_prod]
      exact hull_le_mul_left r (𝓚₀.over_prod (v 0)) (.prod fun l _ => map_pow 𝓚₀.prod _ _ ▸ (𝓚₀.over_prod (v _)).pow _) μ0.le
  generalize ∏ l ∈ .range L, V l ^ 2 ^ l = R at rich size few
  have oR := 𝓚₀.over_prod fun j => (size j).over
  have x (i : ℕ) := (y.pow i).mul oR
  have l := mul_pos μ0 C0
  rw [map_mul, map_pow, mul_comm C] at few
  obtain ⟨i, mem, step⟩ := Finset.exists_lt_of_sum_lt (s := .range M) (g := fun _ => θ / 4 * μ)
    (f := fun i => (𝓚₀.prod (Z · n) ^ (i + 1) * 𝓚₀.prod R).hull k₀ (μ * C) - (𝓚₀.prod (Z · n) ^ i * 𝓚₀.prod R).hull k₀ (μ * C)) <| by
      rw [Finset.sum_range_sub fun i => (𝓚₀.prod (Z · n) ^ i * 𝓚₀.prod R).hull k₀ (μ * C), Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      linear_combination few + (𝓚₀.prod (Z · n) ^ 0 * 𝓚₀.prod R).hull_nonneg (k := k₀) l.le + θ / 4 * μ * many
  replace few : (𝓚₀.prod (Z · n) ^ (i + 1) * 𝓚₀.prod R).hull k₀ (μ * C) ≤ θ / 4 * (μ * C) := by
    refine (hull_le_mul_left r (x _) (y.pow (M - (i + 1))) l.le).trans ?_
    rwa [← mul_assoc, pow_sub_mul_pow _ (Finset.mem_range.1 mem)]
  refine ⟨over_emb c o, (Z · n) ^ i * R, fun j => ⟨(small i mem j).1.mul (size j).over, ((𝓕 j).H.tilt_mul_le_two (small i mem j).1 (size j).over zero_le_one).trans
    (by linarith [(small i mem j).2, (size j).le zero_le_one])⟩, ?_⟩
  rw [← sysMap_prod same, map_mul 𝓚₀.prod, map_pow]
  refine (covers_of_absorbs c (θ := θ) (x i) o μ0 C0 m.succ_pos ((le_div_iff₀ μ0).2 ?_) ?_).mono (by push_cast; rw [← one_div]; linarith)
  · linarith [hull_le_mul_left r oR (y.pow i) μ0.le, mul_pos θ0 μ0]
  have := cov _ (x i) _ l.le
  rw [family, ← mul_assoc (𝓚₀.prod _), ← pow_succ'] at this
  grw [this]
  generalize (𝓚₀.prod (Z · n) ^ (i + 1) * 𝓚₀.prod R).hull k₀ (μ * C) = a, (𝓚₀.prod (Z · n) ^ i * 𝓚₀.prod R).hull k₀ (μ * C) = b at step few ⊢
  field_simp
  linear_combination 4 * C * step + 4 * few + θ * l

end Compositum
end FormsAsCovers.Powers
